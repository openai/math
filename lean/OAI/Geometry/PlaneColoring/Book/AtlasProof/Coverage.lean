module

public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage
public import OAI.Geometry.PlaneColoring.Book.AtlasProof.CoverageChecks
public import OAI.Geometry.PlaneColoring.Pipes.TicketCoverage
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Book.AtlasProof.Reframe
import OAI.Geometry.PlaneColoring.Book.AtlasProof.Clash
import OAI.Geometry.PlaneColoring.GapPathExtension

/-! From coverage checks to a good atlas. -/

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open Pipes

private lemma allowed_mono {a b : Nat} (hle : a ≤ b) {p : Pair} (h : Allowed b p) :
    Allowed a p :=
  ⟨⟨h.1.1, fun h1 => h.1.2 (h1.trans hle)⟩, fun h2 => h.2 (h2.trans hle)⟩

private lemma exclusiveBits (x f g n m mask : Bits)
    (hx : ((x &&& f) ||| ((~~~x) &&& n)) &&& mask = 0)
    (hy : ((x &&& g) ||| ((~~~x) &&& m)) &&& mask = 0) :
    ((n &&& g) ||| (m &&& f)) &&& mask = 0 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := congrArg (fun a : Bits => a[i]) hx
  have h2 := congrArg (fun a : Bits => a[i]) hy
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at *
  cases hx' : x[i] <;> cases hm : mask[i] <;> simp [hx',hm] at h1 h2 ⊢ <;> simp [h1,h2]

private lemma exclusive {k : Nat} {a b : Flags} {p : Q}
    (ha : Accept k a p) (hb : Accept k b p) :
    ¬ Conflict k a b := by
  rintro (h|⟨hk,h⟩)
  · exact h (exclusiveBits _ _ _ _ _ _ ha.1 hb.1)
  · apply h
    simpa only [BitVec.and_allOnes] using exclusiveBits (bits p) a.forbid b.forbid a.need b.need (BitVec.allOnes _)
      (by rw [ha.2 hk]; simp)
      (by rw [hb.2 hk]; simp)

section
variable (checks : CoverageChecks)
include checks

private lemma spread {i : Nat} (hi : i < orbits.size) (k : SymId)
    (hk : i < orbitSplit ∨ k.toNat < 16) : Spreads i k := by
  by_cases h : i < orbitSplit
  · let j := i*128 + k.toNat
    have hj : j < orbitSplit * 128 := by have := k.isLt; omega
    have h' := checks.spread j (by unfold spreadSize; omega)
    have hk' := k.isLt
    rw [spreadRow,spreadIndex,ite_eq_left hj,ite_eq_left hj,
      show j/128 = i by omega, show j%128 = k.toNat by omega] at h'
    simpa using h'
  · let j := orbitSplit * 128 + (i-orbitSplit)*16 + k.toNat
    have hj : ¬ j < orbitSplit * 128 := by omega
    have h' := checks.spread j (by unfold spreadSize; omega)
    rw [spreadRow,spreadIndex,ite_eq_right hj,ite_eq_right hj,
      show orbitSplit + (j - orbitSplit*128)/16 = i by omega,
      show j%16 = k.toNat by omega] at h'
    simpa using h'

private lemma orbit_cover (hc : SymCheck) {i : Nat} (hi : i < orbits.size)
    (g : GI) (hg : g.stab (orbits.row i).pair.p.ty) :
    Allowed (orbits.row i).last.toNat ((orbits.row i).pair.turn g) ∧
    Allowed (orbits.row i).last.toNat ((orbits.row i).pair.turn g).swap := by
  obtain ⟨e,hsmall⟩ := hc _ _ hg
  have h' := (spread checks hi (symId (orbits.row i).pair.p.ty g)
    (hsmall.imp_left (spread checks hi 0 (.inr (by decide))).1)).2
  rw [e] at h'
  exact h'

end

variable {H : Cover} {s : Score H} [Sound] [Census s]

/-- Both directions of a pair satisfy the stage condition. -/
private def Both (k : Nat) (v : View s) (a b : Ang) : Prop :=
  Allowed k (v.pair a b) ∧ Allowed k (v.pair b a)

private lemma via_orbit (checks : CoverageChecks) (hc : SymCheck)
    {i k : Nat} (hi : i < orbits.size) (hk : k ≤ (orbits.row i).last.toNat)
    (u v : View s) (hx : u.x = v.x)
    {a b : Ang} (hp : u.pair a b = (orbits.row i).pair) :
    Both k v a b := by
  have ht : (orbits.row i).pair.p.ty = u.ty := by rw [← hp]; exact u.pipe_ty _
  have h := orbit_cover checks hc hi (u.delta v) (by rw [ht]; exact u.stab_delta v hx)
  rw [← hp, u.pair_delta v hx] at h
  refine ⟨allowed_mono hk h.1, ?_⟩
  rw [v.pair_swap]
  exact allowed_mono hk h.2

private lemma pivot (z : Place) (sq : Square) (m : Match s z sq)
    {i : Ix} {g : GI} (p : Pivoted sq i g) :
    ∃ u : View s, u.x = z.pos i ∧
      u.pair (z.dir i false) (z.dir i true) = (sq.pair i).turn g := by
  obtain ⟨hi,hg⟩ := p
  rw [← m.ty i hi] at hg
  exact ⟨(m.view i hi).turn g hg, m.x i hi, by rw [View.pair_turn,m.pair]⟩

private lemma via_corner (checks : CoverageChecks) (hc : SymCheck)
    {k l : Nat} {z : Place} {sq : Square} (m : Match s z sq)
    (i : Ix) (hi : (sq.corner i).reached)
    (proj : Project) (h : ProjectsTo l sq i proj) (hkl : k ≤ l)
    (v : View s) (hx : z.pos i = v.x) :
    Both k v (z.dir i false) (z.dir i true) := by
  obtain ⟨stab,hkey,hk,e⟩ := h hi
  obtain ⟨u,x,ep⟩ := pivot z sq m ⟨hi,stab⟩
  rw [← ep] at e
  split at e
  · rw [← u.pair_swap] at e
    exact And.symm (via_orbit checks hc hkey (hkl.trans hk) u v (x.trans hx) e)
  · exact via_orbit checks hc hkey (hkl.trans hk) u v (x.trans hx) e

/-- Squares retained through stage k. -/
private def Retained (k : Nat) (sq : Square) : Prop :=
  ∃ i, i < stageZero ∧ k ≤ last i ∧ source.row i = sq

private lemma projection (checks : CoverageChecks) (hc : SymCheck)
    {k : Nat} (cov : Coverage s (Retained k)) :
    PairCoverage s (Allowed k) := by
  intro v a b
  obtain ⟨_,⟨row,hr,hk,rfl⟩,z,i,j,m,hi,hx,rfl,rfl⟩ := cov v.x v.node a b
  have h := via_corner checks hc m i hi _
    (allFour_apply (checks.corners row hr) i) hk v hx
  cases j
  · exact h.1
  · exact h.2

omit [Sound] [Census s] in
private lemma no_blocked {k : Nat} (cov : PairCoverage s (Allowed k))
    (v : View s) (a b : Ang) (e f : GapI) :
    ¬ Blocked k (v.pair a b) e f := by
  rintro ⟨he,hf,h,hbad⟩
  obtain ⟨c,hac,hbc⟩ := v.extend_gap a b e f he hf h
  rw [← hac, ← hbc] at hbad
  exact exclusive (cov v a c).1 (cov v b c).1 hbad

private lemma advance (checks : CoverageChecks) (hc : SymCheck)
    {k : Nat} (hk : k < 2) (cov : Coverage s (Retained k)) :
    Coverage s (Retained (k+1)) := by
  have pairs := projection checks hc cov
  apply cov.mono_actual
  rintro _ ⟨i,hi,hle,rfl⟩ z m
  by_cases lt : k < last i
  · exact ⟨i,hi,lt,rfl⟩
  exfalso
  have eq : k = last i := by omega
  subst k
  have low : finalSize ≤ i := by
    by_contra! h
    rw [last, ite_eq_left h] at hk
    omega
  have step := checks.paths (i-finalSize) (by omega)
  dsimp only at step
  rw [Nat.add_sub_of_le low] at step
  obtain ⟨pv,hblock⟩ := step
  obtain ⟨u,_,ep⟩ := pivot _ _ m pv
  rw [← ep] at hblock
  exact no_blocked pairs u _ _ _ _ hblock

omit [Sound] in
private lemma final_bound (i : Nat) (h : 2 ≤ last i) : i < finalSize := by
  unfold last at h
  split at h
  · assumption
  · split at h <;> omega

variable [H.Good] [H.CrossingCrown] [HasTickets s]

private lemma initial (checks : CoverageChecks) : Coverage s (Retained 0) := by
  have all : Coverage s (fun sq => ∃ i, i < total ∧ source.row i = sq) := by
    apply reframe HasTickets.coverage
    rintro _ ⟨r,hr,rfl⟩
    have h := checks.tickets r.toNat (BitVec.lt_def.mp hr)
    dsimp only at h
    rw [show BitVec.ofNat 18 r.toNat = r by simp] at h
    exact ⟨_,_,⟨_,h.1,rfl⟩,h.2⟩
  apply all.mono_actual
  rintro _ ⟨i,hi,rfl⟩ z m
  by_cases hr : i < stageZero
  · exact ⟨i,hr,Nat.zero_le _,rfl⟩
  have h := checks.queen (i-stageZero) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt hr)] at h
  exact (no_clash m _ _ h).elim

public theorem good (checks : CoverageChecks) (hc : SymCheck) : base.Good s := by
  have h1 : Coverage s (Retained 1) := advance checks hc (by decide) (initial checks)
  have h2 : Coverage s (Retained 2) := advance checks hc (by decide) h1
  constructor
  · apply h2.mono_actual
    rintro _ ⟨i,_,h,rfl⟩ _ _
    have hi : i < base.ns.toNat := final_bound i h
    refine ⟨BitVec.ofNat 18 i, ?_, (checks.prefixEq i hi).symm⟩
    rwa [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hi base.ns.isLt)]
  · exact fun v a b => (projection checks hc h2 v a b).2 (le_refl _)

end OAI.Geometry.PlaneColoring.Book.AtlasProof
