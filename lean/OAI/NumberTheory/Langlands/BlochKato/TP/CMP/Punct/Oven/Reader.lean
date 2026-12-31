module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Meromorphic readings before transfer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

open scoped DC Classical

set_option backward.isDefEq.respectTransparency.types false in
/-- One test's evaluation context. -/
structure Reader where
  face : Finset ℕ
  row : F.Row face
  root : ℕ
  cut : Set (Paint K)
  Z : DC F.E.R
  port : Port F.F cut Z face root
  C : Curve F.E.R
  fil : C.Fil
  stamp : C.A →ₗ[F.E.R] Z
  lit : port.raft.On fil stamp
  joins : ∀ i, ∀ hi : i ∈ face, (port.reroot hi).Joined
  fin : cut.Finite
  nn : ∀ c ∈ cut, 0 ≤ c
  fresh : ∀ {d}, Pegs K face d → (F.heat face).Fresh F.F cut d
  full : F.T.Full (fun _ => C.L F.v)

theorem peg_pin (hi : i ∈ A) (a) : Pegs K A (F.pin i a) :=
  Pegs.tack hi _

theorem pin_drip (i a) : F.pin i a = drip K i (Finsupp.single F.v a) :=
  (drip_single K i _ _).symm

theorem Away.peg {F : Oven K} (h : F.Away A d) : Pegs K A d := by
  induction h with
  | zero => exact .zero
  | tack hi _ => exact Pegs.tack hi _
  | add _ _ h k => exact h.add k

namespace Reader

variable {F} (r : F.Reader)

abbrev loc := r.C.L F.v
abbrev tail := r.fil.tail F.v

def reading (p : Pegs K r.face d) :
    Fuel.Reading F.F (F.heat r.face) r.cut d (r.Z.cycles 0) where
  shot _ := (r.port.emb _).cycles 0
  inj ha := fun _ _ h =>
    Subtype.ext (r.port.inj (p.add (Away.peg ha)) (congrArg Subtype.val h))
  fit ha hb h _ := Subtype.ext (r.port.up (p.add (Away.peg ha)) (p.add (Away.peg hb)) h _)

def globe (p : Pegs K r.face d) : F.V r.face d →ₗ[F.E.R] r.C.A :=
  (LinearEquiv.ofInjective r.stamp r.lit.mono).symm.toLinearMap.comp
    ((Submodule.inclusion r.lit.range.ge).comp (r.reading p).view)

theorem stamp_globe (p : Pegs K r.face d) (x) :
    r.stamp (r.globe p x) = ((r.reading p).view x).val :=
  congrArg Subtype.val ((LinearEquiv.ofInjective r.stamp r.lit.mono).apply_symm_apply _)

theorem applied (p : Pegs K r.face d) (x) (hc : F.Away r.face c)
    (hx : x.val ∈ F.F.W (d+c)) :
    r.stamp (r.globe p x) =
      (r.port.emb (d+c)).f (rinse F.F r.cut _ ⟨x,hx⟩).val := by
  rw [r.stamp_globe,(r.reading p).applied x hc hx]
  rfl

theorem applied_le (p : Pegs K r.face d) (x) (hc : F.Away r.face c)
    (q : Pegs K r.face e) (h : e ≤ d+c) (hx : x.val ∈ F.F.W e) :
    r.stamp (r.globe p x) = (r.port.emb e).f (rinse F.F r.cut _ ⟨x,hx⟩).val := by
  rw [r.applied p x hc (F.F.W_mono h hx), ← r.port.up q (p.add hc.peg) h]
  rfl

def read (p : Pegs K r.face d) : F.V r.face d →ₗ[F.E.R] r.loc :=
  (r.C.ev F.v).comp (r.globe p)

theorem zero (p : Pegs K r.face d) (x) :
    r.read p x = 0 ↔ x.val ∈ (F.heat r.face).Deno F.F r.cut d := by
  rw [← (r.reading p).zero (r.fresh p), ← Subtype.coe_inj, ← r.stamp_globe]
  exact ((map_eq_zero_iff (r.C.ev F.v) (r.lit.good.inj F.v)).trans
    (map_eq_zero_iff r.stamp r.lit.mono).symm)

theorem read_mono (p : Pegs K r.face d) (q : Pegs K r.face e) (h : d ≤ e) (x) :
    r.read p x = r.read q ⟨x,F.V_sub h x.2⟩ := by
  obtain ⟨c,hc,hx⟩ := (F.heat r.face).pick F.F x.2
  apply congrArg (r.C.ev F.v)
  apply r.lit.mono
  rw [r.applied p x hc hx]
  exact (r.applied_le q ⟨x,F.V_sub h x.2⟩ hc (p.add (Away.peg hc)) (add_le_add_left h _) hx).symm

/-- Plain incidence on two tests of this oven. -/
structure Link (s : F.Reader) where
  sub : r.face ⊆ s.face
  f : r.C.Hom s.C
  α : r.Z ⟶d s.Z
  sync : Raft.Sync r.fil s.fil r.stamp s.stamp α f
  converts (d : Paint K) : F.F.To r.cut d s.cut d
  fits {d : Paint K} (p : Pegs K r.face d) : r.port.Fits s.port α (converts d).map

variable {r} {s : F.Reader}

theorem Link.natural (l : r.Link s) (p : Pegs K r.face d)
    (q : Pegs K s.face e) (h : d ≤ e) (x) :
    l.f.loc F.v (r.read p x) = s.read q ⟨x,F.V_mono l.sub h x.2⟩ := by
  obtain ⟨c,hc,hx⟩ := (F.heat r.face).pick F.F x.2
  rw [read,LinearMap.comp_apply,l.f.comm]
  apply congrArg (s.C.ev F.v)
  apply s.lit.mono
  rw [← l.sync.stamp,r.applied p x hc hx,l.fits (p.add (Away.peg hc))]
  exact (s.applied_le q ⟨x,F.V_mono l.sub h x.2⟩ (Away.widen hc l.sub)
    ((p.add (Away.peg hc)).widen l.sub) (add_le_add_left h _) hx).symm

variable (r)

theorem joined : r.port.Joined := r.joins r.root r.port.here

theorem free (h : F.Away r.face d) :
    ∃ u : Holes, u F.v = 0 ∧ r.port.Gain (drip K r.root u - d) := by
  induction h with
  | zero => exact ⟨0,rfl,by simpa using r.port.gain_zero⟩
  | @tack i p hi hp =>
    obtain ⟨u,hu⟩ := jet_cofinal p
    have hv : p ≤ jet (alter u F.v 0) := by
      intro x
      specialize hu x
      by_cases n : x.rational = F.v
      · simp [hp.dry x n,n]
      · simpa [n] using hu
    obtain ⟨w,g,n⟩ := r.joined.swap hi (alter u F.v 0)
    exact ⟨w,n F.v (by simp),g.mono ((Pegs.drip r.port.here _).sub (Pegs.tack hi p))
      (sub_le_sub_left (tack_mono K i hv) _)⟩
  | add _ _ h k =>
    obtain ⟨u,n,g⟩ := h
    obtain ⟨v,n',g'⟩ := k
    exact ⟨u+v, by simp [n,n'], by rw [map_add,add_sub_add_comm]; exact g.add g'⟩

theorem guard_tail (p : Pegs K r.face d) {u : Holes}
    (g : r.port.Gain (drip K r.root u - d)) (x) :
    r.read p x ∈ r.tail (-u F.v) := by
  obtain ⟨c,hc,hx⟩ := (F.heat r.face).pick F.F x.2
  obtain ⟨w,n,k⟩ := r.free hc
  refine r.lit.tail_iff.mpr ⟨-(u+w), by simp [n], ?_⟩
  change r.stamp _ ∈ r.port.strand _
  rw [map_neg,neg_neg,map_add]
  have h := g.add k
  rw [← add_sub_add_comm] at h
  exact h.le (p.add (Away.peg hc)) ⟨_,(r.applied p x hc hx).symm⟩

theorem bound (p : Pegs K r.face d) :
    ∃ a, ∀ x, r.read p x ∈ r.tail a := by
  obtain ⟨u,g⟩ := r.joined.reach p
  exact ⟨_, r.guard_tail p g⟩

theorem initial (x) : r.read Pegs.zero x ∈ r.tail 0 := by
  simpa using r.guard_tail Pegs.zero (u := 0) (by simpa using r.port.gain_zero) x

theorem deeper (p : Pegs K r.face d) (hi : i ∈ r.face) (a) :
    ∀ᶠ b in atTop, ∀ x, x.val ∈ F.V r.face (d - F.pin i b) → r.read p x ∈ r.tail a := by
  obtain ⟨u,g⟩ := r.joined.reach p
  let t := max (a + u F.v) 0
  obtain ⟨z,k⟩ := r.joins i hi _ r.port.here F.v t (le_max_right ..)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop z] with b b0 hb x hx
  let q := p.sub (F.peg_pin hi b)
  rw [← r.read_mono q p (sub_le_self _ (F.pin_nonneg b0)) ⟨x,hx⟩]
  refine r.fil.anti _ ?_ (r.guard_tail q (u := u - Finsupp.single F.v t) ?_ _)
  · simp; linarith [show a + u F.v ≤ t from le_max_left ..]
  · rw [map_sub]
    rw [← F.pin_drip]
    rw [← F.pin_drip,← F.pin_drip] at k
    have w : r.port.Gain (F.pin i z - F.pin r.root t) := ⟨k.pegs,k.step⟩
    have e : ∀ x y z w : Paint K, x-y-(z-w) = x-z+(w-y) := by intros; abel
    rw [e]
    exact g.add (w.mono ((F.peg_pin hi b).sub (F.peg_pin r.port.here t))
      (sub_le_sub_right (needle_mono _ hb) _))

private theorem abroad_root {u : Holes} (hu : -a ≤ u F.v) :
    ∃ c, F.Away r.face c ∧ -drip K r.root u ≤ F.pin r.root a + c := by
  let w := (-u - Finsupp.single F.v a) ⊔ 0
  have n : w F.v = 0 := by simp [w]; linarith
  refine ⟨drip K r.root w, .tack r.port.here
    ⟨jet_nonneg (le_sup_right), fun x h => by simp [h,n]⟩, ?_⟩
  rw [F.pin_drip,← map_neg,← map_add]
  exact drip_mono K _ (sub_le_iff_le_add'.mp le_sup_left)

theorem hits (p : Pegs K r.face d) (h : F.pin r.root a ≤ d)
    {x : r.C.A} (hx : r.C.ev F.v x ∈ r.tail (-a)) :
    ∃ y, r.read p y = r.C.ev F.v x := by
  obtain ⟨u,hu,z,e⟩ := r.lit.tail_iff.mp hx
  obtain ⟨c,hc,v⟩ := r.abroad_root hu
  have le := v.trans (add_le_add_left h _)
  have hz := r.lit.inc_cycle (e.symm ▸ r.lit.cycle x)
  obtain ⟨y,ey⟩ := (r.reading p).hits (r.fresh p) hc
    ((F.F.up r.cut le).cycles 0 ⟨z,hz⟩)
  refine ⟨y, congrArg (r.C.ev F.v) (r.lit.mono ?_)⟩
  rw [r.stamp_globe,ey]
  exact (r.port.up (Pegs.drip r.port.here u).neg (p.add hc.peg) le z).trans e

theorem dense (p : Pegs K r.face d) (h : F.pin r.root a ≤ d) (b) :
    r.tail (-a) ≤ (r.read p).range ⊔ r.tail b := by
  intro y hy
  obtain ⟨x,hx⟩ := r.lit.good.dense F.v (max (-a) b) y
  have k : r.C.ev F.v x ∈ r.tail (-a) := by
    simpa using (r.tail (-a)).sub_mem hy (r.fil.anti _ (le_max_left ..) hx)
  exact Submodule.mem_sup.mpr
    ⟨_, r.hits p h k, _, r.fil.anti _ (le_max_right ..) hx, add_sub_cancel _ _⟩

theorem tight (p : Pegs K r.face d) (hd : 0 ≤ d) (hb : 0 ≤ b) {x}
    (hx : r.read p x ∈ r.tail b) :
    x.val ∈ (F.heat r.face).Deno F.F r.cut d ⊔ F.V r.face (d - F.pin r.root b) := by
  let q := p.sub (F.peg_pin r.port.here b)
  obtain ⟨y,e⟩ := r.hits q (a := -b) (by simpa [sub_eq_add_neg])
    (x := r.globe p x) (by simpa)
  rw [r.read_mono q p (sub_le_self _ (F.pin_nonneg hb))] at e
  refine Submodule.mem_sup.mpr ⟨x.val-y.val, ?_, _, y.2, sub_add_cancel _ _⟩
  apply (r.zero p (x - ⟨y,F.V_sub (sub_le_self _ (F.pin_nonneg hb)) y.2⟩)).mp
  rw [map_sub]
  exact sub_eq_zero.mpr e.symm

end Reader

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
