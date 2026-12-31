module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Lower.SharpGeometryFromWarpBounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.PassageThroughTwoBridges
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Straight
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List


open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Lower

open Set Filter
open scoped FastCol Topology
variable [Scale]

open scoped FastVector Hyper

/-! ## Loading the real models

Carry the single-step ward and split costs here as well (including
relevant synthesis input costs), so we have one slow diagonal choice
for the whole kit. -/

/-- Data on one real model, at standard `k` and with budget `P`. -/
structure Load (c : Cast) (k : ℕ) (T : VortexWinding.Twin) (W : VortexWinding.Ward)
    (S : VortexWinding.Split) (P : ℝ) : Prop where
  twin : T.Law k
  ward : W.Law T P
  split : S.Law W c
  degree : (T.m : ℝ) ≤ P
  jet (j z) : JetBoundAt j 2 (1 / P) T.c z P
  scale : Funds P S.scale
  shrink : Funds P S.shrink
  move : PotentialSynthesis.Device.Input P P S.move
  radius : 6 * (T.L : ℝ) ≤ P
  angle (j z) : JetBoundAt j 2 (1 / P) S.angle z P
  offset (j z) : JetBoundAt j 2 (1 / P) S.offset z P

omit [Scale] in
theorem load (c : Cast) (k : ℕ) : ∃ T W S P, Load c k T W S P := by
  obtain ⟨T, W, S, ht, hs, hw⟩ := VortexWinding.exists_wards c k
  have cheap := cheap hs.isMove hs.gev hs.support
  use T, W, S
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [hw, eventually_ge_atTop (T.m : ℝ),
    ht.gev_c.jetNorm_periodic ht.periodic, funds (one_pos.trans_le hs.scale_ge),
    funds hs.shrink_pos, cheap, eventually_ge_atTop (6 * (T.L : ℝ)),
    hs.angle_reg.jetNorm_periodic hs.angle_periodic,
      hs.offset_reg.jetNorm_periodic hs.offset_periodic]
    with P h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨ht, h₀, hs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- Representatives with standards improving, all costs slow. -/
structure Pier where
  c : Cast
  k : RepresentativeSequence ℕ
  T : RepresentativeSequence VortexWinding.Twin
  W : RepresentativeSequence VortexWinding.Ward
  S : RepresentativeSequence VortexWinding.Split
  P : RepresentativeSequence ℝ
  load (i) : Load c (k i) (T i) (W i) (S i) (P i)
  big : (Hyper.mk k).Big
  slow : P ≼ 1

theorem pier (c : Cast) : ∃ b : Pier, b.c = c := by
  choose T W S P h using load c
  obtain ⟨k, hk, hP⟩ := slow_diagonal P
  exact ⟨⟨c, k, _, _, _, _, fun i => h _, hk, hP⟩, rfl⟩

/-! ## The step -/

/-- Match one step with its asymptotic version. -/
structure Seed (T : RepresentativeSequence VortexWinding.Twin) (s : Single) : Prop where
  m : Hyper.mk (fun i => (T i).m) = s.m
  σ : Hyper.mk (fun i => ((T i).L : ℝ)) = s.σ
  α : Hyper.mk (fun i => (T i).scale) = s.α
  c ⦃z a⦄ : Represents z a → VRep (fun i => (T i).c (z i)) (s.c a)

namespace Pier
variable (b : Pier)

theorem twin (i) : (b.T i).Law (b.k i) := (b.load i).twin

theorem ward (i) : (b.W i).Law (b.T i) (b.P i) := (b.load i).ward

theorem split (i) : (b.S i).Law (b.W i) b.c := (b.load i).split

theorem pos i : 0 < b.P i := (b.ward i).P_pos

private theorem grows (n : ℕ) : Ev i, n ≤ b.k i := b.big n

/-- Degree dominates arbitrary standard powers of room growth. -/
private theorem degree (n : ℕ) : Ev i, ((b.T i).L : ℝ) ^ n ≤ (b.T i).m := by
  exact (b.grows n).mono fun i hi => ((b.twin i).cheap_knobs hi).1

theorem prepare : ∃ s, Seed b.T s := by
  obtain ⟨c, r, a⟩ := descend (X := 𝓡) (Y := CEu 2) b.slow b.pos (fun i => (b.load i).jet)
  have g : Regular (fun x => (c x).toVc) := CEu.toVc_smooth.regOn.after r.regOn
  exact ⟨{
    m := Hyper.mk fun i => (b.T i).m
    σ := Hyper.mk fun i => (b.T i).L
    α := Hyper.mk fun i => (b.T i).scale
    c := fun x => (c x).toVc
    m_small := Hyper.slow_mk.mpr (slow_mono b.slow
      (holds_of_all fun i => ⟨Nat.cast_nonneg _, (b.load i).degree⟩))
    m_big := fun n => (b.grows n).mono fun i hi => hi.trans (b.twin i).degree
    α_pos := by transfer i; exact (b.twin i).scale_pos
    det := by transfer i; exact (b.twin i).det
    σ_ge := holds_of_all fun i => (b.twin i).L_ge
    σ_le := b.degree
    regular_c := g
    periodic_c := fun hn x => congrArg CEu.toVc
      (periodic r.repOn (fun i => (b.twin i).periodic) hn x)
    jet_c := fun x => ⟨g.regAt univ_mem, (a x).bound⟩
    }, rfl, rfl, rfl, fun _ _ => r.repOn trivial⟩

end Pier

namespace Seed
variable {T : RepresentativeSequence VortexWinding.Twin} {s : Single}
  (r : Seed T s) {n : Hyper ℕ} {n' : RepresentativeSequence ℕ}
include r

theorem len (h : s.fits n) (e : Hyper.mk n' = n) :
    Represents (fun i => ((T i).m : ℝ) ^ n' i) (s.len n) :=
  s.represents_len h e (by rw [← r.m]; rfl)

theorem degree : Represents (fun i => ((T i).m : ℝ)) s.m.colNat :=
  Hyper.projectsTo_mk.mp (show (Hyper.mk _).up.ProjectsTo _ from
    r.m.symm ▸ s.m_small.poly.represents)

theorem size (h : s.fits n) (e : Hyper.mk n' = n) :
    Represents (fun i => ((T i).L : ℝ) ^ n' i) (s.size n) :=
  s.represents_size h e r.σ

theorem wid (e : Hyper.mk n' = n) :
    Represents (fun i => (T i).scale ^ n' i) (s.wid n) :=
  s.represents_wid e r.α

theorem cost (h : s.fits n) (e : Hyper.mk n' = n) :
    (fun i => 6 * ((T i).L : ℝ) ^ n' i) ≼ 1 :=
  slow_mul (Growth.const _) ((represents_small (r.size h e)).mpr (s.norm_size h).le)

end Seed

namespace Pier
variable (b : Pier)

/-- Even accumulated warp fees remain slow (at fitting depths). -/
theorem fee {s} (r : Seed b.T s) {n n'} (h : s.fits n) (e : Hyper.mk n' = n) :
    (fun i => (b.T i).K ^ n' i) ≼ 1 := by
  rw [← Hyper.slow_mk]
  change ((Hyper.mk (fun i => (b.T i).K)).ipow (Hyper.mk n')).Slow
  rw [e]
  apply h.pow_slow (holds_of_all fun i => zero_le_one.trans (b.twin i).K_ge)
  rw [← r.m]
  exact fun j => (b.grows j).mono fun i a => ((b.twin i).cheap_knobs a).2

theorem input (i) : PotentialSynthesis.Device.Input (b.P i) (b.P i) (b.T i).sail :=
  input_cycle ⟨(b.twin i).move,
    (b.twin i).supp.ball_of_closedBall.mono (Metric.ball_subset_ball (b.load i).radius),
    (b.ward i).move⟩

end Pier

/-! ## Memory sums -/

theorem turn {θ : Hyper Ang} {θ' : RepresentativeSequence Ang} (e : Hyper.mk θ' = θ) :
    Represents (fun i => Ang.real (θ' i)) (Hyper.colAng θ) := by
  subst θ
  exact Hyper.projectsTo_mk.mp (Hyper.moderate_toRealAng _).represents

private theorem get {l : RepresentativeSequence (List Ang)}
    {j : Hyper ℕ} {j' : RepresentativeSequence ℕ}
    (e : Represents j' j) :
    Represents (fun i => Ang.real (l i)[j' i]!) (Hyper.colAng ((Hyper.mk l).get j)) := by
  cases e
  apply turn
  transfer i
  simp [List.getElem!_eq_getElem?_getD]

namespace Seed
variable {T : RepresentativeSequence VortexWinding.Twin} {s : Single} (r : Seed T s)
  {l : Hyper (List Ang)} {l' : RepresentativeSequence (List Ang)}
include r

/-- The angle offset is faithfully represented, at fitting depths. -/
theorem off (h : s.fits l.length) (e : Hyper.mk l' = l) :
    Represents (fun i => (T i).off (l' i)) (s.off l) := by
  subst l
  unfold Single.off VortexWinding.Twin.off
  refine RepOn.hyperSum ?_ h.small.poly.card_range rfl
  exact fun _ _ _ e => (r.degree.sub Represents.one).mul (get e)

theorem tilt (h : s.fits l.length) (e : Hyper.mk l' = l)
    {θ : Hyper Ang} {θ' : RepresentativeSequence Ang} (a : Hyper.mk θ' = θ) :
    Represents (fun i => (T i).tilt (l' i) (θ' i)) (s.tilt l θ) :=
  (r.off h e).sub (turn a)

theorem memory (h : s.fits l.length) (e : Hyper.mk l' = l)
    {z x} (hz : Represents z x) :
    VRep (fun i => (T i).memory (l' i) (z i)) (s.memory l x) := by
  subst l
  change Represents (fun i => ((T i).memory (l' i) (z i)).ofLp) (s.memory _ x)
  simp only [VortexWinding.Twin.memory, WithLp.ofLp_sum, Single.memory]
  refine RepOn.hyperSum ?_ h.small.poly.card_range rfl
  intro j' j hj ej
  refine (r.c (((r.len (h.mono (Hyper.mem_range.mp hj).le) ej).mul hz).add
    (get ej))).smul (r.wid ?_)
  cases ej; rfl

theorem folded (h : s.fits l.length) (e : Hyper.mk l' = l)
    {y p} (hy : VRep y p) :
    VRep (fun i => (T i).folded (l' i) (y i)) (shift (s.off l) (s.fold l p)) := by
  have ej : Hyper.mk (fun i => (l' i).length) = l.length := by subst l; rfl
  have w := r.wid ej
  have m := r.memory h e (hy.comp 2)
  simp only [Fold.toFun, Single.fold_h, Single.fold_f, Single.fold_c, shift]
  rw [← mk3_add, add_zero]
  apply cases_fin_three
  · exact (w.mul (hy.comp 0)).add (m.comp 0)
  · exact (w.mul (hy.comp 1)).add (m.comp 1)
  · exact ((r.len h ej).mul (hy.comp 2)).add (r.off h e)

end Seed

/-! ## Ambient endpoints -/

section

omit [Scale] in
private theorem pair {d n : ℕ} {l r : ℝ}
    (h : l * r = (((d ^ 2 : ℕ) : ℝ) * d) ^ n) : (l * r) ^ 2 ≤ ((((d ^ 2 : ℕ) : ℝ)) ^ n) ^ 3 := by
  rw [h, Nat.cast_pow, ← pow_succ]
  simp only [← pow_mul]
  exact le_of_eq (congrArg ((d : ℝ) ^ ·) (by ring))

omit [Scale] in
private theorem suit {t : VortexWinding.Twin} {k} (h : t.Law k) (l : List Ang) :
    Suit (t.ambient l) (6 * (t.L : ℝ) ^ l.length) (t.K ^ l.length) ((t.m : ℝ) ^ l.length) where
  supp := h.ambient_supp _
  rates x := by
    obtain ⟨_, _, a, b, c, _, d⟩ := h.warp (t.turns l) l.length (cyc3.symm x)
    exact ⟨_, _, a, b, pair c, by simpa [VortexWinding.Twin.ambient] using (d 1).conjOrtho cyc3⟩

private theorem Pier.paid (b : Pier) {s} (r : Seed b.T s)
    {l : Hyper (List Ang)} {l'} (hl : s.fits l.length) (e : Hyper.mk l' = l) :
    Paid (fun i => (b.T i).ambient (l' i))
      (fun i => 6 * ((b.T i).L : ℝ) ^ (l' i).length)
      (fun i => (b.T i).K ^ (l' i).length)
      (fun i => ((b.T i).m : ℝ) ^ (l' i).length)
      (s.len l.length) := by
  subst l
  exact ⟨holds_of_all fun i => suit (b.twin i) _, r.cost hl rfl, b.fee r hl rfl, r.len hl rfl⟩

/-- The entire family and its relationship with the real motions. -/
structure Port extends Pier where
  t : Twin
  r : 𝓡
  seed : Seed T t.s
  sail : Boards (fun i => (T i).sail) P t.move r
  reel : Reel (fun i => (T i).ambient) {l | t.s.fits l.length} t.ambient

theorem port (c : Cast) : ∃ b : Port, b.c = c := by
  obtain ⟨a, rfl⟩ := pier c
  obtain ⟨s, d⟩ := a.prepare
  obtain ⟨m, r, b⟩ := board a.slow (holds_of_all a.input)
  obtain ⟨e, w⟩ := exists_reel (G := fun i => (a.T i).ambient)
    (S := {l | s.fits l.length}) (fun _ hl => (a.paid d hl rfl).exists_plays)
  exact ⟨⟨a, ⟨s, m, e⟩, r, d, b, w⟩, rfl⟩

theorem Port.warp (a : Port) {l : Hyper (List Ang)}
    (hl : a.t.s.fits l.length) : Warp (a.t.ambient l) ‖a.t.s.len l.length‖ :=
  (a.reel hl l.mk_seq).warp (a.paid a.seed hl l.mk_seq)

end

/-! ## Rooms -/

namespace Port
variable (a : Port) {l : Hyper (List Ang)}

/-- Occupants of either room get packed according to the same fold. -/
theorem place (h : a.t.s.fits l.length) {p} (hp : p ∈ strip 1) :
    a.t.s.fold l p ∈ rim ∧
    (0 < l.length → a.t.s.fold l p ∈ strip 0.4) ∧
    ∀ b, a.t.ambient l (room b p) =
      a.t.s.size l.length • room b (shift (a.t.s.off l) (a.t.s.fold l p)) := by
  obtain ⟨y, hy, o⟩ := occupant hp
  have e : Hyper.mk (fun i => (l.seq i).length) = l.length :=
    congrArg Hyper.length l.mk_seq
  have z := a.seed.folded h l.mk_seq hy
  have loose := strip_of Represents.one z (holds_of_all fun i => (a.twin i).folded_maps _ (o i))
  refine ⟨strip_subset_rim ((shift_mem_strip_iff _).mp loose), fun n => ?_, fun b => ?_⟩
  · have hn : Ev i, 0 < (l.seq i).length := by transfer i [n]; exact n
    exact (shift_mem_strip_iff _).mp (strip_of (Represents.ofScientific ..) z
      (hn.mono fun i m => VortexWinding.ctube_mono (by norm_num) (by norm_num)
        ((a.twin i).folded_lands m (o i))))
  · exact ((a.reel h l.mk_seq).endpoint (chamber hy (strip_subset_rim hp) b)).eq_of_eq
      ((chamber z (strip_subset_rim loose) b).smul (a.seed.size h e))
      (holds_of_all fun i => (a.twin i).ambient_placed _ _ _ (o i))

/-- No overlap: compare the two room locations via the ambient equivalence. -/
theorem same (h : a.t.s.fits l.length) {p q}
    (hp : p ∈ strip 1) (hq : q ∈ strip 1) :
    Same (a.t.s.fold l p) (a.t.s.fold l q) ↔ Same p q := by
  have g := (a.t.ambient l).injective.eq_iff (a := room false p) (b := room false q)
  rw [(a.place h hp).2.2 false, (a.place h hq).2.2 false] at g
  simp only [room, Bool.false_eq_true, ↓reduceIte] at g
  rw [smul_right_inj (a.t.s.size_pos h).ne', ← ring_rotate, ← ring_rotate] at g
  rwa [(O2.injective_act _).eq_iff,
    ring_eq (a.place h hp).1 (a.place h hq).1,
    ring_eq (strip_subset_rim hp) (strip_subset_rim hq)] at g

/-! ## Rehearsals -/

theorem nil : a.t.ambient .nil = .refl _ := by
  have f := a.reel (l := .nil) a.t.s.fits_zero (l' := fun _ => []) rfl
  refine Equiv.ext fun x => ?_
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  exact (f.endpoint hy).eq_of_eq hy (holds_of_all fun _ => by simp)

/-- Project a block update: around-the-circle rotations and dilations
in the physical chart → rehearsals in the sharp universe. -/
private theorem combine {l' : RepresentativeSequence (List Ang)}
    {j : Hyper (List Ang)} {j' : RepresentativeSequence (List Ang)}
    {G : RepresentativeSequence Motion} {e : AsymptoticVector3 → AsymptoticVector3}
      {z : RepresentativeSequence ℝ} {θ}
    (hl : a.t.s.fits l.length) (hj : a.t.s.fits j.length)
    (el : Hyper.mk l' = l) (ej : Hyper.mk j' = j)
    (hz : Represents z θ)
    (g : ∀ ⦃y x⦄, VRep y x → VRep (fun i => G i 1 (y i)) (e x))
    (m : ∀ i y, (a.T i).ambient (j' i) 1 y =
      (((G i).conjOrtho (Coil.spinZ (z i))).dilate (((a.T i).L : ℝ) ^ (l' i).length)) 1
        ((a.T i).ambient (l' i) 1 y)) (x) :
    a.t.ambient j x = rehearse (a.t.s.size l.length) θ e (a.t.ambient l x) := by
  have d := a.seed.size hl (n' := fun i => (l' i).length) (congrArg Hyper.length el)
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  refine ((a.reel hj ej).endpoint hy).eq_of_eq
    ((spin hz (g (spin hz.neg (((a.reel hl el).endpoint hy).smul
      (d.inv (a.t.s.size_pos hl).ne'))))).smul d)
    (holds_of_all fun i => ?_)
  rw [m, Motion.dilate_apply _ (pow_ne_zero _ (a.twin i).L_pos.ne'),
    Motion.conjOrtho_apply, Coil.spinZ_neg]

theorem recur (hl : a.t.s.fits l.length) (θ : Hyper Ang) (x) :
    a.t.ambient (l ++ Hyper.pureList θ) x =
      rehearse (a.t.s.size l.length) (a.t.s.tilt l θ) (a.t.move.f 1) (a.t.ambient l x) := by
  obtain ⟨l', el⟩ := exists_represents l
  obtain ⟨θ', u⟩ := exists_represents θ
  refine a.combine (G := fun i => (a.T i).sail)
    (j' := fun i => l' i ++ [θ' i]) hl ?_ el ?_
    (a.seed.tilt hl el u) (fun _ _ => a.sail.f Represents.one) ?_ x
  · rw [Hyper.length_append, Hyper.length_pureList]; exact hl.add a.t.s.fits_one
  · cases el; cases u; rfl
  · intro i y
    rw [VortexWinding.Twin.ambient_snoc, Motion.trans_apply, Motion.freeze_apply]

theorem append {j : Hyper (List Ang)} (hl : a.t.s.fits l.length) (hj : a.t.s.fits j.length) (x) :
    a.t.ambient (l ++ j) x =
      rehearse (a.t.s.size l.length) (a.t.s.off l) (a.t.ambient j) (a.t.ambient l x) := by
  obtain ⟨l', el⟩ := exists_represents l
  obtain ⟨j', ej⟩ := exists_represents j
  refine a.combine (G := fun i => (a.T i).ambient (j' i)) (j' := fun i => l' i ++ j' i)
    hl ?_ el ?_ (a.seed.off hl el) (fun _ _ => (a.reel hj ej).endpoint) ?_ x
  · rw [Hyper.length_append]; exact hl.add hj
  · cases el; cases ej; rfl
  · intro i y
    rw [VortexWinding.Twin.ambient_append _ _ (a.twin i).L_pos.ne', Motion.trans_apply]

/-- Zero-angle stack represented. -/
theorem stack {n n'} (h : a.t.s.fits n) (e : Hyper.mk n' = n) :
    Plays (fun i => (a.T i).stack (n' i)) (a.t.ambient (zeros n)) := by
  subst n
  simp_rw [← VortexWinding.Twin.ambient_zeros]
  exact a.reel h.zeros rfl

/-! ## All together -/

private theorem filled : a.t.s.Filled where
  image h n _ hp := (a.place h hp).2.1 n
  same := a.same

theorem taken : a.t.Taken a.T a.r where
  law := a.filled.law
  request := a.sail.request
  warp := a.warp
  nil := a.nil
  recur := a.recur
  append := a.append
  room h b _ hp := (a.place h hp).2.2 b
  ni := a.reel.ni
  ni_symm := a.reel.symm.ni
  r_ge := a.sail.ge
  r_norm := a.sail.unit
  ready := by
    refine ⟨_, _, a.sail.radius, slow_mul (Growth.const 2) a.slow, holds_of_all fun i => ?_⟩
    have h := a.input i
    have d : a.P i ≤ 2 * a.P i := le_mul_of_one_le_left (a.pos i).le (by norm_num)
    exact ⟨h.bound.one_le.trans d, le_rfl, h.move, h.supp.mono (Metric.ball_subset_ball d),
      h.bound.mono d⟩
  move_v := a.sail.v
  len := a.seed.len
  size := a.seed.size
  tilt h e := a.seed.tilt h e
  ambient h e := (a.reel h e).endpoint
  ambient_symm h e := (a.reel h e).symm.endpoint

end Port

end VorticityPreparation.Asymptotic.Wind.Lower

end

end OAI.MathematicalPhysics.NavierStokes
