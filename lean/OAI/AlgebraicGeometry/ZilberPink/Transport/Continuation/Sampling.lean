module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.SheetLifts

/-!
Sampling geometry.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open SurfaceMetric Exterior Metric
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {N d : ℕ} {rs rw : ℝ}
variable {s : ℂ} (b : Bridge Φ m rs rw)
  (v : φ ∈ Φ) (hs : ‖s‖ ≤ rs)
include b v hs

lemma zones {w : ℂ} (near : ‖w‖ ≤ rw) :
    (w ≠ 0 → w ∈ AnalyticChart m.P φ s) ∧ 1+w ∈ AnalyticChart m.P φ s := by
  obtain ⟨g,j⟩ := b.inside v hs near
  refine ⟨fun h => ?_,j⟩
  change m.P.value _ _ _ ≠ 0
  rw [m.rear.factor_value,ite_eq_left b.rear]
  exact mul_ne_zero g h

variable {D : ℝ} (sm : 8*exp (-D) ≤ rw) (rw1 : rw ≤ 1)
include sm rw1

lemma cross {w : ℂ} (hw : ‖w‖ = exp (-D)) {C k : ℝ} (big : 1 ≤ C) (dep : D ≤ C*k) :
    Edges (AnalyticChart m.P φ s) w 1 C k ∧ Edges (AnalyticChart m.P φ s) 1 w C k := by
  have d : exp (-C*k) ≤ exp (-D) := exp_le_exp.mpr (by linarith)
  have d0 := exp_pos (-D)
  suffices h : Edges (AnalyticChart m.P φ s) w 1 C k from
    ⟨h,h.right,h.left,h.ball_right,h.ball_left,by rw [dist_comm]; exact h.sep⟩
  refine ⟨by linarith,by simpa,fun z hz => ?_,fun z hz => ?_,?_⟩
  · rw [mem_ball] at hz
    have k := dist_triangle z w 0; simp at k
    exact (zones b v hs (by linarith)).1 (by rintro rfl; rw [dist_zero_left] at hz; linarith)
  · rw [mem_ball,dist_eq_norm] at hz
    simpa using (zones b v hs (w:=z-1) (by linarith)).2
  · have k := dist_triangle 0 w 1; simp at k; linarith

lemma lakeshore (co : ChartBranch m φ s N) (h : CircleQuotient) :
    ∃ B : BlaschkeData, B.cp = exp (-D) ∧ B.halo = h ∧
      B.dark ≤ (N+1:ℝ) * (2*D) ∧ SheetSection B φ s m := by
  let z : ℂ := exp (-D)
  have e : ‖z‖ = exp (-D) := by simp [z,Complex.norm_exp]
  have z0 := exp_pos (-D)
  have nz : z ≠ 0 := norm_pos_iff.mp (e.symm ▸ z0)
  have D0 : 0 ≤ D := by
    have := exp_le_one_iff.mp (show exp (-D) ≤ 1 by linarith)
    linarith
  have d : exp (-(2*D)) = exp (-D) * exp (-D) := by rw [← exp_add]; congr 1; ring
  let U := (AnalyticChart m.P φ s : Set ℂ)
  let S := {a : ℂ | a = 0 ∨ z/a ∉ U}
  have sub : S ⊆ insert 0 ((z / ·) '' Uᶜ) :=
    fun _ g => g.imp_right (fun i => ⟨_,i,div_div_cancel₀ nz⟩)
  have fin := ((co.size.1.image (z / ·)).insert 0).subset sub
  have far (a) (ha : a ∈ S) : 2*exp (-(2*D)) ≤ dist a z := by
    by_contra! k
    have l : exp (-D)/2 ≤ ‖a‖ := by
      have t := dist_triangle 0 a z; simp at t; nlinarith
    have p := lt_of_lt_of_le (half_pos z0) l
    have pn := norm_pos_iff.mp p
    have g : ‖z/a-1‖ ≤ rw := by
      rw [div_sub_one pn,norm_div,div_le_iff₀ p, ← dist_eq_norm, dist_comm]
      nlinarith
    exact (ha.resolve_left pn) (by simpa [U] using (zones b v hs g).2)
  let B : BlaschkeData := {
    cp := z
    holes := fin.toFinset
    halo := h
    cp_ne := fun g => by
      have := far _ (fin.mem_toFinset.mp g)
      rw [dist_self] at this; linarith [exp_pos (-(2*D))]
    cp_inside := mem_ball_zero_iff.mpr (by linarith)
    small := by
      intro a ha
      apply mem_ball_zero_iff.mpr
      by_contra! k
      have pa : 0 < ‖a‖ := by linarith
      have pn := norm_pos_iff.mp pa
      have low : ‖z/a‖ ≤ rw := by rw [norm_div,div_le_iff₀ pa,e]; nlinarith
      exact ((fin.mem_toFinset.mp ha).resolve_left pn) ((zones b v hs low).1 (div_ne_zero nz pn)) }
  refine ⟨B,rfl,rfl,(B.dark_le (fun _ ha => far _ (fin.mem_toFinset.mp ha))).trans ?_,
    fun _ ha g => ha.2 (fin.mem_toFinset.mpr (.inl g)),
    fun _ ha => not_not.mp (fun g => ha.2 (fin.mem_toFinset.mpr (.inr g)))⟩
  have l : S.ncard ≤ N+1 :=
    (Set.ncard_le_ncard sub ((co.size.1.image _).insert _)).trans
      ((Set.ncard_insert_le ..).trans (Nat.add_le_add_right
        (Set.ncard_image_le co.size.1 |>.trans co.size.2.2) _))
  rw [Set.ncard_eq_toFinset_card S fin] at l
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)

omit b v hs sm rw1
open VolumeComparison MeasureTheory

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
