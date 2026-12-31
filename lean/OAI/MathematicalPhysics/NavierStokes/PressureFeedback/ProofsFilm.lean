module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.EstimateThroughOneTiltedStroke
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
import OAI.Analysis.AsymptoticField.MatrixNorm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Sector prices on a ray

The relative frame moves like 1 plus a shear. This is proved through
the full analytic extension from a small-error ODE.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise
variable [Scale]

open scoped FastMatrix

variable {J : AsymptoticMatrix3}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Shear.mild
    (h : RankOneShear.Shear J) : Geo.Mild J := by
  obtain ⟨v, n, rfl, -, hc⟩ := h
  intro c hi w
  rw [vecMulVec_mulVec, op_smul_eq_smul, clen_smul, mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_dot_le_clen ..) (clen_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc c hi) (clen_nonneg _)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Shear.motion
    (h : RankOneShear.Shear J) : Fare (fun z => 1 + z • J) 1 := by
  jets
  simpa using h.norm

/-- Expansion capitalized: a DayWear criterion but already at
frame level. -/
structure ArcTurn (J : AsymptoticMatrix3) (P : 𝓡 → AsymptoticMatrix3) (η : ℝ) : Prop where
  small : η < 1
  shear : RankOneShear.Shear J
  error : Fare (fun z => P z - 1 - z • J) η

variable {P : 𝓡 → AsymptoticMatrix3} {η : ℝ}

theorem ArcTurn.fare (h : ArcTurn J P η) : Fare P 1 := by
  simpa [sub_sub, h.small.le] using h.error.add h.shear.motion

theorem ArcTurn.centered (h : ArcTurn 0 P η) : Fare (fun z => P z - 1) η := by
  simpa using h.error

theorem ArcTurn.dual (h : ArcTurn J P η) (hd : ∀ z ∈ slit, (P z).det = 1) :
    ArcTurn (-Jᵀ) (fun z => (P z)⁻¹ᵀ) η := by
  have hi := h.fare.inv_unit_det hd
  have hm : Fare (fun z => 1 - z • J) 1 := by
    simpa [sub_eq_add_neg] using h.shear.dual.motion.transpose
  refine ⟨h.small, h.shear.dual, ?_⟩
  apply (((hi.matMul h.error).matMul hm).neg.transpose.mono (by simp)).congr
  intro z hz
  have a : (1 + z • J) * (1 - z • J) = 1 := by
    simpa [RankOneShear.slant, sub_eq_add_neg] using h.shear.slant_neg z
  dsimp only
  rw [mul_assoc, sub_sub (P z), sub_mul, a, mul_sub, ← mul_assoc,
    inv_mul_of_det_one (hd z hz)]
  simp [sub_eq_add_neg, add_assoc]
  exact add_comm ..

theorem ArcTurn.action {y : 𝓡 → AsymptoticVector3} (h : ArcTurn J P η)
    (hy : ∀ z ∈ slit, y z = P z *ᵥ y 0) :
    Fare (fun z => y z - y 0 - z • (J *ᵥ y 0)) (η * ‖y 0‖) := by
  apply (h.error.mulVec (LineExtensionBound.const ..)).congr
  intro z hz
  dsimp only
  rw [hy z hz, sub_mulVec, sub_mulVec, one_mulVec, smul_mulVec]

section

private theorem integrate {g g' : 𝓡 → AsymptoticMatrix3} {a : ℝ} (h : Fare g' a)
    (hg : NearlyInternalOn g slit) (hz : g 0 = 0)
    (hd : ∀ z ∈ slit, HasDerivAt g (g' z) z) :
    Fare g a :=
  (h.fare_of_deriv hg hd).mono (max_le (by simpa [hz] using h.nonneg) le_rfl)

/-- Integrate the ODE, taking advantage of nilpotence:
`JP - J` is small, so `P - 1 - zJ` is too.
Throughout, "small" denotes Fare budget η times
the cost of P, thus also paying for P by contraction. -/
theorem turn_of_ode (hj : RankOneShear.Shear J) (hf : HasLineExtensionBound solo P) (hz : P 0 = 1)
    {B : 𝓡 → AsymptoticMatrix3} (hd : ∀ z ∈ slit, HasDerivAt P (B z * P z) z)
    (hb : Fare (fun z => B z - J) η) (hη : η < 1) :
    ArcTurn J P η := by
  obtain ⟨m, hm, low⟩ := LineExtensionBound.priceTest.best hf (fun _ => LineExtensionBound.nonneg)
  have rem := hb.matMul hm
  have jp : Fare (fun z => J * P z - J) (η * m) := by
    refine integrate (((LineExtensionBound.const _ J).matMul rem).mono
      (mul_le_of_le_one_left rem.nonneg hj.norm)) ?_ (by simp [hz]) (fun z h => ?_)
    · exact ((NearlyInternalOn.const J).matMul hm.ni).sub (.const _)
    rw [← mul_assoc, mul_sub, hj.square, sub_zero, mul_assoc]
    let L := (LinearMap.mulLeft 𝓡 J).toContinuousLinearMap
    exact (L.hasFDerivAt.comp_hasDerivAt z (hd z h)).sub_const _
  have err : Fare (fun z => P z - 1 - z • J) (η * m) := by
    simp only [sub_sub]
    refine integrate ((rem.add jp).mono (max_self _).le)
      (hm.ni.sub hj.motion.ni) (by simp [hz]) (fun z h => ?_)
    rw [sub_mul, sub_add_sub_cancel]
    exact (hd z h).sub (dc_affine 1 J z)
  have drop : m ≤ max (η * m) 1 := low _ (by simpa [sub_sub] using err.add hj.motion)
  exact ⟨hη, hj, err.mono (by trop [drop, hb.nonneg, hm.nonneg, hη])⟩

end

variable {D : Set 𝓡} {p : Path} {t s w : 𝓡} {c : ℝ}

abbrev rel (p : Path) (t s : 𝓡) := (p s).1 * (p t).1⁻¹

lemma rel_self (ht : (p t).1.det = 1) : rel p t t = 1 :=
  mul_inv_of_det_one ht

lemma rel_deriv (ht : (p s).1.det = 1)
    (hs : HasDerivAt (fun x => (p x).1) (p s).2 s) (t : 𝓡) :
    HasDerivAt (rel p t) (A (p s) * rel p t s) s := by
  let L := (LinearMap.mulRight 𝓡 (p t).1⁻¹).toContinuousLinearMap
  rw [rel, ← mul_assoc, A_frame ht]
  exact L.hasFDerivAt.comp_hasDerivAt s hs

/-- Real-time estimate at small gap. -/
lemma rel_short_error (hp : Runs D p) (hd : uIcc t s ⊆ D)
    (hA : ∀ a ∈ uIcc t s, ‖A (p a)‖ ≤ c)
    (h : ‖s - t‖ * c < 1) : ‖rel p t s - 1‖ ≤ ‖s - t‖ * c := by
  have g : NearlyInternalOn (rel p t) (uIcc t s) :=
    (hp.reg.ni.mono hd).fst.matMul (.const _)
  have cp := (norm_nonneg _).trans (hA _ left_mem_uIcc)
  have hg := g.small_gronwall
    (fun _ hx => (rel_deriv (hp.det _ (hd hx)) (hp.deriv _ (hd hx)) t).hasDerivWithinAt)
    (fun _ hx => norm_matMul_le_of_le (hA _ hx) le_rfl) cp (by rwa [mul_comm])
  rw [rel_self (hp.det _ (hd left_mem_uIcc)), norm_one, mul_one, mul_comm] at hg
  exact hg.2

lemma rel_short (hp : Runs D p) (hd : uIcc t s ⊆ D)
    (hA : ∀ a ∈ uIcc t s, ‖A (p a)‖ ≤ c)
    (h : ‖s - t‖ * c < 1) : ‖rel p t s‖ ≤ 1 := by
  trop [rel_short_error hp hd hA h, h]

lemma rel_short_dual (hp : Runs D p) (hd : uIcc t s ⊆ D)
    (hA : ∀ a ∈ uIcc t s, ‖A (p a)‖ ≤ c)
    (h : ‖s - t‖ * c < 1) : ‖(rel p t s)⁻¹ᵀ - 1‖ ≤ ‖s - t‖ * c := by
  have d := hp.det _ (hd left_mem_uIcc)
  rw [← transpose_one, ← transpose_sub, Matrix.norm_transpose, rel,
    inv_ratio _ (by simp [d])]
  rw [uIcc_comm] at hd hA
  rw [norm_sub_rev s] at h ⊢
  exact rel_short_error hp hd hA h

section

lemma rel_turn (det : ∀ x ∈ D, (p x).1.det = 1)
    (hp : ∀ x ∈ D, HasDerivAt (fun s => (p s).1) (p x).2 x)
    (move : ∀ z ∈ slit, t + z * w ∈ D)
    (hf : HasLineExtensionBound solo (fun z => (ray p t w z).1))
    (hj : RankOneShear.Shear J) (hb : Fare (fun z => w • A (ray p t w z) - J) η)
    (hη : η < 1) :
    ArcTurn J (rel (ray p t w) 0) η := by
  have ht : t ∈ D := by simpa using move 0 zero_mem_slit
  change ArcTurn J (fun z => rel (ray p t w) 0 z) η
  simp only [rel, ray, zero_mul, add_zero]
  refine turn_of_ode hj (hf.loan.matMul (LineExtensionBound.const _ _)).filed ?_
    (fun z hz => ?_) hb hη
  · simpa using rel_self (det _ ht)
  · rw [smul_mul_assoc]
    exact (rel_deriv (det _ (move z hz)) (hp _ (move z hz)) t).scomp z (dc_affine t w z)

/-- A short ray, through its temporal solver Fare. -/
lemma rel_fare (hp : Runs D p)
    (move : ∀ z ∈ slit, t + z * w ∈ D)
    (air : Air (ray p t w) c)
    (h : ‖w‖ * c < 1) :
    Fare (fun z => rel p t (t + z * w) - 1) (‖w‖ * c) := by
  have m := (LineExtensionBound.const _ w).smul air.strain
  simpa [ray, rel] using (rel_turn hp.det hp.deriv move air.filed .zero (by simpa) h).centered

end

section
variable {x : AsymptoticVector3}

lemma rel_det (ht : (p t).1.det = 1) (hs : (p s).1.det = 1) : (rel p t s).det = 1 := by
  simp [rel, ht, hs]

lemma rel_vec (ht : (p t).1.det = 1) :
    (p s).1 *ᵥ x = rel p t s *ᵥ ((p t).1 *ᵥ x) := by
  rw [mulVec_mulVec, rel, mul_assoc, inv_mul_of_det_one ht, mul_one]

lemma rel_dual (ht : (p t).1.det = 1) :
    (p s).1⁻¹ᵀ *ᵥ x = (rel p t s)⁻¹ᵀ *ᵥ ((p t).1⁻¹ᵀ *ᵥ x) := by
  have hd : IsUnit (p t).1.det := by simp [ht]
  rw [mulVec_mulVec, rel, ← transpose_mul, inv_ratio _ hd,
    nonsing_inv_mul_cancel_left _ _ hd]

lemma ArcTurn.column (h : ArcTurn J (rel p 0) η) (ht : (p 0).1.det = 1)
    (hx : ‖(p 0).1 *ᵥ x‖ ≤ c) : Fare (fun z => (p z).1 *ᵥ x) c :=
  ((h.fare.mulVec (LineExtensionBound.const ..)).mono
    (by simpa using hx)).congr (fun _ _ => rel_vec ht)

lemma Air.rate (h : Air p c) (hd : ∀ z ∈ slit, (p z).1.det = 1)
    {B : ℝ} (hx : Fare (fun z => (p z).1 *ᵥ x) B) :
    Fare (fun z => (p z).2 *ᵥ x) (c * B) :=
  (h.strain.mulVec hx).congr fun z hz => by simp [A_frame (hd z hz)]

lemma ArcTurn.pole [Geo.SectorTheory] (h : ArcTurn J (rel p 0) η)
    (hd : ∀ z ∈ slit, (p z).1.det = 1) (k : AsymptoticVector3) :
    let K := fun z => (p z).1⁻¹ᵀ *ᵥ k
    Keel K ∧ Fare (fun z => (K z ⬝ᵥ K z)⁻¹) (‖K 0‖^2)⁻¹ := by
  intro K
  have d := hd 0 zero_mem_slit
  have u := h.dual (fun _ hz => rel_det d (hd _ hz))
  have b := Geo.SectorTheory.ray u.shear.mild u.small
    (u.action (y := K) fun _ _ => rel_dual d)
  exact ⟨b.1, by simpa using b.2⟩

end

/-! ## Tests of the sector criterion -/

structure Test (r : River) where
  ok : r.OK
  t : 𝓡
  mem : t ∈ r.D
  w : 𝓡
  dir : w ∈ r.S.dir t

variable {r : River} {h : ℝ} {flex : Prop}

def River.OK.point (hr : r.OK) (t : 𝓡) (ht : t ∈ r.D) : Test r :=
  ⟨hr, t, ht, 0, hr.zero t ht⟩

namespace Test
variable (d : Test r)

def τ (z : 𝓡) := d.t + z * d.w

def path (p : Path) : Path := fun z => p (d.τ z)
abbrev R := r.R d.t
abbrev Y := r.Y d.t

@[simp] theorem center : d.τ 0 = d.t := by simp [τ]

@[simp] theorem path_center (p) : d.path p 0 = p d.t := by simp [path]

theorem move (z) (hz : z ∈ slit) : d.τ z ∈ r.D :=
  ((d.ok.day _ d.mem _ d.dir).2 z hz).1

theorem span : ‖d.w‖ ≤ 1 := (d.ok.day _ d.mem _ d.dir).1

theorem depth : 1 ≤ d.R := d.ok.one_le _ d.mem

theorem det (hp : Runs r.D p) (z) (hz : z ∈ slit) : (d.path p z).1.det = 1 :=
  hp.det _ (d.move z hz)

end Test

theorem Wear.day (hp : Wear r p h c flex) (d : Test r) :
    DayWear (d.path p) d.w d.R h c r.η flex :=
  hp.arcs _ d.mem _ d.dir

theorem Wear.film [Geo.SectorTheory] (hp : Wear r p h c flex) (d : Test r) :
    Film (d.path p) d.w d.R d.Y h c r.η flex := by
  have a := hp.day d
  obtain ⟨J, hj, hf, ha⟩ := a.sector
  have u : ArcTurn J (rel (d.path p) 0) r.η :=
    rel_turn hp.det hp.deriv d.move a.filed hj ha d.ok.error_lt
  have det := d.det hp.toRuns
  have b : Shape d.R d.Y h c (d.path p 0).1 := by simpa using hp.size _ d.mem
  exact ⟨⟨J, hj, hf, u.error, ha⟩, fun k => ⟨(u.pole det k).1.fare, (u.pole det k).2⟩,
    fun _ hi => u.column (det _ zero_mem_slit) (b.hor _ hi),
    u.column (det _ zero_mem_slit) b.ver⟩

/-- In particular, in the flexible case. -/
theorem Film.turn (hr : r.OK) {R Y}
    (hp : Film p w R Y h c r.η flex) (hf : flex) :
    ArcTurn 0 (rel p 0) r.η := by
  obtain ⟨_, hj, h, k, -⟩ := hp.ratio
  cases h hf
  exact ⟨hr.error_lt, hj, k⟩

theorem Seed.openWear {Y : ℝ}
    (hr : r.OK) (hp : Seed r.S r.R Y c p) (hy : Y ≤ r.b^2) (hc : 1 ≤ c)
    (hw : ∀ t ∈ r.D, ∀ w ∈ r.S.dir t, ‖w‖ * c ≤ r.η) :
    Wear r p (c^2) (c^2) True := by
  refine ⟨hp.toRuns, one_le_pow₀ hc, le_rfl, fun t ht => ?_, fun t ht w h => ?_⟩
  · have k := hr.one_le t ht
    exact ((hp.point ht (hr.zero t ht)).raise (by trop) (by trop) (by trop) hy).toShape
  · have a := hp.day t ht w h
    have hb := ((LineExtensionBound.const _ w).smul a.strain).mono (hw t ht w h)
    refine ⟨a.mono (by trop [hc]), fun i hi => ?_,
      ⟨0, .zero, fun _ => rfl, by simpa⟩⟩
    have mv := Test.move ⟨hr, t, ht, w, h⟩
    have det := Test.det ⟨hr, t, ht, w, h⟩ hp.toRuns
    have u := rel_turn hp.det hp.deriv mv a.filed .zero (by simpa) hr.error_lt
    rw [sq, mul_div_assoc]
    apply a.rate det
    apply u.column (det _ zero_mem_slit)
    simpa [ray] using (hp.shape t ht).hor i hi

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
