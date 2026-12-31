module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Paint
public import OAI.NumberTheory.Langlands.BlochKato.SW.Notch

/-!
# Vertical Frobenius and projection fields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

lemma split_conj (p : B.C.split) (x) :
    B.C.paint (x * B.C.phiBase p * x⁻¹) = 1 := by
  simp [p.prop.2]

namespace Tinting
variable (h : B.τ.Arch) (p : B.C.split)
include h

lemma spin_wheel (x) : Spin (wheel B p x) :=
  spin h (by simp only [map_inv,split_conj,inv_one])

lemma continuous_wheel : Continuous (wheel B p) :=
  h.continuous.comp (((continuous_id.mul continuous_const).mul continuous_inv).inv)

lemma wheel_mul {a} (ha : B.C.paint a = 1) (x) :
    wheel B p (a*x) = wash (B.τ.T a) (wheel B p x) := by
  unfold wheel wash
  rw [← h.T_inv,← h.T_mul ha,
    ← h.T_mul' _ (show B.C.paint a⁻¹ = 1 by simp [ha])]
  simp [mul_assoc]

lemma continuous_crowd : Continuous (fun x => crowd (wheel B p x)) := by
  have := continuous_wheel h p
  unfold crowd; fun_prop

variable [NeZero n]

lemma mean_crowd :
    (∫ x, crowd (wheel B p x) ∂haarProb B.C.base.G) = demand B p • 1 :=
  average h (continuous_crowd h p) (by simp [crowd])
    (fun _ ha _ => by rw [wheel_mul h p ha, (spin h ha).wash_crowd])

lemma demand_range : demand B p ∈ Set.Icc 0 4 := by
  have npos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  constructor
  · exact integral_nonneg fun x => div_nonneg (spin_wheel h p x).tr_range.1 npos.le
  · unfold demand
    rw [← show (∫ _x, (4:ℝ) ∂haarProb B.C.base.G) = 4 by simp]
    apply integral_mono (integrable_compact ((continuous_tr.comp (continuous_crowd h p)).div_const _))
      (integrable_const _)
    intro x
    exact (div_le_iff₀ npos).mpr (by simpa using (spin_wheel h p x).tr_range.2)

/-- Projection field supported on one paint class. -/
lemma angles {x} {η : ℝ} (hx : 4 - η^2 ≤ wobble (wheel B p x)) :
    ∃ β ∈ Set.Icc (1 / (B.C.mask.d * (n : ℝ))) 1, ∃ P, Angles B p P η β := by
  obtain ⟨X,nx,b⟩ := notch (wheel B p x)
  have npos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have d : (1:ℝ) ≤ B.C.mask.d := by exact_mod_cast B.C.mask.d_pos
  let P (y) := wash (B.τ.T (y*x⁻¹)) X
  have c : Continuous P := by
    have := h.continuous
    unfold P wash; fun_prop
  refine ⟨tr X / (B.C.mask.d * (n : ℝ)), ⟨?_,?_⟩,P,c,?_,?_⟩
  · have := b.proj.tr_ge_one nx
    gcongr
  · apply (div_le_one (mul_pos (zero_lt_one.trans_le d) npos)).mpr
    exact (show tr X ≤ n from by simpa using b.proj.tr_range.2).trans
      (le_mul_of_one_le_left npos.le d)
  · rw [average h c
      (fun y => by unfold P; rw [← wash_adj,b.proj.adj])
      (fun a ha y => by unfold P; rw [mul_assoc,h.T_mul ha,wash_wash])]
    congr 1
    rw [← integral_mul_right_eq_self _ x]
    have e : (fun y => tr (P (y*x)) / n) =
        {y | B.C.paint y = 1}.indicator (fun _ => tr X / n) := by
      ext y
      simp only [P,mul_inv_cancel_right]
      by_cases hy : B.C.paint y = 1
      · simp [hy,(spin h hy).tr_wash]
      · simp [hy,h.T_zero hy,wash]
    rw [e,integral_indicator (clopen_paint B.C 1).isClosed.measurableSet,
      setIntegral_const,prob_paint,smul_eq_mul]
    ring
  · intro y
    refine ⟨_,hx,?_⟩
    by_cases hy : B.C.paint (y*x⁻¹) = 1
    · simpa only [← wheel_mul h p hy, inv_mul_cancel_right]
        using b.wash (spin h hy)
    · simp only [P,h.T_zero hy,wash,zero_mul]
      exact .zero ..

end Tinting

/-- Twisted test: mask the inverse reading. -/
def testFn (B : Movie K n 1) (f : Cub n → ℝ) :=
  {x | B.C.paint x = 1}.indicator (fun x => f (B.τ.T x⁻¹))

lemma test_zero {x} (hx : B.C.paint x ≠ 1) (f) :
    testFn B f x = 0 := by simp [testFn,hx]

lemma test_mean (f) (p : B.C.split) :
    B.C.classMean (testFn B f) p = ∫ x, f (wheel B p x) ∂haarProb B.C.base.G := by
  simp [Reel.classMean,testFn,wheel,split_conj]

variable (a : B.SW)
include a

lemma continuous_test {f : Cub n → ℝ} (c : Continuous f) :
    Continuous (testFn B f) :=
  (clopen_paint _ _).continuous_indicator (c.comp (a.tint.continuous.comp (f:=fun x => x⁻¹) continuous_inv))

variable [NeZero n]

lemma demand_mass (hz : B.τ.w = 0) :
    (∫ x, testFn B (fun F => tr (crowd F) / n) x ∂haarProb B.C.base.G) =
    2 / B.C.mask.d := by
  let μ := haarProb B.C.base.G
  let s := {x | B.C.paint x = 1}
  have h := a.tint.toArch
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : testFn B (fun F => tr (crowd F) / n) =
      fun x => s.indicator (fun _ => 2) x + (2/n) * tr (B.τ.T x) := by
    ext x
    unfold testFn s
    by_cases hx : B.C.paint x = 1
    · have hy : B.C.paint x⁻¹ = 1 := by simp [hx]
      simp [hx,(Tinting.spin h hy).crowd_eq]
      rw [h.T_inv,tr_adj]; field_simp; ring
    · simp [hx,h.T_zero hx]
  obtain ⟨x,hx,ne⟩ := a.nontrivial hz
  have m : MeasurableSet s := (clopen_paint _ _).isClosed.measurableSet
  have i : Integrable (fun x => tr (B.τ.T x)) μ :=
    integrable_compact (continuous_tr.comp h.continuous)
  rw [e,integral_add ((integrable_const _).indicator m) (i.const_mul _),
    integral_const_mul,through μ h.continuous tr tr_add tr_smul,
    Tinting.zero_mean h hx ne,tr_zero,mul_zero,add_zero,integral_indicator m,
    setIntegral_const, prob_paint, smul_eq_mul]
  ring

lemma wobbly (hz : B.τ.w = 0) :
    ∃ x, B.C.paint x = 1 ∧ 4 ≤ wobble (B.τ.T x) := by
  have c : IsCompact (B.τ.T '' {x | B.C.paint x = 1}) :=
    (clopen_paint _ _).isClosed.isCompact.image a.tint.continuous
  obtain ⟨y,hy,ne⟩ := a.nontrivial hz
  obtain ⟨_,⟨x,hx,rfl⟩,b⟩ := wobble_top c (a.connected hz).isPreconnected
    ⟨1,map_one _,a.tint.T_one⟩
    (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,show B.C.paint (x*x) = 1 by rw [map_mul,hx,one_mul],a.tint.T_mul hx _⟩)
    (by rintro _ ⟨x,hx,rfl⟩; exact Tinting.spin a.tint.toArch hx)
    ⟨_,⟨y,hy,rfl⟩,ne⟩
  exact ⟨x,hx,b⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
