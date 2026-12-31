module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
public import OAI.NumberTheory.Langlands.PNT.Primes
public import Mathlib.Analysis.Complex.Circle
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.Vague
import OAI.NumberTheory.Langlands.Horizon
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Prime Fourier criterion for horizon convergence
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw

open MeasureTheory.Langlands
open _root_.MeasureTheory PNT TimeGroup Filter Topology
open scoped ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (ν : Nat.Primes → Measure G)

private structure Good (f : TimeGroup G → ℝ) : Prop where
  cont : Continuous f
  comp : HasCompactSupport f
  tendsto : Tendsto (horizonSum ν f) atTop (𝓝 (∫ z, f z ∂kappa G))

variable [∀ p, IsFiniteMeasure (ν p)]

omit [Group G] [IsTopologicalGroup G] in
private lemma slice_int {f : TimeGroup G → ℝ} (h : Continuous f)
    (t : Multiplicative ℝ) (p) : Integrable (fun g => f (t, g)) (ν p) :=
  (h.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] in
private lemma mono {f g : TimeGroup G → ℝ}
    (cf : Continuous f) (cg : Continuous g) (kf : HasCompactSupport f)
    (kg : HasCompactSupport g) (le : f ≤ g) (t : ℝ) :
    horizonSum ν f t ≤ horizonSum ν g t :=
  hasSum_le (fun p => mul_le_mul_of_nonneg_left
    (integral_mono (slice_int ν cf _ p) (slice_int ν cg _ p) (fun _ => le _))
    (deltaPrime_pos p).le) (hasSum_horizonTerm kf t) (hasSum_horizonTerm kg t)

private lemma plus {f g : TimeGroup G → ℝ} (hf : Good ν f) (hg : Good ν g) :
    Good ν (f+g) := by
  refine ⟨hf.cont.add hg.cont, hf.comp.add hg.comp, ?_⟩
  have eq : horizonSum ν (f+g) = horizonSum ν f + horizonSum ν g := by
    ext y
    apply (hasSum_horizonTerm (hf.comp.add hg.comp) y).unique
    have e : horizonTerm ν (f+g) y = horizonTerm ν f y + horizonTerm ν g y := by
      ext p
      simp only [Pi.add_apply, horizonTerm, integral_add (slice_int ν hf.cont ..)
        (slice_int ν hg.cont ..), mul_add]
    rw [e]
    exact (hasSum_horizonTerm hf.comp y).add (hasSum_horizonTerm hg.comp y)
  rw [eq, integral_add' (hf.cont.integrable_of_hasCompactSupport hf.comp)
    (hg.cont.integrable_of_hasCompactSupport hg.comp)]
  exact hf.tendsto.add hg.tendsto

private def t (z : TimeGroup G) : ℝ := z.1.toAdd
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma ct : Continuous (t (G := G)) := continuous_toAdd.comp continuous_fst

omit [MeasurableSpace G] [BorelSpace G] in
private lemma comp {b : ℝ → ℝ} (hb : HasCompactSupport b) :
    HasCompactSupport (b ∘ t (G := G)) := by
  apply HasCompactSupport.intro
    (IsCompact.prod (s := (tsupport b : Set (Multiplicative ℝ))) hb isCompact_univ)
  intro z hz
  change b (t z) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hz ⟨h, trivial⟩)

private lemma via {A : Subalgebra ℝ C(TimeGroup G, ℝ)} (sep : A.SeparatesPoints)
    (test : ∀ b : C(ℝ, ℝ), HasCompactSupport b →
      ∀ p ∈ A, Good ν (fun z => b (t z) * p z)) :
    HorizonLaw ν := by
  intro f cf kf
  obtain ⟨b, onb, _, kb, bnd⟩ :=
    exists_continuous_one_zero_of_isCompact (kf.image ct) isClosed_empty (by simp)
  have k := comp (G := G) kb
  have eq z : b (t z) * f z = f z := by
    by_cases h : f z = 0
    · simp [h]
    · rw [onb (show t z ∈ t '' tsupport f from
        ⟨z, subset_closure (Function.mem_support.mpr h), rfl⟩)]
      exact one_mul _
  let M := ∫ z, b (t z) ∂kappa G
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, pos, sm⟩ : ∃ δ, 0 < δ ∧ (2*δ)*M < ε/2 := by
    have c : Continuous (fun d : ℝ => (2*d)*M) := by fun_prop
    exact ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
      ((c.continuousWithinAt).eventually (gt_mem_nhds (by simpa using half_pos hε)))).exists
  obtain ⟨p, pA, approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep ⟨f, cf⟩ k pos
  let q (a : ℝ) (z : TimeGroup G) := b (t z) * (p z + a)
  have g a : Good ν (q a) := test b kb _ (A.add_mem pA (A.algebraMap_mem a))
  have le z : q (-δ) z ≤ f z ∧ f z ≤ q δ z := by
    rw [← eq z]
    by_cases h : (b ∘ t) z = 0
    · simp [q, show b (t z) = 0 from h]
    · have r : |p z - f z| < δ :=
        (Real.norm_eq_abs _).symm.trans_lt (approx z (subset_closure (Function.mem_support.mpr h)))
      obtain ⟨rl, ru⟩ := abs_lt.mp r
      constructor
      · exact mul_le_mul_of_nonneg_left (by linarith only [ru]) (bnd (t z)).1
      · exact mul_le_mul_of_nonneg_left (by linarith only [rl]) (bnd (t z)).1
  let I := fun g : TimeGroup G → ℝ => ∫ z, g z ∂kappa G
  have iq a : Integrable (q a) (kappa G) :=
    (g a).cont.integrable_of_hasCompactSupport (g a).comp
  have int := cf.integrable_of_hasCompactSupport (μ := kappa G) kf
  have l : I (q (-δ)) ≤ I f := integral_mono (iq _) int fun z => (le z).1
  have u : I f ≤ I (q δ) := integral_mono int (iq _) fun z => (le z).2
  have shortcut : I (q δ) - I (q (-δ)) < ε/2 := by
    have e z : q δ z - q (-δ) z = 2*δ*b (t z) := by unfold q; ring
    dsimp [I]
    rw [← integral_sub (iq _) (iq _)]
    simp_rw [e, integral_const_mul]
    exact sm
  have ev₁ := (g (-δ)).tendsto.eventually
    (lt_mem_nhds (show I f - ε < I (q (-δ)) by linarith))
  have ev₂ := (g δ).tendsto.eventually
    (gt_mem_nhds (show I (q δ) < I f + ε by linarith))
  filter_upwards [ev₁, ev₂] with y hl hu
  rw [Real.dist_eq, abs_sub_lt_iff]
  have lo := hl.trans_le (mono ν (g _).cont cf (g _).comp kf (fun z => (le z).1) y)
  have up := hu.trans_le' (mono ν cf (g _).cont kf (g _).comp (fun z => (le z).2) y)
  change horizonSum ν f y - I f < ε ∧ I f - horizonSum ν f y < ε
  constructor <;> linarith

section
omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private def atom (r : C(ℝ, ℝ)) (c : ℂ) (χ : G →ₜ* Circle) : C(TimeGroup G, ℝ) :=
  ⟨fun z => r (t z) * (c * χ z.2).re,
   (r.continuous.comp ct).mul (by fun_prop)⟩

private inductive Test : C(TimeGroup G, ℝ) → Prop
  | single r c χ : Test (atom r c χ)
  | add {p q} : Test p → Test q → Test (p+q)

private lemma atom_mul (r s : C(ℝ, ℝ)) (c d : ℂ) (χ ψ : G →ₜ* Circle) :
    atom r c χ * atom s d ψ =
    atom (r*s) (c*d/2) (χ*ψ) + atom (r*s) (c*(conj d)/2) (χ*ψ⁻¹) := by
  ext z
  simp only [atom, ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.coe_mk,
    ContinuousMonoidHom.mul_apply, show ψ⁻¹ z.2 = (ψ z.2)⁻¹ from rfl,
    Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [mul_mul_mul_comm (r _) _ (s _), ← mul_add]
  congr 1
  rw [div_mul_eq_mul_div, mul_mul_mul_comm c d,
    div_mul_eq_mul_div, mul_mul_mul_comm c (conj d), ← map_mul]
  generalize c * (χ z.2 : ℂ) = a
  generalize d * (ψ z.2 : ℂ) = b
  simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma Test.mul {p q : C(TimeGroup G, ℝ)} (hp : Test p) (hq : Test q) :
    Test (p*q) := by
  induction hp with
  | add _ _ h k => rw [add_mul]; exact h.add k
  | single =>
    induction hq with
    | add _ _ h k => rw [mul_add]; exact h.add k
    | single => rw [atom_mul]; exact .add (.single ..) (.single ..)

private lemma const (a : ℝ) : Test (algebraMap ℝ C(TimeGroup G, ℝ) a) := by
  have e : algebraMap ℝ C(TimeGroup G, ℝ) a = atom 1 a 1 := by
    ext; simp [atom]
  rw [e]; exact .single ..

private def alg : Subalgebra ℝ C(TimeGroup G, ℝ) where
  carrier := {p | Test p}
  add_mem' := Test.add
  mul_mem' := Test.mul
  algebraMap_mem' := const

private lemma separates
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    (alg (G := G)).SeparatesPoints := by
  intro z w ne
  by_contra h
  have same r c χ : atom r c χ z = atom r c χ w :=
    of_not_not fun d => h ⟨_, ⟨_, Test.single .., rfl⟩, d⟩
  have e : t z = t w := by simpa [atom] using same (ContinuousMap.id ℝ) 1 1
  obtain ⟨χ, u⟩ := sep z.2 w.2 (fun d => ne (Prod.ext e d))
  apply u
  apply Subtype.ext
  apply Complex.ext
  · simpa [atom] using same 1 1 χ
  · simpa [atom] using same 1 Complex.I χ

end

lemma of_character
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (law : ∀ χ : G →ₜ* Circle, HasPNT primes
      (fun p => ∫ x, (χ x : ℂ) ∂ν p) (∫ x, (χ x : ℂ) ∂haarProb G)) :
    HorizonLaw ν := by
  have mass : HasPNT primes (fun p => (ν p).real Set.univ) 1 := by
    simpa using (law 1).map Complex.reCLM
  apply via ν (separates sep)
  intro b kb p tp
  change Test p at tp
  induction tp with
  | add hp hq h k =>
    simp only [ContinuousMap.add_apply, mul_add]
    exact plus ν h k
  | single r c χ =>
    refine ⟨(b.continuous.comp ct).mul (atom r c χ).continuous,
      (comp kb).mul_right, ?_⟩
    let g x := (c * (χ x : ℂ)).re
    let L := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)
    have e (μ : Measure G) [IsFiniteMeasure μ] :
        ∫ x, g x ∂μ = L (∫ x, (χ x : ℂ) ∂μ) :=
      L.integral_comp_comm ((show Continuous (fun x => (χ x : ℂ)) from
        continuous_subtype_val.comp χ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have h : HasPNT primes (fun p => ∫ x, g x ∂ν p) (∫ x, g x ∂haarProb G) := by
      simp_rw [e]
      exact (law χ).map _
    have bound p : ‖∫ x, g x ∂ν p‖ ≤ ‖c‖ • (ν p).real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; simp))
    let a := fun x => b x * r x
    have eq z : b (t z) * atom r c χ z = a (t z) * g z.2 := (mul_assoc ..).symm
    simp_rw [eq]
    have I : ∫ z, a (t z) * g z.2 ∂kappa G =
        (∫ x, a x) • (∫ x, g x ∂haarProb G) :=
      integral_prod_mul (μ := volume (α := Multiplicative ℝ)) a g
    rw [I]
    apply (h.vague (mass.smul ‖c‖) bound (show Continuous a from
      b.continuous.mul r.continuous) kb.mul_right).congr'
    refine Eventually.of_forall fun y => tsum_congr fun p => ?_
    change _ = _ * ∫ x, a (primes.L p - y) * g x ∂ν p
    rw [integral_const_mul]
    exact mul_assoc (deltaPrime p) (a _) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
