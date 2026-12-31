module

public import Mathlib.Algebra.Order.Group.PiLex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The algebra of sharp classes

ADS. Here: the trigonometric test. This really means only
standard frequencies are allowed; equivalently we can approximate
arbitrarily well in Price by (standard) trigonometric polynomials.
We also give synthesis from rapidly decaying standard coefficients.

Arcs and algebra of `Reg`. Characterization by soft spectra, after
demodulating.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Classical
open scoped ComplexConjugate

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Block]
variable {A : Type} [AddCommGroup A] [Module K A]
variable {k : KV 2}

theorem limited_lattice (hk : CartInt k) :
    Limited k ↔ ∃ m : Fin 2 → ℤ, k = fun i => ↑(m i) := by
  rw [limited_pi_iff, cartInt_pi, forall_congr' (fun _ => cartInt_k)] at *
  refine ⟨fun h => ?_, ?_⟩
  · choose m hm using fun i => (h i).exists_int (hk i)
    exact ⟨m, funext hm⟩
  · rintro ⟨m, rfl⟩ i
    simpa using Limited.real (↑(m i))

/-- Standard frequencies, with rapidly decaying coefficients. -/
@[expose] def Fast {B : Type} [Zero B] [Prices B] (f : KV 2 → B) : Prop :=
  (∀ k, CartInt k → f k ≠ 0 → Limited k) ∧
    ∀ p, {k | CartInt k ∧ ¬ Price p (f k)}.Finite

private theorem detect_lattice (hk : CartInt k) : DetectOn gridZ.set (· = k) := by
  refine (DetectOn.high (LiftsOn.id.sub (.const k)) 0).congr fun l hl => ?_
  have h := cartInt_pi.mp ((mem_gridZ_set.mp hl).sub hk)
  refine ⟨fun e => sub_eq_zero.mp (funext fun i => ?_), ?_⟩
  · simpa using (e.apply i).shadows.eq_intCast (cartInt_k.mp (h i))
  · rintro rfl
    simp

section

variable [Prices A] [Arcs A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Fast.lifts {f : KV 2 → A} (h : Fast f) : LiftsOn f gridZ.set := by
  refine .limit fun p => ?_
  let S := (h.2 p).toFinset
  have hs j : j ∈ S ↔ CartInt j ∧ ¬ Price p (f j) := Set.Finite.mem_toFinset _
  refine ⟨fun k => ∑ j ∈ S, if k = j then f j else 0, .sum (fun j hj => ?_), fun k hk => ?_⟩
  · refine .glue₂ (detect_lattice ((hs j).mp hj).1)
      (.ne LiftsOn.id (.const j)) (fun _ _ => Classical.em _) ?_ ?_
    · exact (LiftsOn.const (f j)).congr fun _ h => (ite_eq_left h.2).symm
    · exact (LiftsOn.const 0).congr fun _ h => (ite_eq_right h.2).symm
  · simp only [Finset.sum_ite_eq]
    split
    · rw [sub_self]; exact .zero
    · rw [zero_sub]
      exact (of_not_not (fun h => ‹k ∉ S› ((hs k).mpr ⟨hk, h⟩)) : Price p _).neg

theorem fast_of_lifts [IntegrationTheory] {f : KV 2 → A} (hf : LiftsOn f gridZ.set)
    (h : ∀ k, CartInt k → f k ≠ 0 → Limited k) : Fast f := by
  refine ⟨h, fun p => ?_⟩
  let v : KV 2 := fun _ => mon (-1)
  let D := gridBoxZ (-v) v
  let cast (m : Fin 2 → ℤ) : KV 2 := fun i => ↑(m i)
  let P m k := High p (f k) ∨ k = cast m
  have hd : D.set ⊆ gridZ.set := fun _ hk => hk.1
  have hdet m : DetectOn D.set (P m) := by
    have hc : CartInt (cast m) := cartInt_pi.mpr (fun _ => cartInt_k.mpr (.intCast _))
    exact ((DetectOn.high hf _).or (detect_lattice hc)).mono hd
  have hc k (hk : k ∈ D.set) : ∃ m, P m k := by
    by_cases hz : f k = 0
    · exact ⟨0, .inl (hz ▸ High.zero)⟩
    obtain ⟨m, hm⟩ := (limited_lattice hk.1).mp (h k hk.1 hz)
    exact ⟨m, .inr hm⟩
  obtain ⟨F, hF⟩ := D.compact_set.finite_subcover hdet hc
  refine ((F.finite_toSet.image cast).subset fun k hk => ?_)
  have hp := (h k hk.1 fun he => hk.2 (he ▸ Price.zero)).price
  have hm : k ∈ D.set := by
    rw [mem_gridBoxZ_set_pi]
    intro i
    have hb := abs_le.mp ((hp.apply i).high (show (-1:ℝ) < 0 by norm_num)).abs_lt_mon.le
    exact ⟨cartInt_pi.mp hk.1 i, fun _ => hb.1, fun _ => hb.2⟩
  obtain ⟨m, hf, e|e⟩ := hF k hm
  · exact (hk.2 e.price).elim
  exact ⟨m, hf, e.symm⟩

private def coord (i : Cart.Index A) : A →ₗ[K] K :=
  LinearMap.proj i ∘ₗ Cart.coord.toLinearMap

theorem Trig.lifts {f : KV 2 → A} (h : Trig f) : Lifts f :=
  .of_coord (.pi fun i => (h.scalar (Algebra.linearMap K KC ∘ₗ coord i)).re.congr
    fun a _ => KC.ofK_re (Cart.coord (f a) i))

variable [Module KC A] [IsScalarTower K KC A] {f : KV 2 → A}

theorem Trig.limited (hf : Trig f) (hk : CartInt k)
    (hne : fourierCoeffZ f k ≠ 0) : Limited k := by
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff KC, not_forall] at hne
  obtain ⟨L, h⟩ := hne
  change L (fourierCoeffZ f k) ≠ 0 at h
  rw [map_fourierCoeffZ] at h
  exact hf.finite (L.restrictScalars K) hk h

omit [Prices A] [Arcs A] [Cart A] in
private theorem splitLinear (L : A →ₗ[K] KC) :
    ∃ P Q : A →ₗ[K] KC, ∀ (z : KC) x, z • L x = P (z • x) + Q ((conj z) • x) := by
  let M := L.comp ((LinearMap.lsmul KC A KC.I).restrictScalars K)
  let u : KC := 2⁻¹
  refine ⟨u • (L - KC.I • M), u • (L + KC.I • M), fun z x => ?_⟩
  simp only [M, u, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, LinearMap.add_apply]
  have sr : z + conj z = algebraMap K KC (z.re + z.re) := by ext <;> simp
  have si : KC.I * (conj z - z) = algebraMap K KC (z.im + z.im) := by ext <;> simp
  rw [← smul_add]
  suffices z • L x = (2:KC)⁻¹ •
      (L ((z + conj z) • x) + KC.I • L ((KC.I * (conj z - z)) • x)) by
    rw [this, add_smul, mul_smul, sub_smul, map_add, smul_sub, map_sub, smul_sub]
    congr 1
    abel
  rw [sr, si, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul, map_smul]
  simp only [KC.smul_def, KC.ofK_add, smul_eq_mul]
  linear_combination -L x * KC.re_add_im z

theorem trig_iff : Trig f ↔
    Lifts f ∧ PeriodicZ f ∧ (∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → Limited k) := by
  refine ⟨fun h => ⟨h.lifts, h.periodic, fun _ => h.limited⟩, ?_⟩
  rintro ⟨hl, hp, hf⟩
  refine ⟨hp, fun L => hl.linear L, fun L k hk hn => ?_⟩
  obtain ⟨P, Q, h⟩ := splitLinear L
  have e : fourierCoeffZ (fun x => L (f x)) k =
      P (fourierCoeffZ f k) + Q (fourierCoeffZ f (-k)) := by
    simp only [fourierCoeffZ_apply, h, conj_waveZ, integralZ_add, map_integralZ]
  by_cases e₁ : fourierCoeffZ f k = 0
  · have h₂ := hf _ hk.neg fun hz => hn (by rw [e, e₁, hz]; simp)
    simpa only [neg_neg] using h₂.neg
  · exact hf k hk e₁

variable [FourierTheory]

include R in
theorem Trig.fast [IntegrationTheory] (h : Trig f) : Fast (fourierCoeffZ f) :=
  fast_of_lifts ((lifts_fourierCoeffZ h.lifts).mono (Set.subset_univ _)) (fun _ => h.limited)

omit [Module K A] [Arcs A] [Cart A] [Module KC A] [IsScalarTower K KC A] [FourierTheory] in
theorem Fast.gridSupport (h : Fast f) : GridSupportZ f :=
  ⟨0, fun _ hk hn => (h.1 _ hk hn).price⟩

include R

theorem Trig.synth (h : Trig f) : synthZ (fourierCoeffZ f) = f :=
  synthZ_fourierCoeffZ h.lifts h.periodic ⟨0, fun _ hk hn => (h.limited hk hn).price⟩

theorem Fast.coeff (h : Fast f) (hk : CartInt k) : fourierCoeffZ (synthZ f) k = f k :=
  fourierCoeffZ_synthZ h.lifts h.gridSupport hk

theorem Fast.trig (h : Fast f) : Trig (synthZ f) :=
  trig_iff.mpr ⟨lifts_synthZ h.lifts h.gridSupport, periodicZ_synthZ _, fun _ hk hn =>
    h.1 _ hk (h.coeff hk ▸ hn)⟩

theorem Trig.price_iff [PriceSMul KC A] (h : Trig f) (p : ℝ) :
    (∀ x, Price p (f x)) ↔ ∀ k, CartInt k → Price p (fourierCoeffZ f k) := by
  refine ⟨fun hp k _ => price_fourierCoeffZ (h.lifts.mono (Set.subset_univ _))
    (fun x _ => hp x) k, fun hp => ?_⟩
  have hl := lifts_fourierCoeffZ h.lifts
  rw [← h.synth]
  simpa only [min_self, mul_zero, add_zero] using price_synthZ (q := 0)
    (hl.mono (Set.subset_univ _)) (fun _ hk hn => (h.limited hk hn).price) hp

end

/-! ## Algebra -/

variable {B : Type} [AddCommGroup B] [Module K B]
variable {C : Type} [AddCommGroup C] [Module K C]

namespace Trig

variable {f g : KV 2 → A}

theorem linear (h : Trig f) (L : A →ₗ[K] B) : Trig (fun x => L (f x)) :=
  ⟨fun x y hy => congrArg L (h.periodic x y hy),
   fun M => h.scalar (M.comp L), fun M => h.finite (M.comp L)⟩

theorem add (hf : Trig f) (hg : Trig g) : Trig (fun x => f x + g x) where
  periodic x y hy := congrArg₂ _ (hf.periodic x y hy) (hg.periodic x y hy)
  scalar L := by
    simp only [map_add]
    exact (hf.scalar L).add (hg.scalar L)
  finite L k hk hn := by
    simp only [map_add, fourierCoeffZ_add] at hn
    by_cases hz : fourierCoeffZ (fun x => L (f x)) k = 0
    · rw [hz, zero_add] at hn
      exact hg.finite L hk hn
    · exact hf.finite L hk hz

theorem neg (h : Trig f) : Trig (fun x => -f x) :=
  h.linear (-LinearMap.id)

theorem sub (hf : Trig f) (hg : Trig g) : Trig (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul (h : Trig f) (r : K) : Trig (fun x => r • f x) :=
  h.linear (r • LinearMap.id)

theorem pair {g : KV 2 → B} (hf : Trig f) (hg : Trig g) : Trig (fun x => (f x, g x)) := by
  simpa using (hf.linear (LinearMap.inl K A B)).add (hg.linear (LinearMap.inr K A B))

theorem zero : Trig (fun _ => (0 : A)) where
  periodic _ _ _ := rfl
  scalar _ := .const _
  finite _ _ _ hn := by
    simp only [map_zero, fourierCoeffZ_zero] at hn
    exact (hn rfl).elim

theorem sum {ι : Type*} {S : Finset ι} {f : ι → KV 2 → A}
    (h : ∀ i ∈ S, Trig (f i)) : Trig (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_coord [Prices A] [Arcs A] [Cart A]
    (h : ∀ i, Trig (fun x => Cart.coord (f x) i)) : Trig f := by
  let := Fintype.ofFinite (Cart.Index A)
  suffices Trig (fun x => ∑ i, Cart.coord (f x) i • Cart.unit i) by
    simpa only [Cart.sum_coord] using this
  exact sum fun i _ => (h i).linear (LinearMap.toSpanSingleton _ _ _)

theorem pi {ι : Type} [Finite ι]
    {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    {f : KV 2 → ∀ i, A i} (h : ∀ i, Trig (fun x => f x i)) : Trig f := by
  let := Fintype.ofFinite ι
  suffices Trig (fun x => ∑ i, Pi.single i (f x i)) by simpa only [Finset.univ_sum_single] using this
  exact sum fun i _ => (h i).linear (LinearMap.single _ _ _)

theorem ofK {f : KV 2 → K} (h : Trig f) : Trig (fun x => (f x : KC)) :=
  h.linear (Algebra.linearMap K KC)

theorem re {f : KV 2 → KC} (h : Trig f) : Trig (fun x => (f x).re) := h.linear KC.reₗ

variable [FourierTheory]

theorem const (a : A) : Trig (fun _ => a) where
  periodic _ _ _ := rfl
  scalar _ := .const _
  finite L k hk hn := by
    rw [fourierCoeffZ_const _ hk] at hn
    split at hn
    · subst k
      exact Shadows.zero.limited
    · exact (hn rfl).elim

theorem translate (hf : Trig f) (y : KV 2) : Trig (fun x => f (x + y)) where
  periodic x z hz := by beta_reduce; rw [add_right_comm]; exact hf.periodic _ z hz
  scalar L := (hf.scalar L).comp (LiftsOn.id.add (.const y)) (fun _ _ => trivial)
  finite L k hk hn := by
    have h := fourierCoeffZ_translate (hf.scalar L) (hf.linear L).periodic y hk
    exact hf.finite L hk (fun hz => hn (h.trans (by rw [hz, smul_zero])))

theorem cmul {f g : KV 2 → KC} (hf : Trig f) (hg : Trig g) :
    Trig (fun x => f x * g x) := by
  refine trig_iff.mpr ⟨hf.lifts.mul hg.lifts, ?_, fun k hk hn => ?_⟩
  · exact fun x y hy => congrArg₂ _ (hf.periodic x y hy) (hg.periodic x y hy)
  obtain ⟨l, hl, h⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
    hf.lifts hf.periodic hg.lifts hg.periodic hk hn
  have h₁ := hf.limited hl (fun hz => h (by simp [hz]))
  have h₂ := hg.limited (hk.sub hl) (fun hz => h (by simp [hz]))
  exact sub_add_cancel k l ▸ h₂.add h₁

theorem mul {f g : KV 2 → K} (hf : Trig f) (hg : Trig g) :
    Trig (fun x => f x * g x) := by
  simpa only [← KC.ofK_mul, KC.ofK_re] using (hf.ofK.cmul hg.ofK).re

theorem smul {g : KV 2 → K} (hg : Trig g) (hf : Trig f) :
    Trig (fun x => g x • f x) := by
  have h (L : A →ₗ[K] KC) : Trig (fun x => L (g x • f x)) := by
    simp only [map_smul, KC.smul_def]
    exact hg.ofK.cmul (hf.linear L)
  exact ⟨fun x y hy => congrArg₂ _ (hg.periodic x y hy) (hf.periodic x y hy),
    fun L => (h L).lifts, fun L _ => (h L).limited⟩

theorem bilinear [Prices A] [Arcs A] [Cart A] {g : KV 2 → B}
    (hf : Trig f) (hg : Trig g) (L : A →ₗ[K] B →ₗ[K] C) :
    Trig (fun x => L (f x) (g x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have h x : L (f x) (g x) = ∑ i, coord i (f x) • L (Cart.unit i) (g x) := by
    simpa only [map_sum, map_smul] using! (congrArg (L.flip (g x)) (Cart.sum_coord (f x))).symm
  simp only [h]
  exact sum (fun i _ => (hf.linear _).smul (hg.linear _))

theorem wave (hk : CartInt k) (hl : Limited k) : Trig (waveZ k) := by
  refine trig_iff.mpr ⟨?_, periodicZ_waveZ hk, fun l hi hn => ?_⟩
  · exact ((LiftsOn.const k).pairZ LiftsOn.id).wave
  · rw [fourierCoeffZ_waveZ hk hi] at hn
    split at hn
    · subst l; exact hl
    · exact (hn rfl).elim

variable [Prices A] [Arcs A] [Cart A]

theorem hol (hf : Trig f) (x : KV 2) : Hol f (disc 0 x) := by
  have h (g : KV 2 → KC) (hg : Trig g) : Hol g (disc 0 x) :=
    (hol_iff_fourierCoeffZ hg.lifts hg.periodic).mpr
      (fun _ hk hn => by simpa only [neg_zero] using (hg.limited hk hn).price) x
  intro p hp hm
  refine Cart.arc_iff.mpr fun i => ?_
  have v := h _ (hf.linear (coord i)).ofK hp hm
  simpa only [KC.ofK_re] using! v.re

private theorem limitKC {f : KV 2 → KC}
    (h : ∀ p, ∃ g, Trig g ∧ ∀ x, Price p (f x - g x)) : Trig f := by
  have hl : Lifts f := .limit fun p =>
    let ⟨_, hg, e⟩ := h p
    ⟨_, hg.lifts, fun _ _ => (e _).sub_symm⟩
  refine trig_iff.mpr ⟨hl, fun x y hy => eq_of_price fun p => ?_, fun k hk hn => ?_⟩
  · obtain ⟨g, hg, e⟩ := h p
    exact (e _).sub_trans (by rw [hg.periodic x y hy]; exact (e _).sub_symm)
  · by_contra hu
    refine hn (zero_of_price fun p => ?_)
    obtain ⟨g, hg, e⟩ := h p
    have he := price_fourierCoeffZ ((hl.sub hg.lifts).mono (Set.subset_univ _))
      (fun x _ => e x) k
    rwa [fourierCoeffZ_sub, not_imp_comm.mp (hg.limited hk) hu, sub_zero] at he

theorem limit (h : ∀ p, ∃ g, Trig g ∧ ∀ x, Price p (f x - g x)) : Trig f := by
  refine of_coord fun i => ?_
  suffices ht : Trig (fun x => (coord i (f x) : KC)) by
    simpa only [KC.ofK_re] using! ht.re
  refine limitKC (fun p => ?_)
  obtain ⟨g, hg, e⟩ := h p
  refine ⟨_, (hg.linear (coord i)).ofK, fun x => ?_⟩
  rw [← KC.ofK_sub, ← map_sub]
  exact (Cart.price_iff.mp (e x) i).ofK

end Trig

section

variable [Prices A] [Arcs A] [Cart A] [FourierTheory]

section

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Module KC A] [IsScalarTower K KC A]
variable {f : KV 2 → A}

omit [Prices A] [Arcs A] [Cart A] in
theorem Trig.wave_smul (hk : CartInt k) (hl : Limited k) (a : A) :
    Trig (fun x => waveZ k x • a) :=
  (Trig.wave hk hl).linear ((LinearMap.toSpanSingleton KC A a).restrictScalars K)

include R

/-- Fourier truncation to desired price. -/
theorem Trig.truncate [PriceSMul KC A] [IntegrationTheory] (hf : Trig f) (p : ℝ) :
    ∃ S : Finset (KV 2), (∀ k, k ∈ S ↔ CartInt k ∧ ¬ Price p (fourierCoeffZ f k)) ∧
      (∀ k ∈ S, CartInt k ∧ Limited k) ∧
      ∀ x, Price p (f x - ∑ k ∈ S, waveZ k x • fourierCoeffZ f k) := by
  let S := (hf.fast.2 p).toFinset
  have hs k : k ∈ S ↔ CartInt k ∧ ¬ Price p (fourierCoeffZ f k) := Set.Finite.mem_toFinset _
  have hb k (hk : k ∈ S) : CartInt k ∧ Limited k :=
    let ⟨hi, hn⟩ := (hs k).mp hk
    ⟨hi, hf.limited hi (fun e => hn (e ▸ Price.zero))⟩
  refine ⟨S, hs, hb, ?_⟩
  have ht : Trig (fun x => ∑ k ∈ S, waveZ k x • fourierCoeffZ f k) :=
    .sum (fun k hk => .wave_smul (hb k hk).1 (hb k hk).2 _)
  refine ((hf.sub ht).price_iff p).mpr (fun k hk => ?_)
  rw [fourierCoeffZ_sub]
  let g := fun l x => waveZ l x • fourierCoeffZ f l
  have e : (fun x => ∑ k ∈ S, waveZ k x • fourierCoeffZ f k) = ∑ k ∈ S, g k :=
    funext (fun x => (Finset.sum_apply x S g).symm)
  rw [e, ← fourierCoeffZLinear_apply (∑ k ∈ S, g k), map_sum, Finset.sum_apply]
  have hv (l) (hl : l ∈ S) : fourierCoeffZLinear (g l) k =
      if k = l then fourierCoeffZ f l else 0 :=
    (fourierCoeffZ_waveZ_smul (fourierCoeffZ f l) (hb l hl).1 hk).trans (by split <;> simp [*])
  rw [Finset.sum_congr rfl hv, Finset.sum_ite_eq]
  split
  · rw [sub_self]; exact .zero
  · rw [sub_zero]
    exact of_not_not (fun hn => ‹k ∉ S› ((hs k).mpr ⟨hk, hn⟩))

end

/-! ## A Gauss principle

Simultaneous maximum (in Price) for countably many trig functions.
Consequently, pointwise convergence already implies uniform convergence.
-/

section

variable [IntegrationTheory]

private structure Gauss (f : KV 2 → KC) (p : ℝ) : Prop where
  trig : Trig f
  price : ∀ x, Price p (f x)
  low : ∃ k, CartInt k ∧ Low p (fourierCoeffZ f k)

variable {f g : KV 2 → KC} {p q : ℝ}

private theorem gauss (hf : Trig f) (hn : f ≠ 0) : ∃ p, Gauss f p := by
  have : ∃ p, ¬∀ k, CartInt k → Price p (fourierCoeffZ f k) := by
    by_contra h
    exact hn (funext fun x => zero_of_price fun p =>
      (hf.price_iff p).mpr (not_not.mp (not_exists.mp h p)) x)
  obtain ⟨p, hp⟩ := this
  let S := (hf.fast.2 p).toFinset
  have hs k : k ∈ S ↔ CartInt k ∧ ¬ Price p (fourierCoeffZ f k) := Set.Finite.mem_toFinset _
  have hne : S.Nonempty := by simpa [Finset.Nonempty, hs] using hp
  obtain ⟨k, hk, hm⟩ := S.exists_max_image (fun k => (fourierCoeffZ f k).abs) hne
  obtain ⟨hi, hn⟩ := (hs _).mp hk
  obtain ⟨q, hq⟩ := exists_exact (show fourierCoeffZ f k ≠ 0 from fun e => hn (e ▸ Price.zero))
  refine ⟨q, hf, (hf.price_iff q).mpr (fun j hj => ?_), k, hi, hq.low⟩
  by_cases hz : Price p (fourierCoeffZ f j)
  · exact hz.mono (le_of_not_ge (mt hq.price_iff.mpr hn))
  · refine price_norm_iff.mp (hq.price.norm.of_abs_le ?_)
    rw [abs_of_nonneg (KC.abs_nonneg _), abs_of_nonneg (KC.abs_nonneg _)]
    exact hm j ((hs _).mpr ⟨hj, hz⟩)

private theorem Gauss.lead (h : Gauss f p) :
    ∃ k, CartInt k ∧ ExactPrice p (fourierCoeffZ f k) ∧
      ∀ j, CartInt j → toLex k < toLex j → High p (fourierCoeffZ f j) := by
  let S := {k | CartInt k ∧ Low p (fourierCoeffZ f k)}
  have hf : S.Finite :=
    (h.trig.fast.2 (p+1)).subset fun _ hk => ⟨hk.1, fun hp => hk.2 (hp.high (lt_add_one _))⟩
  have hs k : k ∈ hf.toFinset ↔ CartInt k ∧ Low p (fourierCoeffZ f k) :=
    Set.Finite.mem_toFinset _
  obtain ⟨k, hk, hm⟩ := hf.toFinset.exists_max_image toLex
    (by simpa only [Finset.Nonempty, hs] using h.low)
  obtain ⟨hi, hn⟩ := (hs _).mp hk
  exact ⟨k, hi, ⟨(h.trig.price_iff p).mp h.price k hi, hn⟩, fun j hj e =>
    of_not_not fun hn => e.not_ge (hm _ ((hs _).mpr ⟨hj, hn⟩))⟩

omit [IntegrationTheory] [FourierTheory] in
private theorem coeff_trunc_mul (f g : KV 2 → KC) (k : KV 2) (S : Finset (KV 2)) :
    fourierCoeffZ (fun x => (∑ j ∈ S, waveZ j x • fourierCoeffZ f j) * g x) k =
      ∑ j ∈ S, fourierCoeffZ f j * fourierCoeffZ g (k - j) := by
  induction S using Finset.induction_on with
  | empty => simp [fourierCoeffZ_zero]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj, add_mul, fourierCoeffZ_add, ih]
    congr 1
    have e x : waveZ j x • fourierCoeffZ f j * g x =
        fourierCoeffZ f j • waveZ j x • g x := by
      simp only [smul_eq_mul]; ring
    simp only [e]
    rw [fourierCoeffZ_smul, fourierCoeffZ_modulate, smul_eq_mul]

private theorem Gauss.mul (hf : Gauss f p) (hg : Gauss g q) : Gauss (fun x => f x * g x) (p+q) := by
  obtain ⟨k, hk, hk₁, hk₂⟩ := hf.lead
  obtain ⟨l, hl, hl₁, hl₂⟩ := hg.lead
  refine ⟨hf.trig.cmul hg.trig, fun _ => (hf.price _).mul (hg.price _),
    k+l, hk.add hl, ?_⟩
  obtain ⟨S, hs, hb, he⟩ := hf.trig.truncate (p+1)
  let u := fun x => ∑ i ∈ S, waveZ i x • fourierCoeffZ f i
  have hu : Trig u := .sum (fun i hi => .wave_smul (hb i hi).1 (hb i hi).2 _)
  have hv := (hf.trig.cmul hg.trig).sub (hu.cmul hg.trig)
  have a := (hv.price_iff (p+1+q)).mp (fun x => by
    rw [← sub_mul]; exact (he x).mul (hg.price x)) _ (hk.add hl)
  rw [fourierCoeffZ_sub] at a
  suffices b : Low (p+q) (fourierCoeffZ (fun x => u x * g x) (k+l)) by
    simpa using b.add (a.high (by linarith))
  have hk' : k ∈ S := (hs _).mpr ⟨hk, fun hp => hk₁.low (hp.high (lt_add_one _))⟩
  unfold u
  rw [coeff_trunc_mul, ← Finset.add_sum_erase _ _ hk', add_sub_cancel_left]
  refine (hk₁.mul hl₁).low.add (High.sum (fun i hi => ?_))
  obtain ⟨hn, hi⟩ := Finset.mem_erase.mp hi
  have hj := (hb i hi).1
  have hm := (hk.add hl).sub hj
  rcases lt_or_gt_of_ne (toLex.injective.ne hn) with e|e
  · have ho : toLex l < toLex k + toLex l - toLex i := by
      rw [lt_sub_iff_add_lt', add_lt_add_iff_right]; exact e
    exact ((hf.trig.price_iff p).mp hf.price i hj).mul_high (hl₂ _ hm ho)
  · exact (hk₂ i hj e).mul_price ((hg.trig.price_iff q).mp hg.price _ hm)

private theorem Gauss.point (h : Gauss f p) : ∃ x ∈ unitZ.set, Low p (f x) := by
  by_contra hn
  have hh x (hx : x ∈ unitZ.set) : High p (f x) :=
    of_not_not fun h => hn ⟨x, hx, h⟩
  obtain ⟨k, _, hk⟩ := h.low
  let P (n : ℕ) x := High (p + 1 / (n+1)) (f x)
  have hl : LiftsOn f unitZ.set := h.trig.lifts.mono (Set.subset_univ _)
  have hm x (_ : x ∈ unitZ.set) : Monotone (fun i => P i x) := by
    intro i j hij hi
    exact hi.mono (by gcongr)
  have hc x (hx : x ∈ unitZ.set) : ∃ n, P n x := by
    obtain ⟨q, hq, he⟩ := hh x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    exact ⟨n, he.high (by linarith)⟩
  obtain ⟨n, hb⟩ := unitZ.compact_set.uniform_cover (P := P) (fun _ => .high hl _) hm hc
  exact hk ((price_fourierCoeffZ hl (fun _ hx => (hb _ hx).price) k).high
    (lt_add_of_pos_right p (by positivity)))

private theorem meet {ι : Type*} [Countable ι] {f : ι → KV 2 → KC} {p : ι → ℝ}
    (h : ∀ i, Gauss (f i) (p i)) : ∃ x ∈ unitZ.set, ∀ i, Low (p i) (f i x) := by
  apply unitZ.compact_set.countable_inter
  · intro i; simp only [Low, not_not]
    exact .high ((h i).trig.lifts.mono (Set.subset_univ _)) _
  · suffices H : ∀ F : Finset ι, ∃ f' p', Gauss f' p' ∧
        ∀ x, Low p' (f' x) → ∀ i ∈ F, Low (p i) (f i x) by
      intro F
      obtain ⟨_, _, hg, e⟩ := H F
      obtain ⟨x, hx, hx'⟩ := hg.point
      exact ⟨x, hx, e x hx'⟩
    intro F
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨_, h⟩ := gauss (Trig.const (1 : KC)) (fun he => one_ne_zero (congrFun he 0))
      exact ⟨_, _, h, by simp⟩
    | @insert i F _ ih =>
      obtain ⟨_, _, hg, e⟩ := ih
      refine ⟨_, _, (h i).mul hg, fun x hx j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact fun hz => hx (hz.mul_price (hg.price _))
      · exact e x (fun hz => hx (((h i).price _).mul_high hz)) j hj

private theorem testKC {ι : Type*} [Countable ι] {f : ι → KV 2 → KC} (h : ∀ i, Trig (f i)) :
    ∃ x ∈ unitZ.set, ∀ i p, Price p (f i x) → ∀ y, Price p (f i y) := by
  choose p hp using fun i : {i // f i ≠ 0} => gauss (h i) i.property
  obtain ⟨x, hx, e⟩ := meet hp
  refine ⟨x, hx, fun i q hq y => ?_⟩
  by_cases hi : f i = 0
  · rw [hi]; exact Price.zero
  · exact ((hp ⟨i, hi⟩).price y).mono (hq.le (e ⟨i, hi⟩))

theorem trig_test {ι : Type*} [Countable ι] {f : ι → KV 2 → A} (h : ∀ i, Trig (f i)) :
    ∃ x ∈ unitZ.set, ∀ i p, Price p (f i x) → ∀ y, Price p (f i y) := by
  obtain ⟨x, hx, e⟩ := testKC (fun i : ι × Cart.Index A => ((h i.1).linear (coord i.2)).ofK)
  refine ⟨x, hx, fun i p hp y => Cart.price_iff.mpr fun j => ?_⟩
  have hz := e (i, j) p (Cart.price_iff.mp hp j).ofK y
  exact price_ofK_iff.mp hz

end

variable [IntegrationTheory]

open Filter

theorem trig_uniform {f : ℕ → KV 2 → A} {g : KV 2 → A} (h : ∀ n, Trig (f n))
    (hc : ∀ x, Convs (fun n => f n x) (g x)) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ x, Price p (f n x - g x) := by
  obtain ⟨x, _, e⟩ := trig_test (fun i : ℕ × ℕ => (h i.1).sub (h i.2))
  refine (hc x p).mono fun n hn y => ?_
  obtain ⟨m, hm, hm'⟩ := ((hc x p).and (hc y p)).exists
  exact (e (n,m) p (hn.sub_trans hm.sub_symm) y).sub_trans hm'

theorem trig_of_convs {f : ℕ → KV 2 → A} {g : KV 2 → A} (h : ∀ n, Trig (f n))
    (hc : ∀ x, Convs (fun n => f n x) (g x)) : Trig g :=
  .limit fun p =>
    let ⟨n, hn⟩ := (trig_uniform h hc p).exists
    ⟨_, h n, fun x => (hn x).sub_symm⟩

theorem trig_of_limZ {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → KV 2 → A} {g : KV 2 → A} (h : ∀ᶠ i in l, Trig (f i))
    (hc : ∀ x, LimZ l (fun i => f i x) (g x)) : Trig g := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually h)
  exact trig_of_convs (fun n => hN (n + N) (Nat.le_add_left ..))
    (fun x => (hc x).comp (hu.comp (tendsto_add_atTop_nat N)))

omit [IntegrationTheory] in
theorem Trig.prod {ι : Type*} {S : Finset ι} {f : ι → KV 2 → K}
    (h : ∀ i ∈ S, Trig (f i)) : Trig (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [IntegrationTheory] in
theorem Trig.multilinear {ι : Type} [Fintype ι] {f : ι → KV 2 → A}
    (h : ∀ i, Trig (f i)) (L : MultilinearMap K (fun _ : ι => A) B) :
    Trig (fun x => L (fun i => f i x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  conv => arg 1; ext x; rw [multilinear_coord L]
  exact .sum fun j _ => Trig.smul (.prod fun i _ => (h i).linear (coord (j i))) (.const _)

section

variable [Prices B] [Arcs B] [Cart B] [ArcTheory]

theorem Trig.post_taylor {f : KV 2 → A} (hf : Trig f) {g : A → B} {a : A} (hg : HolAt g a)
    (hc : ∀ x, Convs (fun n => ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i g a (fun _ => f x - a)) (g (f x))) :
    Trig (fun x => g (f x)) :=
  trig_of_convs (fun _ => .sum fun i _ => Trig.const_smul
    (Trig.multilinear (fun _ => hf.sub (.const a)) (hg.iterZMultilinear i)) _) hc

theorem Trig.post {f : KV 2 → A} (hf : Trig f) {g : A → B} {a : A} {r : ℝ}
    (hg : Hol g (disc r a)) (h : ∀ x, f x ∈ disc r a) : Trig (fun x => g (f x)) :=
  hf.post_taylor ⟨_, hg⟩ (fun x => hg.convs_taylor_disc (h x))

end

theorem Trig.dif [ArcTheory] {f : KV 2 → A} (hf : Trig f) (v : KV 2) :
    Trig (fun x => difZ f x v) :=
  trig_of_limZ (.of_forall fun t => ((hf.translate _).sub hf).const_smul t⁻¹)
    (fun x => ((show HolAt f x from ⟨_, hf.hol _⟩).hasDifZ v).limZ)

end

/-! ## Intrinsic class -/

open Filter

variable [Arcs A] [Arcs B] [Arcs C]
variable {w : KV 2} {D : Set (KV 2)} {f g : KV 2 → KV 2 → A}

namespace Reg

theorem mono (hf : Reg w D f) {D' : Set (KV 2)} (h : D' ⊆ D) : Reg w D' f :=
  ⟨fun hZ => hf.trig (h hZ), fun hZ => hf.soft (h hZ),
    fun hz hm => hf.arc hz (fun _ ht => h (hm ht))⟩

theorem congr (hf : Reg w D f) (h : Set.EqOn f g D) : Reg w D g where
  trig hZ := h hZ ▸ hf.trig hZ
  soft hZ := h hZ ▸ hf.soft hZ
  arc hz hm ψ := (hf.arc hz hm ψ).congr (fun _ ht => congrFun (h (hm ht)) _)

theorem translate [FourierTheory] (hf : Reg w D f) (v : KV 2) :
    Reg w D (fun Z ψ => f Z (ψ + v)) where
  trig hZ := (hf.trig hZ).translate v
  soft hZ hn _ := (hf.soft hZ hn _).trans (hf.soft hZ hn _).symm
  arc hz hm ψ := by
    simpa only [sub_add_eq_add_sub] using hf.arc hz hm (ψ + v)

variable [Prices A] [Cart A] [Prices B] [Cart B] [Prices C] [Cart C]

theorem add (hf : Reg w D f) (hg : Reg w D g) : Reg w D (fun Z ψ => f Z ψ + g Z ψ) :=
  ⟨fun h => (hf.trig h).add (hg.trig h), fun h n y => by rw [hf.soft h n y, hg.soft h n y],
    fun z m y => (hf.arc z m y).add (hg.arc z m y)⟩

omit [Prices A] [Cart A] [Prices B] [Cart B] in
theorem pair {g : KV 2 → KV 2 → B} (hf : Reg w D f) (hg : Reg w D g) :
    Reg w D (fun Z ψ => (f Z ψ, g Z ψ)) :=
  ⟨fun h => (hf.trig h).pair (hg.trig h), fun h n y =>
    congrArg₂ _ (hf.soft h n y) (hg.soft h n y),
    fun z m y => (hf.arc z m y).pair (hg.arc z m y)⟩

theorem linear (hf : Reg w D f) (L : A →ₗ[K] B) : Reg w D (fun Z ψ => L (f Z ψ)) :=
  ⟨fun h => (hf.trig h).linear L, fun h n y => congrArg L (hf.soft h n y),
    fun z m y => (hf.arc z m y).linear L⟩

theorem neg (hf : Reg w D f) : Reg w D (fun Z ψ => -f Z ψ) :=
  hf.linear (-LinearMap.id)

theorem sub (hf : Reg w D f) (hg : Reg w D g) : Reg w D (fun Z ψ => f Z ψ - g Z ψ) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [Prices A] [Cart A] in
theorem zero : Reg w D (fun _ _ => (0 : A)) :=
  ⟨fun _ => .zero, fun _ _ _ => rfl, fun _ _ _ => .const _⟩

theorem sum {ι : Type*} {S : Finset ι} {f : ι → KV 2 → KV 2 → A}
    (h : ∀ i ∈ S, Reg w D (f i)) : Reg w D (fun Z ψ => ∑ i ∈ S, f i Z ψ) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_coord (h : ∀ i, Reg w D (fun Z ψ => Cart.coord (f Z ψ) i)) : Reg w D f := by
  let := Fintype.ofFinite (Cart.Index A)
  suffices Reg w D (fun Z ψ => ∑ i, Cart.coord (f Z ψ) i • Cart.unit i) by
    simpa only [Cart.sum_coord] using this
  exact sum fun i _ => (h i).linear (LinearMap.toSpanSingleton _ _ _)

theorem pi {ι : Type} [Finite ι]
    {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Arcs (A i)]
    {f : KV 2 → KV 2 → ∀ i, A i} (h : ∀ i, Reg w D (fun Z ψ => f Z ψ i)) : Reg w D f :=
  ⟨fun hz => .pi (fun i => (h i).trig hz), fun hz n y => funext (fun i => (h i).soft hz n y),
    fun z m y i => (h i).arc z m y⟩

variable [FourierTheory]

omit [Prices A] [Cart A] in
theorem const (a : A) : Reg w D (fun _ _ => a) :=
  ⟨fun _ => .const _, fun _ _ _ => rfl, fun _ _ _ => .const _⟩

omit [Prices A] [Cart A] in
theorem plain {f : KV 2 → A}
    (h : ∀ ⦃z⦄, Curve z → Set.MapsTo z delta D → Arc (fun t => f (z t))) :
    Reg w D (fun Z _ => f Z) :=
  ⟨fun _ => .const _, fun _ _ _ => rfl, fun z m _ => h z m⟩

theorem bilinear {g : KV 2 → KV 2 → B} (hf : Reg w D f) (hg : Reg w D g)
    (L : A →ₗ[K] B →ₗ[K] C) : Reg w D (fun Z ψ => L (f Z ψ) (g Z ψ)) :=
  ⟨fun h => (hf.trig h).bilinear (hg.trig h) L,
    fun h n y => congrArg₂ (fun a b => L a b) (hf.soft h n y) (hg.soft h n y),
    fun z m y => (hf.arc z m y).bilinear (hg.arc z m y) L⟩

theorem smul {s : KV 2 → KV 2 → K} (hs : Reg w D s) (hf : Reg w D f) :
    Reg w D (fun Z ψ => s Z ψ • f Z ψ) := hs.bilinear hf (LinearMap.lsmul K A)

theorem mul {f g : KV 2 → KV 2 → K} (hf : Reg w D f) (hg : Reg w D g) :
    Reg w D (fun Z ψ => f Z ψ * g Z ψ) := hf.smul hg

variable [ArcTheory] [IntegrationTheory]

theorem post (hf : Reg w D f) {g : A → B} {a : A} {r : ℝ}
    (hg : Hol g (disc r a)) (h : ∀ Z ∈ D, ∀ ψ, f Z ψ ∈ disc r a) :
    Reg w D (fun Z ψ => g (f Z ψ)) :=
  ⟨fun hz => (hf.trig hz).post hg (h _ hz), fun hz n y => congrArg g (hf.soft hz n y),
    fun z m y => hg (hf.arc z m y) (fun _ ht => h _ (m ht) _)⟩

theorem of_limZ {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → KV 2 → KV 2 → A} (h : ∀ᶠ i in l, Reg w D (f i))
    (hc : ∀ Z ∈ D, ∀ ψ, LimZ l (fun i => f i Z ψ) (g Z ψ)) : Reg w D g where
  trig hz := trig_of_limZ (h.mono (fun _ hi => hi.trig hz)) (hc _ hz)
  soft hz n y := (hc _ hz y).uniq ((hc _ hz 0).congr (h.mono (fun _ hi => (hi.soft hz n y).symm)))
  arc z m y := arc_of_limZ (h.mono (fun _ hi => hi.arc z m y)) (fun _ ht => hc _ (m ht) _)

theorem dif (hf : Reg w D f) (v : KV 2) : Reg w D (fun Z ψ => difZ (f Z) ψ v) :=
  of_limZ (.of_forall fun t => (const t⁻¹).smul ((hf.translate _).sub hf))
    (fun _ hz _ => (HolAt.hasDifZ ⟨_, (hf.trig hz).hol _⟩ v).limZ)

end Reg

section

/-! ## Characterizing the demodulated coefficients -/

variable [Prices A] [Cart A] [Module KC A] [IsScalarTower K KC A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [FourierTheory]
include R

theorem coeff_eq {Z} (hf : Trig (f Z)) (hk : CartInt k) : coeff w f k Z =
    fourierCoeffZ (fun ψ => f Z (ψ - turn w Z)) k := by
  simp only [sub_eq_add_neg, fourierCoeffZ_translate hf.lifts hf.periodic _ hk,
    waveZ_neg_right, coeff, waveZ_neg_left]

theorem arc_iff_coeff {z : K → KV 2} (h : ∀ t ∈ delta, Trig (f (z t))) :
    (∀ ψ, Arc (fun t => f (z t) (ψ - turn w (z t)))) ↔
      ∀ k, CartInt k → Arc (fun t => coeff w f k (z t)) := by
  have ht t (ht : t ∈ delta) : Trig (fun ψ => f (z t) (ψ - turn w (z t))) := by
    simp only [sub_eq_add_neg]
    exact (h _ ht).translate _
  refine (arc_iff_fourierCoeffZ (fun _ ht' => (ht _ ht').lifts)
    (fun _ ht' => (ht _ ht').periodic)).trans ?_
  exact ⟨fun g _ hk => (g _ hk).congr (fun _ ht => (coeff_eq (h _ ht) hk).symm),
    fun g _ hk => (g _ hk).congr (fun _ ht => coeff_eq (h _ ht) hk)⟩

theorem Reg.arc_coeff (hf : Reg w D f) {z} (hz : Curve z) (hm : Set.MapsTo z delta D)
    (hk : CartInt k) : Arc (fun t => coeff w f k (z t)) :=
  (arc_iff_coeff (fun _ ht => hf.trig (hm ht))).mp (hf.arc hz hm) _ hk

omit R in
theorem Reg.coeff_zero (hf : Reg w D f) {Z} (hZ : Z ∈ D) (hn : ¬Ring Z)
    (hk : CartInt k) (hk' : k ≠ 0) : coeff w f k Z = 0 := by
  rw [coeff, show f Z = fun _ => f Z 0 from funext (hf.soft hZ hn),
    fourierCoeffZ_const _ hk, ite_eq_right hk', smul_zero]

theorem reg_iff_coeff :
    Reg w D f ↔ (∀ Z ∈ D, Trig (f Z)) ∧
      (∀ Z ∈ D, ¬Ring Z → ∀ k, CartInt k → k ≠ 0 → coeff w f k Z = 0) ∧
      (∀ z, Curve z → Set.MapsTo z delta D → ∀ k, CartInt k →
        Arc (fun t => coeff w f k (z t))) := by
  refine ⟨fun hf => ⟨fun _ => hf.trig, fun _ hZ hn _ => hf.coeff_zero hZ hn,
    fun _ hz hm _ => hf.arc_coeff hz hm⟩, ?_⟩
  rintro ⟨ht, hs, ha⟩
  refine ⟨fun h => ht _ h, ?_, fun hz hm =>
    (arc_iff_coeff (fun _ e => ht _ (hm e))).mpr (ha _ hz hm)⟩
  intro Z hZ hn ψ
  have h := ht _ hZ
  have hg := h.translate ψ
  suffices (fun x => f Z (x + ψ)) = f Z by simpa using congrFun this 0
  refine fourierCoeffZ_inj hg.lifts hg.periodic h.lifts h.periodic (fun k hk => ?_)
  rw [fourierCoeffZ_translate h.lifts h.periodic ψ hk]
  by_cases hi : k = 0
  · rw [hi, waveZ_zero_left, one_smul]
  · have hz : fourierCoeffZ (f Z) k = 0 := by simpa [coeff] using hs _ hZ hn k hk hi
    rw [hz, smul_zero]

theorem reg_synth {a : KV 2 → KV 2 → A} (ha : ∀ Z ∈ D, Fast (a Z))
    (hs : ∀ Z ∈ D, ¬Ring Z → ∀ k, CartInt k → k ≠ 0 → a Z k = 0)
    (hc : ∀ z, Curve z → Set.MapsTo z delta D → ∀ k, CartInt k →
      Arc (fun t => a (z t) k)) :
    Reg w D (fun Z ψ => synthZ (a Z) (ψ + turn w Z)) := by
  let g Z ψ := synthZ (a Z) (ψ + turn w Z)
  have ht Z (hZ : Z ∈ D) : Trig (g Z) := (ha Z hZ).trig.translate _
  have he Z (hZ : Z ∈ D) k (hk : CartInt k) : coeff w g k Z = a Z k := by
    rw [coeff_eq (ht _ hZ) hk]
    simp only [g, sub_add_cancel, (ha _ hZ).coeff hk]
  exact reg_iff_coeff.mpr ⟨ht,
    fun _ hZ hn _ hk hne => (he _ hZ _ hk).trans (hs _ hZ hn _ hk hne),
    fun _ hz hm _ hk => (hc _ hz hm _ hk).congr (fun _ e => (he _ (hm e) _ hk).symm)⟩

end

/-! ## Moving the meridian -/

variable [Prices A] [Cart A]
variable [FourierTheory] [ArcTheory]
variable {z : K → KV 2}

/-- Along sharp arcs one may simultaneously move total phases slowly. -/
theorem Reg.arc_joint (hf : Reg w D f) (hz : Curve z) (hm : Set.MapsTo z delta D)
    {ψ : K → KV 2} {c} (hψ : Arc ψ) (hc : Set.MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => f (z t) (ψ t - turn w (z t))) := by
  apply arc_diag (fun t s => f (z t) (ψ s - turn w (z t)))
  · intro t ht
    simp only [sub_eq_add_neg]
    exact ((hf.trig (hm ht)).translate (-(turn w (z t)))).hol c hψ hc
  exact fun _ _ => hf.arc hz hm _

variable [ElemTheory]

theorem Reg.arc_slide (hf : Reg w D f) (iw : CartInt w)
    {p : ℝ} (hp : 2 * τVal ≤ p) (pw : Price (-p) w)
    (hz : Curve z) {y : K → KV 2} (hy : Arc y)
    (d : ∀ t ∈ delta, High p (y t - z t)) (hm : Set.MapsTo y delta D)
    {ψ : K → KV 2} {c} (hψ : Arc ψ) (hc : Set.MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => f (y t) (ψ t - turn w (z t))) := by
  have hy' := hz.tweak hy (fun _ ht => (d _ ht).mono hp)
  by_cases r : Ring (z 0)
  · let b t := twist w (sweep (z t) (y t))
    have hr t ht := ((hz.ring_iff (t := t) ht).mpr r).exact
    have k t (ht : t ∈ delta) : High 0 (y t - z t) := by zprice [d t ht, hp]
    have hb : Arc b := by
      simp only [b, twist, div_eq_mul_inv]
      exact ((arc_sweep hz.arc hy hr k).mul (.const _)).smul (.const _)
    have ha : Set.MapsTo (fun t => ψ t + b t) delta (disc 0 c) := by
      intro t ht
      have : High p (sweep (z t) (y t)) := high_sweep (hr t ht) (k t ht) (d t ht)
      have : High 0 (b t) := by unfold b twist; zprice [this, pw]
      change High 0 (ψ t + b t - c)
      rw [add_sub_right_comm]
      exact (show High 0 _ from hc ht).add this
    refine (hf.arc_joint hy' hm (hψ.add hb) ha).congr (fun t ht => ?_)
    have hi : CartInt (turn w (y t) - (turn w (z t) + b t)) := sweep_turn iw (hr t ht) (k t ht)
    convert ((hf.trig (hm ht)).periodic _ _ hi).symm using 2
    abel
  · refine (hf.arc hy' hm 0).congr (fun t ht => ?_)
    have hnr := mt (hz.ring_iff ht).mp r
    have eq := hf.soft (hm ht) (mt (ring_iff ((d _ ht).mono hp)).mp hnr)
    exact (eq _).trans (eq _).symm

theorem Reg.shift (hf : Reg w D f) (iw : CartInt w)
    {p : ℝ} (hp : 2 * τVal ≤ p) (pw : Price (-p) w)
    {v : KV 2} (hv : High p v) (hD : ∀ Z ∈ D, Z + v ∈ D) :
    Reg w D (fun Z => f (Z + v)) where
  trig hZ := hf.trig (hD _ hZ)
  soft hZ n := hf.soft (hD _ hZ) (mt (ring_iff (by simpa using hv.mono hp)).mp n)
  arc hz hm ψ := hf.arc_slide iw hp pw hz (hz.arc.add (.const _))
    (fun _ _ => by simpa using hv) (fun _ ht => hD _ (hm ht)) (.const ψ)
    (fun _ _ => mem_disc_self)

/-- Differentiation in meridian directions, before demodulation. -/
theorem Reg.dif_mer [IntegrationTheory] (hf : Reg w D f) (iw : CartInt w) (hD : WideZ D)
    (ha : ∀ Z ∈ D, ∀ ψ, HolAt (fun X => f X ψ) Z) (v : KV 2) :
    Reg w D (fun Z ψ => difZ (fun X => f X ψ) Z v) := by
  refine Reg.of_limZ ?_ (fun Z hZ ψ => ((ha Z hZ ψ).hasDifZ v).limZ)
  obtain ⟨d, hd⟩ := hD
  obtain ⟨p, hp⟩ := exists_price w
  obtain ⟨q, hq⟩ := exists_price v
  let r := max d (max (-p) (2 * τVal))
  have pw : Price (-r) w := hp.mono (neg_le.mpr (le_max_of_le_right (le_max_left ..)))
  have hm : 2 * τVal ≤ r := le_max_of_le_right (le_max_right ..)
  filter_upwards [show disc (r-q) 0 ∈ puncturedZ (0 : K)
      from mem_inf_of_left (disc_mem_nhdsZ _)] with t ht
  have hv : High r (t • v) := by
    have : High (r-q) t := by simpa only [sub_zero] using (show High _ _ from ht)
    simpa using this.smul_price hq
  have hd' Z (hZ : Z ∈ D) : Z + t • v ∈ D :=
    hd _ hZ (add_mem_disc (hv.mono (le_max_left ..)))
  exact (Reg.const t⁻¹).smul ((hf.shift iw hm pw hv hd').sub hf)

/-- On the core, before demodulation, holomorphy through any
uniform meridian width finer than ring thickness and inverse winding;
unit width in phase. -/
theorem Reg.hol_box (hf : Reg w D f) (iw : CartInt w)
    {p : ℝ} (hp : 2 * τVal ≤ p) (pw : Price (-p) w)
    {Z} (hz : Core Z) (hm : disc p Z ⊆ D) (c : KV 2) :
    Hol (Function.uncurry f) (disc p Z ×ˢ disc 0 c) := by
  intro a ha ma
  let b := turn w Z
  have hb : Set.MapsTo (fun t => (a t).2 + b) delta (disc 0 (c + b)) := by
    intro t ht
    change High 0 (_ - _)
    rw [add_sub_add_right_eq_sub]
    exact (ma ht).2
  have hc : Curve (fun _ => Z) := .build hz (.const _) (fun _ _ => .refl _)
  simpa only [b, add_sub_cancel_right] using! hf.arc_slide iw hp pw hc ha.fst
    (fun _ e => (ma e).1) (fun _ e => hm (ma e).1) (ha.snd.add (.const b)) hb

omit [Prices A] [Cart A] [FourierTheory] [ArcTheory] [ElemTheory] in
theorem Reg.branch (hf : Reg w D f) (iw : CartInt w) {Z} (hZ : Z ∈ D)
    {θ} (e : polar (radius Z) θ = Z) (ψ : KV 2) :
    f Z (ψ - turn w Z) = f Z (ψ - twist w θ) := by
  by_cases r : Ring Z
  · convert ((hf.trig hZ).periodic _ _ (turn_int iw r.pos.ne' e)).symm using 2
    abel
  · exact (hf.soft hZ r _).trans (hf.soft hZ r _).symm

theorem Reg.hol_polarLog (hf : Reg w D f) (iw : CartInt w) (h : ∀ Z, Ring Z → Z ∈ D)
    {x : K} (hx : Price 0 x) (θ : K) (ψ : KV 2) :
    Hol (fun a => f (polarLog a.1 a.2.1) (a.2.2 - twist w a.2.1)) (disc 0 (x, θ, ψ)) := by
  rw [disc_prod, disc_prod]
  intro a ha ma
  have px t (ht : t ∈ delta) : Price 0 (a t).1 := by
    simpa using ((show High 0 ((a t).1 - x) from (ma ht).1).price.add hx)
  have hr t ht := h _ (ring_polarLog (px t ht) (a t).2.1)
  have u := polarLog_curve hx ha.fst (fun _ e => (ma e).1) ha.snd.fst (fun _ e => (ma e).2.1)
  refine (hf.arc_joint u (fun _ e => hr _ e) ha.snd.snd (fun _ e => (ma e).2.2)).congr ?_
  intro t ht
  exact hf.branch iw (hr t ht) (by rw [radius_polarLog (px t ht)]; rfl) _

omit [Prices A] [Cart A] [FourierTheory] [ArcTheory] [ElemTheory] in
open Ultra in
theorem Reg.lifts_demod {R : Type} [Reps A R] (hf : Reg w D f) (iw : CartInt w)
    (hl : LiftsOn (Function.uncurry f) (D ×ˢ Set.univ)) :
    LiftsOn (fun a => f a.1 (a.2 - turn w a.1)) (D ×ˢ Set.univ) := by
  obtain ⟨F, hF⟩ := hl
  obtain ⟨v, hv⟩ := exists_reads w
  refine ⟨fun a => F (a.1, a.2 - (Complex.arg ⟨a.1 0, a.1 1⟩ / (2 * Real.pi)) • v), ?_⟩
  intro a ha z hz
  obtain ⟨θ, ht, e⟩ := exists_angle_reads hz.fst
  have h : Reads (twist w θ)
      ((Complex.arg ⟨z.1 0, z.1 1⟩ / (2 * Real.pi)) • v) :=
    (ht.div ((Reads.ofNat _).mul (show Reads K.pi Real.pi from Reads.real _)) (by zprice [])).smul hv
  change Reads (f _ _) _
  rw [hf.branch iw ha.1 e]
  exact @hF (a.1, a.2 - twist w θ) ⟨ha.1, trivial⟩ _ (hz.fst.pair (hz.snd.sub h))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma
