module

public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen
public import Mathlib.Algebra.BigOperators.Finprod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Euler lengths

For the finite Euler formulas we use additivity on exact sequences
within the subcategory of good objects only. Isomorphism invariance
of the length function is required on all objects; see `LocalLen`.

* `euler` is defined using finitely supported sum (thus defaults to zero
  in case of infinite support). Intended for cohomologically bounded
  complexes with good cohomology.
* `euler_les` uses additivity within the good subcategory to break up
  each length into two ranks (lengths of images); then remaining ranks
  cancel with alternating signs.
* `euler_terms` gives the usual formula from terms in case of a bounded
  complex on good objects, similarly.
* See also `EulerCell` for computing by summing contributions over
  cells and for rank inequalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

open BSD.SharedCat HomologicalComplex

namespace BSD.P2.LocalLen

variable {C : Type*} [Category* C] [Abelian C]
  (L : LocalLen C)

/-- Euler length, via cohomology. -/
def euler (K : CochainComplex C ℤ) : ℝ :=
  ∑ᶠ i, (-1 : ℝ)^i * L.len (K.homology i)

section arithmetic

/-- Alternating sum. -/
def alternating (x : ℤ → ℝ) : ℝ := ∑ᶠ i, (-1 : ℝ)^i * x i

open Function

variable {x y w : ℤ → ℝ}

lemma alternating_shift (x : ℤ → ℝ) (n : ℤ) :
    alternating (fun i => x (i - n)) = (-1 : ℝ)^n * alternating x := by
  unfold alternating
  rw [← finsum_comp_equiv (Equiv.addRight n), mul_finsum]
  refine finsum_congr fun i => ?_
  change (-1 : ℝ)^(i+n) * x (i+n-n) = _
  rw [add_sub_cancel_right, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0)]
  ac_rfl

lemma alternating_add (hx : HasFiniteSupport x) (hy : HasFiniteSupport y) :
    alternating (fun i => x i + y i) = alternating x + alternating y := by
  have h {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
      HasFiniteSupport fun i => (-1 : ℝ)^i * f i :=
    Set.Finite.subset hf fun i (hi : _ ≠ 0) (h : f i = 0) => hi (by simp [h])
  simp only [alternating, mul_add, finsum_add_distrib (h hx) (h hy)]

lemma alternating_balance (hy : HasFiniteSupport y) (hw : HasFiniteSupport w)
    (h : ∀ i, x i = y i + w i + w (i-1)) : alternating x = alternating y := by
  have hw' : HasFiniteSupport fun i => w (i-1) :=
    Set.Finite.preimage sub_left_injective.injOn hw
  have : HasFiniteSupport fun i => y i + w i :=
    (Set.Finite.union hy hw).subset (support_add ..)
  rw [funext h, alternating_add this hw', alternating_add hy hw, alternating_shift]
  simp

end arithmetic

section basic

variable {K K' : CochainComplex C ℤ}

lemma euler_congr (e : ∀ i, K.homology i ≅ K'.homology i) :
    L.euler K = L.euler K' :=
  finsum_congr fun i => by rw [L.iso (e i)]

lemma euler_qRel (h : QRel K K') : L.euler K = L.euler K' :=
  L.euler_congr h.homologyIso

lemma euler_iso (e : K ≅ K') : L.euler K = L.euler K' :=
  L.euler_qRel (.iso e)

lemma euler_supported (n : ℤ) (h : ∀ i, i ≠ n → K.ExactAt i) :
    L.euler K = (-1 : ℝ)^n * L.len (K.homology n) :=
  finsum_eq_single _ n fun i hi => by rw [L.zero (h i hi).isZero_homology, mul_zero]

lemma euler_acyclic (h : K.Acyclic) : L.euler K = 0 := by
  rw [L.euler_supported 0 (fun i _ => h i), L.zero (h 0).isZero_homology, mul_zero]

lemma euler_shift (K : CochainComplex C ℤ) (n : ℤ) :
    L.euler (K⟦n⟧) = (-1 : ℝ)^n * L.euler K := by
  let x i := L.len (K.homology i)
  have hpow : (-1 : ℝ)^(-n) = (-1 : ℝ)^n := by
    rw [zpow_neg, ← inv_zpow]
    simp
  change alternating _ = (-1 : ℝ)^n * alternating x
  rw [← hpow, ← alternating_shift]
  refine congrArg alternating (funext fun i => L.iso ?_)
  exact ((homologyFunctor C _ (0 : ℤ)).shiftIso n i _ (by omega)).app K

lemma finite_len_homology (h : K.CohBounded) :
    Function.HasFiniteSupport fun i => L.len (K.homology i) :=
  h.finite.subset fun _ hi hi' => hi (L.zero hi')

end basic

section rank

variable {X Y Z : C}

lemma ok_image (f : X ⟶ Y) (hx : L.ok X) (hy : L.ok Y) : L.ok (image f) :=
  L.ok.prop_of_iso (Abelian.imageIsoImage f)
    (L.ok.prop_kernel (cokernel.π f) hy (L.ok.prop_cokernel f hx hy))

lemma len_exact_pair {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g)
    (hx : L.ok X) (hy : L.ok Y) (hz : L.ok Z) :
    L.len Y = L.rk f + L.rk g := by
  have hs : IsSES (image.ι f) (factorThruImage g) := by
    refine ⟨?_, inferInstance, inferInstance⟩
    rwa [← exactPair_epi_comp_iff (factorThruImage f),
      ← exactPair_comp_mono_iff (image.ι g), image.fac, image.fac]
  exact L.exact hs.shortExact (L.ok_image f hx hy) hy (L.ok_image g hy hz)

lemma rk_nonneg (f : X ⟶ Y) (hx : L.ok X) (hy : L.ok Y) : 0 ≤ L.rk f :=
  L.nonneg (L.ok_image f hx hy)

lemma rk_le_source (f : X ⟶ Y) (hx : L.ok X) (hy : L.ok Y) : L.rk f ≤ L.len X := by
  have hk := L.ok.prop_kernel f hx hy
  rw [L.len_exact_pair (.kernel f) hk hx hy]
  exact le_add_of_nonneg_left (L.rk_nonneg _ hk hx)

lemma rk_le_target (f : X ⟶ Y) (hx : L.ok X) (hy : L.ok Y) : L.rk f ≤ L.len Y := by
  have hk := L.ok.prop_cokernel f hx hy
  rw [L.len_exact_pair (.cokernel f) hx hy hk]
  exact le_add_of_nonneg_right (L.rk_nonneg _ hy hk)

lemma rk_epi (f : X ⟶ Y) [Epi f] : L.rk f = L.len Y :=
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  have := isIso_of_mono_of_epi (image.ι f)
  L.iso (asIso (image.ι f))

lemma rk_mono (f : X ⟶ Y) [Mono f] : L.rk f = L.len X :=
  L.iso (imageMonoIsoSource f)

lemma len_le_of_exact_pair {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g)
    (hx : L.ok X) (hy : L.ok Y) (hz : L.ok Z) :
    L.len Y ≤ L.len X + L.len Z := by
  rw [L.len_exact_pair h hx hy hz]
  exact add_le_add (L.rk_le_source f hx hy) (L.rk_le_target g hy hz)

lemma finite_rk_of_source {A B : ℤ → C} (f : ∀ i, A i ⟶ B i)
    (ha : ∀ i, L.ok (A i)) (hb : ∀ i, L.ok (B i))
    (h : Function.HasFiniteSupport fun i => L.len (A i)) :
    Function.HasFiniteSupport fun i => L.rk (f i) :=
  Set.Finite.subset h fun i hi hi' => hi <| le_antisymm
    ((L.rk_le_source _ (ha i) (hb i)).trans hi'.le) (L.rk_nonneg _ (ha i) (hb i))

end rank

section les

variable {A B D : ℤ → C}
  {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
  (s : LES f g)
  (ha : ∀ i, L.ok (A i)) (hb : ∀ i, L.ok (B i)) (hd : ∀ i, L.ok (D i))

include s ha hb hd

lemma len_les_le₁ (i : ℤ) : L.len (A i) ≤ L.len (D (i-1)) + L.len (B i) :=
  L.len_le_of_exact_pair (s.exact₁' (i-1) i (by omega)) (hd _) (ha _) (hb _)

lemma len_les_le₂ (i : ℤ) : L.len (B i) ≤ L.len (A i) + L.len (D i) :=
  L.len_le_of_exact_pair (s.exact₂ i) (ha _) (hb _) (hd _)

lemma len_les_le₃ (i : ℤ) : L.len (D i) ≤ L.len (B i) + L.len (A (i+1)) :=
  L.len_le_of_exact_pair (s.exact₃ i) (hb _) (hd _) (ha _)

lemma len_les (i : ℤ) : L.len (A i) + L.len (D i) =
    L.len (B i) + L.rk (s.δ i) + L.rk (s.δ (i-1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  rw [L.len_exact_pair (s.exact₁ j) (hd _) (ha _) (hb _),
    L.len_exact_pair (s.exact₂ _) (ha _) (hb _) (hd _),
    L.len_exact_pair (s.exact₃ _) (hb _) (hd _) (ha _),
    add_sub_cancel_right]
  ac_rfl

lemma alternating_les
    (fa : Function.HasFiniteSupport fun i => L.len (A i))
    (fb : Function.HasFiniteSupport fun i => L.len (B i))
    (fd : Function.HasFiniteSupport fun i => L.len (D i)) :
    alternating (fun i => L.len (B i)) =
      alternating (fun i => L.len (A i)) + alternating (fun i => L.len (D i)) := by
  rw [← alternating_add fa fd]
  exact (alternating_balance fb
    (L.finite_rk_of_source _ hd (fun i => ha (i+1)) fd) (L.len_les s ha hb hd)).symm

end les

lemma euler_les {A B D : CochainComplex C ℤ}
    {f : ∀ i, A.homology i ⟶ B.homology i}
    {g : ∀ i, B.homology i ⟶ D.homology i}
    (s : LES f g)
    (ha : ∀ i, L.ok (A.homology i)) (hb : ∀ i, L.ok (B.homology i))
    (hd : ∀ i, L.ok (D.homology i))
    (fa : A.CohBounded) (fb : B.CohBounded) :
    L.euler B = L.euler A + L.euler D := by
  exact L.alternating_les s ha hb hd (L.finite_len_homology fa)
    (L.finite_len_homology fb) (L.finite_len_homology (s.cohBounded₃ fb fa))

section terms

variable (K : CochainComplex C ℤ)
  (h : ∀ i, L.ok (K.X i))

include h

lemma ok_cycles (i : ℤ) : L.ok (K.cycles i) :=
  (L.ok.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) (h _) (h _) :)

lemma ok_homology (i : ℤ) : L.ok (K.homology i) :=
  (L.ok.prop_of_isColimit_cokernelCofork (K.homologyIsCokernel _ i rfl) (h _)
    (L.ok_cycles K h i) :)

lemma rk_toCycles (i : ℤ) :
    L.rk (K.toCycles i (i+1)) = L.rk (K.d i (i+1)) := by
  have he : ExactPair (K.iCycles i) (K.d i (i+1)) :=
    .of_isKernel _ (K.cyclesIsKernel _ _ (by simp))
  have he' : ExactPair (K.iCycles i) (K.toCycles i (i+1)) := by
    rwa [← exactPair_comp_mono_iff (K.iCycles (i+1)), toCycles_i]
  exact add_left_cancel ((L.len_exact_pair he' (L.ok_cycles K h i) (h i)
    (L.ok_cycles K h _)).symm.trans (L.len_exact_pair he (L.ok_cycles K h i) (h i) (h _)))

lemma len_term (i : ℤ) :
    L.len (K.X i) = L.len (K.homology i) + L.rk (K.d i (i+1)) + L.rk (K.d (i-1) i) := by
  have he : ExactPair (K.iCycles i) (K.d i (i+1)) :=
    .of_isKernel _ (K.cyclesIsKernel _ _ (by simp))
  have hf : ExactPair (K.toCycles (i-1) i) (K.homologyπ i) :=
    .of_isCokernel _ (K.homologyIsCokernel _ _ (by simp))
  have hc := L.ok_cycles K h i
  have hr := L.rk_toCycles K h (i-1)
  rw [sub_add_cancel] at hr
  rw [L.len_exact_pair he hc (h _) (h _), L.rk_mono,
    L.len_exact_pair hf (h _) hc (L.ok_homology K h i), L.rk_epi (K.homologyπ i), hr]
  ac_rfl

lemma euler_terms (f : K.StrictlyBounded) :
    L.euler K = ∑ᶠ i, (-1 : ℝ)^i * L.len (K.X i) := by
  have hf : Function.HasFiniteSupport fun i => L.len (K.X i) :=
    f.finite.subset fun i hi hi' => hi (L.zero hi')
  symm
  refine alternating_balance (L.finite_len_homology f.cohBounded)
    (L.finite_rk_of_source (fun i => K.d i (i+1)) h (fun i => h (i+1)) hf) fun i => ?_
  rw [sub_add_cancel]
  exact L.len_term K h i

end terms
end BSD.P2.LocalLen

end OAI.NumberTheory.BirchSwinnertonDyer
