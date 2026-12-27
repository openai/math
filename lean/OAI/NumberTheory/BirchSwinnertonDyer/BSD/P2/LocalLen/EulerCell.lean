module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TermBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Euler lengths of cellular complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

open BSD.SharedCat

namespace BSD.P2.LocalLen

variable {C : Type*} [Category* C] [Abelian C]
  (L : LocalLen C)

attribute [local instance] Abelian.hasFiniteBiproducts

-- Product formulas following OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len, with `ok` hypotheses.

lemma ok_biprod {X Y} (hX : L.ok X) (hY : L.ok Y) : L.ok (X ⊞ Y) :=
  L.ok.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

lemma len_biprod {X Y} (hX : L.ok X) (hY : L.ok Y) :
    L.len (X ⊞ Y) = L.len X + L.len Y := by
  let S : ShortComplex C := .mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  let s : S.Splitting := ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact L.exact s.shortExact hX (L.ok_biprod hX hY) hY

variable {I : Type*}

lemma ok_biproduct [Finite I] (X : I → C) (h : ∀ i, L.ok (X i)) : L.ok (⨁ X) :=
  L.ok.prop_of_iso (biproduct.isoProduct X).symm (L.ok.prop_pi X h)

lemma len_biproduct [Fintype I] (X : I → C) (h : ∀ i, L.ok (X i)) :
    L.len (⨁ X) = ∑ i, L.len (X i) := by
  classical
  induction n : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h _ ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
        rw [Fintype.sum_empty]
        exact L.zero ((IsZero.iff_id_eq_zero _).mpr
          (biproduct.hom_ext _ _ (fun i => isEmptyElim i)))
    | inr he =>
        obtain ⟨i⟩ := he
        refine (L.exact (IsSES.cokernel (biproduct.ι X i)).shortExact (h i) (L.ok_biproduct X h)
          (L.ok.prop_cokernel _ (h i) (L.ok_biproduct X h))).trans ?_
        change (L.len (X i) + L.len (cokernel _)) = _
        rw [L.iso (cokernelBiproductιIso X i),
            ih (Fintype.card {j // j ≠ i})
              ((Fintype.card_subtype_lt (x := i) (by simp)).trans_eq n)
              (Subtype.restrict (· ≠ i) X) (fun j => h j) rfl]
        have e := Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => L.len (X j))
        rw [@Fintype.sum_unique ℝ _ (Subtype.fintype (· = i)) _ _] at e
        exact e

lemma len_pi [Fintype I] (X : I → C) (h : ∀ i, L.ok (X i)) :
    L.len (∏ᶜ X) = ∑ i, L.len (X i) :=
  (L.iso (biproduct.isoProduct X).symm).trans (L.len_biproduct X h)

variable [Preorder I] (c : Cell I)

lemma ok_cochain_X [Finite I] (X : I ⥤ C) (h : ∀ i, L.ok (X.obj i)) (n : ℤ) :
    L.ok ((c.cochain X).X n) :=
  L.ok.prop_pi (fun i : {i // c.deg i = n} => X.obj i) (fun i => h i)

lemma ok_cochain [Finite I] (X : I ⥤ C) (h : ∀ i, L.ok (X.obj i)) :
    ∀ n, L.ok ((c.cochain X).homology n) :=
  L.ok_homology _ (L.ok_cochain_X c X h)

lemma euler_cochain [Fintype I] (X : I ⥤ C) (h : ∀ i, L.ok (X.obj i)) :
    L.euler (c.cochain X) = ∑ i, (-1 : ℝ)^(c.deg i) * L.len (X.obj i) := by
  rw [L.euler_terms _ (L.ok_cochain_X c X h) (c.strictlyBounded_cochain X)]
  let f n i := if c.deg i = n then (-1 : ℝ)^n * L.len (X.obj i) else 0
  have hf i : Function.HasFiniteSupport (fun n => f n i) := by
    refine (Set.finite_singleton (c.deg i)).subset fun n (hn : f n i ≠ 0) => ?_
    exact (by_contra fun h => hn (_root_.ite_eq_right (Ne.symm h)) : n = c.deg i)
  calc
    _ = ∑ᶠ n, ∑ i, f n i := by
      refine finsum_congr fun n => ?_
      change _ * L.len (∏ᶜ fun i : {i // c.deg i = n} => X.obj i) = _
      rw [L.len_pi (fun i : {i // c.deg i = n} => X.obj i) (fun i => h i), Finset.mul_sum]
      simp only [f]
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      rw [finsum_sum_comm _ _ (fun i _ => hf i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finsum_eq_single _ (c.deg i) (fun n hn => _root_.ite_eq_right hn.symm)]
      exact _root_.ite_eq_left rfl

lemma ok_total_X [Finite I] (X : ChDiagram I C) (h : ∀ i n, L.ok ((X.obj i).X n)) (n : ℤ) :
    L.ok ((c.total X).X n) :=
  L.ok.prop_pi (fun i => (X.obj i).X (n - c.deg i)) (fun i => h i _)

lemma euler_total_strict [Fintype I] (X : ChDiagram I C)
    (h : ∀ i n, L.ok ((X.obj i).X n)) (hb : ∀ i, (X.obj i).StrictlyBounded) :
    L.euler (c.total X) = ∑ i, (-1 : ℝ)^(c.deg i) * L.euler (X.obj i) := by
  rw [L.euler_terms _ (L.ok_total_X c X h) (c.strictlyBounded_total X hb)]
  let f n i := L.len ((X.obj i).X (n - c.deg i))
  have ht n : L.len ((c.total X).X n) = ∑ i, f n i :=
    L.len_pi _ (fun i => h i (n - c.deg i))
  simp only [ht, Finset.mul_sum]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.euler_terms _ (h i) (hb i)]
    exact alternating_shift (fun n => L.len ((X.obj i).X n)) (c.deg i)
  · intro i _
    refine ((hb i).finite.preimage (sub_left_injective (b := c.deg i)).injOn).subset ?_
    intro n hn hz
    exact hn (show (-1 : ℝ)^n * f n i = 0 from by unfold f; rw [L.zero hz, mul_zero])

section inequalities

variable {A B D : C}

lemma len_homology_le (K : CochainComplex C ℤ) (h : ∀ n, L.ok (K.X n)) (n : ℤ) :
    L.len (K.homology n) ≤ L.len (K.X n) := by
  rw [L.len_term K h n]
  exact (le_add_of_nonneg_right (L.rk_nonneg _ (h _) (h _))).trans
    (le_add_of_nonneg_right (L.rk_nonneg _ (h _) (h _)))

lemma len_mono (f : A ⟶ B) [Mono f] (ha : L.ok A) (hb : L.ok B) : L.len A ≤ L.len B :=
  (L.rk_mono f).symm.le.trans (L.rk_le_target f ha hb)

lemma len_epi (f : A ⟶ B) [Epi f] (ha : L.ok A) (hb : L.ok B) : L.len B ≤ L.len A :=
  (L.rk_epi f).symm.le.trans (L.rk_le_source f ha hb)

lemma len_kernel_add (f : A ⟶ B) (ha : L.ok A) (hb : L.ok B) :
    L.len (kernel f) + L.rk f = L.len A := by
  rw [← L.rk_mono (kernel.ι f)]
  exact (L.len_exact_pair (.kernel f) (L.ok.prop_kernel _ ha hb) ha hb).symm

lemma add_len_cokernel (f : A ⟶ B) (ha : L.ok A) (hb : L.ok B) :
    L.rk f + L.len (cokernel f) = L.len B := by
  rw [← L.rk_epi (cokernel.π f)]
  exact (L.len_exact_pair (.cokernel f) ha hb (L.ok.prop_cokernel _ ha hb)).symm

variable (f : A ⟶ B) (g : B ⟶ D) (ha : L.ok A) (hb : L.ok B) (hd : L.ok D)
include ha hb hd

lemma rk_epi_comp [Epi f] : L.rk (f ≫ g) = L.rk g := by
  have he := (exactPair_epi_comp_iff f).mpr (.cokernel g)
  have h := L.ok.prop_cokernel g hb hd
  exact add_right_cancel ((L.len_exact_pair he ha hd h).symm.trans
    (L.len_exact_pair (.cokernel g) hb hd h))

lemma rk_comp_mono [Mono g] : L.rk (f ≫ g) = L.rk f := by
  have he := (exactPair_comp_mono_iff g).mpr (.kernel f)
  have h := L.ok.prop_kernel f ha hb
  exact add_left_cancel ((L.len_exact_pair he h ha hd).symm.trans
    (L.len_exact_pair (.kernel f) h ha hb))

lemma rk_comp_via_image : L.rk (f ≫ g) = L.rk (image.ι f ≫ g) := by
  simpa using L.rk_epi_comp (factorThruImage f) (image.ι f ≫ g)
    ha (L.ok_image f ha hb) hd

lemma rk_comp_le_left : L.rk (f ≫ g) ≤ L.rk f := by
  rw [L.rk_comp_via_image f g ha hb hd]
  exact L.rk_le_source _ (L.ok_image f ha hb) hd

lemma rk_comp_le_right : L.rk (f ≫ g) ≤ L.rk g := by
  have := L.rk_comp_mono (f ≫ factorThruImage g) (image.ι g)
    ha (L.ok_image g hb hd) hd
  rw [Category.assoc, image.fac] at this
  rw [this]
  exact L.rk_le_target _ ha (L.ok_image g hb hd)

lemma rk_add_rk_le : L.rk f + L.rk g ≤ L.len B + L.rk (f ≫ g) := by
  rw [L.rk_comp_via_image f g ha hb hd]
  let u := image.ι f ≫ g
  let m : kernel u ⟶ kernel g :=
    kernel.lift g (kernel.ι u ≫ image.ι f) (by rw [Category.assoc]; exact kernel.condition u)
  have : Mono m := by
    have : Mono (m ≫ kernel.ι g) := by
      unfold m
      rw [kernel.lift_ι]
      infer_instance
    exact mono_of_mono m (kernel.ι g)
  have h := L.ok_image f ha hb
  have hle := L.len_mono m (L.ok.prop_kernel _ h hd) (L.ok.prop_kernel _ hb hd)
  change L.len (image f) + _ ≤ _
  rw [← L.len_kernel_add u h hd, ← L.len_kernel_add g hb hd, add_right_comm _ (L.rk g) _]
  exact add_le_add_left (add_le_add_left hle _) _

end inequalities
end BSD.P2.LocalLen

end OAI.NumberTheory.BirchSwinnertonDyer
