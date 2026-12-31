module

public import OAI.NumberTheory.Langlands.FRep.Weights
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.RootsClass
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Elementary properties of weights

Includes passage along SES, products and duals, and vanishing of intertwiners.
-/

public section

set_option autoImplicit false

noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.FRep

open Langlands Langlands.Extensions

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {v : FinPlace F} {s t : Set ℤ} {w w' : ℤ}

lemma WeightsIn.inter (hs : X.WeightsIn ι s) (ht : X.WeightsIn ι t) :
    X.WeightsIn ι (s ∩ t) := by
  filter_upwards [hs, ht] with v hs ht z hz
  obtain ⟨j, hj, ej⟩ := hs z hz
  obtain ⟨k, hk, ek⟩ := ht z hz
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have : (j : ℝ) / 2 = (k : ℝ) / 2 :=
    (Real.strictMono_rpow_of_base_gt_one hq).injective (ej.symm.trans ek)
  have : j = k := by exact_mod_cast div_left_inj' (two_ne_zero' ℝ) |>.mp this
  exact ⟨j, ⟨hj, this.symm ▸ hk⟩, ej⟩

lemma WeightsIn.nonempty (h : X.WeightsIn ι s) (hne : 0 < X.dim) : s.Nonempty := by
  obtain ⟨v, hv⟩ := h.exists
  have : 0 < (X.gFrobRoots v).card := by rwa [gFrobRoots, card_roots]
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp this
  obtain ⟨w, hw, -⟩ := hv z hz
  exact ⟨w, hw⟩

lemma WeightsIn.mem (h : X.WeightsIn ι s) (hw : X.HasWeight ι w) (hne : 0 < X.dim) :
    w ∈ s := by
  obtain ⟨j, hj, (rfl : j = w)⟩ := (h.inter hw.weightsIn_singleton).nonempty hne
  exact hj

lemma HasWeight.unique (hw : X.HasWeight ι w) (hw' : X.HasWeight ι w') (hne : 0 < X.dim) :
    w = w' :=
  hw'.weightsIn_singleton.mem hw hne

lemma Iso.weightsIn_iff (h : X.Iso Y) : X.WeightsIn ι s ↔ Y.WeightsIn ι s := by
  simp only [WeightsIn, gFrobRoots, h.roots]

lemma Iso.hasWeight_iff (h : X.Iso Y) : X.HasWeight ι w ↔ Y.HasWeight ι w :=
  weightsIn_singleton.symm.trans (h.weightsIn_iff.trans weightsIn_singleton)

lemma weightsIn_zero :
    (0 : FRep (QpBar p) (AbsGal F)).WeightsIn ι s := by
  simp [WeightsIn, gFrobRoots]

lemma hasWeight_zero :
    (0 : FRep (QpBar p) (AbsGal F)).HasWeight ι w :=
  weightsIn_zero.hasWeight

lemma weightsIn_of_dim_eq_zero (h : X.dim = 0) : X.WeightsIn ι s :=
  (show X.Iso 0 by simpa).weightsIn_iff.mpr weightsIn_zero

lemma hasWeight_of_dim_eq_zero (h : X.dim = 0) : X.HasWeight ι w :=
  (weightsIn_of_dim_eq_zero h).hasWeight

lemma weightsIn_empty_iff : X.WeightsIn ι ∅ ↔ X.dim = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos fun hd => (h.nonempty hd).ne_empty rfl,
    weightsIn_of_dim_eq_zero⟩

lemma hasWeight_one :
    (1 : FRep (QpBar p) (AbsGal F)).HasWeight ι 0 := by
  simp [HasWeight, gFrobRoots]

/-! ### Short exact sequences -/

lemma SES.weightsIn_iff (h : X.SES Y Z) :
    Y.WeightsIn ι s ↔ X.WeightsIn ι s ∧ Z.WeightsIn ι s := by
  simp only [WeightsIn, gFrobRoots, h.roots, Multiset.mem_add, or_imp,
    forall_and, eventually_and]

lemma SES.hasWeight_iff (h : X.SES Y Z) :
    Y.HasWeight ι w ↔ X.HasWeight ι w ∧ Z.HasWeight ι w := by
  simpa only [weightsIn_singleton] using (h.weightsIn_iff (ι := ι) (s := {w}))

lemma WeightsIn.of_isSubquotient (h : X.WeightsIn ι s) (hs : Y.IsSubquotient X) :
    Y.WeightsIn ι s := by
  obtain ⟨_, _, _, h₁, h₂⟩ := hs.exists_ses
  exact (h₂.weightsIn_iff.mp (h₁.weightsIn_iff.mp h).1).2

lemma HasWeight.of_isSubquotient (h : X.HasWeight ι w) (hs : Y.IsSubquotient X) :
    Y.HasWeight ι w :=
  (h.weightsIn_singleton.of_isSubquotient hs).hasWeight

lemma WeightsIn.of_embeds (h : X.WeightsIn ι s) (hs : Y.Embeds X) : Y.WeightsIn ι s :=
  h.of_isSubquotient hs.isSubquotient

lemma WeightsIn.sub (h : X.WeightsIn ι s) (S : X.Subrep) : (X.sub S).WeightsIn ι s :=
  h.of_embeds (X.embeds_sub S)

lemma WeightsIn.quot (h : X.WeightsIn ι s) (S : X.Subrep) : (X.quot S).WeightsIn ι s :=
  ((X.ses_sub_quot S).weightsIn_iff.mp h).2

lemma weightsIn_prod :
    (X.prod Y).WeightsIn ι s ↔ X.WeightsIn ι s ∧ Y.WeightsIn ι s :=
  (X.ses_prod Y).weightsIn_iff

lemma WeightsIn.prod (h : X.WeightsIn ι s) (h' : Y.WeightsIn ι s) :
    (X.prod Y).WeightsIn ι s :=
  weightsIn_prod.mpr ⟨h, h'⟩

lemma HasWeight.of_embeds (h : X.HasWeight ι w) (hs : Y.Embeds X) : Y.HasWeight ι w :=
  h.of_isSubquotient hs.isSubquotient

lemma HasWeight.sub (h : X.HasWeight ι w) (S : X.Subrep) : (X.sub S).HasWeight ι w :=
  h.of_embeds (X.embeds_sub S)

lemma HasWeight.quot (h : X.HasWeight ι w) (S : X.Subrep) : (X.quot S).HasWeight ι w :=
  ((X.ses_sub_quot S).hasWeight_iff.mp h).2

lemma hasWeight_prod :
    (X.prod Y).HasWeight ι w ↔ X.HasWeight ι w ∧ Y.HasWeight ι w :=
  (X.ses_prod Y).hasWeight_iff

lemma HasWeight.prod (h : X.HasWeight ι w) (h' : Y.HasWeight ι w) :
    (X.prod Y).HasWeight ι w :=
  hasWeight_prod.mpr ⟨h, h'⟩

section
variable {I : Type} [Finite I] {A : I → FRep (QpBar p) (AbsGal F)}

lemma weightsIn_pi :
    (pi A).WeightsIn ι s ↔ ∀ i, (A i).WeightsIn ι s := by
  let := Fintype.ofFinite I
  unfold WeightsIn gFrobRoots
  rw [← eventually_all]
  apply eventually_congr
  filter_upwards with v
  simp only [roots_pi, Multiset.mem_sum, Finset.mem_univ, true_and, forall_exists_index]
  exact forall_comm

lemma hasWeight_pi :
    (pi A).HasWeight ι w ↔ ∀ i, (A i).HasWeight ι w := by
  simpa only [weightsIn_singleton] using (weightsIn_pi (A := A) (ι := ι) (s := {w}))

end

lemma WeightsIn.hom_eq_zero (h : X.WeightsIn ι s) (h' : Y.WeightsIn ι t)
    (hd : Disjoint s t) (f : X.Hom Y) : f = 0 := by
  have hh := (f.ses_ker_range.weightsIn_iff.mp h).2.inter (h'.sub f.range)
  rw [hd.inter_eq, weightsIn_empty_iff, dim_sub_eq_zero, f.range_eq_bot] at hh
  exact hh

lemma HasWeight.hom_eq_zero (h : X.HasWeight ι w) (h' : Y.HasWeight ι w')
    (hne : w ≠ w') (f : X.Hom Y) : f = 0 :=
  h.weightsIn_singleton.hom_eq_zero h'.weightsIn_singleton (by simpa) f

/-! ### Tensor constructions -/

open scoped Pointwise

lemma WeightsIn.tensor (hx : X.WeightsIn ι s) (hy : Y.WeightsIn ι t) :
    (X.tensor Y).WeightsIn ι (s + t) := by
  filter_upwards [hx, hy] with v hx hy z hz
  have hq : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [gFrobRoots, roots_tensor, Multiset.mem_tensor] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  obtain ⟨j, hj, ej⟩ := hx a ha
  obtain ⟨k, hk, ek⟩ := hy b hb
  refine ⟨j + k, Set.add_mem_add hj hk, ?_⟩
  rw [map_mul, norm_mul, ej, ek, Int.cast_add, add_div, Real.rpow_add hq]

lemma HasWeight.tensor (hx : X.HasWeight ι w) (hy : Y.HasWeight ι w') :
    (X.tensor Y).HasWeight ι (w + w') := by
  simpa only [Set.singleton_add_singleton, FRep.weightsIn_singleton] using
    hx.weightsIn_singleton.tensor hy.weightsIn_singleton

lemma WeightsIn.dual (hx : X.WeightsIn ι s) : X.dual.WeightsIn ι (-s) := by
  filter_upwards [hx] with v hx z hz
  have hq : 0 ≤ (v.q : ℝ) := by positivity
  rw [gFrobRoots, roots_dual, Multiset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨j, hj, ej⟩ := hx a ha
  refine ⟨-j, by simpa, ?_⟩
  rw [map_inv₀, norm_inv, ej, Int.cast_neg, neg_div, Real.rpow_neg hq]

lemma HasWeight.dual (hx : X.HasWeight ι w) : X.dual.HasWeight ι (-w) := by
  simpa only [Set.neg_singleton, FRep.weightsIn_singleton] using
    hx.weightsIn_singleton.dual

lemma WeightsIn.linHom (hx : X.WeightsIn ι s) (hy : Y.WeightsIn ι t) :
    (X.linHom Y).WeightsIn ι (t - s) := by
  rw [sub_eq_add_neg, add_comm]
  exact (X.dual_tensor_hom Y).weightsIn_iff.mp (hx.dual.tensor hy)

lemma HasWeight.linHom (hx : X.HasWeight ι w) (hy : Y.HasWeight ι w') :
    (X.linHom Y).HasWeight ι (w' - w) := by
  rw [sub_eq_add_neg, add_comm]
  exact (X.dual_tensor_hom Y).hasWeight_iff.mp (hx.dual.tensor hy)

private lemma periodic_of_finite_range {G M : Type*} [Group G] [Monoid M]
    (f : G →* M) (h : (Set.range f).Finite) (g : G) :
    ∃ n : ℕ, 0 < n ∧ f (g ^ n) = f 1 := by
  let φ := f.toHomUnits
  have : Finite φ.range := by
    let := h.fintype
    let i : φ.range → Set.range f := fun u => ⟨u.1.val, by
      rcases u with ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩⟩
    exact Finite.of_injective i (fun x y he =>
      Subtype.ext <| Units.ext <| congrArg Subtype.val he)
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (φ.rangeRestrict g))
  rw [← map_pow] at he
  refine ⟨n, hn, ?_⟩
  rw [map_one]
  exact congrArg (fun x : φ.range => x.1.val) he

lemma hasWeight_of_finite (h : (Set.range X.ρ).Finite) : X.HasWeight ι 0 := by
  filter_upwards with v z hz
  obtain ⟨n, hn, he⟩ := periodic_of_finite_range X.ρ h v.gFrob
  have hz' : z ^ n ∈ X.roots (v.gFrob ^ n) := by
    rw [roots_pow]
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  have hr : X.roots (v.gFrob ^ n) = X.roots 1 := by simp only [roots, charpoly, he]
  rw [hr, roots_one_group, Multiset.mem_replicate] at hz'
  rw [Int.cast_zero, zero_div, Real.rpow_zero,
    ← pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne']
  rw [← norm_pow, ← map_pow, hz'.2, map_one, norm_one, one_pow]

/-- Translation into arithmetic Frobenius convention. -/
lemma hasWeight_iff_arithmetic :
    X.HasWeight ι w ↔
    ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ X.aFrobRoots v,
      ‖ι z‖ = (v.q : ℝ) ^ ((-w : ℝ) / 2) := by
  unfold HasWeight
  apply eventually_congr
  filter_upwards with v
  have hq : 0 ≤ (v.q : ℝ) := by positivity
  rw [gFrobRoots, aFrobRoots, v.gFrob_eq, roots_inv]
  simp only [Multiset.mem_map, forall_exists_index, and_imp]
  rw [neg_div, Real.rpow_neg hq]
  constructor
  · intro h z hz
    rw [← h z⁻¹ z hz rfl, map_inv₀, norm_inv, inv_inv]
  · rintro h _ z hz rfl
    rw [map_inv₀, norm_inv, h z hz, inv_inv]

end OAI.NumberTheory.Langlands.FRep
