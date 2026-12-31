module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Weierstrass domains
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
variable {σ : Type}

def cut (x : σ → A) : Set (Berk A) := {z | ∀ i, z (x i) ≤ 1}

section
omit [IsUltrametricDist A] [CompleteSpace A]

lemma cut_eq_rat (x : σ → A) : cut x = rat x (fun _ => 1) := by
  simp [cut, rat]

lemma isClosed_cut (x : σ → A) : IsClosed (cut x) := by
  simp only [cut, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (Berk.continuous_eval _) continuous_const

lemma isOpen_all_lt [Finite σ] (x : σ → A) (r : ℝ) :
    IsOpen {z : Berk A | ∀ i, z (x i) < r} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (Berk.continuous_eval _) continuous_const

lemma interior_cut [Finite σ] {x : σ → A} {z : Berk A} (h : ∀ i, z (x i) < 1) :
    z ∈ interior (cut x) := by
  refine interior_maximal ?_ (isOpen_all_lt x 1) h
  exact fun _ h i => (h i).le
end

section
variable [Finite σ]

variable (K) in
lemma isRegion_cut (x : σ → A) : IsRegion K (cut x) := by
  rw [cut_eq_rat]
  exact isRegion_rat K _ _ (by simp)

lemma IsDom.cut_generates {f : A →ₐ[K] B} {x : σ → A} (h : IsDom (cut x) f) :
    Generates f (fun i => f (x i)) := by
  rw [cut_eq_rat] at h
  obtain ⟨z,hz,e⟩ := h.rat_generates (by simp)
  convert hz using 1
  exact funext fun i => by simpa using (e i).symm

lemma IsDom.dense_cut {f : A →ₐ[K] B} {x : σ → A} (h : IsDom (cut x) f) :
    DenseRange f :=
  h.cut_generates.dense_of_subalgebra f.range (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)
end

lemma exists_between_norm (L : Type*) [NontriviallyNormedField L] [IsAlgClosed L]
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : ∃ c : L, r < ‖c‖ ∧ ‖c‖ < s := by
  obtain ⟨t,hrt,hts⟩ := exists_between hrs
  obtain ⟨u,htu,hus⟩ := exists_between hts
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm L
  have ht := hr.trans_lt hrt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖a‖ ((one_lt_div ht).mpr htu)
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simpa using ha.trans hn)
  obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow (pow_pos ht n) ha
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ (k+1)) hpos
  rw [div_pow, lt_div_iff₀ (pow_pos ht n)] at hn
  have he : ‖c‖ ^ n = ‖a‖ ^ (k+1) := by rw [← norm_pow, hc, norm_zpow]
  refine ⟨c,hrt.trans (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (he.symm ▸ hk')),
    lt_trans (lt_of_pow_lt_pow_left₀ n (ht.trans htu).le ?_) hus⟩
  rw [he, add_comm, zpow_add₀ (zero_lt_one.trans ha).ne', zpow_one]
  exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans_lt hn

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

lemma _root_.OAI.AlgebraicGeometry.Langlands.Berk.apply_smul (z : Berk A) (c : K) (a : A) :
    z (c • a) = ‖c‖ * z a := by
  rw [Algebra.smul_def, map_mul, z.apply_algebraMap K]

lemma cut_smul_lt {x : σ → A} {c : K} (hc : ‖c‖ < 1) {z : Berk A}
    (hz : z ∈ cut x) (i) : z (c • x i) < 1 := by
  rw [Berk.apply_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hz i)).trans_lt hc

lemma cut_subset_smul {x : σ → A} {c : K} (hc : ‖c‖ < 1) :
    cut x ⊆ cut (fun i => c • x i) := fun _ hz i => (cut_smul_lt hc hz i).le

variable (K) in
lemma exists_expand_cut [IsAlgClosed K] {x : σ → A} {U : Set (Berk A)}
    (hu : IsOpen U) (h : cut x ⊆ U) :
    ∃ c : K, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧ cut (fun i => c • x i) ⊆ U := by
  let S := {p : ℝ × Berk A | (∀ i, p.1 * p.2 (x i) ≤ 1) ∧ p.2 ∈ Uᶜ}
  have hs : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le
      (continuous_fst.mul ((Berk.continuous_eval _).comp continuous_snd)) continuous_const).inter
      (hu.isClosed_compl.preimage continuous_snd)
  have hn : 1 ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨_,z⟩,⟨hz,hn⟩,rfl⟩
    exact hn (h (fun i => by simpa using hz i))
  obtain ⟨l,u,⟨hl,hu'⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isClosedMap_fst_of_compactSpace S hs).isOpen_compl.mem_nhds hn)
  obtain ⟨c,hc,hc'⟩ := exists_between_norm K (le_max_left 0 l) (max_lt zero_lt_one hl)
  refine ⟨c,(le_max_left ..).trans_lt hc,hc',fun z hz => ?_⟩
  by_contra he
  exact hlu ⟨(le_max_right ..).trans_lt hc,hc'.trans hu'⟩
    ⟨(‖c‖,z),⟨fun i => by simpa [Berk.apply_smul] using hz i, he⟩,rfl⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
