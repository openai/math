module

public import OAI.NumberTheory.BSD.C03.Form.LatTensor
public import OAI.NumberTheory.BSD.Central.Arith.Split
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# Lattice decomposition at split places

If a bare place v splits into a finite family w, then its lattice space
(on a bundle B) is the product of the lattice spaces of w i. Likewise the
valuation decomposes with the weights. The correspondence respects
integrality (for bundle arrows) and tensors. See `Splits.mergeIso`.

Proof: we characterize when local lattices Lᵢ merge to a lattice M:

1. After shifting far down (using each respective place), M is below
   each Lᵢ in the poset of forms.
2. The v-weighted valuation of M is the sum of the wᵢ-weighted valuations
   of Lᵢ.

This is shift invariant. Shifting into a large common interval [-t,0]
reduces to the product decomposition of cuts on the reduction.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.AC.BarePlace
variable {A : AC} {v : A.BarePlace} {B D : A.Bundle}

private theorem eventually_embed (M : v.Lat B) :
    ∀ᶠ t : ℝ in atTop, ∃ X, shift M (-t) = v.embed (2*t) B X := by
  obtain ⟨a,b,ha,hb⟩ := M.capped
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with t h₁ h₂
  refine ⟨_, (v.embed_cut_of_bounds _ B _ ?_ ?_).symm⟩
  · rw [le_shift_iff, neg_neg, shift_anchor]
    exact (anchor_mono (by linarith only [h₁, le_max_left (2*t) 0])).trans ha
  · rw [shift_le_iff, neg_neg]
    exact hb.trans (anchor_mono h₂)

public theorem Each.embed_le_embed_iff {x : A.BarePlace} (h : v.Each x)
    {t : ℝ} (X : (v.R t B).Cut) (Y : (x.R t B).Cut) :
    (v.embed t B X).form ≤ (x.embed t B Y).form ↔
      (v.down x t B.obj).map X ≤ Y := by
  rw [← Bundle.observe_le_observe (B := B)
    (v.embed_nonpos ..) (x.embed_nonpos ..),
    observe_embed, observe_embed, ← Hom.gc, ← h.down_comp_proj, Hom.comp_map,
    Hom.map_comap_of_surjective (v.proj_surjective t B.obj)]

namespace Splits

variable {ι : Type} [Fintype ι] {w : ι → A.BarePlace}
    (s : v.Splits w)

public structure Merges (_s : v.Splits w)
    (M : v.Lat B) (L : ∀ i, (w i).Lat B) : Prop where
  low : ∃ t : ℝ, ∀ i, (shift M t).form ≤ (shift (L i) t).form
  weight : v.n * len M = ∑ i, (w i).n * len (L i)

variable {M : v.Lat B} {L : ∀ i, (w i).Lat B}

public theorem merges_zero :
    s.Merges (0 : v.Lat B) (fun _ => 0) := by
  constructor
  · exact ⟨0, fun _ => by rw [shift_zero, shift_zero]; exact le_refl _⟩
  · simp

variable {s}

public theorem Merges.shift_all (h : s.Merges M L) (t : ℝ) :
    s.Merges (shift M t) (fun i => shift (L i) t) := by
  constructor
  · obtain ⟨u, hu⟩ := h.low
    refine ⟨-t+u, fun i => ?_⟩
    rw [shift_shift, shift_shift, ← add_assoc, add_neg_cancel, zero_add]
    exact hu i
  · simp only [len_shift, Lat.rate_eq, mul_add, h.weight,
      Finset.sum_add_distrib, ← Finset.sum_mul, s.wt]

private theorem Merges.eventually_low (h : s.Merges M L) :
    ∀ᶠ t : ℝ in atTop, ∀ i, (shift M (-t)).form ≤ (shift (L i) (-t)).form := by
  obtain ⟨u, hu⟩ := h.low
  filter_upwards [eventually_ge_atTop (-u)] with t ht i
  rw [show -t = u + (-t-u) by abel, shift_add, shift_add]
  exact (v.shift_mono _ (hu i)).trans
    ((s.each i) (sub_nonpos.mpr (neg_le.mp ht)) _)

variable (s)

public theorem merges_embed {t : ℝ} (X : (v.R t B).Cut) :
    s.Merges (v.embed t B X)
      (fun i => (w i).embed t B (s.cutIso t B.obj X i)) := by
  constructor
  · refine ⟨0, fun i => ?_⟩
    rw [shift_zero, shift_zero, (s.each i).embed_le_embed_iff]
    exact le_refl _
  · have wt_embed (x : A.BarePlace) (Y : (x.R t B).Cut) :
        x.n * len (x.embed t B Y) = A.dlen Y - x.n * (max t 0 * B.rank) := by
      rw [len_embed, mul_sub, mul_div_cancel₀ _ x.n_ne_zero]
    simp only [wt_embed, Finset.sum_sub_distrib, ← Finset.sum_mul, s.wt]
    rw [s.dlen X]
    rfl

private theorem exists_components (M : v.Lat B) :
    ∃ L, s.Merges M L := by
  obtain ⟨t, X, hX⟩ := (eventually_embed M).exists
  have h := (s.merges_embed X).shift_all t
  rw [← hX, shift_neg_shift] at h
  exact ⟨_, h⟩

private theorem exists_merge (L : ∀ i, (w i).Lat B) :
    ∃ M, s.Merges M L := by
  obtain ⟨t, ht⟩ := (eventually_all.mpr (fun i => eventually_embed (L i))).exists
  choose Y hY using ht
  obtain ⟨X, hX⟩ := (s.cutIso (2*t) B.obj).surjective Y
  have h := (s.merges_embed X).shift_all t
  simp only [hX, ← hY, shift_neg_shift] at h
  exact ⟨_, h⟩

variable {s}

private theorem Merges.components_antisymm {L' : ∀ i, (w i).Lat B}
    (h : s.Merges M L) (h' : s.Merges M L')
    (le : ∀ i, L i ≤ L' i) (i : ι) : L i = L' i := by
  by_contra ne
  have lt : ∑ j, (w j).n * len (L j) < ∑ j, (w j).n * len (L' j) :=
    Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (len_mono (le j)) (w j).n_pos.le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (Lat.strictMono_len (lt_of_le_of_ne (le i) ne)) (w i).n_pos⟩
  exact lt.ne (h.weight.symm.trans h'.weight)

private theorem Merges.present (h : s.Merges M L) :
    ∀ᶠ t : ℝ in atTop, ∃ X,
      shift M (-t) = v.embed (2*t) B X ∧
      ∀ i, shift (L i) (-t) = (w i).embed (2*t) B (s.cutIso (2*t) B.obj X i) := by
  filter_upwards [eventually_embed M, h.eventually_low,
    eventually_all.mpr (fun i => eventually_embed (L i))]
    with t ⟨X, hX⟩ low present
  have k := h.shift_all (-t)
  rw [hX] at k
  refine ⟨X, hX, fun i => ((s.merges_embed X).components_antisymm k ?_ i).symm⟩
  intro j
  obtain ⟨Y, hY⟩ := present j
  rw [hY, embed_le_embed]
  have le := low j
  rw [hX, hY, (s.each j).embed_le_embed_iff] at le
  exact le

public theorem Merges.integral_iff {M' : v.Lat D} {L' : ∀ i, (w i).Lat D}
    (h : s.Merges M L) (h' : s.Merges M' L') (f : B ⟶ᵦ D) :
    M.Integral M' f.fiber ↔ ∀ i, (L i).Integral (L' i) f.fiber := by
  obtain ⟨t, ⟨X, hX, hL⟩, Y, hY, hL'⟩ := (h.present.and h'.present).exists
  rw [← Lat.integral_shift_shift M M' (-t), hX, hY, integral_embed_iff,
    s.le_iff]
  refine forall_congr' (fun i => ?_)
  rw [← Lat.integral_shift_shift (L i) _ (-t), hL i, hL' i, integral_embed_iff,
    ← Hom.comp_map, (s.each i).down_natural, Hom.comp_map]
  rfl

public theorem Merges.le_iff {M' : v.Lat B} {L' : ∀ i, (w i).Lat B}
    (h : s.Merges M L) (h' : s.Merges M' L') :
    M ≤ M' ↔ L ≤ L' :=
  h.integral_iff h' B.id

public theorem Merges.eq_iff {M' : v.Lat B} {L' : ∀ i, (w i).Lat B}
    (h : s.Merges M L) (h' : s.Merges M' L') :
    M = M' ↔ L = L' := by
  rw [le_antisymm_iff, h.le_iff h', h'.le_iff h, ← le_antisymm_iff]

public theorem Merges.tens [A.Tensor] [v.IsMonoidal] [∀ i, (w i).IsMonoidal]
    {M' : v.Lat D} {L' : ∀ i, (w i).Lat D}
    (h : s.Merges M L) (h' : s.Merges M' L') :
    s.Merges (M.tens M') (fun i => (L i).tens (L' i)) := by
  constructor
  · obtain ⟨t, ht⟩ := h.low
    obtain ⟨u, hu⟩ := h'.low
    refine ⟨t+u, fun i => ?_⟩
    rw [Lat.shift_tens, Lat.shift_tens]
    exact Form.tens_mono (ht i) (hu i)
  · simp only [Lat.len_tens, mul_comm B.rank, mul_add, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, h.weight, h'.weight]

public section

variable (s)

/-- Simultaneous modification at a splitting family. -/
def merge (B : A.Bundle) (L : ∀ i, (w i).Lat B) : v.Lat B :=
  (s.exists_merge L).choose

/-- Local components at a splitting family. -/
def components (B : A.Bundle) (M : v.Lat B) : ∀ i, (w i).Lat B :=
  (s.exists_components M).choose

theorem merges_merge (L : ∀ i, (w i).Lat B) :
    s.Merges (s.merge B L) L :=
  (s.exists_merge L).choose_spec

theorem merges_components (M : v.Lat B) :
    s.Merges M (s.components B M) :=
  (s.exists_components M).choose_spec

theorem Merges.merge_eq {s : v.Splits w} (h : s.Merges M L) :
    s.merge B L = M :=
  ((s.merges_merge L).eq_iff h).mpr rfl

theorem Merges.components_eq {s : v.Splits w} (h : s.Merges M L) :
    s.components B M = L :=
  ((s.merges_components M).eq_iff h).mp rfl

@[simp] theorem merge_components (M : v.Lat B) :
    s.merge B (s.components B M) = M :=
  (s.merges_components M).merge_eq

@[simp] theorem components_merge (L : ∀ i, (w i).Lat B) :
    s.components B (s.merge B L) = L :=
  (s.merges_merge L).components_eq

@[simp] theorem merge_le_merge {L L' : ∀ i, (w i).Lat B} :
    s.merge B L ≤ s.merge B L' ↔ L ≤ L' :=
  (s.merges_merge L).le_iff (s.merges_merge L')

/-- The lattice decomposes as the product of the lattices at the splitting places. -/
@[expose] def mergeIso (B : A.Bundle) : (∀ i, (w i).Lat B) ≃o v.Lat B where
  toFun := s.merge B
  invFun := s.components B
  left_inv := s.components_merge
  right_inv := s.merge_components
  map_rel_iff' := s.merge_le_merge

@[simp] theorem mergeIso_apply (L : ∀ i, (w i).Lat B) :
    s.mergeIso B L = s.merge B L := rfl

@[simp] theorem mergeIso_symm_apply (M : v.Lat B) :
    (s.mergeIso B).symm M = s.components B M := rfl

variable (B)

theorem merge_mono : Monotone (s.merge B) :=
  (s.mergeIso B).monotone

@[simp] theorem merge_zero :
    s.merge B (fun _ => 0) = 0 :=
  s.merges_zero.merge_eq

theorem merge_shift (L : ∀ i, (w i).Lat B) (t : ℝ) :
    s.merge B (fun i => shift (L i) t) = shift (s.merge B L) t :=
  ((s.merges_merge L).shift_all t).merge_eq

@[simp] theorem merge_anchor (t : ℝ) :
    s.merge B (fun _ => anchor t) = anchor t :=
  (s.merges_zero.shift_all t).merge_eq

theorem len_merge (L : ∀ i, (w i).Lat B) :
    v.n * len (s.merge B L) = ∑ i, (w i).n * len (L i) :=
  (s.merges_merge L).weight

theorem merge_inf (L L' : ∀ i, (w i).Lat B) :
    s.merge B (fun i => L i ⊓ L' i) = s.merge B L ⊓ s.merge B L' :=
  (s.mergeIso B).map_inf L L'

theorem merge_sup (L L' : ∀ i, (w i).Lat B) :
    s.merge B (fun i => L i ⊔ L' i) = s.merge B L ⊔ s.merge B L' :=
  (s.mergeIso B).map_sup L L'

theorem merge_embed (t : ℝ) (X : ∀ i, ((w i).R t B).Cut) :
    s.merge B (fun i => (w i).embed t B (X i)) =
      v.embed t B ((s.cutIso t B.obj).symm X) := by
  obtain ⟨Y, rfl⟩ := (s.cutIso t B.obj).surjective X
  rw [OrderIso.symm_apply_apply]
  exact (s.merges_embed Y).merge_eq

theorem cut_merge (t : ℝ) (L : ∀ i, (w i).Lat B) :
    v.cut t B (s.merge B L) =
      (s.cutIso t B.obj).symm (fun i => (w i).cut t B (L i)) := by
  apply v.embed_injective
  rw [embed_cut, ← merge_embed]
  simp only [embed_cut]
  rw [s.merge_sup B (fun i => L i ⊓ 0) (fun _ => anchor (-max t 0)),
      s.merge_inf B L (fun _ => 0), merge_zero, merge_anchor]

variable {B}

/-- Integrality for merged lattices is componentwise, for an integral arrow. -/
theorem integral_merge_iff (f : B ⟶ᵦ D) (L : ∀ i, (w i).Lat B) (L' : ∀ i, (w i).Lat D) :
    (s.merge B L).Integral (s.merge D L') f.fiber ↔ ∀ i, (L i).Integral (L' i) f.fiber :=
  (s.merges_merge L).integral_iff (s.merges_merge L') f

theorem integral_merge_iff_of_integral
    {f : B.fiber ⟶ₒ D.fiber} (hf : B.Integral D f)
    (L : ∀ i, (w i).Lat B) (L' : ∀ i, (w i).Lat D) :
    (s.merge B L).Integral (s.merge D L') f ↔ ∀ i, (L i).Integral (L' i) f :=
  s.integral_merge_iff hf.lift L L'

theorem transport_merge_iff (e : B ≅ᵦ D) (L : ∀ i, (w i).Lat B) (L' : ∀ i, (w i).Lat D) :
    (s.merge B L).form.transport e.fiber = (s.merge D L').form ↔
      ∀ i, (L i).form.transport e.fiber = (L' i).form := by
  simp only [Form.transport_eq_iff, forall_and]
  exact and_congr (s.integral_merge_iff e.hom _ _) (s.integral_merge_iff e.symm.hom _ _)

theorem merge_tens [A.Tensor] [v.IsMonoidal] [∀ i, (w i).IsMonoidal]
    (L : ∀ i, (w i).Lat B) (L' : ∀ i, (w i).Lat D) :
    s.merge (B ⊗ᵦ D) (fun i => (L i).tens (L' i)) = (s.merge B L).tens (s.merge D L') :=
  ((s.merges_merge L).tens (s.merges_merge L')).merge_eq

end
end Splits

end OAI.NumberTheory.BSD.AC.BarePlace
