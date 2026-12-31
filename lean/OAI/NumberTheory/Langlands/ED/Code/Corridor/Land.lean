module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Rail
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Transverse splitting

Unary interpolation with sufficiently many translates gives the
collective splitting of a leg on the descended space. Also check
the transverse width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

open Module

variable {A : Arm}

lemma mp_hermitian_mat {B : Mat} (hs : B.IsSymm) : (mp B).IsHermitian := by
  ext i j : 1
  simp [hs.apply i j]

lemma neg_mid {B : Mat} (hb : B.det ≠ 0) {W : Width (Fin 2)}
    (hw : W.val = -(mp B)⁻¹) :
    (-W).val = -(mp (-B))⁻¹ := by
  have he : -(mp B)⁻¹ = (mp (-B))⁻¹ :=
    (inv_eq_left_inv (by rw [mp_neg, neg_mul_neg, nonsing_inv_mul _ (mp_det_unit hb)])).symm
  exact congrArg Neg.neg (hw.trans he)

lemma rank_one_act (p : Dir) (d : ℤ) (y : Plane) :
    ((1/(d : ℚ)) • Width.sq (vp p)).val *ᵥ y = ((vp p ⬝ᵥ y)/d) • vp p := by
  change (_ • (Width.sq (vp p)).val) *ᵥ y = _
  rw [smul_mulVec]
  have hs : (Width.sq (vp p)).val *ᵥ y = (vp p ⬝ᵥ y) • vp p := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    simp [Fin.sum_univ_two, mulVec, dotProduct, mul_assoc, mul_add]
  rw [hs, ← smul_assoc, Rat.smul_def]
  push_cast
  rw [one_div, inv_mul_eq_div]

namespace Good

lemma width (h : Good A) {W : Width (Fin 2)} (hw : W.val = -(mp A.B)⁻¹) :
    W + evalWidth A.B A.p = (1/(A.e : ℚ)) • Width.sq (vp A.r) := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  change (W.val + (evalWidth ..).val) *ᵥ _ = _
  rw [evalWidth, hw, add_mulVec, neg_mulVec, ← unpull, rank_one_act, rank_one_act,
    ← h.point_unpull, Arm.point, along, neg_div, neg_smul, ← Arm.d]
  abel

variable [Phases] [Division] [TorsionData] [UnaryLaws] [InfiniteLaws] {ι α κ : Type}

lemma sweep_split (h : Good A) (u : Plane)
    [Fintype ι] [Fintype α] {a : ι → Plane} (hd : Distinct A.p a) (hi : A.e < Fintype.card ι)
    (b : ∀ i, Basis α K0 (A.curve u (a i)))
    {r : ℚ} (hr : 2 < r) {g} (hg : g ∈ unary r) (l : Dual K0 A.center) :
    ∃ c : ι × α → P → K0, (∀ i, c i ∈ unary (r-1/A.e)) ∧
      ∀ L, ∑ i, c i * h.sweep u (a i.1) L (b i.1 i.2) = (l L) • g := by
  have hl : l ∈ Submodule.span K0 (Set.range test) := by rw [test_span]; trivial
  induction hl using Submodule.span_induction with
  | zero =>
    exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨d,hd,hd'⟩ := ih'
    exact ⟨c+d, fun i => add_mem (hc _) (hd _), by
      simp [add_mul, Finset.sum_add_distrib, hc',hd', add_smul]⟩
  | smul s _ _ ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    exact ⟨s • c, fun i => Submodule.smul_mem _ _ (hc _), by
      simp [← Finset.smul_sum, hc', smul_smul]⟩
  | mem l hl =>
    obtain ⟨w,rfl⟩ := hl
    let ev : Dual K0 A.W := LinearMap.proj w.2 ∘ₗ A.W.subtype
    obtain ⟨d,hd,hd'⟩ :=
      interpolate_split h.e_pos (h.distinct_height u hd) hi ev hr hg
    let F (i) := (h.shift u (a i)).symm w.1
    let r (i) (j) := (b i).repr (F i) j
    refine ⟨fun i => r i.1 i.2 • d i.1, fun i => Submodule.smul_mem _ _ (hd _), fun L => ?_⟩
    change _ = ev (L.val w.1) • g
    rw [← hd', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : ∑ j, r i j • b i j = F i := (b i).sum_repr _
    calc
      _ = d i * h.sweep u (a i) L (F i) := by
        rw [← hr, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_mul_assoc, mul_smul_comm]
      _ = _ := by rw [sweep_apply, show h.shift u (a i) (F i) = w.1 from LinearEquiv.apply_symm_apply ..]

end Good

lemma gamma_adjust [Division] [TorsionData] [TorsionLaws] {s v : Plane}
    (hv : s = v ∨ s = -v) {r g} (hg : g ∈ unary r) :
    (fun y => g (s ⬝ᵥ y)) ∈ gamma (r • Width.sq v) := by
  have := gamma_of_unary hg s
  rwa [show Width.sq s = Width.sq v by rcases hv with rfl|rfl <;> simp] at this

lemma unary_adjust [Division] [TorsionData] [TorsionLaws] {s v : Plane}
    (hv : s = v ∨ s = -v) {r g} (hg : g ∈ unary r) :
    ∃ f ∈ unary r, ∀ y, f (s ⬝ᵥ y) = g (v ⬝ᵥ y) := by
  rcases hv with rfl | rfl
  · exact ⟨g,hg,fun _ => rfl⟩
  exact ⟨fun x => g (-x), by simpa using unary_scale hg (-1), by simp⟩

variable [Phases] [Division] [TorsionData] [TorsionLaws] [UnaryLaws] [InfiniteLaws]

lemma Good.legOK (h : Good A) {κ : Type} {u} {L : Leg A.B u κ} (b : Basis κ K0 A.center)
    {s} (hs : s = vp A.r ∨ s = -vp A.r)
    (hl : ∀ a j f y, L A.p a j f y = h.sweep u a (b j) f (s ⬝ᵥ y))
    {W : Width (Fin 2)} (hw : W.val = -(mp A.B)⁻¹) :
    LegOK L W A.p := by
  have hm a j f : L A.p a j f ∈ gamma (W + evalWidth A.B A.p) := by
    rw [h.width hw, funext (hl a j f)]
    exact gamma_adjust hs (h.sweep_mem ..)
  refine ⟨hm, ?_⟩
  intro ι α _ _ a hd hi B
  have hi : A.e < Fintype.card ι := by rwa [h.e_val]
  refine ⟨fun i j => hm _ _ _, ?_⟩
  intro _ j d hd' g hg
  obtain ⟨g',hg₀,hg'⟩ := unary_adjust hs hg
  obtain ⟨c,hc,hc'⟩ := h.sweep_split u hd hi B hd' hg₀ (b.coord j)
  refine ⟨fun i y => c i (s ⬝ᵥ y), fun i => ?_, fun k y => ?_⟩
  · rw [← Arm.r, h.width hw, ← sub_smul]
    exact gamma_adjust hs (hc i)
  · have := congrFun (hc' (b k)) (s ⬝ᵥ y)
    simp_rw [hl]
    rw [← Arm.r, ← hg']
    simpa [Finsupp.single_apply] using this
end Corridor
end OAI.NumberTheory.Langlands.ED.Code
