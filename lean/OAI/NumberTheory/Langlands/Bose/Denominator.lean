module

public import OAI.NumberTheory.Langlands.Bose.Insert
import OAI.NumberTheory.Langlands.Tensor.BlendOps

/-! # Exact chord by common denominator and a cutoff at zero -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


namespace Denominator

def move (u : AffineEnd Space) (m : Mask Space) := m.map (u + ·)

theorem valid (u) (m : Mask Space) (h : m.Valid) : (move u m).Valid :=
  h.map (u := (u.2 + ·)) (fun _ _ h => by dsimp; gcongr) (fun _ => rfl)

theorem profile (u) (m : Mask Space) (z) :
    (move u m).profile z = aff u z + m.profile z :=
  m.profile_map (u := (aff u z + ·)) (x := z)
    (fun _ _ h => by dsimp; gcongr) (fun _ => aff_add ..)

theorem kernel (u : AffineEnd Space) (m : Mask Space) (c : Clause Space) :
    maskKernel (move u m) (c.map (u + ·)) = maskKernel m c := by
  ext z
  rw [maskKernel, maskKernel, c.profile_map (u := (aff u z + ·)) (x := z)
    (fun _ _ h => by dsimp; gcongr) (fun _ => aff_add ..),
    profile, Clause.o_map, aff_add]
  grind

variable {a b : ℝ} (hab : a+b=1) (u v : AffineEnd Space)
  (d : ℝ) {A : Type} [CommRing A]

include hab

private theorem mix (x : AffineEnd Space) :
    a • u + b • v + x = a • (u+x) + b • (v+x) := by
  rw [smul_add, smul_add, add_add_add_comm (a • u) (a • x), ← add_smul, hab, one_smul]

private theorem blend_taps (l : List (AffineEnd Space)) (y : A) :
    Sheet.Blend a b (taps d (l.map (u + ·)) y) (taps d (l.map (v + ·)) y)
      (taps d (l.map (a • u + b • v + ·)) y) := by
  induction l with
  | nil => exact .one
  | cons x l ih =>
    simp only [List.map_cons, taps_cons]
    rw [mix hab]
    exact (blend_tap ..).mul ih

omit hab in
private theorem blend_root :
    Sheet.Blend a b (rootLeg d u) (rootLeg d v) (rootLeg d (a • u + b • v)) := by
  unfold rootLeg
  rw [show (fun n : ℕ => -(n*((a • u + b • v).2/d))) =
      (fun n : ℕ => a*(-(n*(u.2/d))) + b*(-(n*(v.2/d)))) by ext; simp; ring]
  exact .single ..

theorem blend (m : Mask Space) (y : A) :
    Sheet.Blend a b ((move u m).sheet d y) ((move v m).sheet d y)
      ((move (a • u + b • v) m).sheet d y) := by
  induction m generalizing A with
  | base c =>
    simp only [move, Mask.map, Mask.sheet_base, Clause.endpoints_map]
    exact blend_taps hab ..
  | clip m c ih =>
    have step (w) : move w (m.clip c) = (move w m).clip (c.map (w + ·)) := rfl
    simp only [step, Mask.sheet_clip, kernel, Clause.more_map, extract, Clause.o_map]
    rw [mix hab u v c.o]
    set r := -(∫ z, maskKernel m c z ∂beta d)
    conv_rhs => rw [show r = a*r + b*r by rw [← add_mul, hab, one_mul]]
    exact (((ih _).mul (blend_taps hab ..)).zipWith (blend_root ..) _).shift ..

omit hab

open scoped RealInnerProductSpace

theorem guard {U : Set Space} (h : U ∈ 𝓝 0) :
    ∃ F : Fan Space, F.prof 0 < 0 ∧ ∀ z ∉ U, 0 ≤ F.prof z := by
  obtain ⟨ε, he, hU⟩ := Metric.mem_nhds_iff.mp h
  let V (w : Space) := {z | 1 < ⟪w, z⟫}
  obtain ⟨t, k⟩ := (isCompact_sphere (0 : Space) 1).elim_finite_subcover V
    (fun w => isOpen_lt continuous_const (by fun_prop))
    (fun z hz => Set.mem_iUnion.mpr ⟨(2 : ℝ) • z, by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      change 1 < ⟪_, _⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hz]
      norm_num⟩)
  let F : Fan Space := ⟨Option (↥t), fun i => (i.elim 0 Subtype.val, -ε)⟩
  obtain ⟨i, e⟩ := F.exists_index 0
  refine ⟨F, by simpa [e, F] using he, fun z hz => ?_⟩
  have ez : ε ≤ ‖z‖ := le_of_not_gt fun g => hz (hU (by simpa))
  have nz := he.trans_le ez
  obtain ⟨w, hw, g⟩ := Set.mem_iUnion₂.mp (@k (‖z‖⁻¹ • z) (by simp [norm_smul, nz.ne']))
  change 1 < ⟪_, _⟫ at g
  rw [real_inner_smul_right, lt_inv_mul_iff₀ nz, mul_one] at g
  refine le_trans ?_ (Fan.le_prof (F.mem (some ⟨w, hw⟩)) z)
  change 0 ≤ ⟪w, z⟫ + -ε
  linarith

/-- A valid mask playing minus a denominator, cut off near zero. -/
theorem make {U : Set Space} (h : U ∈ 𝓝 0) (D : Fan Space) :
    ∃ m : Mask Space, m.Valid ∧ m.profile 0 < -D.prof 0 ∧
      (∀ z ∉ U, -D.prof z ≤ m.profile z) ∧ ∀ z, m.profile z ≤ -D.prof z := by
  suffices ∀ t : Finset D.I, ∃ m : Mask Space, m.Valid ∧ m.profile 0 < -D.prof 0 ∧
      (∀ z ∉ U, -D.prof z ≤ m.profile z) ∧ ∀ i ∈ t, ∀ z, m.profile z ≤ -aff (D.e i) z by
    obtain ⟨m, v, l, h, g⟩ := this Finset.univ
    refine ⟨m, v, l, h, fun z => ?_⟩
    obtain ⟨i, e⟩ := D.exists_index z
    rw [e]
    exact g i (Finset.mem_univ _) z
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨F, p, n⟩ := guard h
    obtain ⟨a, ha, e⟩ := D.exists_eq 0
    obtain ⟨c, k, _⟩ := (F.move (-a)).clause
    have eq (z) : (Mask.base c).profile z = F.prof z + -aff a z := by simp [k]
    refine ⟨Mask.base c, Mask.valid_base _, by rw [eq, e];linarith, ?_, by simp⟩
    intro z hz
    rw [eq]
    linarith [Fan.le_prof ha z, n z hz]
  | @insert i t _ ih =>
    obtain ⟨m, v, l, s, g⟩ := ih
    let c : Clause Space := ⟨-D.e i, []⟩
    have ge (z) := Fan.le_prof (D.mem i) z
    have eq (z) : c.profile z = -aff (D.e i) z := by
      obtain ⟨a, ha, e⟩ := c.profile_eq z
      simp [c, Clause.endpoints] at ha
      rw [e, ha, aff_neg]
    refine ⟨m.clip c, Mask.valid_clip.mpr ⟨v, l.trans_le ?_, ?_⟩,
      (min_le_left ..).trans_lt l, ?_, ?_⟩
    · simpa [c] using neg_le_neg (ge 0)
    · simp [Clause.Steep, c]
    · intro z hz
      rw [Mask.profile_clip, eq]
      exact le_min (s z hz) (neg_le_neg (ge _))
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Mask.profile_clip, eq];exact min_le_right ..
      · exact (min_le_left ..).trans (g j hj z)

def lens (m : Mask Space) (l : List (AffineEnd Space)) : Lens Space :=
  ⟨l.map (move · m)⟩

theorem lens_blend {a b : ℝ} (hab : a+b=1)
    (m : Mask Space) (t : List (AffineEnd Space × AffineEnd Space)) (y : A) :
    Sheet.Blend a b ((lens m (t.map Prod.fst)).sheet d y) ((lens m (t.map Prod.snd)).sheet d y)
      ((lens m (t.map (fun p => a • p.1 + b • p.2))).sheet d y) := by
  simp only [lens, Lens.sheet, List.map_map]
  exact Sheet.Blend.list_prod (fun _ _ => blend hab ..)

theorem profile_le_iff (l : Lens Space) (f : Space → ℝ) (z : Space) (d : ℝ) :
    l.profile f z ≤ d ↔ f z ≤ d ∧ ∀ m ∈ l.masks, m.profile z ≤ d := by
  induction l using Lens.inductionOn with
  | nil => simp [Lens.nil, Lens.profile]
  | cons m l ih =>
    rw [Lens.profile_cons, max_le_iff, ih]
    simp [Lens.cons, and_left_comm]

theorem upgrade {U : Set Space} (h0 : 0 ∈ U) {D : Fan Space} {m : Mask Space}
    (v : m.Valid) (lt : m.profile 0 < -D.prof 0)
    (ge : ∀ z ∉ U, -D.prof z ≤ m.profile z)
    (le : ∀ z, m.profile z ≤ -D.prof z)
    {ι : Type} {s : Finset ι} {hs : s.Nonempty} {e : ι → AffineEnd Space} {h f : Space → ℝ}
    (eq : ∀ z, f z = s.sup' hs (fun i => aff (e i) z) - D.prof z)
    (hf : h ≤ f) (hf' : ∀ z ∈ U, h z = f z) :
    (lens m (s.toList.map e)).Upgrade h f := by
  have mem (n) : n ∈ (lens m (s.toList.map e)).masks ↔ ∃ i ∈ s, move (e i) m = n := by
    simp [lens]
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := (mem n).mp hn
    refine ⟨valid _ _ v, ?_⟩
    rw [profile, hf' 0 h0, eq, sub_eq_add_neg]
    exact add_lt_add_of_le_of_lt (Finset.le_sup' (fun i => aff (e i) 0) hi) lt
  · ext z
    apply eq_of_forall_ge_iff
    intro d
    rw [profile_le_iff]
    constructor
    · rintro ⟨hd, k⟩
      by_cases hz : z ∈ U
      · exact (hf' z hz).symm.trans_le hd
      obtain ⟨i, hi, w⟩ := Finset.exists_mem_eq_sup' hs (fun i => aff (e i) z)
      refine le_trans ?_ (k _ ((mem _).mpr ⟨i, hi, rfl⟩))
      rw [profile, eq, w, sub_eq_add_neg]
      exact add_le_add le_rfl (ge z hz)
    · intro hd
      refine ⟨(hf z).trans hd, fun n hn => le_trans ?_ hd⟩
      obtain ⟨i, hi, rfl⟩ := (mem n).mp hn
      rw [profile, eq, sub_eq_add_neg]
      exact add_le_add (Finset.le_sup' (fun i => aff (e i) z) hi) (le z)

end Denominator
end OAI.NumberTheory.Langlands.Bose
