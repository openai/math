module

public import OAI.GeometricTopology.Continuum.DustPatchCover
public import OAI.Topology.CompactBounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric
open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Wall

structure Patch (ε : ℝ) where
  pos : 0 < ε
  zone : Set ℂ
  zone_open : IsOpen zone
  compact : IsCompact (closure zone)
  B : Set ℂ
  D : Set ℂ
  compact_B : IsCompact B
  compact_D : IsCompact D
  meets_B : B.Nonempty
  meets_D : D.Nonempty
  up : ℂ
  norm_up : ‖up‖ = 1
  separated ⦃x y⦄ (hx : x ∈ B) (hy : y ∈ D) (s : ℝ) : y = x + s • up → x = y

namespace Patch

/-- Ray saturation of a set in a prescribed direction. -/
def saturation (S : Set ℂ) (e : ℂ) : Set ℂ :=
  {y | ∃ x ∈ S, y - x ∈ (fun s : ℝ => s • e) '' Ici 0}

lemma subset_saturation (S : Set ℂ) (e : ℂ) :
    S ⊆ saturation S e :=
  fun y hy => ⟨y,hy,0,self_mem_Ici,by simp⟩

lemma closed_saturation {S : Set ℂ} {e : ℂ} (h : IsCompact S) (he : ‖e‖ = 1) :
    IsClosed (saturation S e) := by
  have hi : Isometry (fun s : ℝ => s • e) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, dist_eq_norm]
  unfold saturation
  refine HasCompactBounds.isClosed_exists (fun _ => ⟨S,h,.of_forall fun _ _ h => h.1⟩)
    ((h.isClosed.preimage continuous_snd).inter ?_)
  exact (hi.isClosedEmbedding.isClosedMap _ isClosed_Ici).preimage
    (continuous_fst.sub continuous_snd)

lemma distance_mono {S : Set ℂ} (h : S.Nonempty) (e : ℂ) {t : ℝ} (ht : 0 ≤ t) (y : ℂ) :
    infDist (y + t • e) (saturation S e) ≤ infDist y (saturation S e) := by
  refine (le_infDist (h.mono (subset_saturation S e))).mpr ?_
  rintro x ⟨x',hx',s,hs,hx⟩
  rw [← dist_add_right y x (t • e)]
  exact infDist_le_dist_of_mem ⟨x',hx',s+t,add_nonneg hs ht,by dsimp only at *; rw [add_smul, hx]; abel⟩

variable {ε : ℝ} (P : Patch ε) {x y : ℂ} {s t : ℝ}

def u (y : ℂ) := infDist y (saturation P.B P.up)
def v (y : ℂ) := infDist y (saturation P.D (-P.up))

lemma up_ne : P.up ≠ 0 := norm_ne_zero_iff.mp (P.norm_up ▸ one_ne_zero)

lemma u_zero (hx : x ∈ P.B) : P.u x = 0 :=
  infDist_zero_of_mem (subset_saturation _ _ hx)
lemma v_zero (hx : x ∈ P.D) : P.v x = 0 :=
  infDist_zero_of_mem (subset_saturation _ _ hx)

lemma zeros (hu : P.u x = 0) (hv : P.v x = 0) : x ∈ P.B ∩ P.D := by
  obtain ⟨b,hb,r,hr,hrx⟩ := ((closed_saturation P.compact_B P.norm_up).mem_iff_infDist_zero
    (P.meets_B.mono (subset_saturation ..))).mpr hu
  obtain ⟨d,hd,t,ht,htx⟩ := ((closed_saturation P.compact_D (by rw [norm_neg,P.norm_up])).mem_iff_infDist_zero
    (P.meets_D.mono (subset_saturation ..))).mpr hv
  dsimp only at hrx htx
  have h : (r+t) • P.up = d - b := by
    rw [add_smul, hrx, ← neg_neg (t • _), ← smul_neg, htx]
    abel
  obtain rfl := P.separated hb hd (r+t) (by rw [h]; abel)
  rw [sub_self,smul_eq_zero_iff_left P.up_ne] at h
  have : r = 0 := by linarith [mem_Ici.mp hr, mem_Ici.mp ht]
  subst r
  rw [zero_smul] at hrx
  exact sub_eq_zero.mp hrx.symm ▸ ⟨hb,hd⟩

/-- Displacement budget, evaluated at the source (not target) site. -/
def h (x : ℂ) : ℝ := min ε (infDist x P.zoneᶜ) / 2

lemma h_continuous : Continuous P.h :=
  (continuous_const.min (continuous_infDist_pt _)).div_const _

lemma h_nonneg (x) : 0 ≤ P.h x :=
  div_nonneg (le_min P.pos.le infDist_nonneg) (by norm_num)

lemma h_lt (x) : P.h x < ε :=
  (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)).trans_lt (half_lt_self P.pos)

lemma h_pos (hx : x ∈ P.zone) : 0 < P.h x := by
  have hne : P.zoneᶜ.Nonempty :=
    (nonempty_compl.mpr P.compact.ne_univ).mono (compl_subset_compl.mpr subset_closure)
  exact div_pos (lt_min P.pos ((P.zone_open.isClosed_compl.notMem_iff_infDist_pos hne).mp
    (not_not.mpr hx))) (by norm_num)

lemma h_zero (hx : x ∉ P.zone) : P.h x = 0 := by
  rw [h,infDist_zero_of_mem (show x ∈ P.zoneᶜ from hx),min_eq_right P.pos.le,zero_div]

lemma h_lip (x y : ℂ) : |P.h x - P.h y| ≤ dist x y / 2 := by
  have aux (x y : ℂ) : P.h x - P.h y ≤ dist x y / 2 := by
    unfold h
    have : infDist x P.zoneᶜ ≤ infDist y P.zoneᶜ + dist x y := infDist_le_infDist_add_dist
    cases min_cases ε (infDist y P.zoneᶜ) <;>
      linarith [min_le_left ε (infDist x P.zoneᶜ), min_le_right ε (infDist x P.zoneᶜ),
        dist_nonneg (x:=x) (y:=y)]
  exact abs_sub_le_iff.mpr ⟨aux x y, dist_comm y x ▸ aux y x⟩

def rootFun (x : ℂ) (s : ℝ) :=
  (P.h x + s) * P.u (x - s • P.up) - (P.h x - s) * P.v (x - s • P.up)

/-- Negative displacement s along the directed line. -/
def IsRoot (x : ℂ) (s : ℝ) : Prop :=
  |s| ≤ P.h x ∧ P.rootFun x s = 0

lemma root_continuous : Continuous fun p : ℂ × ℝ => P.rootFun p.1 p.2 := by
  have hu : Continuous P.u := continuous_infDist_pt _
  have hv : Continuous P.v := continuous_infDist_pt _
  have hh := P.h_continuous
  unfold rootFun
  fun_prop

lemma exists_root (x : ℂ) : ∃ s, P.IsRoot x s := by
  have hf : Continuous (P.rootFun x) := by
    have := P.root_continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq] using this
  have hh := P.h_nonneg x
  have hm : 0 ∈ Icc (P.rootFun x (-P.h x)) (P.rootFun x (P.h x)) := by
    unfold rootFun
    rw [add_neg_cancel, sub_self, zero_mul, zero_mul, sub_zero]
    exact ⟨sub_nonpos.mpr (mul_nonneg (by linarith) infDist_nonneg),
      mul_nonneg (add_nonneg hh hh) infDist_nonneg⟩
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc (by linarith) hf.continuousOn hm
  exact ⟨s, abs_le.mpr hs, h⟩

/-- The algebra of uniqueness: as s increases, the target moves down,
so u increases and v decreases (both weakly). Thus both products in the
equation have to remain constant. -/
private lemma unique_aux {s t h a b c d : ℝ} (st : s < t)
    (hs : |s| ≤ h) (ht : |t| ≤ h) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b)
    (hs' : (h+s)*a - (h-s)*b = 0)
    (ht' : (h+t)*c - (h-t)*d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hac' := mul_le_mul_of_nonneg_left hac
    (show 0 ≤ h+s by linarith [(abs_le.mp hs).1])
  have hdb' := mul_le_mul_of_nonneg_left hdb
    (show 0 ≤ h-t by linarith [(abs_le.mp ht).2])
  have hsum : c+b ≤ 0 := by
    by_contra! hsum
    linarith [mul_pos (sub_pos.mpr st) hsum]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma root_unique (hs : P.IsRoot x s) (ht : P.IsRoot x t) : s = t := by
  wlog h : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge h)).symm
  by_contra hn
  have he : x - s • P.up = x - t • P.up + (t-s) • P.up := by module
  have hf : x - t • P.up = x - s • P.up + (t-s) • (-P.up) := by module
  have hu : P.u (x - s • P.up) ≤ P.u (x - t • P.up) := by
    rw [he]; exact distance_mono P.meets_B _ (sub_nonneg.mpr h) _
  have hv : P.v (x - t • P.up) ≤ P.v (x - s • P.up) := by
    rw [hf]; exact distance_mono P.meets_D _ (sub_nonneg.mpr h) _
  obtain ⟨ha,hb,hc,hd⟩ := unique_aux (lt_of_le_of_ne h hn) hs.1 ht.1
    infDist_nonneg infDist_nonneg hu hv hs.2 ht.2
  have := P.separated (P.zeros hc hd).1 (P.zeros ha hb).2 (t-s) he
  rw [he] at this
  have : (t-s) • P.up = 0 := by simpa using this.symm
  exact hn (sub_eq_zero.mp ((smul_eq_zero_iff_left P.up_ne).mp this)).symm

def shift (x : ℂ) : ℝ := (P.exists_root x).choose

lemma shift_spec (x) : P.IsRoot x (P.shift x) :=
  (P.exists_root x).choose_spec

lemma shift_continuous : Continuous P.shift := by
  apply continuous_iff_isClosed.mpr
  intro A hA
  have e : P.shift ⁻¹' A = {x | ∃ s ∈ A, P.IsRoot x s} := by
    ext x
    exact ⟨fun hx => ⟨_,hx,P.shift_spec x⟩, by
      rintro ⟨s,hs,h⟩
      obtain rfl := P.root_unique h (P.shift_spec x)
      exact hs⟩
  rw [e]
  apply HasCompactBounds.isClosed_exists
  · intro x
    exact ⟨Icc (-ε) ε, isCompact_Icc, .of_forall fun y s h =>
      abs_le.mp (h.2.1.trans (P.h_lt y).le)⟩
  · exact (hA.preimage continuous_snd).inter
      ((isClosed_le continuous_snd.abs (P.h_continuous.comp continuous_fst)).inter
        (isClosed_eq P.root_continuous continuous_const))

/-- Target site in the previous stage. -/
def target (x : ℂ) : ℂ := x - P.shift x • P.up

lemma continuous : Continuous P.target :=
  continuous_id.sub (P.shift_continuous.smul continuous_const)

lemma dist_bound (x) : dist x (P.target x) ≤ P.h x := by
  rw [target, dist_eq_norm, sub_sub_cancel, norm_smul, P.norm_up,mul_one]
  exact (P.shift_spec x).1

lemma dist_lt (x) : dist x (P.target x) < ε :=
  (P.dist_bound x).trans_lt (P.h_lt x)

lemma outside (hx : x ∉ P.zone) : P.target x = x :=
  (dist_le_zero.mp ((P.dist_bound x).trans (P.h_zero hx).le)).symm

lemma inside (hx : x ∈ P.zone) : P.target x ∈ P.zone := by
  by_contra hn
  have h := P.h_lip x (P.target x)
  rw [P.h_zero hn, sub_zero, abs_of_nonneg (P.h_nonneg x)] at h
  linarith [P.h_pos hx, P.dist_bound x]

lemma relation (x) :
    P.shift x * (P.u (P.target x) + P.v (P.target x)) =
      P.h x * (P.v (P.target x) - P.u (P.target x)) := by
  have e := (P.shift_spec x).2
  unfold rootFun at e
  unfold target
  linarith

lemma top (hb : P.target x ∈ P.B) (hd : P.target x ∉ P.D) : P.shift x = P.h x := by
  have h := P.relation x
  rw [P.u_zero hb,zero_add,sub_zero] at h
  exact mul_right_cancel₀ (fun hz => hd (P.zeros (P.u_zero hb) hz).2) h

lemma bottom (hd : P.target x ∈ P.D) (hb : P.target x ∉ P.B) :
    P.shift x = -P.h x := by
  have h := P.relation x
  rw [P.v_zero hd,add_zero,zero_sub,mul_neg,← neg_mul] at h
  exact mul_right_cancel₀ (fun hz => hb (P.zeros hz (P.v_zero hd)).1) h

/-- A common target determines relative position by the two shifts. If their
difference is small enough, the sources must be identical. -/
lemma tie (e : P.target x = P.target y)
    (h : |P.shift x - P.shift y| ≤ |P.h x - P.h y|) : x = y := by
  have hxy : x - y = (P.shift x - P.shift y) • P.up := by
    rw [sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp e
  have hd : dist x y ≤ dist x y / 2 := calc
    dist x y = |P.shift x - P.shift y| := by
      rw [dist_eq_norm,hxy,norm_smul,P.norm_up,mul_one]; rfl
    _ ≤ _ := h.trans (P.h_lip x y)
  exact dist_le_zero.mp (by linarith)

lemma unique_regular (e : P.target x = P.target y) (h : P.target x ∉ P.B ∩ P.D) : x = y := by
  have hu : 0 ≤ P.u (P.target x) := infDist_nonneg
  have hv : 0 ≤ P.v (P.target x) := infDist_nonneg
  have hp : 0 < P.u (P.target x) + P.v (P.target x) := by
    by_contra! hn
    exact h (P.zeros (by linarith) (by linarith))
  have hy := P.relation y
  rw [← e] at hy
  apply P.tie e
  apply le_of_mul_le_mul_right _ hp
  conv_lhs =>
    rhs
    rw [← abs_of_pos hp]
  rw [← abs_mul, sub_mul, P.relation, hy, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

lemma unique_top (e : P.target x = P.target y)
    (hx : P.shift x = P.h x) (hy : P.shift y = P.h y) : x = y :=
  P.tie e (by rw [hx,hy])

lemma unique_bottom (e : P.target x = P.target y)
    (hx : P.shift x = -P.h x) (hy : P.shift y = -P.h y) : x = y :=
  P.tie e (by rw [hx,hy,neg_sub_neg,abs_sub_comm])

end Patch
end OAI.Geometry.PlaneColoring.Wall
