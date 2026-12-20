module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Rib
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Packet cuts

Defined as infimum of inner approximations. Each outer approximation
is below every inner, and the ranks squeeze, so both converge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {d d' : ℝ}
open Topology

/-- Recovered packet cut (a petal). -/
def petal [W.Zonal] (D : Deck W E) (Ps : GoodSet) (v : QRow ℕ) (P : E.Point KB) (d : ℝ)
    (B : Box) (w : ℝ) : W.G.Cut :=
  (D.slot B w).full ⊓ ⨅ β : Set.Ioi (0:ℝ), D.rib Ps v P β (β * max d 0) B w

lemma petal_le [W.Zonal] {d w : ℝ} : D.petal Ps v P d B w ≤ (D.slot B w).full :=
  inf_le_left

lemma petal_max [W.Zonal] (D : Deck W E) (Ps : GoodSet) (v : QRow ℕ) (P : E.Point KB) (d : ℝ) :
    D.petal Ps v P (max d 0) = D.petal Ps v P d := by
  unfold petal
  simp

lemma clip_limit (a d c : ℝ) :
    Tendsto (fun β : ℝ => clip01 ((c + β*d)/(β*a))) atTop (𝓝 (clip01 (d/a))) := by
  apply continuous_clip01.continuousAt.tendsto.comp
  have h := ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).add_const d
  rw [zero_add] at h
  refine (h.div_const a).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  dsimp
  field_simp

lemma clip_lower_limit (a d c h : ℝ) :
    Tendsto (fun β : ℝ => clip01 ((c + β*d - h)/(β*a))) atTop (𝓝 (clip01 (d/a))) := by
  exact (clip_limit a d (c-h)).congr fun β => by rw [sub_add_eq_add_sub]

lemma fraction_limit (ha : 0 < a) {h} (hh : 0 ≤ h) (d c : ℝ) :
    Tendsto (fun β => fraction a h β (c + β*d)) atTop (𝓝 (clip01 (d/a))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (clip_lower_limit a d c h)
    (clip_limit a d c)
    ((eventually_gt_atTop 0).mono fun _ hp => (fraction_bounds ha hh hp _).1)
    ((eventually_gt_atTop 0).mono fun _ hp => (fraction_bounds ha hh hp _).2)

lemma comparable_limit {S : Sheet} [S.Length] {A : S.Ob}
    {ι : Type*} {l : Filter ι} {f : ι → S.Cut} {x}
    (rank : Tendsto (fun i => A.codim (f i)) l (𝓝 (A.codim x)))
    (cmp : ∀ᶠ i in l, f i ≤ x ∨ x ≤ f i) :
    Tendsto f l (𝓝 x) := by
  have eq {u v : S.Cut} (h : u ≤ v) : dist (A.codim u) (A.codim v) = dist u v := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (A.codim_anti h)), Cut.dist_eq,
      d1_of_le h, Ob.codim, Ob.codim]
    ring
  rw [tendsto_iff_dist_tendsto_zero] at rank ⊢
  apply rank.congr'
  filter_upwards [cmp] with i hi
  rcases hi with hi|hi
  · exact eq hi
  · rw [dist_comm, eq hi, dist_comm]

lemma petal_le_inner [W.Zonal] (hβ : 0 < β) (hd : 0 ≤ d) (w : ℝ) :
    D.petal Ps v P d B w ≤ D.rib Ps v P β (β*d) B w := by
  rw [petal, max_eq_left hd]
  exact inf_le_of_right_le (ciInf_le ⟨⊥, fun _ _ => bot_le⟩ (⟨β,hβ⟩ : Set.Ioi (0:ℝ)))

variable [W.Zonal]
attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a)
include h

lemma outer_le_petal (hP : P ∈ E.labels) (hβ : 0 < β) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    D.rib Ps v P β (B.h + β*d) B w ≤ D.petal Ps v P d B w := by
  rw [petal, max_eq_left hd]
  refine le_inf ((h.rib_thread hP hβ _ B).reg w).le (le_ciInf ?_)
  rintro ⟨γ,hγ : 0 < γ⟩
  exact h.rib_compare hP hγ hβ (mul_nonneg hγ.le hd)
    (add_nonneg B.h_nonneg (mul_nonneg hβ.le hd)) (by
      intro z hz hz' _
      apply le_trans (b := d)
      · rw [div_le_iff₀ hγ]
        nlinarith
      · rw [le_div_iff₀ hβ]
        nlinarith) w

lemma rib_rank_limit (hP : P ∈ E.labels) (hd : 0 ≤ d) (B : Box) (w : ℝ)
    {c} (hc : 0 ≤ c) :
    Tendsto (fun β => (D.slot B w).codim (D.rib Ps v P β (c + β*d) B w)) atTop
      (𝓝 (D.rank B * clip01 (d/a))) := by
  apply ((fraction_limit h.pos B.h_nonneg d c).const_mul (D.rank B)).congr'
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (h.rib_codim hP hβ (add_nonneg hc (mul_nonneg hβ.le hd)) B w).symm

private lemma petal_rank (hP : P ∈ E.labels) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    (D.slot B w).codim (D.petal Ps v P d B w) = D.rank B * clip01 (d/a) := by
  apply le_antisymm
  · apply ge_of_tendsto (h.rib_rank_limit hP hd B w B.h_nonneg)
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact Ob.codim_anti _ (h.outer_le_petal hP hβ hd B w)
  · apply le_of_tendsto (h.rib_rank_limit hP hd B w le_rfl)
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [zero_add]
    exact Ob.codim_anti _ (petal_le_inner hβ hd w)

lemma petal_codim (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    (D.slot B w).codim (D.petal Ps v P d B w) = D.rank B * clip01 (d/a) := by
  rw [← petal_max, h.petal_rank hP (le_max_right ..), clip01, clip01,
    ← max_div_div_right h.pos.le, zero_div, max_assoc, max_self]

lemma petal_full (hP : P ∈ E.labels) (hd : d ≤ 0) (B : Box) (w : ℝ) :
    D.petal Ps v P d B w = (D.slot B w).full := by
  apply (Ob.codim_eq_zero_iff petal_le).mp
  rw [h.petal_codim hP, clip01, max_eq_right (div_nonpos_of_nonpos_of_nonneg hd h.pos.le),
    min_eq_left zero_le_one, mul_zero]

lemma petal_bot (hP : P ∈ E.labels) (hd : a ≤ d) (B : Box) (w : ℝ) :
    D.petal Ps v P d B w = ⊥ := by
  symm
  apply Ob.eq_of_codim (A := D.slot B w) bot_le
  rw [Ob.codim_bot, h.petal_codim hP, clip01,
    min_eq_right (le_max_of_le_left ((one_le_div h.pos).mpr hd)), mul_one]
  exact h.len_slot ..

lemma outer_limit (hP : P ∈ E.labels) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    Tendsto (fun β => D.rib Ps v P β (B.h + β*d) B w) atTop (𝓝 (D.petal Ps v P d B w)) := by
  apply comparable_limit (A := D.slot B w)
  · rw [h.petal_codim hP]
    exact h.rib_rank_limit hP hd B w B.h_nonneg
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact .inl (h.outer_le_petal hP hβ hd B w)

lemma inner_limit (hP : P ∈ E.labels) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    Tendsto (fun β => D.rib Ps v P β (β*d) B w) atTop (𝓝 (D.petal Ps v P d B w)) := by
  apply comparable_limit (A := D.slot B w)
  · rw [h.petal_codim hP]
    simpa only [zero_add] using h.rib_rank_limit hP hd B w le_rfl
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    exact .inr (petal_le_inner hβ hd w)

lemma petal_anti (hP : P ∈ E.labels) (le : d ≤ d') (B : Box) (w : ℝ) :
    D.petal Ps v P d' B w ≤ D.petal Ps v P d B w := by
  rcases le_total d 0 with hd|hd
  · rw [h.petal_full hP hd]
    exact petal_le
  have hd' := hd.trans le
  apply le_of_tendsto_of_tendsto (h.inner_limit hP hd' B w) (h.inner_limit hP hd B w)
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact h.rib_compare hP hβ hβ (mul_nonneg hβ.le hd) (mul_nonneg hβ.le hd')
    (fun _ _ _ _ => by gcongr) w

lemma continuous_petal (hP : P ∈ E.labels) (B : Box) (w : ℝ) :
    Continuous (fun d => D.petal Ps v P d B w) := by
  rw [continuous_iff_continuousAt]
  intro d
  apply comparable_limit (A := D.slot B w)
  · simp only [h.petal_codim hP]
    exact (continuous_const.mul (continuous_clip01.comp
      (continuous_id'.div_const a))).tendsto d
  · exact Eventually.of_forall fun t =>
      (le_total d t).imp (fun le => h.petal_anti hP le B w)
        (fun le => h.petal_anti hP le B w)

/-- Prefix barrier comparison. -/
lemma petal_escape (hP : P ∈ E.labels) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : t ≤ B.h)
    {s} (hs : 0 ≤ s) (hs' : s ≤ B.h)
    (hd : 0 ≤ d) (cmp : (t-s)/β ≤ d) (w : ℝ) :
    D.pref B s w ⊓ D.petal Ps v P d B w ≤ D.rib Ps v P β t B w := by
  apply le_of_tendsto (tendsto_const_nhds.inf_nhds (h.outer_limit hP hd B w))
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  apply h.rib_escape hP hβ hγ ht (add_nonneg B.h_nonneg (mul_nonneg hγ.le hd)) hs hs'
  intro z hz hz'
  apply le_trans (b := d)
  · exact le_trans (by gcongr) cmp
  · rw [le_div_iff₀ hγ]
    linarith

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
