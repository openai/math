module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Padding the height

Some applications need ramps through both sides of the boundary. Allow
small upward perturbations of the height. For such a perturbation
use a common domain around the box, with collars and a vanishing
criterion used to prove support.

Also provide the link to frozen boundary assignments at offset zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]

namespace Params

open ArithmeticGeometry.Langlands

variable (a : Params p)

/-- Allowed indices (for contact) including central. -/
def Allowed (k : ℤ) : Prop := k = a.j ∨ k ∈ a.K

def margin : ℝ := a.b * a.dval

lemma margin_pos : 0 < a.margin := mul_pos a.b_pos a.dval_pos

lemma margin_lt : a.margin < a.level a.j := by
  refine (mul_lt_mul_of_pos_left a.dval_lt a.b_pos).trans_le ?_
  unfold level
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a.b_pos.le a.one_le_m) (w_pos ..).le

def loose : ℝ := pRad p (a.d / 2)

lemma loose_gt : pRad p a.d < a.loose :=
  pRad_strictAnti p (half_lt_self (by exact_mod_cast a.d_pos))

end Params

namespace Chamber
variable {a : Params p} (D : Chamber a)

def lift (δ : ℝ) (z : C p) := D.H z + δ

lemma k_allowed {v} (hv : v ∈ D.box.bd) : a.Allowed (D.k v) := by
  by_cases h : v = D.box.outer.g
  · exact .inl (h ▸ D.k_outer)
  · exact .inr (D.k_mem _ hv h)

/-- A collar. Classical condition suffices. -/
structure Near (v : BLine (C p)) (z : C p) : Prop where
  norm : ‖z‖ < a.loose
  disk : v ≠ D.box.outer.g → dist z (D.sample v) < D.r v
  upper : D.H z < extend D.H v + a.margin

/-- The common open domain for the moving ramp outputs. At offset zero,
use just trunk; otherwise allow every point near which off-box
points are covered by collars. -/
def pad (δ : ℝ) : Set (BLine (C p)) :=
  if δ = 0 then D.box.trunk
  else
    {x | HarmAt x D.H ∧ x 0 < a.loose ∧
      extend D.H x + δ ∈ Set.Ioo 0 (a.peak + 2 * a.margin) ∧
      ∀ᶠ z in x.cn,
      (pt z ∈ D.box.set ∨ ∃ v ∈ D.box.bd, D.Near v z)}

lemma pad_zero : D.pad 0 = D.box.trunk := ite_eq_left rfl

lemma harm_pad (δ) : HarmOn (D.pad δ) (D.lift δ) := by
  apply HarmOn.add _ (harmOn_const _)
  unfold pad
  split
  · exact D.harm.mono D.box.trunk_subset
  · exact fun _ hx ↦ hx.1

variable [IsAlgClosed (C p)]

lemma isOpen_pad (δ) : IsOpen (D.pad δ) := by
  unfold pad
  split
  · exact D.box.isOpen_trunk
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨h,hn,hl,h'⟩
    exact h.eventually.and (((continuous_eval _).continuousAt.eventually (gt_mem_nhds hn)).and
      (((h.continuousAt.add continuousAt_const).eventually (isOpen_Ioo.mem_nhds hl)).and
        (eventually_cn h')))

lemma pad_bounds {δ x} (hx : x ∈ D.pad δ) :
    x 0 < a.loose ∧ extend (D.lift δ) x ∈ Set.Ioo 0 (a.peak + 2 * a.margin) := by
  unfold pad at hx
  split at hx
  · subst δ
    rw [show D.lift 0 = D.H by ext; simp [lift]]
    exact ⟨(D.eval_lt hx).trans a.loose_gt, D.pos _ hx,
      (D.le_peak (D.box.trunk_subset hx)).trans_lt
        (lt_add_of_pos_right _ (by linarith only [a.margin_pos]))⟩
  unfold lift
  rw [hx.1.extend_add (harmAt_const _), extend_const]
  exact ⟨hx.2.1, hx.2.2.1⟩

lemma pad_pos {δ z} (hz : pt z ∈ D.pad δ) : 0 < D.lift δ z := by
  rw [← (D.harm_pad δ _ hz).extend_pt]
  exact (D.pad_bounds hz).2.1

lemma near_cn {v} (hv : v ∈ D.box.bd) : ∀ᶠ z in v.cn, D.Near v z := by
  have h : ∀ᶠ z in v.cn, v ≠ D.box.outer.g → dist z (D.sample v) < D.r v :=
    eventually_all.mpr (D.collar hv)
  filter_upwards [D.cn_outer a.loose_gt (D.box.bd_subset hv), h,
    (D.tendsto (D.box.bd_subset hv)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ a.margin_pos))] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma subset_pad {δ} (hδ : δ ∈ Set.Ioc 0 a.margin) : D.box.set ⊆ D.pad δ := by
  rw [pad, ite_eq_right hδ.1.ne']
  intro x hx
  refine ⟨D.harm x hx, (D.eval_le hx).trans_lt a.loose_gt,
    ⟨add_pos_of_nonneg_of_pos (D.nonneg hx) hδ.1,
      add_lt_add_of_le_of_lt (D.le_peak hx) (by linarith [hδ.1, hδ.2])⟩, ?_⟩
  by_cases h : x ∈ D.box.bd
  · filter_upwards [D.near_cn h] with z hz using .inr ⟨x,h,hz⟩
  have hi : x ∈ interior D.box.set := by rw [D.box.interior_set]; exact ⟨hx,h⟩
  filter_upwards [(tendsto_pt_cn x) (mem_interior_iff_mem_nhds.mp hi)] with z hz using .inl hz

/-- Nonpositivity criterion, e.g. for the valuation deficit on restriction. -/
lemma pad_max {δ} (hδ : δ ∈ Set.Icc 0 a.margin)
    {f : C p → ℝ} (hf : WPSHOn (D.pad δ) f)
    (zero : ∀ z, pt z ∈ D.pad δ → ∀ v ∈ D.box.bd, D.Near v z → f z ≤ 0)
    (z) (hz : pt z ∈ D.pad δ) : f z ≤ 0 := by
  rcases hδ.1.eq_or_lt with h | h
  · subst δ
    rw [D.pad_zero] at hf hz zero
    suffices f z ≤ ∑ v ∈ D.box.bd, D.box.weight (pt z) v * 0 by simpa
    refine Box.trunk_compare (c := fun _ ↦ 0) hf ?_ hz
    intro v hv t ht
    filter_upwards [D.near_cn hv] with w hw using fun h ↦ (zero w h v hv hw).trans ht.le
  · have sub := D.subset_pad ⟨h, hδ.2⟩
    have hz' := hz
    rw [pad, ite_eq_right h.ne'] at hz'
    have e := hz'.2.2.2
    rw [cn_pt] at e
    rcases e.self_of_nhds with hi | ⟨v,hv,hn⟩
    · refine (hf.mono sub).boundPSH.compare D.box (fun _ h ↦ h)
        (fun _ ↦ 0) (harmOn_const _) ?_ z hi
      intro v hv
      filter_upwards [D.near_cn hv,
        (tendsto_pt_cn v) ((D.isOpen_pad δ).mem_nhds (sub (D.box.bd_subset hv)))]
        with w hw hpad using zero w hpad v hv hw
    · exact zero z hz v hv hn

end Chamber

namespace Chamber
variable {a : Params p} (D : Chamber a)

/-- Contact agreement through the needed height and a bit more. -/
structure Returns {X : Type*} (y : C p → ℝ → X) (r : ℤ → ℝ → X) : Prop where
  center (t) (ht : 0 ≤ t) : y a.center t = r a.j t
  near {v z} : v ∈ D.box.bd → D.Near v z →
    ∀ t ∈ Set.Icc 0 (extend D.H v + 2 * a.margin), y z t = r (D.k v) t

variable {X Y : Type*} {y : C p → ℝ → X} {r : ℤ → ℝ → X}

/-- Assignments on the finite stage, frozen at vertex height. -/
def frozen (r : ℤ → ℝ → X) : Places D.box → X
  | none => r a.j a.centerHeight
  | some v => r (D.k v) (extend D.H v)

variable {D}

lemma Returns.map (h : D.Returns y r) (f : X → Y) :
    D.Returns (fun z t ↦ f (y z t)) (fun k t ↦ f (r k t)) where
  center _ h₀ := congrArg f (h.center _ h₀)
  near hv hn _ ht := congrArg f (h.near hv hn _ ht)

variable [IsAlgClosed (C p)]

lemma Returns.near_lift (h : D.Returns y r) {δ} (hδ : δ ≤ a.margin)
    {z} (hz : pt z ∈ D.pad δ) {v} (hv : v ∈ D.box.bd) (hn : D.Near v z) :
    y z (D.lift δ z) = r (D.k v) (D.lift δ z) :=
  h.near hv hn _ ⟨(D.pad_pos hz).le, by unfold lift; linarith only [hδ, hn.upper]⟩

lemma Returns.link [PseudoMetricSpace X] (h : D.Returns y r)
    (hr : ∀ k, a.Allowed k → ContinuousOn (r k) (Set.Ici 0)) :
    (placeStage D.center_mem).Link (D.frozen r) (fun z ↦ y z (D.H z)) where
  center := by
    change r _ _ = y a.center (D.H a.center)
    rw [D.center_H, h.center _ a.center_pos.le]
  near v hv := by
    rw [place_germ _ _ _ hv]
    let l := v.cn ⊓ 𝓟 (pt ⁻¹' D.box.trunk)
    have t : Tendsto D.H l (𝓝[Set.Ici 0] (extend D.H v)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(D.tendsto (D.box.bd_subset hv)).mono_left inf_le_left,
        mem_of_superset (mem_inf_of_right (mem_principal_self _))
          (fun _ hx ↦ (D.heights hx).1.le)⟩
    have t' : Tendsto (fun z ↦ y z (D.H z)) l (𝓝 (r (D.k v) (extend D.H v))) := by
      apply ((hr _ (D.k_allowed hv) _ (D.bd_nonneg v hv)).tendsto.comp t).congr'
      refine eventually_inf_principal.mpr ?_
      filter_upwards [D.near_cn hv] with z hn
      exact fun hz ↦ (h.near hv hn _ ⟨(D.heights hz).1.le,
        by linarith only [hn.upper, a.margin_pos]⟩).symm
    simpa [frozen] using (tendsto_const_nhds (x := r (D.k v) (extend D.H v))).dist t'

end Chamber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
