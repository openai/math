module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Sequences


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H

set_option autoImplicit false
variable {A : Arith} {X Y : A.C}

namespace Tape.K10.Far

/-- The sum of two cylinders in a tensor product. -/
abbrev box (U : Cut X) (V : Cut Y) : Cut (X ⊗ Y) := U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V

section
variable {U U' : Cut X} {V V' : Cut Y}

lemma box_rat (hu : Rational U) (hv : Rational V) : Rational (box U V) :=
  (hu.tensor (rational_top _)).sup ((rational_top _).tensor hv)

@[gcongr] lemma box_mono (hu : U ≤ U') (hv : V ≤ V') : box U V ≤ box U' V' :=
  sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)

end
variable (U U' : Cut X) (V V' : Cut Y)

lemma box_bot : box U (⊥ : Cut Y) = U ⊗ₖ ⊤ := by simp [box]

lemma bot_box : box (⊥ : Cut X) V = ⊤ ⊗ₖ V := by simp [box]

lemma box_top : box U (⊤ : Cut Y) = ⊤ := by simp [box]

lemma top_box : box (⊤ : Cut X) V = ⊤ := by simp [box]

lemma box_size : size (box U V) =
    mass X * mass Y - (mass X - size U) * (mass Y - size V) := by
  unfold box
  have h := size_inf_add_size_sup (U ⊗ₖ ⊤) (⊤ ⊗ₖ V)
  rw [← tensorCut_eq_inf] at h
  simp at h
  linarith only [h]

lemma box_sup : box U V ⊔ box U' V' = box (U ⊔ U') (V ⊔ V') := by
  simp only [box, tensorCut_sup, sup_tensorCut]
  ac_rfl

lemma dir_box_left : dirDist (box U V) (box U' V) =
    dirDist U U' * (mass Y - size V) := by
  simp only [dirDist_eq_size_sup_sub, box_sup, sup_idem, box_size]
  ring

lemma dir_box_right : dirDist (box U V) (box U V') =
    (mass X - size U) * dirDist V V' := by
  simp only [dirDist_eq_size_sup_sub, box_sup, sup_idem, box_size]
  ring

lemma dist_box_left : dist (box U V) (box U' V) =
    dist U U' * (mass Y - size V) := by
  simp only [dist_eq_dirDist_add, dir_box_left, add_mul]

lemma dist_box_right : dist (box U V) (box U V') =
    (mass X - size U) * dist V V' := by
  simp only [dist_eq_dirDist_add, dir_box_right, mul_add]

lemma inf_box : box (U ⊓ U') V = box U V ⊓ box U' V := by
  refine eq_of_le_of_size_eq (le_inf (box_mono inf_le_left le_rfl)
    (box_mono inf_le_right le_rfl)) ?_
  rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm, box_sup, sup_idem]
  simp only [box_size]
  rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup U U').symm]
  ring

lemma box_inf : box U (V ⊓ V') = box U V ⊓ box U V' := by
  refine eq_of_le_of_size_eq (le_inf (box_mono le_rfl inf_le_left)
    (box_mono le_rfl inf_le_right)) ?_
  rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm, box_sup, sup_idem]
  simp only [box_size]
  rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup V V').symm]
  ring

lemma box_mask :
    (U ⊗ₖ V) ⊓ box U' V' ≤ box (U ⊓ U') (V ⊓ V') := by
  rw [inf_box, box_inf, box_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ inf_le_right)
  · exact inf_le_left.trans ((tensorCut_mono le_rfl le_top).trans le_sup_left)
  · exact inf_le_left.trans ((tensorCut_mono le_rfl le_top).trans le_sup_left)
  · exact inf_le_left.trans ((tensorCut_mono le_top le_rfl).trans le_sup_right)

lemma box_swap : pushCut (β_ _ _).hom (box U V) = box V U := by
  unfold box
  rw [pushCut_sup, pushCut_braiding, pushCut_braiding, sup_comm]

lemma box_proj {U : Cut X} (hu : Rational U) :
    pullCut ((sat U).proj ▷ Y) (⊤ ⊗ₖ V) = box U V := by
  rw [← tensorHom_id, pullCut_tensor, pullCut_tensor_bot]
  rw [pullCut_proj_bot, hu.liftCut_sat, pullCut_id, pullCut_id, pullCut_top,
      tensorCut_bot, sup_bot_eq]

section

variable (d : Depth A) {U U' : Cut X} {V V' : Cut Y}

lemma spec_dir_push (f : X ⟶ Y) [Mono f] (hs : Saturated (imageSubobject f))
    (hu : Rational U) (hu' : Rational U') :
    dirDist (d.spec (pushCut f U)) (d.spec (pushCut f U')) =
      dirDist (d.spec U) (d.spec U') := by
  have := d.mono_redMap f hs
  rw [← d.spec_push_mono f hs hu, ← d.spec_push_mono f hs hu', Torsion.dirDist_push_mono]

lemma spec_dir_pull (f : Y ⟶ X) [Epi f] (hu : Rational U) (hu' : Rational U') :
    dirDist (d.spec (pullCut f U)) (d.spec (pullCut f U')) =
      dirDist (d.spec U) (d.spec U') := by
  rw [← d.spec_pull_epi f hu, ← d.spec_pull_epi f hu', Torsion.dirDist_pull_epi]

lemma spec_dir_cyl (X : A.C) [Bundle X] (hv : Rational V) (hv' : Rational V') :
    dirDist (d.spec ((⊤ : Cut X) ⊗ₖ V)) (d.spec (⊤ ⊗ₖ V')) =
      mass X * dirDist (d.spec V) (d.spec V') := by
  rw [← Torsion.dirDist_push_mono (d.redRight ..).hom, d.redRight_spec _ hv,
      d.redRight_spec _ hv', dirDist_top_tensor]

lemma spec_dir_box_right (hu : Rational U) (hv : Rational V) (hv' : Rational V') :
    dirDist (d.spec (box U V)) (d.spec (box U V')) =
      (mass X - size U) * dirDist (d.spec V) (d.spec V') := by
  have := hu.saturated.bundle
  rw [← box_proj V hu, ← box_proj V' hu,
      spec_dir_pull _ _ ((rational_top _).tensor hv) ((rational_top _).tensor hv'),
      spec_dir_cyl _ _ hv hv', mass_quot, hu.mass_sat]

lemma spec_dir_box_left (hu : Rational U) (hu' : Rational U') (hv : Rational V) :
    dirDist (d.spec (box U V)) (d.spec (box U' V)) =
      dirDist (d.spec U) (d.spec U') * (mass Y - size V) := by
  have hs : Saturated (imageSubobject (β_ X Y).hom) := by
    rw [Subobject.image_eq_top_iff.mpr (by infer_instance)]
    exact saturated_top _
  rw [← spec_dir_push d _ hs (box_rat hu hv) (box_rat hu' hv),
      box_swap, box_swap, spec_dir_box_right d hv hu hu', mul_comm]
end

lemma box_inf_fin {ι : Type*} (s : Finset ι) (U : ι → Cut X) :
    box (s.inf U) V = s.inf (fun i => box (U i) V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.inf_insert, inf_box, ih, Finset.inf_insert]

lemma box_degree [Neutral X] [Neutral Y]
    {U : Cut X} {V : Cut Y} (hu : Rational U) (hv : Rational V) :
    cutDeg (box U V) =
      cutDeg U * (mass Y - size V) + (mass X - size U) * cutDeg V := by
  rw [box, hu.cutDeg_sup_tensor hv, hu.cutDeg_tensor_top,
      hv.cutDeg_top_tensor, hu.cutDeg_tensor hv, deg_eq_zero X, deg_eq_zero Y]
  ring

lemma box_continuous : Continuous (fun p : Cut X × Cut Y => box p.1 p.2) := by
  unfold box
  fun_prop

lemma binary_tendsto {ι α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] (op : α → β → γ) (hc : Continuous (fun p : α × β => op p.1 p.2))
    {l : Filter ι} {U : α} {V : β} {u : ι → α} {v : ι → β}
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => op (u i) (v i)) l (𝓝 (op U V)) :=
  (hc.tendsto (U,V)).comp (hu.prodMk_nhds hv)

lemma box_tendsto {ι : Type*} {l : Filter ι} {U : Cut X} {V : Cut Y}
    {u : ι → Cut X} {v : ι → Cut Y}
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => box (u i) (v i)) l (𝓝 (box U V)) :=
  binary_tendsto box box_continuous hu hv

structure Free (u : ℝ → Cut X) : Prop where
  rat : ∀ n, Rational (u n)
  cheap : Tendsto (fun n => cutDeg (u n)) atTop (𝓝 0)
namespace Free

variable {u v : ℝ → Cut X}

lemma const {U : Cut X} (hu : Clear U) : Free (fun _ => U) :=
  ⟨fun _ => hu.1, by rw [hu.2]; exact tendsto_const_nhds⟩

lemma of_lb [Neutral X] (ru : ∀ n, Rational (u n))
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, b n ≤ cutDeg (u n)) :
    Free u :=
  ⟨ru, tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds h
    (fun _ => cutDeg_nonpos _)⟩

variable [Neutral X] [Neutral Y]

lemma push (hu : Free u) (f : X ⟶ Y) :
    Free (fun n => pushCut f (u n)) :=
  of_lb (fun n => (hu.rat n).push f) hu.cheap (fun n => (hu.rat n).cutDeg_le_push f)

lemma pull (hu : Free u) (f : Y ⟶ X) :
    Free (fun n => pullCut f (u n)) :=
  of_lb (fun n => (hu.rat n).pull f) hu.cheap (fun n => (hu.rat n).cutDeg_le_pull f)

lemma inf (hu : Free u) (hv : Free v) : Free (fun n => u n ⊓ v n) := by
  have h := hu.cheap.add hv.cheap
  rw [add_zero] at h
  refine of_lb (fun n => (hu.rat n).inf (hv.rat n)) h (fun n => ?_)
  exact ((hu.rat n).supermodular (hv.rat n)).trans
    (add_le_of_nonpos_left (cutDeg_nonpos _))

lemma sup (hu : Free u) (hv : Free v) : Free (fun n => u n ⊔ v n) := by
  have h := hu.cheap.add hv.cheap
  rw [add_zero] at h
  refine of_lb (fun n => (hu.rat n).sup (hv.rat n)) h (fun n => ?_)
  exact ((hu.rat n).supermodular (hv.rat n)).trans
    (add_le_of_nonpos_right (cutDeg_nonpos _))

lemma box {v : ℝ → Cut Y} (hu : Free u) (hv : Free v) :
    Free (fun n => Far.box (u n) (v n)) := by
  have h := (hu.cheap.mul_const (mass Y)).add (hv.cheap.const_mul (mass X))
  rw [zero_mul, mul_zero, add_zero] at h
  refine of_lb (fun n => box_rat (hu.rat n) (hv.rat n)) h (fun n => ?_)
  rw [box_degree (hu.rat n) (hv.rat n)]
  exact add_le_add
    (mul_le_mul_of_nonpos_left (sub_le_self _ (size_nonneg _)) (cutDeg_nonpos _))
    (mul_le_mul_of_nonpos_right (sub_le_self _ (size_nonneg _)) (cutDeg_nonpos _))

end Free

end Tape.K10.Far

open Tape.K10.Far

namespace H

/-- Rank closure of rational cuts. -/
def Visible (U : Cut X) := U ∈ closure {u | Rational u}

variable {U V : Cut X}

lemma isClosed_visible : IsClosed {u : Cut X | Visible u} := isClosed_closure

lemma Rational.visible (h : Rational U) : Visible U := subset_closure h

lemma visible_top (X : A.C) : Visible (⊤ : Cut X) := (rational_top _).visible
lemma visible_bot (X : A.C) : Visible (⊥ : Cut X) := (rational_bot _).visible

namespace Visible

lemma approx (h : Visible U) :
    ∃ u : ℕ → Cut X, (∀ n, Rational (u n)) ∧ Tendsto u atTop (𝓝 U) :=
  mem_closure_iff_seq_limit.mp h

lemma push (h : Visible U) (f : X ⟶ Y) : Visible (pushCut f U) :=
  (show MapsTo (pushCut f) {u | Rational u} {v | Rational v} from
    fun _ hu => Rational.push hu f).closure (by fun_prop) h

lemma pull (h : Visible U) (f : Y ⟶ X) : Visible (pullCut f U) :=
  (show MapsTo (pullCut f) {u | Rational u} {v | Rational v} from
    fun _ hu => Rational.pull hu f).closure (by fun_prop) h

lemma inf (h : Visible U) (h' : Visible V) : Visible (U ⊓ V) :=
  map_mem_closure₂ (f := (· ⊓ ·)) (by unfold Function.uncurry; fun_prop) h h'
    (fun _ hu _ hv => Rational.inf hu hv)

lemma sup (h : Visible U) (h' : Visible V) : Visible (U ⊔ V) :=
  map_mem_closure₂ (f := (· ⊔ ·)) (by unfold Function.uncurry; fun_prop) h h'
    (fun _ hu _ hv => Rational.sup hu hv)

lemma tensor {V : Cut Y} (h : Visible U) (h' : Visible V) : Visible (U ⊗ₖ V) :=
  map_mem_closure₂ (f := (· ⊗ₖ ·)) (by unfold Function.uncurry; fun_prop) h h'
    (fun _ hu _ hv => Rational.tensor hu hv)

lemma box {V : Cut Y} (h : Visible U) (h' : Visible V) : Visible (box U V) :=
  (h.tensor (visible_top _)).sup ((visible_top _).tensor h')

end Visible
end H

namespace Tape.K10.Far

/-- Cheap families, in terms of an approximating family chosen diagonally. -/
structure Cheap (u : ℝ → Cut X) : Prop where
  visible : ∀ n, Visible (u n)
  approx : ∃ v : ℝ → Cut X, Free v ∧ Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)

variable {u v : ℝ → Cut X}

lemma Free.toCheap (h : Free u) : Cheap u :=
  ⟨fun n => (h.rat n).visible, u, h, by simp⟩

namespace Cheap

lemma const {U : Cut X} (hu : Clear U) : Cheap (fun _ => U) :=
  (Free.const hu).toCheap

lemma top [Neutral X] : Cheap (fun _ => (⊤ : Cut X)) :=
  const (clear_top X)

lemma bot [Neutral X] : Cheap (fun _ => (⊥ : Cut X)) :=
  const (clear_bot X)

lemma point (h : Cheap u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ U, Rational U ∧ dist (u n) U ≤ ε ∧ |cutDeg U| ≤ ε := by
  obtain ⟨v,hv,h⟩ := h.approx
  filter_upwards [h.eventually_le_const hε, (hv.cheap.abs).eventually_le_const
    (show |(0 : ℝ)| < ε by simpa)] with n h₁ h₂
  exact ⟨_,hv.rat n,h₁,h₂⟩

lemma of_point (hu : ∀ n, Visible (u n))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ U, Rational U ∧ dist (u n) U ≤ ε ∧ |cutDeg U| ≤ ε) :
    Cheap u := by
  let S := {U : Cut X // Rational U}
  have : Nonempty S := ⟨⟨⊤,rational_top X⟩⟩
  let f (n : ℝ) (s : S) := max (dist (u n) s.val) |cutDeg s.val|
  have hf n : BddBelow (range (f n)) :=
    ⟨0, by rintro _ ⟨s,rfl⟩; exact dist_nonneg.trans (le_max_left ..)⟩
  choose v hv using fun n => exists_lt_of_ciInf_lt (show ⨅ s, f n s < (⨅ s, f n s) + Real.exp (-n)
    from lt_add_of_pos_right _ (Real.exp_pos _))
  have lim (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, f n (v n) < ε := by
    filter_upwards [h _ (half_pos hε),
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos hε)]
      with n ⟨U,r,d,m⟩ e
    exact (hv n).trans_le ((add_le_add
      ((ciInf_le (hf n) (⟨U,r⟩ : S)).trans (max_le d m)) e).trans_eq (add_halves ε))
  refine ⟨hu,fun n => (v n).1, ⟨fun n => (v n).2,?_⟩,?_⟩ <;>
    apply Metric.tendsto_nhds.mpr <;> intro ε hε <;>
    filter_upwards [lim ε hε] with n hn <;> rw [Real.dist_eq, sub_zero]
  · exact (max_lt_iff.mp hn).2
  · simpa using (max_lt_iff.mp hn).1

lemma close (h : ∀ ε > (0 : ℝ), ∃ v, Cheap v ∧ ∀ n, dist (u n) (v n) ≤ ε) :
    Cheap u := by
  apply of_point
  · intro n
    rw [show Visible (u n) ↔ u n ∈ closure {U | Visible U} by
      rw [isClosed_visible.closure_eq]; rfl]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v,hv,hd⟩ := h _ (half_pos hε)
    exact ⟨_,hv.visible n,(hd n).trans_lt (half_lt_self hε)⟩
  · intro ε hε
    obtain ⟨v,hv,hd⟩ := h _ (half_pos hε)
    filter_upwards [hv.point (half_pos hε)] with n ⟨U,r,d,m⟩
    exact ⟨U,r,(dist_triangle ..).trans ((add_le_add (hd n) d).trans_eq (add_halves ε)),
      m.trans (half_lt_self hε).le⟩

variable [Neutral X] [Neutral Y]

lemma push (h : Cheap u) (f : X ⟶ Y) : Cheap (fun n => pushCut f (u n)) := by
  obtain ⟨w,hw,t⟩ := h.approx
  refine ⟨fun n => (h.visible n).push _, _, hw.push f, ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_pushCut_le ..) t

lemma pull (h : Cheap u) (f : Y ⟶ X) : Cheap (fun n => pullCut f (u n)) := by
  obtain ⟨w,hw,t⟩ := h.approx
  refine ⟨fun n => (h.visible n).pull _, _, hw.pull f, ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_pullCut_le ..) t

lemma inf (h : Cheap u) (k : Cheap v) : Cheap (fun n => u n ⊓ v n) := by
  obtain ⟨x,hx,t⟩ := h.approx
  obtain ⟨y,hy,s⟩ := k.approx
  refine ⟨fun n => (h.visible n).inf (k.visible n), _, hx.inf hy, ?_⟩
  have g := t.add s
  rw [add_zero] at g
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_inf_le_add ..) g

lemma sup (h : Cheap u) (k : Cheap v) : Cheap (fun n => u n ⊔ v n) := by
  obtain ⟨x,hx,t⟩ := h.approx
  obtain ⟨y,hy,s⟩ := k.approx
  refine ⟨fun n => (h.visible n).sup (k.visible n), _, hx.sup hy, ?_⟩
  have g := t.add s
  rw [add_zero] at g
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_sup_le_add ..) g

lemma box (h : Cheap u) {v : ℝ → Cut Y} (k : Cheap v) :
    Cheap (fun n => box (u n) (v n)) := by
  obtain ⟨x,hx,t⟩ := h.approx
  obtain ⟨y,hy,s⟩ := k.approx
  refine ⟨fun n => (h.visible n).box (k.visible n), _, hx.box hy, ?_⟩
  have g := (t.mul_const (mass Y)).add (s.const_mul (mass X))
  rw [zero_mul, mul_zero, add_zero] at g
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (Far.box (x n) (v n)) _).trans ?_)
    g
  rw [dist_box_left, dist_box_right]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_self _ (size_nonneg _)) dist_nonneg)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg _)) dist_nonneg)

lemma tensor (h : Cheap u) {v : ℝ → Cut Y} (k : Cheap v) :
    Cheap (fun n => u n ⊗ₖ v n) := by
  simpa only [box_bot, bot_box, ← tensorCut_eq_inf] using
    (h.box bot).inf (bot.box k)

end Cheap
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
