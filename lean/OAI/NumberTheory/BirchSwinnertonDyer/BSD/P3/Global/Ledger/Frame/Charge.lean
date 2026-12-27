module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.Compact

/-!
# Counting inequalities and drop
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat QForm
open scoped ENNReal
namespace Ledger

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z W : QForm P}
attribute [local irreducible] Frac.functor

open Filter Topology RAb.Part
namespace Frame
variable (b : Frame X)

variable (A B : Subobject X)

abbrev shadow : X.generic.Part := (rationalCut A).part

theorem shadow_mono {A B : Subobject X} (le : A ≤ B) : shadow A ≤ shadow B :=
  Subobject.part_mono ((cut_le_iff ..).mpr le)

theorem shadow_top : shadow (⊤ : Subobject X) = ⊤ := by
  rw [shadow, cut_top, Subobject.part_top]

theorem shadow_inf : shadow (A ⊓ B) = shadow A ⊓ shadow B := by
  rw [shadow, cut_inf, Subobject.part_inf]

theorem shadow_im : shadow A = RAb.Part.image ⊤ (genericMap A.arrow) := by
  rw [shadow, cut_eq, Subobject.part_image]

theorem shadow_ker : shadow A = RAb.Part.preimage ⊥ (genericMap A.proj) := by
  rw [shadow, cut_proj, Subobject.part_kernel]

theorem shadow_push (f : X ⟶ Y) : shadow (A.push f) = (shadow A).image (genericMap f) := by
  rw [shadow, cut_push, Subobject.part_push]

theorem shadow_kernel (f : X ⟶ Y) :
    shadow (kernelSubobject f) = RAb.Part.preimage ⊥ (genericMap f) := by
  rw [shadow, cut_kernel, Subobject.part_kernel]

theorem shadow_image (f : X ⟶ Y) :
    shadow (imageSubobject f) = RAb.Part.image ⊤ (genericMap f) := by
  rw [shadow, cut_image, Subobject.part_image]

theorem h_grade (D : (B : QForm P).generic.Part) :
    h (D.image (genericMap B.arrow)) (shadow A) =
      h (D.image (genericMap (A.gradeπ B))) ⊥ := by
  rw [shadow_ker, ← h_image, ← image_comp, ← genericMap_comp, ← A.gradeπ_gradeι B,
    genericMap_comp, image_comp, h_im]

theorem charge :
    h (shadow B) (shadow A) = m.e.ext (A.grade B) := by
  rw [shadow_im B, h_grade, image_top]; rfl

def region (t : ℝ) : X.generic.Part := b.box t ⊓ shadow A

theorem region_sub (t) :
    b.region A t = ((b.sub A.arrow).box t).image (genericMap A.arrow) := by
  rw [region, box_sub, image_preimage, shadow_im, inf_comm]

theorem region_mono {A B : Subobject X} (le : A ≤ B) (t : ℝ) :
    b.region A t ≤ b.region B t :=
  inf_le_inf_left _ (shadow_mono le)

theorem region_inf (t) :
    b.region A t ⊓ shadow B = b.region (A ⊓ B) t := by
  rw [region, inf_assoc, ← shadow_inf]; rfl

theorem region_top (t) : b.region ⊤ t = b.box t := by rw [region, shadow_top, inf_top_eq]

theorem region_bot (t) : b.region ⊥ t = ⊥ := by
  rw [region, shadow, cut_bot, Subobject.part_bot, inf_bot_eq]

theorem region_minus {r s t : ℝ} (h : Real.exp r + Real.exp s ≤ Real.exp t) :
    b.region A r - b.region B s ≤ b.region (A ⊔ B) t := by
  refine le_inf ((Part.sub_mono inf_le_left inf_le_left).trans (b.box_minus h))
    ((Part.sub_mono inf_le_right inf_le_right).trans ?_)
  unfold shadow
  rw [sub_eq_add_neg, Subobject.part_neg, cut_sup, Subobject.part_sup]

def N (t : ℝ) : ℝ := (h (b.region A t) ⊥).toReal
def dev : ℝ := (b.sub A.arrow).d

theorem region_fin (t) : h (b.region A t) ⊥ ≠ ⊤ := by
  rw [region_sub, h_im]; exact box_fin _ _

theorem N_top (t) : b.N ⊤ t = b.count t := by rw [N, region_top, count]

theorem N_bot (t) : b.N ⊥ t = 0 := by rw [N, region_bot, h_self, ENNReal.toReal_zero]

theorem N_sub (t) : b.N A t = (b.sub A.arrow).count t := by
  rw [N, region_sub, h_im, count]

theorem N_lower (t) : b.dev A ≤ b.N A t - m.r.size A * t := by
  rw [N_sub]; exact lower ..

theorem N_mono {A B : Subobject X} (le : A ≤ B) (t) : b.N A t ≤ b.N B t :=
  ENNReal.toReal_mono (b.region_fin _ _) (h_mono_left (b.region_mono le _) _)

theorem N_limit :
    Tendsto (fun t => b.N A t - m.r.size A * t) atTop (𝓝 (b.dev A)) := by
  simp only [N_sub]; exact limit ..

theorem N_shift (c : ℝ) :
    Tendsto (fun t => b.N A (t+c) - m.r.size A * t) atTop
      (𝓝 (b.dev A + m.r.size A * c)) := by
  refine (((b.N_limit A).comp (tendsto_atTop_add_const_right atTop c tendsto_id)).add_const
    (m.r.size A * c)).congr (fun t => ?_)
  simp only [Function.comp_apply, id_eq]
  ring

theorem dev_top : b.dev ⊤ = b.d := by
  refine tendsto_nhds_unique (b.N_limit _) ?_
  simp only [N_top, Mass.size_top]
  exact b.limit

theorem dev_bot : b.dev ⊥ = 0 := by
  refine tendsto_nhds_unique (b.N_limit _) ?_
  simp only [N_bot, Mass.size_bot, zero_mul, sub_zero]
  exact tendsto_const_nhds

def gap (t : ℝ) : ℝ := (h (b.region A t) (shadow B)).toReal

theorem gap_fin (t) : h (b.region A t) (shadow B) ≠ ⊤ :=
  ne_top_of_le_ne_top (b.region_fin A t) (h_anti_right _ bot_le)

theorem fill (t) :
    b.N A t ≤ b.gap A B t + b.N (A ⊓ B) t := by
  unfold N gap
  rw [← ENNReal.toReal_add (b.gap_fin A B t) (b.region_fin _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨b.gap_fin A B t,
    b.region_fin _ _⟩) ?_
  rw [← region_inf]
  exact h_triangle_inf ..

theorem pad {r s t : ℝ} (e : Real.exp r + Real.exp s ≤ Real.exp t) :
    b.gap A B r + b.N B s ≤ b.N (A ⊔ B) t := by
  unfold N gap
  rw [← ENNReal.toReal_add (b.gap_fin A B r) (b.region_fin _ _)]
  refine ENNReal.toReal_mono (b.region_fin _ _) ?_
  exact (add_le_add (h_anti_right _ (show b.region B s ≤ shadow B from inf_le_right))
    le_rfl).trans ((h_add_le_sub ..).trans (h_mono_left (b.region_minus A B e) _))

private theorem adjust (t : ℝ) {x y : ℝ} (h : Real.exp (-x) + 1 ≤ Real.exp y) :
    Real.exp (t + -x) + Real.exp t ≤ Real.exp (t+y) := by
  rw [Real.exp_add, Real.exp_add, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem dev_pair {x y : ℝ} (e : Real.exp (-x) + 1 ≤ Real.exp y) :
    b.dev A + b.dev B ≤ b.dev (A ⊓ B) + b.dev (A ⊔ B) +
      y * m.r.size (A ⊔ B) + (m.r.size A - m.r.size (A ⊓ B)) * x := by
  have h := le_of_tendsto_of_tendsto'
    ((b.N_shift A (-x)).add (b.N_limit B))
    ((b.N_shift (A ⊓ B) (-x)).add (b.N_shift (A ⊔ B) y))
    (fun t => by
      linarith [b.pad A B (adjust t e), b.fill A B (t + -x),
        congrArg (· * t) ((m.fin X).size_modular A B)])
  linarith only [h]

theorem dev_drop (le : A ≤ B) (hr : m.r.size A = m.r.size B) :
    b.dev B = m.e (A.grade B) + b.dev A := by
  have rk : m.r (A.grade B) = 0 := by rw [m.r_grade le, hr, sub_self]
  let v := b.sub B.arrow
  let i := (B : QForm P).toArch
  let T := v.L.push i
  have : Mono i := v.clean
  have hT : LCLattice T := v.lattice
  let D := v.L ⊓ (rationalCut A).pull (genericMap B.arrow)
  let S := D.push i
  have st : S ≤ T := Subobject.push_mono _ inf_le_left
  have vol : (cokernel (S.ofLE T st)).entropy = m.e.ext (A.grade B) := by
    rw [entropy_between]
    dsimp only [T, S]
    rw [Subobject.part_push, h_image, Subobject.part_push, preimage_image_of_mono]
    dsimp only [D]
    rw [Subobject.part_inf, h_inf_self, Subobject.part_pull, ← h_image]
    rw [← shadow, h_grade, ← Subobject.part_push,
      (v.integral.push (A.gradeπ B)).full rk, Subobject.part_top]
    rfl
  have hS : LCLattice S := (hT.of_le_iff st).mpr (by
    rw [LCFinite, vol]; exact m.small rk)
  have add := hS.origin_of_le hT st
  rw [vol, ← Mass.real_eq] at add
  have cx (t) : b.N A t = (h (S.part ⊓ v.ball t) 0).toReal := by
    have e : b.region A t = b.region B t ⊓ shadow A := by
      rw [region_inf, inf_eq_right.mpr le]
    rw [N, e, region_sub, ← image_inf_preimage, h_im]
    change (h (v.box t ⊓ _) ⊥).toReal = _
    have c : v.box t ⊓ (shadow A).preimage (genericMap B.arrow) =
        D.part ⊓ (v.ball t).preimage i := by
      dsimp only [D]
      rw [Subobject.part_inf, Subobject.part_pull, box, inf_right_comm]
    rw [c, ← h_im i, image_inf_preimage, ← Subobject.part_push]
    rfl
  have drop : b.dev B - b.dev A = latticeOrigin T - latticeOrigin S := by
    refine tendsto_nhds_unique ((b.N_limit B).sub (b.N_limit A))
      (((hT.tendsto_count_sub v.room hS).comp Real.tendsto_exp_atTop).congr (fun t => ?_))
    rw [hr, sub_sub_sub_cancel_right, cx, N_sub, count, box_h]
    rfl
  linarith only [drop, add]

/-- centering constant -/
def c : ℝ := b.d / m.r X

def fee : ℝ := b.c * m.r.size A - b.dev A

theorem normalized : b.c * m.r X = b.d := by
  by_cases z : m.r X = 0
  · have h : 𝟙 X = 0 := b.clean.eq_zero ((X.rank_eq_zero.mp z).eq_of_src ..)
    have e : (⊤ : Subobject X) = ⊥ := by
      rw [← Subobject.push_id (⊤ : Subobject X), h, Subobject.push_zero]
    rw [z, mul_zero, ← dev_top, e, dev_bot]
  · exact div_mul_cancel₀ _ z

theorem fee_left (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A, -b.fee A ≤ ε + K * m.r.size A := by
  obtain ⟨t, ht⟩ := (b.small.eventually (gt_mem_nhds he)).exists
  change b.count t < ε at ht
  refine ⟨max 0 (-t - b.c), le_max_left .., fun A => ?_⟩
  have h := b.N_mono (le_top (a := A)) t
  rw [N_top] at h
  unfold fee
  linarith [b.N_lower A t, mul_le_mul_of_nonneg_right (le_max_right 0 (-t - b.c))
    (m.r.size_nonneg A)]

theorem fee_right (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A, -b.fee A ≤ ε + K * (m.r X - m.r.size A) := by
  obtain ⟨t, ht⟩ := (b.limit.eventually (gt_mem_nhds (lt_add_of_pos_right b.d he))).exists
  change b.count t - _ < _ at ht
  refine ⟨max 0 (t + b.c), le_max_left .., fun A => ?_⟩
  have h := b.N_mono (le_top (a := A)) t
  rw [N_top] at h
  unfold fee
  linarith [b.N_lower A t, b.normalized, mul_le_mul_of_nonneg_right
    (le_max_right 0 (t + b.c)) (sub_nonneg.mpr (m.size_le A))]

theorem budget_shift {x y : ℝ} (hy : 0 < y) (e : Real.exp (-x) + 1 ≤ Real.exp y) :
    ∀ᶠ t in atTop, ∀ A, b.gap ⊤ A (t + -x) ≤ b.fee A +
      (t + b.c) * (m.r X - m.r.size A) + (1 + m.r X) * y := by
  filter_upwards [((b.N_shift ⊤ y).eventually (gt_mem_nhds
    (lt_add_of_pos_right _ hy)))] with t ht A
  change b.N ⊤ (t+y) - _ < _ at ht
  rw [Mass.size_top, dev_top] at ht
  have h := b.pad ⊤ A (adjust t e)
  rw [top_sup_eq] at h
  unfold fee
  linarith [b.normalized, b.N_lower A t]

/-- Imposing a cut on a large box costs at most the fee plus a linear
term in the rank deficit, and an additive constant. -/
theorem budget :
    ∀ᶠ t in atTop, ∀ A, b.gap ⊤ A t ≤ b.fee A +
      (t + b.c) * (m.r X - m.r.size A) + (1 + m.r X) * Real.log 2 := by
  have e : Real.exp (-(0:ℝ)) + 1 ≤ Real.exp (Real.log 2) := by
    rw [neg_zero, Real.exp_zero, Real.exp_log (by norm_num)]
    norm_num
  simpa only [neg_zero, add_zero] using b.budget_shift (Real.log_pos (by norm_num)) e

theorem h_box (t) : h (b.box t) (shadow A) =
    ENNReal.ofReal (b.gap ⊤ A t) := by
  rw [gap, ENNReal.ofReal_toReal (b.gap_fin _ _ _), region_top]

section Arrays

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable (u : Rows ι W X) (S : Subobject W)

theorem N_step (a : ι) (t) :
    (b.rows u).N S t ≤ b.N (S.push (u.π a)) t +
      (b.rows u).N (S ⊓ kernelSubobject (u.π a)) t := by
  refine (fill _ _ _ _).trans (add_le_add ?_ le_rfl)
  apply ENNReal.toReal_mono (b.region_fin _ _)
  rw [shadow_kernel, ← h_image]
  apply h_mono_left
  rw [region, region, shadow_push, box_rows]
  refine le_inf ?_ (image_mono _ inf_le_right)
  rw [image_le_iff_le_preimage]
  refine inf_le_left.trans (?_ : rect (wide u) (b.box t) ≤ _)
  exact iInf_le (fun i => (b.box t).preimage ((wide u).π i)) a

theorem N_grade (t) : (b.rows u).N S t ≤ ∑ i, b.N (u.part i S) t := by
  have e := steps (Fintype.card ι) (fun k => (b.rows u).N (S ⊓ u.vanish k) t)
  simp only [u.vanish_zero, inf_top_eq, u.vanish_last, inf_bot_eq, N_bot, sub_zero] at e
  rw [e]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [u.vanish_succ, ← inf_assoc, sub_le_iff_le_add]
  exact b.N_step ..

def toll : ℝ := b.c * m.r.size S - (b.rows u).dev S

theorem toll_grade : ∑ i, b.fee (u.part i S) ≤ b.toll u S := by
  have h : (b.rows u).dev S ≤ ∑ i, b.dev (u.part i S) := by
    refine le_of_tendsto_of_tendsto' (N_limit _ _) (tendsto_finsetSum _
      (fun i _ => b.N_limit (u.part i S))) (fun t => ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (m.fin _).sum_size_part]
    exact sub_le_sub (b.N_grade u S t) le_rfl
  unfold fee toll
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (m.fin _).sum_size_part]
  linarith

theorem dev_cut (v : Frame W) (h : ∀ t, v.box t = rect (wide u) (b.box t)) :
    v.dev (u.cut A) = Fintype.card ι * b.dev A := by
  refine tendsto_nhds_unique (v.N_limit _) (((b.N_limit A).const_mul _).congr (fun t => ?_))
  have e : v.N (u.cut A) t = Fintype.card ι * b.N A t := by
    rw [N, region, h, shadow, cut_rows, rect_cut, ← rect_inf, ← rect_bot (wide u),
      h_rect, ENNReal.toReal_mul, ENNReal.toReal_natCast, N, region, shadow]
  rw [m.r.size_cut, e]
  ring

theorem dev_rows : (b.rows u).d = Fintype.card ι * b.d := by
  simpa only [Rows.cut_top, dev_top] using b.dev_cut ⊤ u _ (b.box_rows u)

theorem toll_top : b.toll u ⊤ = 0 := by
  rw [toll, Mass.size_top, m.r.rows u, dev_top, dev_rows, mul_left_comm, b.normalized,
    sub_self]

theorem toll_unit : b.toll (.unit X) A = b.fee A := by
  have h := b.dev_cut A _ _ (b.box_rows (.unit X))
  simp only [Rows.unit_cut] at h
  rw [toll, h, fee]
  simp

variable {u}

theorem replicate {v : Rows κ Y X} {w : Rows τ W Y} (r : w.Refines u v)
    (T : Subobject Y) :
    b.toll u (w.cut T) = Fintype.card τ * b.toll v T := by
  have h : (wide w).Refines (wide u) (wide v) := r.fmap _
  have g := (b.rows v).dev_cut T w (b.rows u) (fun t => by
    rw [box_rows, box_rows, rect_refine _ h])
  rw [toll, g, toll, Mass.size_cut]
  ring

end Arrays

def height : Height m X where
  val := b.toll
  replicate := b.replicate
  grade u A := by simp only [b.toll_unit]; exact b.toll_grade ..
  drop _ _ _ u {A B} h hr := by
    unfold toll
    rw [(b.rows u).dev_drop A B h hr, hr]
    ring
  bot u := by rw [toll, dev_bot, Mass.size_bot, mul_zero, sub_zero]
  top := b.toll_top
  radii u A B _ _ hs := by
    unfold toll
    linarith [(b.rows u).dev_pair A B hs,
      congrArg (b.c * ·) ((m.fin _).size_modular A B)]
  left := by simp only [b.toll_unit]; exact b.fee_left
  right := by simp only [b.toll_unit]; exact b.fee_right

theorem height_one : b.height.one A = b.fee A := b.toll_unit A

end Frame

end Ledger

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
