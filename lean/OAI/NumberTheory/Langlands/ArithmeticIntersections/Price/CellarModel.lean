module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAperture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# The strip Cellar
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory
variable {R : Arith} {X : R.Bundle}
open Arith.Place

section
variable {v : R.Place}

lemma slide_suffix_iff {s p t : ℝ} (h : s ≤ p)
    (x : Sb (v.reduce s t X.obj)) (y : Sb (v.reduce p t X.obj)) :
    (v.slide s t p t X.obj).push x ≤ y ↔ v.grow s t X x ≤ v.grow p t X y := by
  rw [← Lat.part_le_part (v.grow_upper _ _ _ _) (v.grow_upper _ _ _ _), part_grow, part_grow,
    Mor.push_le_iff, ← v.proj_slide_suffix h, Mor.seq_pull,
    (v.proj_epic _ _ _).pull_le_pull]

def readings : Option v.Eval → Subrank (v.Lat X)
  | none => Ranked.subrank _
  | some e => ⟨e.value, e.value_mono, e.value_modular⟩

lemma readings_squeeze {x : v.Lat X} {t : ℝ} (lo : ∀ e, t ≤ readings e x)
    (hi : readings none x ≤ t) : ∀ e, readings e x = t := by
  have h := le_antisymm hi (lo none)
  rintro (_|e)
  · exact h
  have he : ∀ᵐ e : v.Eval ∂v.law, e.value x - t = 0 := by
    apply (integral_eq_zero_iff_of_nonneg
      (fun e => sub_nonneg.mpr (show t ≤ e.value x from lo (.some e)))
      ((integrable_value x).sub (integrable_const t))).mp
    rw [integral_sub (integrable_value x) (integrable_const t), integral_value x,
      integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp
    ((isClosed_eq ((Eval.continuous_value x).sub continuous_const)
      continuous_const).closure_subset (Measure.dense_of_ae he e))
end

namespace IsSlots

variable [Arith.EvalRank] {F : GField} {r w : ℝ}
    {P : Profile F.G → X.Cut} (h : IsSlots X r w P)
    (A : Palette R F) (v : FinPlace F) [(A.spec v).Good]

def cellar : Cellar F where
  r := r
  hr := h.mult_nonneg
  w := w
  hw := h.width_nonneg
  L := (A.place v).Lat X
  S H f := (A.spec v).strip 0 H X (P f)
  mono H := ((A.spec v).monotone_strip 0 H X).comp h.mono
  cap := (A.place v).scalarLat X
  cap_mono := Lat.scalar_mono
  lower hp f := by
    rw [scalarLat_zero]
    exact (A.spec v).strip_nonneg hp X _
  upper _ _ := (A.spec v).strip_upper _ _ _ _
  lift := shiftIso _
  inf_cap hp hk _ := (A.spec v).strip_inf_scalar hp hk _ _
  sup_cap {p H} hp hk f := by
    rw [(A.spec v).strip_sup_scalar hp hk]
    change _ = shift _ p
    rw [(A.spec v).shift_strip,zero_add,sub_add_cancel]
  E := Option (A.place v).Eval
  val := readings
  sector := none
  val_sector _ := rfl
  squeeze := readings_squeeze

  lift_val e p x := by
    rw [← h.rank]
    rcases e with _|e
    · exact rk_shift x p
    · exact e.value_shift x p
  val_S e H hp f := by
    have hw : Arith.width 0 H = H := by
      rw [Arith.width, sub_zero, max_eq_left hp]
    rw [← h.slot_rank]
    rcases e with _|e
    · change rk ((A.spec v).strip ..) = _
      rw [(A.spec v).rank_strip,min_eq_left hp,mul_zero,zero_add,hw]
    · change e.value ((A.place v).grow ..) = _
      rw [e.value_grow,min_eq_left hp,mul_zero,zero_add,e.len_sp,hw]

variable {s p t D : ℝ}

lemma cellar_m : (h.cellar A v).m = crossLen A X P v := by
  funext H f g
  let v' := A.place v
  change rk (v'.grow 0 H X _ ⊓ v'.grow 0 H X _) - r*w*min 0 H = _
  rw [← v'.grow_inf, rank_grow,h.rank,add_sub_cancel_left]
  rfl

lemma cellar_shift (s t : ℝ) (f) :
    shift (X := (A.place v).Lat X) ((h.cellar A v).S (t-s) f) s =
      (A.place v).grow s t X (A.sp v s t X (P f)) := by
  change shift ((A.spec v).strip ..) _ = _
  rw [(A.spec v).shift_strip,zero_add,sub_add_cancel]
  rfl

lemma sp_le_cellar (s t : ℝ) (f g) :
    A.sp v s t X (P f) ≤ A.sp v s t X (P g) ↔
    (h.cellar A v).S (t-s) f ≤ (h.cellar A v).S (t-s) g := by
  erw [← (A.place v).grow_le_grow s t X, ← h.cellar_shift, ← h.cellar_shift,
    shift_le_shift_iff]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_spCross_eq (hst : s ≤ t) (e : (A.place v).Eval) (f a b) (hf : f.mass ≤ w) :
    e.len (spCross A X P v s t (f+a) (f+b)).obj =
      (t-s)*(r*f.mass) + (h.cellar A v).excess (some e) (t-s) f a b := by
  let C := h.cellar A v
  change _ = (t-s)*(C.r*f.mass) + C.excess _ _ _ _ _
  rw [Cellar.excess, C.val_of_mass _ (sub_nonneg.mpr hst) hf, add_sub_cancel]
  have hv := e.value_grow s t X (spCross A X P v s t (f+a) (f+b))
  simp only [spCross, grow_inf, ← h.cellar_shift, ← shift_inf, e.value_shift,
    min_eq_left hst] at hv
  rw [add_comm, add_right_inj] at hv
  exact hv.symm

lemma crossLen_eq (hp : 0 ≤ p) (f a b) (hf : f.mass ≤ w) :
    crossLen A X P v p (f+a) (f+b) =
      p*(r*f.mass) + (h.cellar A v).excess (h.cellar A v).sector p f a b := by
  let C := h.cellar A v
  rw [← h.cellar_m]
  change C.m .. = p*(C.r*f.mass) + C.excess _ _ _ _ _
  rw [Cellar.m,min_eq_left hp,mul_zero,sub_zero,Cellar.excess, C.val_of_mass _ hp hf, add_sub_cancel]

lemma bottom_cellar (hD : 0 ≤ D) (ht : s+D ≤ t) (f a b)
    (he : (h.cellar A v).excess (h.cellar A v).sector (t-s) f a b ≤
      (h.cellar A v).excess (h.cellar A v).sector D f a b) :
    ((A.place v).slide s t (s+D) t X.obj).push (spCross A X P v s t (f+a) (f+b)) ≤
      A.sp v (s+D) t X (P f) := by
  have hp : s ≤ s+D := le_add_of_nonneg_right hD
  have hb := (h.cellar A v).bottom hD (le_sub_iff_add_le'.mpr ht) he
  have h₁ := shift_mono_left (X := (A.place v).Lat X) s hb

  have hs :
      shift (X := (A.place v).Lat X) ((h.cellar A v).cap D) s = (A.place v).scalarLat X (s+D) := by
    change shift ((A.place v).scalarLat X D) s = _
    rw [Lat.scalarLat_eq,Lat.scalarLat_eq,shift_shift]
    rw [add_comm]
  rw [slide_suffix_iff (X := X) hp, spCross, grow_inf]
  suffices (A.place v).grow s t X (A.sp v s t X (P (f+a))) ⊓
      (A.place v).grow s t X (A.sp v s t X (P (f+b))) ≤
      (A.place v).grow s t X (A.sp v s t X (P f)) ⊔ (A.place v).scalarLat X (s+D) from
    this.trans_eq ((A.spec v).strip_sup_scalar hp ht X (P f))
  erw [← hs, ← h.cellar_shift, ← h.cellar_shift, ← h.cellar_shift, ← shift_sup, ← shift_inf]
  exact h₁

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots
