module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Sublinear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Small
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

def weight (n : ℕ) : ℝ≥0 := (n : ℝ≥0)⁻¹

variable (i : Index)

/-- Probe after scaling. -/
abbrev Index.site (P : Probe.{u}) := P.upScale i.U weight

instance : (i.site P).Saturated := Up.saturated i.free

theorem Index.tendsto (a : ℕ → ℝ≥0∞) :
    Tendsto (fun n => a n / n) i.U (𝓝 (Up.scale i.U weight a)) := by
  refine (Up.tendsto_scale i.U weight a).congr' ?_
  filter_upwards [i.free (eventually_gt_atTop 0)] with n hn
  rw [weight, ENNReal.coe_inv (Nat.cast_pos.mpr hn).ne', ENNReal.coe_natCast,
    div_eq_mul_inv, mul_comm]

theorem Index.scale_eq {a : ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (h : Tendsto (fun n => a n / n) atTop (𝓝 r)) :
    Up.scale i.U weight a = r :=
  tendsto_nhds_unique (i.tendsto a) (h.mono_left i.free)

theorem star_le_of_negl {D : ℕ → P.RAb} {A B : ∀ n, (D n).Part}
    (g : Negl (fun n => h (A n) (B n))) :
    Part.star i.U weight A ≤ Part.star i.U weight B :=
  h_eq_zero.mp ((h_star ..).trans (i.scale_eq g))

section

/-- Sublinear along the precision ultrafilter. -/
def SublinearAt (f : ℕ → ℝ) : Prop := Tendsto (fun n => f n / n) i.U (𝓝 0)

variable {f g : ℕ → ℝ}

theorem Sublinear.at_i (h : Sublinear f) : SublinearAt i f :=
  Tendsto.mono_left h i.free

namespace SublinearAt
variable {i}

theorem const (c : ℝ) : SublinearAt i (fun _ => c) := (Sublinear.const c).at_i i

theorem add (hf : SublinearAt i f) (hg : SublinearAt i g) :
    SublinearAt i (fun n => f n + g n) := by
  simpa [SublinearAt, add_div] using Tendsto.add hf hg

theorem max (hf : SublinearAt i f) (hg : SublinearAt i g) :
    SublinearAt i (fun n => max (f n) (g n)) := by
  unfold SublinearAt at *
  simpa [max_div_div_right] using hf.max hg

theorem eventually_le_mul (hf : SublinearAt i f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in i.U, f n ≤ ε * n := by
  unfold SublinearAt at hf
  filter_upwards [hf.eventually (ge_mem_nhds hε), i.free (eventually_gt_atTop 0)] with n hn hn'
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn

end SublinearAt

end

abbrev Slack := {s : ℕ → ℝ // SublinearAt i s}
instance : Inhabited (Slack i) := ⟨⟨_, SublinearAt.const 0⟩⟩

namespace Raw

variable {D : ℕ → P.RAb} (B : ∀ n, Balls (D n))

def part (r : ℝ) : (RAb.star i.U weight D).Part :=
  ⨆ s : Slack i, Part.star i.U weight (fun n => (B n).ball (Real.exp (r*n+s.val n)))

theorem star_le (r : ℝ) {s} (hs : SublinearAt i s) :
    Part.star i.U weight (fun n => (B n).ball (Real.exp (r*n+s n))) ≤ part i B r :=
  le_iSup_of_le (⟨s,hs⟩ : Slack i) le_rfl

private theorem exp_add_le (x y z : ℝ) :
    Real.exp (x+y) + Real.exp (x+z) ≤ Real.exp (x+(max y z+1)) := by
  calc
    _ ≤ Real.exp (x+max y z) + Real.exp (x+max y z) := by gcongr <;> simp
    _ ≤ _ := by
      rw [← add_assoc, Real.exp_add _ 1, ← mul_two]
      exact mul_le_mul_of_nonneg_left (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (Real.exp_pos _).le

theorem isGroup (r : ℝ) : (part i B r).IsGroup := by
  apply Part.IsGroup.of_eq
  · apply le_antisymm _ (Part.le_add_l _ _)
    rw [part, Part.iSup_add]
    refine iSup_le fun s => ?_
    rw [Part.add_iSup]
    refine iSup_le fun t => ?_
    rw [← Part.star_add]
    refine le_trans ?_ (star_le i B r ((s.property.max t.property).add (SublinearAt.const 1)))
    refine Part.star_mono fun n => ?_
    exact ((B n).add_ball (Real.exp_pos _).le (Real.exp_pos _).le).trans
      ((B n).ball_mono (exp_add_le ..))
  · simp only [part, Part.neg_iSup, ← Part.star_neg, Balls.neg_ball]

def sub (r : ℝ) := (isGroup i B r).subobject

end Raw

variable (X : ℕ → Ban 𝕜 P)

/-- Unrestricted star object. -/
abbrev starObj : (i.site P).RAb := RAb.star i.U weight (fun n => (X n).obj)

/-- Subgroup defined by the radius condition `exp(r*n + sublinear)`. -/
abbrev zone (r : ℝ) : Subobject (starObj i X) :=
  Raw.sub i (fun n => (X n).gauge.toBalls) r

/-- Exponential precision object. -/
@[instance_reducible]
def asObj : (i.site P).RAb :=
  Subobject.grade (zone i X (-1)) (zone i X 0)

theorem zone_part (r : ℝ) :
    (zone i X r).part = ⨆ s : Slack i, Part.star i.U weight
      (fun n => (X n).ball (Real.exp (r*n+s.val n))) :=
  Part.IsGroup.part_subobject _

theorem star_le_zone (r : ℝ) {s} (hs : SublinearAt i s) :
    Part.star i.U weight (fun n => (X n).ball (Real.exp (r*n+s n))) ≤ (zone i X r).part := by
  rw [zone_part]
  exact le_iSup_of_le (⟨s,hs⟩ : Slack i) le_rfl

theorem zone_mono : Monotone (zone i X) := by
  intro r t h
  rw [← Subobject.part_le_iff, zone_part, zone_part]
  exact iSup_mono fun _ => Part.star_mono fun n =>
    (X n).gauge.ball_mono (Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) _))

theorem tiny_le : zone i X (-1) ≤ zone i X 0 := zone_mono i X (by norm_num)

variable {X} {Y Z : ℕ → Ban 𝕜 P} {f f' : ∀ n, X n ⟶ Y n}

abbrev starHom (f : ∀ n, X n ⟶ Y n) : starObj i X ⟶ starObj i Y :=
  RAb.starMap i.U weight (fun n => (f n).hom)

variable [P.Saturated]

theorem HasRate.push_zone {r} (hf : HasRate r f) (t : ℝ) :
    (zone i X t).push (starHom i f) ≤ zone i Y (t+r) := by
  obtain ⟨s, hs, hs'⟩ := hasRate_iff.mp hf
  rw [← Subobject.part_le_iff, Subobject.part_push, zone_part, Part.image_iSup]
  refine iSup_le fun u => le_trans ?_ (star_le_zone _ _ _ ((hs.at_i i).add u.property))
  rw [starHom, ← Part.star_image]
  refine star_le_of_negl i (Negl.mono hs' (Eventually.of_forall fun n => ?_))
  rw [Ban.ocost_scaled _ _ (Real.exp_pos (t*n+u.val n)), ← Real.exp_add]
  exact le_of_eq (by congr 3; ring)

theorem IsGood.push_le (hf : IsGood f) (r : ℝ) :
    (zone i X r).push (starHom i f) ≤ zone i Y r := by
  simpa using hf.push_zone i r

/-- The arrow induced by a good family on asymptotic groups. -/
def asMap (hf : IsGood f) : asObj i X ⟶ asObj i Y :=
  Subobject.gradeMap (starHom i f) (hf.push_le i _) (hf.push_le i _)

variable {i}

theorem asMap_congr {hf : IsGood f} {hf' : IsGood f'} (h : ∀ n, f n = f' n) :
    asMap i hf = asMap i hf' := by
  obtain rfl := funext h
  rfl

variable (i)

@[simp] theorem asMap_id : asMap i (X := X) HasRate.id = 𝟙 _ := by
  simp only [asMap, starHom, Ban.id_hom, starMap_id]
  exact Subobject.gradeMap_id ..

theorem asMap_comp {g : ∀ n, Y n ⟶ Z n} (hf : IsGood f) (hg : IsGood g) :
    asMap i (hf.comp hg) = asMap i hf ≫ asMap i hg := by
  simp only [asMap, starHom, Ban.comp_hom, starMap_comp]
  exact Subobject.gradeMap_comp ..

theorem asMap_add (hf : IsGood f) (hf' : IsGood f') :
    asMap i (hf.add hf') = asMap i hf + asMap i hf' := by
  simp only [asMap, starHom, Ban.add_hom, starMap_add]
  exact Subobject.gradeMap_add ..

variable {i}

/-- A tiny family induces the zero map. -/
theorem asMap_eq_zero {hf : IsGood f} (h : IsTiny f) : asMap i hf = 0 := by
  rw [asMap, Subobject.gradeMap_eq_zero_iff]
  simpa using h.push_zone i 0

theorem asMap_eq_zero_of {hf : IsGood f} (h : ∀ n, f n = 0) :
    asMap i hf = 0 :=
  asMap_eq_zero (HasRate.zero.congr (Eventually.of_forall fun n => (h n).symm))

variable (i)

@[simp] theorem asMap_zero : asMap i (X := X) (Y := Y) HasRate.zero = 0 :=
  asMap_eq_zero HasRate.zero

theorem asMap_neg (hf : IsGood f) :
    asMap i hf.neg = -asMap i hf := by
  rw [eq_neg_iff_add_eq_zero, ← asMap_add]
  exact asMap_eq_zero_of fun n => neg_add_cancel _

theorem asMap_sub (hf : IsGood f) (hf' : IsGood f') :
    asMap i (hf.sub hf') = asMap i hf - asMap i hf' := by
  rw [sub_eq_add_neg, ← asMap_neg, ← asMap_add]
  exact asMap_congr fun _ => sub_eq_add_neg ..

variable {i}

theorem asMap_eq {hf : IsGood f} {hf' : IsGood f'} (h : IsTiny fun n => f n - f' n) :
    asMap i hf = asMap i hf' := by
  rw [← sub_eq_zero, ← asMap_sub]
  exact asMap_eq_zero h

theorem asMap_congr' {hf : IsGood f} {hf' : IsGood f'} (h : ∀ᶠ n in atTop, f n = f' n) :
    asMap i hf = asMap i hf' :=
  asMap_eq (HasRate.zero.congr (h.mono fun _ h => (sub_eq_zero.mpr h).symm))

variable (i)

/-- Restrict scalars to ℝ. -/
theorem HasRate.real {r} (hf : HasRate r f) : HasRate r (fun n => (f n).real) := by
  simpa [HasRate] using hf

omit [P.Saturated] in
theorem asObj_real : asObj i (fun n => (X n).real) = asObj i X := rfl

theorem asMap_real (hf : IsGood f) :
    asMap i hf.real = asMap i hf := rfl

/-- The functor on fixed spaces. -/
@[instance_reducible]
def asFunctor : Ban 𝕜 P ⥤ (i.site P).RAb where
  obj X := asObj i (fun _ => X)
  map f := asMap i (HasRate.const f)
  map_id _ := asMap_id i
  map_comp f g := asMap_comp i (HasRate.const f) (HasRate.const g)

theorem asFunctor_obj (X : Ban 𝕜 P) : (asFunctor i).obj X = asObj i (fun _ => X) := rfl

theorem asFunctor_map {X Y : Ban 𝕜 P} (f : X ⟶ Y) :
    (asFunctor i).map f = asMap i (HasRate.const f) := rfl

instance : (asFunctor (𝕜 := 𝕜) (P := P) i).Additive where
  map_add {_ _ f g} := asMap_add i (HasRate.const f) (HasRate.const g)

theorem asFunctor_real :
    Ban.forgetReal 𝕜 P ⋙ asFunctor i = asFunctor i := rfl

/-- Invertibility of identity minus a small perturbation. -/
theorem isIso_id_sub_asMap {f : ∀ n, X n ⟶ X n} (hf : IsGood f)
    (h : Tendsto (fun n => ocost (f n) (-1)) atTop (𝓝 0)) :
    IsIso (𝟙 _ - asMap i hf) := by
  obtain ⟨g, hg, h₁, h₂⟩ := small_inverse f h
  refine ⟨asMap i hg, ?_, ?_⟩
  · rw [← asMap_id, ← asMap_sub, ← asMap_comp]
    exact asMap_eq h₁
  · rw [← asMap_id, ← asMap_sub, ← asMap_comp]
    exact asMap_eq h₂

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
