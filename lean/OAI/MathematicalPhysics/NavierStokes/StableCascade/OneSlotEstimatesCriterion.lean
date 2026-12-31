module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ports
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Height
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Slicing for histories

* `split a`: read age `a` in the corresponding epoch units (clip to unit interval).
* `place a`: insert a single epoch at that age of a longer timeline.
* `join`: stitch an array of epochs (pad with zero before and after).

We give parallel real and Col constructions, then compatibility on representatives.
-/

namespace StableCascade.Age
open Analysis.AsymptoticField Set
open scoped Classical

variable [Scale] {w : ℕ}

namespace R
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i : ℕ)

def place (a : ℕ) : Cad X →L[ℝ] Cad X :=
  Cad.segment (start i a) (start i (a + 1)) ∘L
    Cad.retime (-(factor i a * start i a)) (factor i a)

def split (a : ℕ) : Cad X →L[ℝ] Cad X :=
  Cad.segment 0 1 ∘L Cad.retime (start i a) (factor i a)⁻¹

def join : (Fin w → Cad X) →L[ℝ] Cad X :=
  ∑ a : Fin w, place i a ∘L ContinuousLinearMap.proj a

lemma join_eq (f : Fin w → Cad X) :
    join i f = ∑ a : Fin w, place i a (f a) :=
  sum_apply ..

lemma split_apply (a : ℕ) (f : Cad X) (t) :
    split i a f t = if t ∈ Ico 0 1 then f (dnN i a t) else 0 := by
  simp only [split, ContinuousLinearMap.comp_apply, Cad.segment_apply, Cad.retime_apply,
    max_eq_left (inv_nonneg.mpr ((good i).factor_pos a).le), IV.Age.Clock.dnN_eq]

lemma place_apply (a : ℕ) (f : Cad X) (t) :
    place i a f t = if t ∈ window i a then f (upN i a t) else 0 := by
  simp only [place, window, IV.Age.Clock.window, ContinuousLinearMap.comp_apply,
    Cad.segment_apply, Cad.retime_apply, max_eq_left ((good i).factor_pos a).le,
    (good i).upN_eq]
  rw [mul_sub, sub_eq_neg_add]

lemma join_apply (f : Fin w → Cad X) (a : Fin w) {t} (ht : t ∈ window i a) :
    join i f t = f a (upN i a t) := by
  rw [← Cad.eval_apply, join_eq, map_sum,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Cad.eval_apply, place_apply, ite_eq_left ht]
  intro b _ hb
  rw [Cad.eval_apply, place_apply]
  exact ite_eq_right (fun ht' => hb (Fin.ext ((good i).unique ht' ht)))

lemma join_zero (f : Fin w → Cad X) {t} (ht : t ∉ Ico 0 (start i w)) :
    join i f t = 0 := by
  rw [← Cad.eval_apply, join_eq, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [Cad.eval_apply, place_apply, ite_eq_right (fun e => ht ((good i).window_prefix a.isLt e))]

end R

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]

def place (a : ℕ) : MCad X →L[𝓡] MCad X :=
  MCad.segment (start a) (start (a + 1)) ∘L
    MCad.retime (-(factor a * start a)) (factor a)

def split (a : ℕ) : MCad X →L[𝓡] MCad X :=
  MCad.segment 0 1 ∘L MCad.retime (start a) (factor a)⁻¹

def join : (Fin w → MCad X) →L[𝓡] MCad X :=
  ∑ a : Fin w, place a ∘L ContinuousLinearMap.proj a

lemma join_eq (f : Fin w → MCad X) :
    join f = ∑ a : Fin w, place a (f a) :=
  sum_apply ..

lemma norm_place (a : ℕ) : ‖place (X := X) a‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (ProductBound.le_one (MCad.norm_segment _ _) (norm_nonneg _) (MCad.norm_retime _ _))

lemma norm_split (a : ℕ) : ‖split (X := X) a‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (ProductBound.le_one (MCad.norm_segment _ _) (norm_nonneg _) (MCad.norm_retime _ _))

lemma norm_join : ‖join (w := w) (X := X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [join_eq]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ =>
      (place _).le_of_opNorm_le_of_le (norm_place _) (norm_le_pi_norm f a)

variable {f : MCad X} {f₀ : ∀ i, Cad (X₀ i)}

lemma represents_split (hf : Represents f₀ f) (a : ℕ) :
    Represents (fun i => R.split i a (f₀ i)) (split a f) := by
  have hs : Represents (fun i => R.start i a) (start a) := (start_eq a).symm
  have hr : Represents (fun i => (R.factor i a)⁻¹) (factor a)⁻¹ := by
    rw [factor_eq]
    rfl
  exact Rep.segment (Rep.retime hf hs hr) (a := 0) (a₀ := fun _ => 0) (b := 1)
    (b₀ := fun _ => 1) rfl rfl

lemma represents_place (hf : Represents f₀ f) (a : ℕ) :
    Represents (fun i => R.place i a (f₀ i)) (place a f) := by
  have hs (b) : Represents (fun i => R.start i b) (start b) := (start_eq b).symm
  have hr : Represents (fun i => R.factor i a) (factor a) := (factor_eq a).symm
  have h : Represents (fun i => -(R.factor i a * R.start i a)) (-(factor a * start a)) := by
    rw [factor_eq, start_eq]
    rfl
  -- Explicit for performance.
  simp only [place, R.place, ContinuousLinearMap.comp_apply]
  exact Rep.segment (Rep.retime hf h hr) (hs a) (hs (a + 1))

lemma represents_join {u : Fin w → MCad X} {u₀ : ∀ i, Fin w → Cad (X₀ i)} (hu : Represents u₀ u) :
    Represents (fun i => R.join i (u₀ i)) (join u) := by
  simp only [join_eq, R.join_eq]
  exact Represents.sum (fun a => represents_place (hu a) a) _

lemma ni_split (a : ℕ) : NearlyInternal (split (X := X) a) :=
  ⟨_, fun _ _ _ h => represents_split h a⟩

lemma ni_place (a : ℕ) : NearlyInternal (place (X := X) a) :=
  ⟨_, fun _ _ _ h => represents_place h a⟩

lemma ni_join : NearlyInternal (join (w := w) (X := X)) :=
  ⟨_, fun _ _ _ h => represents_join h⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]

lemma split_apply (a : ℕ) (f : MCad X) (t) :
    split a f t = if t ∈ Ico 0 1 then f (dnN a t) else 0 := by
  simp only [split, ContinuousLinearMap.comp_apply, MCad.segment_apply, MCad.retime_apply,
    max_eq_left (inv_nonneg.mpr (good.factor_pos a).le), IV.Age.Clock.dnN_eq]

lemma place_apply (a : ℕ) (f : MCad X) (t) :
    place a f t = if t ∈ window a then f (upN a t) else 0 := by
  simp only [place, window, IV.Age.Clock.window, ContinuousLinearMap.comp_apply,
    MCad.segment_apply, MCad.retime_apply, max_eq_left (good.factor_pos a).le,
    good.upN_eq]
  rw [mul_sub, sub_eq_neg_add]

lemma join_apply (f : Fin w → MCad X) (a : Fin w) {t} (ht : t ∈ window a) :
    join f t = f a (upN a t) := by
  rw [← MCad.eval_apply, join_eq, map_sum,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _), MCad.eval_apply, place_apply, ite_eq_left ht]
  intro b _ hb
  rw [MCad.eval_apply, place_apply]
  exact ite_eq_right (fun ht' => hb (Fin.ext (good.unique ht' ht)))

lemma join_dn (f : Fin w → MCad X) (a : Fin w) {t} (ht : t ∈ Ico 0 1) :
    join f (dnN a t) = f a t := by
  rw [join_apply f a ((good.dnN_window _ _).mpr ht)]
  simp only [good.upN_dnN]

lemma join_zero (f : Fin w → MCad X) {t} (ht : t ∉ Ico 0 (start w)) :
    join f t = 0 := by
  rw [← MCad.eval_apply, join_eq, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [MCad.eval_apply, place_apply, ite_eq_right (fun e => ht (good.window_prefix a.isLt e))]

lemma split_window (a : ℕ) (f : MCad X) {t} (ht : t ∈ window a) :
    split a f (upN a t) = f t := by
  rw [split_apply, ite_eq_left ((good.upN_unit _ _).mpr ht)]
  simp only [good.dnN_upN]

lemma split_eqOn (f : MCad X) : EqOn f (split 0 f) (Ico 0 1) :=
  fun _ ht => by rw [split_apply, ite_eq_left ht]; rfl

lemma place_split (a : ℕ) (f : MCad X) :
    place a (split a f) = MCad.segment (start a) (start (a + 1)) f :=
  MCad.ext fun t => by
    rw [place_apply, MCad.segment_apply]
    exact if_ctx_congr Iff.rfl (split_window a f) (fun _ => rfl)

lemma join_split (f : MCad X) :
    join (w := w) (fun a => split a f) = MCad.segment 0 (start w) f :=
  MCad.ext fun t => by
    rw [MCad.segment_apply]
    split
    · rename_i h
      obtain ⟨a, ha⟩ := IV.Age.Clock.exists_window _ h
      rw [join_apply _ a ha, split_window _ _ ha]
    · exact join_zero _ ‹_›

lemma split_zero (f : MCad X) : split 0 f = MCad.segment 0 1 f :=
  MCad.ext fun _ => by rw [split_apply, MCad.segment_apply]; rfl

end StableCascade.Age

/-! ## Column criterion interface -/

namespace StableCascade.Ball
open Analysis.AsymptoticField RegularStages Set

/-- Zero up to time s (excluding s). -/
def Quiet {X : Type} [Zero X] (s : Hyper ℝ) (f : Hyper ℝ → X) : Prop :=
  ∀ t ∈ Ico 0 s, f t = 0

section
open MCad
variable [Scale] {t : Hyper ℝ} {d d' : MCad 𝓡}

lemma ii_epoch_congr (h : EqOn d d' (Ico 0 1)) (ht : t ∈ Icc 0 1) :
    ii 0 t.col d = ii 0 t.col d' := by
  rw [← Hyper.col_zero]
  apply ii_congr_hyper Hyper.slow_zero.moderate (Hyper.slow_one.moderate.of_le ht.1 ht.2)
  rw [uIoo_of_le ht.1]
  exact fun _ hs => h ⟨hs.1.le, hs.2.trans_le ht.2⟩

lemma ii_epoch_zero (h : Quiet 1 d) (ht : t ∈ Icc 0 1) : ii 0 t.col d = 0 :=
  (ii_epoch_congr (d' := 0) (fun _ hs => (h _ hs).trans (MCad.zero_apply _).symm) ht).trans
    (map_zero _)

end

variable [Scale] [Params]

/-- Unit allowance with peaks on ancestors' tag locations. -/
abbrev kHeight (t : Hyper ℝ) := height maskK t.col

lemma kHeight_one (t) : 1 ≤ kHeight t := one_le_height ..

/-- Tests for the insertion price in weighted coordinates. No restrictions
on the portion of the field later than the test interval. -/
def Sun [Tests.Weight] (k : Tests.H) : Prop :=
  Quiet Tests.left k ∧ ∀ t ∈ Tests.I, Tests.G t * ‖k t‖ ≤ kHeight t

end StableCascade.Ball

namespace StableCascade.Tests
open Analysis.AsymptoticField

variable [Scale] [p : Params] [Width] [Weight] [Instrument]

/-- Charges against primitive, and (when the trial field has the
weighted bound with peaks) even a bound on the embedded extract. -/
class Meter : Prop where
  thin (k : H) {C} : MCad.IILe 0 1 k C → ‖extract k‖ ≤ Real.exp (p.B 548) * C
  weighted {k : H} : Ball.Sun k → ‖embed (extract k)‖ ≤ Real.exp (p.B 548)

end StableCascade.Tests

namespace StableCascade.Ball

open Analysis.AsymptoticField RegularStages Age Budget MCad Set
open scoped FastCol DelayedFeedback.FastGL
open PressureLaw (cost)

section Interface
variable [Scale] [p : Params] [Width] [Width.Poly]

/-- A GL row.

* `x`, `u`: clamp coordinate, actuator input.
* `k`: field in own time.
* `j`, `d`, `w`: singular field and clock ports (rate, warp), in child time.
* `b`: packet input.

`Output` fields dual: k in child time; j, d, w in own time.
-/
abbrev Case (B : VS) := (setup B).V × (setup B).Z

variable {B : VS}

namespace Case
variable (c : Case B)

def x : Tests.X := c.1.1
def u : Tests.U := c.1.2
def k : Tests.H := Age.join c.2.1
def j : Tests.H := Age.join fun a => (c.2.2.1 a).1
def d : MCad 𝓡 := Age.join fun a => (c.2.2.1 a).2.1
def w : MCad 𝓡 := Age.join fun a => (c.2.2.1 a).2.2
def b : B.X := c.2.2.2

end Case

/-- Full output histories of the slot. -/
structure Output where
  k : Tests.H
  j : Tests.H
  d : MCad 𝓡
  w : MCad 𝓡

/-- The six types of columns in the ordinary estimate. -/
inductive Kind
| X
| U
| K
| J (a : edge)
| R
| B
deriving DecidableEq

/-- Sharp input conditions by column. `D` the packet allowance. -/
structure Column (D : ℝ) (c : Case B) (l : Kind) : Prop where
  x : ‖c.x‖ ≤ 1
  u : ‖c.u‖ ≤ 1
  k : ∀ t, ‖c.k t‖ ≤ height maskK t.col
  j : ∀ t, ‖c.j t‖ ≤ height maskJ t.col
  d : ‖c.d‖ ≤ 1
  w : ‖c.w‖ ≤ 1
  b : ‖c.b‖ ≤ D
  prim : IILe 0 last c.k (PressureLaw.cost 566)⁻¹
  x0 : l ≠ .X → c.x = 0
  u0 : l ≠ .U → c.u = 0
  k0 : l ≠ .K → c.k = 0
  j0 : (∀ a, l ≠ .J a) → c.j = 0
  window {a} : l = .J a → ∀ t, t ∉ window a.val → c.j t = 0
  d0 : l ≠ .R → c.d = 0
  w0 : l ≠ .R → c.w = 0
  b0 : l ≠ .B → c.b = 0

/-- Weight-sensitive tests. -/
def Special [Tests.Weight] (D : ℝ) (c : Case B) : Prop :=
  Column D c .X ∨ Column D c .U ∨
    c.x = 0 ∧ c.u = 0 ∧ Sun c.k ∧ c.j = 0 ∧ c.d = 0 ∧ c.w = 0 ∧ c.b = 0

/-- Coarse inputs sufficient to test the packet row (and elsewhere). -/
structure Mega (D : ℝ) (c : Case B) : Prop where
  x : ‖c.x‖ ≤ PressureLaw.cost 575
  u : ‖c.u‖ ≤ PressureLaw.cost 575
  k : ∀ t, ‖c.k t‖ ≤ PressureLaw.cost 575 * height maskK t.col
  j : ∀ t, ‖c.j t‖ ≤ PressureLaw.cost 575 * height maskJ t.col
  d : ‖c.d‖ ≤ PressureLaw.cost 575
  w : ‖c.w‖ ≤ PressureLaw.cost 575
  b : ‖c.b‖ ≤ PressureLaw.cost 575 * D
  prim : IILe 0 last c.k (PressureLaw.cost 575)

abbrev price := PressureLaw.cost 565
abbrev tiny := (PressureLaw.cost 580)⁻¹
abbrev gain := Real.exp (-0.1 * HarmonicTransfer.Ex.N)
abbrev rad (s : ℝ) := Real.exp (s * p.B 568)

def Kind.kFee : Kind → ℝ
| .X | .U | .R => price
| .K => gain
| .J _ | .B => tiny

def Kind.jFee : Kind → ℝ
| .J a => if p.K 569 ≤ a.val then gain else price
| _ => price

/-- Bound on inconsistency of warp with its rate, on the first epoch. -/
def Warp (d w : MCad 𝓡) (A : ℝ) : Prop :=
  ∀ t ∈ Ico 0 1, ‖w t - ii 0 t.col d‖ ≤ A

/-- Ordinary output goals. -/
structure Fee [Tests.Instrument] (c : Case B) (o : Output) (l : Kind) : Prop where
  k : ∀ t ∈ life, ‖o.k t‖ ≤ l.kFee * height maskK t.col
  j : ∀ t ∈ life, ‖o.j t‖ ≤ l.jFee * height maskJ t.col
  prim : l ≠ .R → IILe 0 last (o.k - Tests.beta c.u) tiny
  warp : l = .R → Warp c.d c.w (rad (-18)) → IILe 0 1 o.k (rad (-16))

/-- Goals on the special tests. -/
def Bright [Tests.Weight] (j : Tests.H) : Prop :=
  Quiet Tests.left j ∧ ∀ t ∈ Tests.I, Tests.G t * ‖j t‖ ≤ price

/-- The clock row goals. -/
structure Rate (c : Case B) (o : Output) : Prop where
  first {A : ℝ} : IILe 0 1 c.k A → ∀ t ∈ Ico 0 1, ‖o.d t‖ ≤ price * A
  next {A : ℝ} : IILe 0 1 c.k A →
    ∀ t ∈ life, ‖o.d (dn t)‖ ≤ max (price * A) ‖c.d t‖
  motion : ∀ t ∈ life, o.w t = ii 0 t.col o.d
  quiet : Quiet Tests.left c.k → Quiet 1 o.d

abbrev delivery : Hyper ℝ := 0.055

section
variable [Tests.Instrument]

/-- Regularity, realization of orders, and causality cuts.
Needed for both sharp and perturbed slots. -/
structure Stamp (P : DelayedFeedback.Plant (setup B)) (ord : Case B → Output) : Prop where
  ni : NearlyInternal P.dyn
  extract : P.extract = Tests.extract
  embed : P.embed = Tests.embed
  realize (c : Case B) (a : edge) :
    (P.dyn c).1 a = Age.split a (ord c).k ∧
    (P.dyn c).2.1 a = (Age.split a (ord c).j, Age.split a (ord c).d, Age.split a (ord c).w)
  cut (c : Case B) (s : Hyper ℝ) :
    s ∈ Icc 0 last → c.x = 0 → c.u = 0 → c.b = 0 → Quiet (dn s) c.k →
    Quiet s c.j → Quiet s c.d → Quiet s c.w →
    Quiet s (ord c).k ∧ Quiet (dn s) (ord c).j ∧
      Quiet (dn s) (ord c).d ∧ Quiet (dn s) (ord c).w ∧ (P.dyn c).2.2 = 0
  delay (c : Case B) :
    c.b = 0 → Quiet delivery c.k →
    Quiet delivery (ord c).j ∧ Quiet delivery (ord c).d ∧ Quiet delivery (ord c).w

/-- Sensor requirements. -/
structure Sense (T : DelayedFeedback.Sensor (setup B)) : Prop where
  ni : NearlyInternal T
  norm : ‖T‖ ≤ fee 931
  delay (k : Tests.H) : Quiet delivery k → T (k, 0) = 0

/-- Sharp estimates at a reference slot. -/
structure Sharp [Tests.Weight] (D : ℝ) (P : DelayedFeedback.Plant (setup B))
    (ord : Case B → Output) : Prop where
  purse : D ∈ Icc 1 (fee 930)
  rate (c : Case B) : Rate c (ord c)
  porch (c : Case B) : Mega D c → ‖(P.dyn c).2.2‖ ≤ D
  column (c : Case B) (l : Kind) : Column D c l → Fee c (ord c) l
  special (c : Case B) : Special D c → Bright (ord c).j

/-- Conclusion: clamp with ball weights providing access, and
Open for any eligible sensor. -/
structure Ready (D : ℝ) (P : DelayedFeedback.Plant (setup B)) : Prop where
  clamp : ∃ h : DelayedFeedback.Clamp glp P, ∀ c : Case B, ‖c.1‖ ≤ 1 → h.ball c.2 → Mega D c
  opened (T : DelayedFeedback.Sensor (setup B)) : Sense T → DelayedFeedback.Open glp P T

end

/-- Cost in superposing columns to Mega. -/
abbrev boost := cpowN (p.B 577)

/-! ### First consequences -/

lemma Case.k_first (c : Case B) (t : Hyper ℝ) (ht : t ∈ Ico 0 1) :
    c.k t = MCad.apply (X := Col FrameRegistration.HighJet) (c.2.1 0) t :=
  join_dn (X := Col FrameRegistration.HighJet) c.2.1 0 ht

section
variable {c : Case B} {D : ℝ} {l : Kind} [HarmonicTransfer.FarApart]

lemma Column.mega (h : Column D c l) : Mega D c := by
  have hp : 1 ≤ PressureLaw.cost 575 := by trop []
  exact ⟨h.x.trans hp, h.u.trans hp,
    fun t => (h.k t).trans (le_mul_of_one_le_left (height_pos ..).le hp),
    fun t => (h.j t).trans (le_mul_of_one_le_left (height_pos ..).le hp),
    h.d.trans hp, h.w.trans hp, h.b.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h.b) hp),
    h.prim.mono (by trop [])⟩

end

variable [Tests.Instrument] [Tests.Weight] [Tests.Meter]

omit [Width.Poly] in
lemma extract_congr {k k' : Tests.H} (he : EqOn k k' (Ico 0 1)) :
    Tests.extract k = Tests.extract k' := by
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  apply le_trans (Tests.Meter.thin (C := 0) _ ?_) (mul_zero _).le
  apply (IILe.zero le_rfl).congr Hyper.slow_zero.moderate Hyper.slow_one.moderate
  rw [uIoo_of_le zero_le_one]
  intro t ht
  rw [MCad.zero_apply, MCad.sub_apply, he ⟨ht.1.le, ht.2⟩, sub_self]

lemma extract_k (c : Case B) :
    Tests.extract c.k = Tests.extract (c.2.1 0) :=
  extract_congr fun t => c.k_first t

end Interface

/-! ## Linear utilities

To jointly stitch the port payload; for further work with actual
fixtures, not needed for the abstract column criterion.
-/

variable [Scale]

/-- A nonexpanding NI linear stage. -/
structure Wire (A B : VS) where
  run : A.X →L[𝓡] B.X
  ni : NearlyInternal run
  bound (x) : ‖run x‖ ≤ ‖x‖

namespace Wire
variable {A B C : VS}

lemma norm_le (f : Wire A B) : ‖f.run‖ ≤ 1 :=
  f.run.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact f.bound x

def ofNorm (f : A.X →L[𝓡] B.X) (h : NearlyInternal f) (b : ‖f‖ ≤ 1) : Wire A B :=
  ⟨f, h, fun x => (f.le_of_opNorm_le b x).trans_eq (one_mul _)⟩

def id : Wire A A :=
  ⟨.id .., .id, fun _ => le_rfl⟩

def comp (f : Wire B C) (g : Wire A B) : Wire A C :=
  ⟨f.run.comp g.run, f.ni.after g.ni, fun _ => (f.bound _).trans (g.bound _)⟩

def fst : Wire (A ×ₚ B) A :=
  ⟨.fst .., NearlyInternalOn.id.fst, fun _ => le_max_left ..⟩

def snd : Wire (A ×ₚ B) B :=
  ⟨.snd .., NearlyInternalOn.id.snd, fun _ => le_max_right ..⟩

def pair (f : Wire A B) (g : Wire A C) : Wire A (B ×ₚ C) :=
  ⟨f.run.prod g.run, f.ni.prod g.ni, fun x => max_le (f.bound x) (g.bound x)⟩

def prodMap {D : VS} (f : Wire A B) (g : Wire C D) : Wire (A ×ₚ C) (B ×ₚ D) :=
  (f.comp fst).pair (g.comp snd)

variable {ι : Type} [Fintype ι]

@[implicit_reducible] def list (ι : Type) [Fintype ι] (A : VS) := VS.of (ι → A.X)

def proj (i : ι) : Wire (list ι A) A :=
  ⟨.proj i, .eval i, fun x => norm_le_pi_norm x i⟩

def pi (f : ι → Wire A B) : Wire A (list ι B) :=
  ⟨.pi fun i => (f i).run, .pi fun i => (f i).ni, fun x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (f i).bound x⟩

def map (f : Wire A B) : Wire (list ι A) (list ι B) :=
  pi fun i => f.comp (proj i)

def joinProd (f : Wire (list ι A) A) (g : Wire (list ι B) B) :
    Wire (list ι (A ×ₚ B)) (A ×ₚ B) :=
  (f.comp fst.map).pair (g.comp snd.map)

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def split (a : ℕ) : Wire (VS.of (CCad E)) (VS.of (CCad E)) :=
  ofNorm _ (ni_split (X := Col E) a) (norm_split (X := Col E) a)

def join (w : ℕ) : Wire (list (Fin w) (VS.of (CCad E))) (VS.of (CCad E)) :=
  ofNorm (Age.join (X := Col E) (w := w)) ni_join norm_join

end

variable [Params]

abbrev bundleVS (B : VS) := KPort ×ₚ JPort ×ₚ B
abbrev stateVS (B : VS) := list edge KPort ×ₚ list edge JPort ×ₚ B

def gather (B : VS) : Wire (stateVS B) (bundleVS B) :=
  let k := join FrameRegistration.HighJet (width + 1)
  let r := join ℝ (width + 1)
  k.prodMap ((k.joinProd (r.joinProd r)).prodMap id)

def dispatch (B : VS) : Wire (bundleVS B) (stateVS B) :=
  let k := split FrameRegistration.HighJet
  let r := split ℝ
  (pi fun (a : edge) => k a).prodMap
    ((pi fun (a : edge) => (k a).prodMap ((r a).prodMap (r a))).prodMap id)

end Wire

variable [Params] [Width] [Width.Poly] {B : VS}

abbrev Bundle (B : VS) := (Wire.bundleVS B).X

/-- Stitch ports from edges. -/
def gather (B : VS) : (setup B).Z →L[𝓡] Bundle B := (Wire.gather B).run

/-- Split ports into edges. -/
def dispatch (B : VS) : Bundle B →L[𝓡] (setup B).Z := (Wire.dispatch B).run

lemma ni_gather (B : VS) : NearlyInternal (gather B) := (Wire.gather B).ni
lemma ni_dispatch (B : VS) : NearlyInternal (dispatch B) := (Wire.dispatch B).ni

lemma norm_gather (B : VS) : ‖gather B‖ ≤ 1 := (Wire.gather B).norm_le
lemma norm_dispatch (B : VS) : ‖dispatch B‖ ≤ 1 := (Wire.dispatch B).norm_le

lemma gather_apply (z : (setup B).Z) : gather B z =
    (Age.join (X := Col FrameRegistration.HighJet) z.1,
      (Age.join (X := Col FrameRegistration.HighJet) fun a => (z.2.1 a).1,
        Age.join (X := 𝓡) fun a => (z.2.1 a).2.1, Age.join (X := 𝓡) fun a => (z.2.1 a).2.2),
      z.2.2) :=
  rfl

lemma dispatch_apply (f : Bundle B) : dispatch B f =
    (fun (a : edge) => Age.split (X := Col FrameRegistration.HighJet) a f.1,
      fun (a : edge) => (Age.split (X := Col FrameRegistration.HighJet) a f.2.1.1,
        Age.split (X := 𝓡) a f.2.1.2.1, Age.split (X := 𝓡) a f.2.1.2.2),
      f.2.2) :=
  rfl

end StableCascade.Ball

end

end OAI.MathematicalPhysics.NavierStokes
