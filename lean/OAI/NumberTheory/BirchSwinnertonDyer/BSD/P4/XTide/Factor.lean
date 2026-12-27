module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ProbeTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

/-!
# Divisible systems and precision division on sections
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open BSD.P3.Vol BSD.Depth
variable [CostCat C] {I J : Type} {h : V → ℝ} {u : I → ℝ} {c : ℝ}

structure Divisible (h : V → ℝ) (u : I → ℝ) (c : ℝ) (X : I → XTide v C) : Prop where
  regular : ∀ i, (X i).Regular
  tame : Tame (tameSys C) h u X
  band : FlexBand (tameSys C) h u regular
  charge : Charge h u c X

variable {X : I → XTide v C}

namespace Divisible

variable (D : Divisible h u c X)
include D

theorem reindex (s : J → I) {w} (e : Poly w (fun j => u (s j))) :
    Divisible h w c (fun j => X (s j)) :=
  ⟨fun _ => D.regular _,(D.tame.reindex s).mono e,(D.band.reindex s).mono e,
    (D.charge.reindex s).mono e⟩

theorem point (i : I) : Divisible h (fun _ : Unit => 0) c (fun _ => X i) :=
  D.reindex (fun _ => i) (.const ..)


variable {q r : I → ℝ}

theorem annihilate (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r) {a b}
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : High X r a) (hb : High X q b) (hab : a ≤ b)
    {K : I → C} {f : ∀ i, ((X i).X (r i)).E (b i) ⟶ K i}
    (mf : Weight u 0 f)
    (z : ∀ i, (X i).alpha (hqr i) (hb i) ((ha i).mono (hab i)) ≫ f i = 0) :
    Weight u (fun i => -(b i v - a i v) / budget c (r i))
      (fun i => ((X i).X _).inc (ha i) (hab i) ≫ f i) := by
  obtain ⟨g,mg⟩ := D.charge.here mq mr hqr ma mb ha hb hab
  exact ((mg.comp mf).of_le (by simp)).congr (by intro i; simp [z])

end Divisible

theorem budget_one (c r) : 1 ≤ budget c r := le_max_left ..

theorem budget_pos (c r) : 0 < budget c r := zero_lt_one.trans_le (budget_one ..)

theorem budget_rate {r s} (mr : Poly u r) (ms : Moderate u s) (c) :
    Read.Rate u s (fun i => budget c (r i)) :=
  ⟨ms,(Moderate.const ..).max ((Moderate.const ..).mul mr.exp),fun _ => budget_pos ..⟩


abbrev label (c r : ℝ) := Label.single 0 (budget c r) (budget_pos ..)

theorem regular {r} (mr : Poly u r) (c) : Regular u (fun i => label c (r i)) := by
  refine ⟨.const _ 0,.const _ 0,
    (budget_rate mr (.const _ 0) c).scale.ell.of_le' (fun i => ?_)⟩
  change |Real.log (budget c (r i))| ≤ _
  rw [abs_of_nonneg (Real.log_nonneg (budget_one ..))]
  exact Real.log_le_log (budget_pos ..)
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))


section Path
omit [CostCat C]

/-- Raise the pole at the archimedean place by n plus deficit. -/
def rise (X : XTide v C) (q r : ℝ) (a : Pole V) (n : ℕ) : Pole V :=
  a + Finsupp.single v (n + max ((X.X q).ceil - (X.X r).ceil) 0)


variable (X : XTide v C) (q r : ℝ) (a : Pole V) (n : ℕ)

theorem rise_high (ha : (X.X r).High a) : (X.X q).High (X.rise q r a n) := by
  unfold Data.High rise
  rw [deg_add,deg_single]
  have := le_max_left ((X.X q).ceil - (X.X r).ceil) 0
  unfold Data.High at ha
  linarith

theorem le_rise : a ≤ X.rise q r a n := by
  apply le_add_of_nonneg_right
  exact Finsupp.single_nonneg.mpr (by positivity)

theorem bump_rise : Bump v a (X.rise q r a n) :=
  ⟨X.le_rise q r a n,by intro w hw; simp [rise,hw]⟩

theorem rise_v : (n : ℝ) ≤ X.rise q r a n v - a v := by simp [rise]

end Path

namespace Divisible

theorem rise (D : Divisible h u c X) {q r} (mq : Poly u q) (mr : Poly u r)
    {a} (ma : SmallPole h u a) {n : I → ℕ} (mn : Moderate u (fun i => n i)) :
    SmallPole h u (fun i => (X i).rise (q i) (r i) (a i) (n i)) :=
  ma.add (.single (.const ..) (mn.add
    (((D.tame.here.frame mq).obj.ceil.sub (D.tame.here.frame mr).obj.ceil).max (.const ..))))


end Divisible

/-! ### Representatives of section division at varying precision -/

/-- Agreement up to a given weight (typically a negative precision). -/
def Accord {A B : I → C} (u w : I → ℝ) (f g : ∀ i, A i ⟶ B i) : Prop :=
  Weight u w (fun i => f i - g i)

namespace Accord

variable {A B K : I → C} {w : I → ℝ} {f g k : ∀ i, A i ⟶ B i}

lemma weight (p : Accord u w f g) : Weight u w (fun i => f i - g i) := p

lemma symm (p : Accord u w f g) : Accord u w g f :=
  p.weight.neg.congr (fun _ => neg_sub ..)

lemma trans (p : Accord u w f g) (q : Accord u w g k) : Accord u w f k :=
  (p.weight.add q.weight).congr (fun _ => sub_add_sub_cancel ..)

lemma pre {e : ∀ i, K i ⟶ A i} (p : Accord u w f g) (h : Weight u 0 e) :
    Accord u w (fun i => e i ≫ f i) (fun i => e i ≫ g i) := by
  simpa [Accord] using h.comp p.weight

lemma post {e : ∀ i, B i ⟶ K i} (p : Accord u w f g) (h : Weight u 0 e) :
    Accord u w (fun i => f i ≫ e i) (fun i => g i ≫ e i) := by
  simpa [Accord] using p.weight.comp h

end Accord

section
omit [CostCat C]

/-- A pole increase from high-for-`r` to high-for-both. -/
structure Span (X : XTide v C) (q r : ℝ) where
  a : Pole V
  b : Pole V
  lo : (X.X r).High a
  hi : (X.X q).High b
  le : a ≤ b

namespace Span

variable {X : XTide v C} {q r : ℝ} (s : Span X q r) (R : X.Regular) (e : q ≤ r)

lemma high : (X.X r).High s.b := s.lo.mono s.le

abbrev length := s.b v - s.a v

/-- Representative of section division, at precision `length / budget`. -/
def divide : (X.X r).E s.a ⟶ (X.X q).E s.b :=
  (X.X r).inc s.lo s.le ≫ (X.probe R e s.hi s.high).retraction

lemma alpha_divide (h : (X.X q).High s.a) :
    X.alpha e h s.lo ≫ s.divide R e = (X.X q).inc h s.le := by
  rw [divide, ← Tide.inc_alpha_assoc, SplitMono.id, Category.comp_id]

/-- Canonical span with specified increase at infinity.
Raise further at a finite place if necessary. -/
abbrev shoot (X : XTide v C) (q r : ℝ) {a} (ha : (X.X r).High a)
    (x : ℝ) (hx : 0 ≤ x) : Span X q r :=
  ⟨a,raiseTo (X.X q).ceil (a + Finsupp.single v x) (other v),ha,raiseTo_deg ..,
    (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hx)).trans (raiseTo_bump ..).le⟩

lemma shoot_length {a} (ha : (X.X r).High a) {x} (hx) :
    (shoot X q r ha x hx).length = x := by
  change raiseTo _ _ _ v - _ = _
  rw [← (raiseTo_bump ..).away (other_ne v).symm]
  simp

/-- Pure increase at infinity, by at least n. -/
abbrev castOut (X : XTide v C) (q r : ℝ) {a} (ha : (X.X r).High a)
    (n : ℕ) : Span X q r :=
  ⟨a,X.rise q r a n,ha,X.rise_high _ _ _ _ ha,X.le_rise _ _ _ _⟩

end Span
end

variable {q r : I → ℝ}

structure Span.Small (h : V → ℝ) (u : I → ℝ)
    (s : ∀ i, Span (X i) (q i) (r i)) : Prop where
  a : SmallPole h u (fun i => (s i).a)
  b : SmallPole h u (fun i => (s i).b)

namespace Divisible

variable (D : Divisible h u c X) (mq : Poly u q) (mr : Poly u r) (e : q ≤ r)
  {s : ∀ i, Span (X i) (q i) (r i)} (ms : Span.Small h u s)

include D mq

lemma shoot {a} (ma : SmallPole h u a) (ha : High X r a) {x}
    (mx : Moderate u x) (hx : 0 ≤ x) :
    Span.Small h u (fun i => Span.shoot (X i) (q i) (r i) (ha i) (x i) (hx i)) :=
  ⟨ma,(ma.add (.single (.const ..) mx)).raiseTo (D.tame.here.frame mq).obj.ceil (.const ..)⟩

include mr ms

lemma divide : Weight u 0 (fun i => (s i).divide (D.regular i) (e i)) :=
  ((D.tame.here.frame mr).obj.inc ms.a ms.b _ _).comp
    (FlexBandTest.probe D.band.here D.tame.here mq mr e ms.b _ _)

/-- The defining identity modulo weight `-length/budget`. -/
lemma divide_alpha :
    Accord u (fun i => -(s i).length / budget c (r i))
      (fun i => (s i).divide (D.regular i) (e i) ≫
        (X i).alpha (e i) (s i).hi (s i).high)
      (fun i => ((X i).X _).inc (s i).lo (s i).le) := by
  have hi i := (s i).hi
  have hr i := (s i).high
  have p := FlexBandTest.probe D.band.here D.tame.here mq mr e ms.b hi hr
  have err := (p.comp (D.tame.here.alpha mq mr e ms.b hi hr)).sub
    (((D.tame.here.frame mr).obj.E ms.b hr).id)
  simpa [Accord, Span.divide] using D.annihilate mq mr e ms.a ms.b (fun i => (s i).lo)
    hi (fun i => (s i).le) err.weight (by simp)

/-- Comparison with division preceded by an increase at the output:
after inclusion to a common high chamber the representative is determined
via retracting alpha there. -/
lemma transport {b} (mb : SmallPole h u b) (le : ∀ i, (s i).b ≤ b i) :
    Accord u (fun i => -(s i).length / budget c (r i))
      (fun i => (s i).divide (D.regular i) (e i) ≫
        ((X i).X _).inc (s i).hi (le i))
      (fun i => ((X i).X _).inc (s i).lo ((s i).le.trans (le i)) ≫
        ((X i).probe (D.regular i) (e i) ((s i).hi.mono (le i))
          ((s i).high.mono (le i))).retraction) := by
  have t := ((D.tame.here.frame mr).obj.inc ms.b mb (fun i => (s i).high) le).comp
    (FlexBandTest.probe D.band.here D.tame.here mq mr e mb (fun i => (s i).hi.mono (le i))
      (fun i => (s i).high.mono (le i)))
  simpa only [Category.assoc, ← Tide.inc_alpha_assoc, SplitMono.id, Category.comp_id,
    Data.inc_inc_assoc] using (D.divide_alpha mq mr e ms).post t.weight

end Divisible
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
