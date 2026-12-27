module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Precision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Stack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Interpreting section precision calculations in PropCat -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

open CategoryTheory BSD.Bound Wide BSD.Depth DSeq BSD.P3.Vol

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable {I : Type} {h : V → ℝ} {c : ℝ}
variable {u q r : I → ℝ} {X : I → XTide v C} {D : ∀ i, Playback (X i)}

abbrev Full (h : V → ℝ) (c : ℝ) (X : XTide v C) :=
  Divisible h (fun _ : Unit => 0) c (fun _ => X)

section

variable {X : XTide v C} {D : Playback X} {q r : ℝ}
variable (d : Full h c X) (m : Playback.Nice h D)

namespace Full

abbrev incl {a b} (ha : (X.X q).High a) (l : a ≤ b) :=
  (PActs.coreMap (((d.tame.here.frame (.const _ q)).obj.inc
    (.const ..) (.const ..) (fun _ => ha) (fun _ => l)).weight)).arrow

abbrev push (e : q ≤ r) {a} (hq : (X.X q).High a) (hr : (X.X r).High a) :=
  (PActs.coreMap (d.tame.here.alpha (.const ..) (.const ..) (fun _ => e) (.const ..)
    (fun _ => hq) (fun _ => hr)).weight).arrow

abbrev pull (e : q ≤ r) (s : Span X q r) :=
  (PActs.coreMap (f := s.divide (d.regular ()) e) (d.divide (.const ..) (.const ..) (fun _ => e) (s := fun _ => s)
    ⟨.const .., .const ..⟩)).arrow

lemma push_pull (e : q ≤ r) (s : Span X q r) (hq : (X.X q).High s.a) :
    d.push e hq s.lo ≫ d.pull e s = d.incl hq s.le :=
  ofLiteralEq ((coreMap_comp ..).trans (congrArg _ (s.alpha_divide (d.regular ()) e hq)))

end Full

namespace Playback.Nice

abbrev step (e : q ≤ r) (w : V) : (X.L q w).prop ⟶ (X.L r w).prop :=
  (m.αP e w).arrow

abbrev openAt (w : V) {a} (ha : (X.X q).High a) :=
  (((m.coord (.const _ q)).expand (.const _ (h w)) (.const ..) (fun _ => ha)).pacts ()
    ((D.atQ _).expand_drop ..)).arrow

end Playback.Nice

lemma Full.open_step (e : q ≤ r) (w : V) {a} (hq : (X.X q).High a)
    (hr : (X.X r).High a) :
    m.openAt w hq ≫ m.step e w = d.push e hq hr ≫ m.openAt w hr :=
  ofLiteralEq ((D.atQ q).expand_laurent ..)

lemma Full.incl_open (w : V) {a b} (ha : (X.X q).High a) (l : a ≤ b) :
    d.incl ha l ≫ m.openAt w (ha.mono l) = m.openAt w ha :=
  ofLiteralEq ((D.atQ q).inc_expand ..)

end

/-- Weight at precision `n/L`, i.e. minus that number. -/
abbrev fee (c r n : ℝ) := -n / budget c r

/-- Standing data and hypotheses for division across a step. -/
structure Round (h : V → ℝ) (c : ℝ) (u : I → ℝ)
    (D : ∀ i, Playback (X i)) (q r : I → ℝ) : Prop where
  d : Divisible h u c X
  good : Playback.Good h u D
  mq : Poly u q
  mr : Poly u r
  e : q ≤ r

namespace Round

variable (p : Round h c u D q r)

include p

lemma test {J : Type} {w : J → ℝ} (a : J → I) (ma : Poly w fun j => u (a j)) :
    Round h c w (fun j => D (a j)) (fun j => q (a j)) (fun j => r (a j)) :=
  ⟨p.d.reindex a ma, p.good.test a ma, ma.trans (p.mq.comp _), ma.trans (p.mr.comp _),
    fun _ => p.e _⟩

lemma pin (i : I) : Full h c (X i) := p.d.point i
lemma m (i : I) : Playback.Nice h (D i) := p.good.point i

abbrev step (i : I) := (p.m i).step (p.e i) v

variable {a : I → Pole V}

lemma push (ma : SmallPole h u a) (hq : High X q a) (hr : High X r a) :
    Costing u 0 (fun i => (p.pin i).push (p.e i) (hq i) (hr i)) :=
  Costing.core (p.d.tame.here.alpha p.mq p.mr p.e ma hq hr).weight

lemma enlarge (ma : SmallPole h u a) (hq : High X q a) :
    ∃ b, SmallPole h u b ∧ High X r b ∧ ∃ l : a ≤ b,
    Costing u 0 (fun i => (p.pin i).incl (hq i) (l i)) :=
  let t := p.d.tame.here
  have mb := ma.raiseTo (t.frame p.mr).obj.ceil (v := fun _ => v) (.const ..)
  ⟨_, mb, fun _ => raiseTo_deg .., fun _ => (raiseTo_bump ..).le,
    Costing.core ((t.frame p.mq).obj.inc ma mb hq _).weight⟩

lemma stepPrice :
    PWt u (fun i => label c (r i)) 0 (fun i => (p.step i).mat) :=
  (p.good.α p.mq p.mr p.e (.const ..)).pwt_drop_K (.const _ 0) _ (regular p.mr c)
    (fun i => by rw [mul_zero]; exact (D i).α_drop ..)

lemma openAt {t} (mt : Poly u t) (w : V) (ma : SmallPole h u a)
    (ha : High X t a) :
    Costing u 0 (fun i => (p.m i).openAt w (ha i)) :=
  Costing.of_drop ((p.good.coord mt).expand (.const ..) ma ha)
    ((ma.eval (fun _ => w)).add (.const _ 1)) (fun _ => Coords.expand_drop ..)

lemma fee_moderate {n} (mn : Moderate u n) :
    Moderate u (fun i => fee c (r i) (n i)) :=
  (mn.neg.mul (regular p.mr c).invK).congr fun _ => (div_eq_mul_inv ..).symm

variable {s : ∀ i, Span (X i) (q i) (r i)} (ms : Span.Small h u s)

abbrev mark (i : I) (w : V) (s : Span (X i) (q i) (r i)) :=
  (p.pin i).pull (p.e i) s ≫ (p.m i).openAt w s.hi

lemma castOut (ma : SmallPole h u a) (ha : High X r a)
    {n : I → ℕ} (mn : Moderate u fun i => n i) :
    Span.Small h u (fun i => Span.castOut (X i) (q i) (r i) (ha i) (n i)) :=
  ⟨ma, p.d.rise p.mq p.mr ma mn⟩

include ms

lemma markPrice (w : V) : Costing u 0 (fun i => p.mark i w (s i)) :=
  (Costing.core (p.d.divide p.mq p.mr p.e ms)).post (p.openAt p.mq w ms.b _)

lemma mark_step {n : I → ℝ} (width : ∀ i, n i ≤ (s i).length) (w : V) :
    Approximates u (fun i => fee c (r i) (n i))
      (fun i => p.mark i w (s i) ≫ (p.m i).step (p.e i) w)
      (fun i => (p.m i).openAt w (s i).lo) := by
  have h : Approximates u (fun i => fee c (r i) (n i))
      (fun i => (p.pin i).pull (p.e i) (s i) ≫ (p.pin i).push (p.e i) (s i).hi (s i).high)
      (fun i => (p.pin i).incl (s i).lo (s i).le) := by
    apply Costing.core
    refine ((p.d.divide_alpha p.mq p.mr p.e ms).weight.of_le ?_).congr fun i => ?_
    · intro i
      exact div_le_div_of_nonneg_right (neg_le_neg (width i)) (budget_pos ..).le
    · change _ = ((p.pin i).pull (p.e i) (s i) ≫ (p.pin i).push _ _ _) () () - _
      rw [PropCat.comp_core_apply]
      rfl
  simp only [mark, Category.assoc]
  refine (h.post (p.openAt p.mr w ms.b (fun i => (s i).high))).cost.congr fun i => ?_
  rw [Category.assoc, ← Full.open_step, Full.incl_open]

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
