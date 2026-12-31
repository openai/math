module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit.MainEarn

/-!
# Transfer experiment

Take all source-destination pairs related by the prime, except require
source and midpoint in core; destination arbitrary measurable subset.
PNT gives a pointwise marginal bound, with small errors for core restrictions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set MeasureTheory
open scoped Classical

variable {P : Type} {i : Input P} (u : Kit i)

def sourceWidth (d : Bool) := if d then u.e else 1

/-- Width bound, including zero for rim. -/
def Thin (r : Tag) (E : Set ℝ) (w : ℝ) :=
  (0 ≤ w ∧ ∃ a, u.span r ∩ E ⊆ Icc a (a+w)) ∨
  (w = 0 ∧ u.span r ∩ E ⊆ u.s.rim)

def transferPay (d : Bool) (r : Tag) (E : Set ℝ) (A w : ℝ) (i : Tag) (x : ℝ) :=
  if i = r then
    if x ∈ E then A*(u.sourceWidth d - 2*u.e^4) else 0
  else if i = src d ∧ (d = true → x ∈ u.s.core) then
    -(loss u.e * A * (w + 2*u.e^4))
  else 0

def transferAxis (_ : Bar) (p : P) :=
  -(u.ν p * (20*u.e^5*u.r p))

def Pair (d : Bool) (r : Tag) (E : Set ℝ) (p : P) (x y : ℝ) :=
  0 < u.r p ∧ x ∈ u.span (src d) ∩ u.s.core ∧ y ∈ u.span r ∩ E ∧ (x+y)/2 ∈ u.s.core

/-- From source to destination. -/
def go (d : Bool) (x q : ℝ) := if d then x+2*q else x-2*q

def transferClip (d : Bool) (r : Tag) (E : Set ℝ) (A : ℝ) (p : P) : Clip Tag Bar where
  move := bridge d r
  region := {x | u.Pair d r E p (if d then x else x+2*u.q p) (if d then x+2*u.q p else x)}
  ask := u.post d A p

def transferRun (d : Bool) (r : Tag) (E : Set ℝ) (A : ℝ) : Run P Tag Bar Unit :=
  ⟨u.ν, fun p _ => u.transferClip d r E A p⟩

variable {u} {d : Bool} {r : Tag} {E : Set ℝ} {A w : ℝ}

private lemma expands_go (d x) : Scale.Expands (go d x) := by
  intro a b
  have e : go d x a - go d x b = (if d then 2 else -2)*(a-b) := by
    unfold go; split <;> ring
  rw [e, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by split <;> norm_num)

private lemma expands_mid (d x) :
    Scale.Expands (fun q => (go d x q + x)/2) := by
  intro a b
  have e : (go d x a + x)/2 - (go d x b + x)/2 =
      (if d then 1 else -1)*(a-b) := by unfold go; split <;> ring
  rw [e, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by split <;> norm_num)

private lemma clip_meas (hE : MeasurableSet E) (p : P) :
    MeasurableSet (u.transferClip d r E A p).region := by
  have hm {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {x | u.Pair d r E p (f x) (g x)} := by
    have hx := measurableSet_Ico (a := lo (src d)) (b := u.top (src d))
    have hy := measurableSet_Ico (a := lo r) (b := u.top r)
    have hc := u.s.measurableSet_core
    have he : MeasurableSet { _x : ℝ | 0 < u.r p } := by by_cases h : 0 < u.r p <;> simp [h]
    exact he.inter (((hx.inter hc).preimage hf).inter
      (((hy.inter hE).preimage hg).inter (hc.preimage ((hf.add hg).div_const 2))))
  apply hm <;> cases d <;> simp <;> fun_prop

private def marginal (u : Kit i) (d : Bool) (r : Tag) (E : Set ℝ) (A : ℝ)
    (p : P) (i : Tag) (x : ℝ) :=
  if i = r then
    if u.Pair d r E p (go (!d) x (u.q p)) x then 2*A*u.r p else 0
  else if i = src d then
    if u.Pair d r E p x (go d x (u.q p)) then -(loss u.e * (2*A*u.r p)) else 0
  else 0

private lemma marginal_eq (dest : Dest d r) (i x) :
    (u.transferRun d r E A).band u.g i x =
      ∑ p ∈ u.D, u.ν p * marginal u d r E A p i x := by
  refine Finset.sum_congr rfl fun p _ => congrArg (u.ν p * ·) ?_
  rw [Fintype.sum_unique]
  change (u.transferClip d r E A p).band (u.q p) i x = _
  by_cases e : i = r
  · subst i
    have n := dest.ne.symm
    cases d <;> dsimp [src] at n <;>
      simp [transferClip, Clip.band, Clip.part, bridge, start, stop, n,
        post, indicator, marginal, go]
  cases d <;>
    simp [transferClip, Clip.band, Clip.part, Clip.same, bridge, start, stop, e,
      post, indicator, marginal, go, src]

namespace Good

variable (h : u.Good)
include h

private lemma left (dest : Dest false r) : u.span r ⊆ Ico 1 16 := by
  rcases dest with rfl|rfl|rfl|rfl
  · exact Ico_subset_Ico le_rfl (show 1+u.e ≤ 16 by linarith only [h.eo])
  all_goals exact Subset.rfl

omit h in private lemma right (dest : Dest true r) : u.span r ⊆ Ico 10 20 := by
  rcases dest with rfl|rfl
  · exact Ico_subset_Ico le_rfl (show (18:ℝ) ≤ 20 by norm_num)
  · exact Ico_subset_Ico (show (10:ℝ) ≤ 19 by norm_num) le_rfl

private lemma midpoint (dest : Dest d r) {x y : ℝ}
    (hx : x ∈ u.span (src d)) (hy : y ∈ u.span r) :
    (x+y)/2 ∈ u.span (via d).tag := by
  cases d
  · change x ∈ Ico 19 20 at hx
    obtain ⟨a,b⟩ := h.left dest hy
    change _ ∈ Ico (10:ℝ) 18
    constructor <;> linarith only [hx.1,hx.2,a,b]
  · change x ∈ Ico 1 (1+u.e) at hx
    obtain ⟨a,b⟩ := right dest hy
    change _ ∈ Ico (1:ℝ) 16
    constructor <;> linarith only [hx.1,hx.2,a,b,h.eo]

lemma outer (r : Tag) : u.span r ⊆ Icc 1 20 := by
  have high : u.top r ≤ 20 := by
    cases r <;> dsimp [top] <;> linarith only [h.eo]
  exact fun _ hx => ⟨(h.band_ok r).lo.trans hx.1, hx.2.le.trans high⟩

private lemma width (d) : u.top (src d) ≤ lo (src d) + 1 := by
  cases d <;> dsimp [src, top, lo] <;> linarith only [h.eo]

private lemma available (dest : Dest d r) (p : P) {x : ℝ}
    (hx : x ∈ (u.transferClip d r E A p).region) :
    (bridge d r).Available u.g p x := by
  change u.Pair d r E p _ _ at hx
  have mid := h.midpoint dest hx.2.1.1 hx.2.2.1.1
  have e : ((if d then x else x+2*u.q p) + (if d then x+2*u.q p else x))/2 =
      x+u.q p := by split <;> ring
  rw [e] at mid
  have mc := hx.2.2.2
  rw [e] at mc
  cases d
  · exact ⟨⟨hx.2.2.1.1, by simp⟩, ⟨hx.2.1.1, fun _ => hx.2.1.2⟩, mid, fun _ => mc⟩
  · exact ⟨⟨hx.2.1.1, fun _ => hx.2.1.2⟩, ⟨hx.2.2.1.1, by simp⟩, mid, fun _ => mc⟩

private lemma transfer_ok (dest : Dest d r) (hA : A ∈ Ioc 0 (2/u.e)) (hE : MeasurableSet E) :
    (u.transferRun d r E A).Good u.g u.e := by
  refine ⟨h.ep, fun p _ => h.νp p, ?_, ?_⟩
  · refine fun p hp _ => ⟨clip_meas hE p, fun x hx => h.available dest p hx, ?_⟩
    rintro ⟨x,hx⟩
    change (bridge d r).Funded u.g p (u.post d A p) (u.g.D p (u.ν p) u.e)
    rw [h.demand]
    change u.Pair d r E p _ _ at hx
    exact h.bridge_funded dest hA hp hx.1
  · intro p hp j x hx k y hy
    refine ⟨?_, fun _ => Subsingleton.elim _ _⟩
    change |-x - -y| < u.q p
    change u.Pair d r E p _ _ at hx hy
    obtain ⟨xl,xh⟩ := hx.2.1.1
    obtain ⟨yl,yh⟩ := hy.2.1.1
    rw [abs_lt]
    have w := h.width d
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at xl xh yl yh <;>
      constructor <;> linarith only [xl, xh, yl, yh, w, (h.q_mem p hp).1]

private lemma reaches (dest : Dest d r) {x : ℝ} (hx : x ∈ u.span r) :
    ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ u.sourceWidth d = 2*(b-a) ∧
      ∀ q ∈ Ioo a b, go (!d) x q ∈ u.span (src d) := by
  cases d
  · obtain ⟨xl,xh⟩ := h.left dest hx
    refine ⟨(19-x)/2, (20-x)/2, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [xh]
    · linarith only
    · linarith only [xl]
    · change (1:ℝ) = _; ring
    · rintro q ⟨a,b⟩
      change x+2*q ∈ Ico 19 20
      constructor <;> linarith only [a,b]
  · obtain ⟨xl,xh⟩ := right dest hx
    refine ⟨(x-1-u.e)/2, (x-1)/2, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [xl,h.eo]
    · linarith only [h.ep]
    · linarith only [xh]
    · change u.e = _; ring
    · rintro q ⟨a,b⟩
      change x-2*q ∈ Ico 1 (1+u.e)
      constructor <;> linarith only [a,b]

private lemma thin (t : u.Thin r E w) (d x) :
    mass u.D u.q (fun p => u.ν p*u.r p) ((go d x) ⁻¹' (u.span r ∩ E)) ≤ w/2 + u.e^4 := by
  rcases t with ⟨hw,a,t⟩|⟨rfl,t⟩
  · let b := if d then (a-x)/2 else (x-a-w)/2
    have hb : b ≤ b+w/2 := by linarith only [hw]
    refine le_trans (h.move.upper _ _ _ hb ?_) (le_of_eq (by ring))
    intro q hq
    have hz : go d x q ∈ Icc a (a+w) := t hq
    cases d <;> dsimp [go] at hz <;> dsimp [b] <;> constructor <;> linarith only [hz.1,hz.2]
  · rw [zero_div, zero_add]
    exact h.move.rim _ _ (expands_go d x) (fun _ hq => t hq)

private lemma receive (dest : Dest d r) (hA : 0 < A)
    (w : ℝ) {x} (hx : x ∈ u.span r) :
    u.transferPay d r E A w r x ≤
      (u.transferRun d r E A).band u.g r x := by
  rw [marginal_eq dest, transferPay, ite_eq_left rfl]
  simp only [marginal, ↓reduceIte]
  have k : 0 ≤ 2*A := by positivity
  have hn (p) (_ : p ∈ u.D) :
      0 ≤ u.ν p * (if u.Pair d r E p (go (!d) x (u.q p)) x then 2*A*u.r p else 0) := by
    refine mul_nonneg (h.νp _).le ?_
    split
    · exact mul_nonneg k (h.r_nonneg p)
    · exact le_rfl
  split
  swap; exact Finset.sum_nonneg hn
  rename_i hE
  obtain ⟨a,b,ha,ab,hb,eq,inc⟩ := h.reaches dest hx
  refine le_trans (le_of_eq ?_) (earn_lower h.move a b ha ab hb _ _
    (expands_go (!d) x) (expands_mid (!d) x) _ k hn ?_)
  · rw [eq]; ring
  · intro p hp q f g
    rcases (h.r_nonneg p).eq_or_lt with e|e
    · simp [← e]
    have src := inc _ q
    have mid := h.midpoint dest src hx
    have pair : u.Pair d r E p (go (!d) x (u.q p)) x :=
      ⟨e, ⟨src,in_core f (h.outer _ src)⟩, ⟨hx,hE⟩, in_core g (h.outer _ mid)⟩
    rw [ite_eq_left pair]
    exact le_of_eq (by ring)

private lemma send (dest : Dest d r) (hA : 0 < A) (t : u.Thin r E w) (x) :
    u.transferPay d r E A w (src d) x ≤
      (u.transferRun d r E A).band u.g (src d) x := by
  rw [marginal_eq dest]
  simp only [transferPay, marginal, dest.ne, ↓reduceIte, true_and]
  split
  · refine le_trans (le_of_eq ?_) (earn_loss (h.thin t d x) (loss u.e*(2*A))
      (mul_nonneg h.loss_pos.le (by positivity)) ?_ ?_)
    · ring
    · intro p _
      rw [show -(loss u.e*(2*A)) * (u.ν p*u.r p) =
        u.ν p * -(loss u.e * (2*A*u.r p)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (h.νp _).le
      split
      · exact le_rfl
      · rw [neg_nonpos]
        have := h.loss_pos
        have := h.r_nonneg p
        positivity
    · intro p _ off
      rw [ite_eq_right, mul_zero]
      exact fun pair => off pair.2.2.1
  · rename_i hn
    refine Finset.sum_nonneg fun p _ => ?_
    rw [ite_eq_right,mul_zero]
    exact fun pair => hn (fun _ => pair.2.1.2)

lemma transfer (dest : Dest d r) (hA : A ∈ Ioc 0 (2/u.e))
    (hE : MeasurableSet E) (t : u.Thin r E w) :
    Earn u.g u.e 0 (u.transferPay d r E A w) u.transferAxis := by
  refine (Earn.run (h.transfer_ok dest hA hE)).relax ?_ ?_ ?_
  · simp [Run.charge, Clip.charge, transferRun, transferClip, post]
  · intro i x hx
    by_cases ei : i = r
    · subst i; exact h.receive dest hA.1 w hx
    by_cases es : i = src d
    · subst i; exact h.send dest hA.1 t x
    simp [marginal_eq dest, marginal, transferPay, ei, es]
  · intro i p hp
    rw [Run.axis, Fintype.sum_unique]
    change -(u.ν p * (20*u.e^5*u.r p)) ≤ u.ν p *
      Clip.same i .x (-(u.e^5*u.r p) * (u.transferClip d r E A p).length)
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (h.νp _).le
    have := h.ep
    have := h.r_nonneg p
    by_cases e : i = .x
    · rw [e, Clip.same_self, neg_mul, neg_le_neg_iff]
      have sub : (u.transferClip d r E A p).region ⊆ Icc 1 20 := by
        intro x hx
        have ok := h.available dest p hx
        exact h.outer _ ok.1.1
      have len : (u.transferClip d r E A p).length ≤ 20 := by
        refine le_trans (measureReal_mono sub (by simp)) ?_
        norm_num [Real.volume_real_Icc]
      exact le_trans (mul_le_mul_of_nonneg_left len (by positivity)) (le_of_eq (by ring))
    · rw [Clip.same_ne e, neg_nonpos]; positivity

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
