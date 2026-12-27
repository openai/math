module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Radiant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.LawCore

/-!
# Feature rules

Normalized scores on a system of boxes, and the part of the box
properties that passes directly through flag expressions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type}

abbrev Slope := {x : ℝ // 0 < x}

structure Trays (s : Radiant Q) where
  roof : Rate → Span → Roof s.X
  flows (a) : s.Flows (fun I ↦ (roof a I).cut)
  nest {a b} : a ≤ b → ∀ I, (roof a I).cut ≤ (roof b I).cut
  product (a b I J) :
    s.Product (roof a I).cut (roof b J).cut (roof (a+b) (I+J)).cut
  scale (q : Rate) (a I) : rsize (roof (q*a) (q • I)).cut = rsize (roof a I).cut

  cone : Slope → Span → Subobject s.X
  cone_flows (g) : s.Flows (cone g)
  cone_product (g I J) : s.Product (cone g I) (cone g J) (cone g (I+J))
  cone_inner {a : Rate} {g : Slope} {I : Span} : a.r ≤ g.val * I.lo → (roof a I).cut ≤ cone g I
  cone_outer {a : Rate} {g : Slope} {I : Span} : g.val * I.hi ≤ a.r → cone g I ≤ (roof a I).cut
  cone_volume : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ g I, rsize (cone g I) = f g.val * Real.log (I.hi/I.lo)

namespace Trays

variable (b : Trays s)

/-- A normalized score on each box. -/
abbrev Feature := ∀ a I, Score (UnderRoof (b.roof a I))

def level (f : b.Feature) (a : Rate) (t : ℝ) (I : Span) :=
  ((f a I).level (t/a.r)).cut

def Convex (f : b.Feature) : Prop :=
  ∀ a r t u I J, s.Product (b.level f a t I) (b.level f r u J) (b.level f (a+r) (t+u) (I+J))

inductive Move (s : Radiant Q) : Span → Span → (s.X ⟶ s.X) → Prop
  | low (I r) : Move s I I (s.low r)
  | incl {I J} : I ≤ J → Move s I J (𝟙 s.X)
  | cut {I J} : J ≤ I → Move s I J (s.cut J)

lemma move_base {a r} {I J} {p} (m : Move s I J p) (l : a ≤ r) :
    push p (b.roof a I).cut ≤ (b.roof r J).cut := by
  refine le_trans ?_ (b.nest l J)
  cases m with
  | low => exact (b.flows _).radial _ _
  | incl i => simpa using (b.flows a).mono i
  | cut i => exact (((b.flows a).radial I).piece_eq J).ge.trans ((b.flows a).restrict i).le

/-- Rules before scaling. `m` is a signed floor, giving a nesting loss
of `-m` per unit change in size. -/
structure Rule (f : b.Feature) (m : ℝ) : Prop where
  floor (a I) : (b.roof a I).cut ≤ b.level f a (m*a.r) I
  push {a r I J p} : Move s I J p → a ≤ r → ∀ t,
    push p (b.level f a t I) ≤ b.level f r (t+m*(r.r-a.r)) J
  convex : b.Convex f

/-- Invariance of mean (scores in units of the box width)
on dilation by a positive integer. -/
def Mean (f : b.Feature) : Prop :=
  ∀ [Length.Complete (LengthInf.Fin Q.RAb)] (q : Rate) (n : ℕ), q.r = n →
    ∀ a I, (f (q*a) (q • I)).trace = (f a I).trace

lemma mean_of_scale {f : b.Feature}
    (h : ∀ (q : Rate) a I t, rsize (b.level f (q*a) (q.r*t) (q • I)) =
      rsize (b.level f a t I)) : b.Mean f := by
  intro _ q _ _ a I
  suffices (f (q*a) (q • I)).law = (f a I).law by rw [Score.trace,this]; rfl
  refine Score.ext_real_Ici fun t => ?_
  rw [Score.law_Ici,Score.law_Ici]
  simpa only [UnderRoof.size_eq,level,Rate.mul,mul_div_mul_left _ _ q.pos.ne',
    mul_div_cancel_right₀ _ a.pos.ne'] using h q a I (t*a.r)

structure Leaf where
  flag : b.Feature
  rule : ∃ m, b.Rule flag m
  bounded (a I) : (flag a I).Bounded
  mean : b.Mean flag

lemma level_anti (f a) : Antitone (b.level f a) :=
  fun _ _ h I ↦ UnderRoof.le_iff.mp ((f a I).antitone
    (div_le_div_of_nonneg_right h a.pos.le))

lemma level_left (f a t I) :
    b.level f a t I = ⨅ u : Set.Iio t, b.level f a u I := by
  refine le_antisymm (le_iInf fun u ↦ b.level_anti _ _ (le_of_lt u.prop) _) ?_
  rw [level,(f a I).left,iInf_subtype',UnderRoof.cut_iInf]
  refine le_iInf fun v ↦ ?_
  have h : v.val * a.r < t := (lt_div_iff₀ a.pos).mp v.prop
  exact iInf_le_of_le (⟨_,h⟩ : Set.Iio t) (by simp [level,a.pos.ne'])

variable {b} {f g : b.Feature} {m n : ℝ} {t u : ℝ} {I J : Span}

lemma level_le {a} : b.level f a t I ≤ (b.roof a I).cut := UnderRoof.below _

lemma Rule.demote (h : b.Rule f m) (l : n ≤ m) : b.Rule f n where
  floor a I := (h.floor a I).trans (b.level_anti _ _
    (mul_le_mul_of_nonneg_right l a.pos.le) _)
  push j a t := (h.push j a t).trans (b.level_anti _ _
    (add_le_add_right (mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (Rate.le.mpr a))) _) _)
  convex := h.convex

lemma Rule.move (h : b.Rule f m) {p} (j : Move s I J p) (a t) :
    Subobject.push p (b.level f a t I) ≤ b.level f a t J := by
  simpa using h.push j (le_refl a) t

lemma Rule.flows (h : b.Rule f m) (a t) : s.Flows (b.level f a t) := by
  have r I : s.Radial (b.level f a t I) := fun q ↦ h.move (.low I q) a t
  refine ⟨r,fun _ ↦ roof_down level_le (b.roof ..).finite, ?_⟩
  intro I J j
  refine le_antisymm ?_ (le_inf (level_le.trans ((b.flows a).support _)) ?_)
  · rw [(r _).piece_eq]; exact h.move (.cut j) _ _
  · simpa using h.move (.incl j) a t

variable [Length.Complete (LengthInf.Fin Q.RAb)]

omit [Length.Complete (LengthInf.Fin Q.RAb)] in
lemma level_const (a : Rate) :
    b.level (fun _ _ ↦ Score.const m) a t I =
      if t ≤ m*a.r then (b.roof a I).cut else ⊥ := by
  simp only [level,Score.level_const,div_le_iff₀ a.pos]; split <;> rfl

omit [Length.Complete (LengthInf.Fin Q.RAb)] in
lemma rule_const (b : Trays s) (m : ℝ) :
    b.Rule (fun _ _ ↦ Score.const m) m where
  floor a I := by simp [level_const]
  push := by
    intro a r I J p j l t
    rw [level_const,level_const]
    split
    · rw [_root_.ite_eq_left (by linarith)]
      exact b.move_base j l
    · simp
  convex := by
    intro a r t u I J
    simp only [level_const]
    split
    · split
      · rw [Rate.add,_root_.ite_eq_left (by linarith)]
        exact b.product a r I J
      · intro _ _ _ _ hy
        simp only [part_bot,Part.bot_apply] at hy; simp [hy]
    · intro _ _ _ hx _
      simp only [part_bot,Part.bot_apply] at hx; simp [hx]

lemma level_inf (a) :
    b.level (fun a I ↦ f a I ⊓ g a I) a t I =
      b.level f a t I ⊓ b.level g a t I := by simp [level]

lemma rule_inf (hf : b.Rule f m) (hg : b.Rule g m) :
    b.Rule (fun a I ↦ f a I ⊓ g a I) m where
  floor a I := by rw [level_inf]; exact le_inf (hf.floor a I) (hg.floor a I)
  push j l t := by
    rw [level_inf,level_inf]
    exact le_inf ((push_mono _ inf_le_left).trans (hf.push j l t))
      ((push_mono _ inf_le_right).trans (hg.push j l t))
  convex := by
    intro _ _ _ _ _ _
    simp only [level_inf]
    intro _ _ _ hx hy
    rw [part_inf] at hx hy ⊢
    exact ⟨hf.convex _ _ _ _ _ _ hx.1 hy.1,hg.convex _ _ _ _ _ _ hx.2 hy.2⟩

omit [Length.Complete (LengthInf.Fin Q.RAb)] in
lemma level_scale (a) {p : ℝ} (hp : 0 < p) :
    b.level (fun a I ↦ (f a I).scale p) a t I =
      b.level f a (t/p) I := by simp [level,Score.level_scale _ hp,div_right_comm]

omit [Length.Complete (LengthInf.Fin Q.RAb)] in
lemma rule_scale (hf : b.Rule f m) {p : ℝ} (hp : 0 < p) :
    b.Rule (fun a I ↦ (f a I).scale p) (m*p) where
  floor a I := by rw [level_scale _ hp, show m*p*a.r/p=m*a.r by field_simp]; exact hf.floor ..
  push {a r} _ _ _ j l t := by
    rw [level_scale _ hp,level_scale _ hp,add_div,
      show m*p*(r.r-a.r)/p=m*(r.r-a.r) by field_simp]
    exact hf.push j l _
  convex := by
    intro _ _ _ _ _ _
    simp only [level_scale _ hp,add_div]
    exact hf.convex ..

private lemma into_add {a : Rate} {x y} (h : t ≤ x+y) :
    b.level f a x I ⊓ b.level g a y I ≤ b.level (fun a I ↦ f a I + g a I) a t I :=
  UnderRoof.le_iff.mp (Score.inf_le_level_add (f := f a I) (g := g a I)
    (a := x/a.r) (b := y/a.r) (t := t/a.r)
    (by rw [← add_div]; exact div_le_div_of_nonneg_right h a.pos.le))

private lemma from_add {a : Rate} {D} (l : u < t)
    (h : ∀ x y, u < x+y → b.level f a x I ⊓ b.level g a y I ≤ D) :
    b.level (fun a I ↦ f a I + g a I) a t I ≤ D := by
  let C : UnderRoof (b.roof a I) := ⟨(b.roof a I).cut ⊓ D, by simp⟩
  suffices z : (f a I + g a I).level (t/a.r) ≤ C from
    (UnderRoof.le_iff.mp z).trans inf_le_right
  apply (Score.level_le_strict _ ((div_lt_div_iff_of_pos_right a.pos).mpr l)).trans
  apply Score.strict_add_le_iff.mpr
  intro x y l
  rw [UnderRoof.le_iff]
  refine le_inf (UnderRoof.below _) ?_
  have w := h (x*a.r) (y*a.r) (by rw [← add_mul]; exact (div_lt_iff₀ a.pos).mp l)
  simpa [level,a.pos.ne'] using w

private lemma from_product {a : Rate} {A C} (l : u < t)
    (h : ∀ x y, u < x+y → s.Product (b.level f a x I ⊓ b.level g a y I) A C) :
    s.Product (b.level (fun a I ↦ f a I + g a I) a t I) A C := by
  obtain ⟨D,g⟩ := Product.adjoint A C
  exact (g _).mpr (from_add l fun x y e ↦ (g _).mp (h x y e))

lemma rule_add (hf : b.Rule f m) (hg : b.Rule g n) :
    b.Rule (fun a I ↦ f a I + g a I) (m+n) where
  floor a I :=
    (le_inf (hf.floor a I) (hg.floor a I)).trans (into_add (add_mul ..).le)
  push := by
    intro a r I J p j l t
    rw [level_left _ _ r]
    apply le_iInf
    rintro ⟨u,hu : u < _⟩
    rw [push_le_iff_le_pull]
    apply from_add (show u-(m+n)*(r.r-a.r)<t by linarith)
    intro x y e
    rw [← push_le_iff_le_pull]
    exact (le_inf ((push_mono _ inf_le_left).trans (hf.push j l x))
      ((push_mono _ inf_le_right).trans (hg.push j l y))).trans (into_add (by linarith))
  convex := by
    intro a r t u I J
    rw [level_left _ _ (a+r)]
    suffices h : ∀ z < t+u, s.Product
      (b.level (fun a I ↦ f a I + g a I) a t I)
      (b.level (fun a I ↦ f a I + g a I) r u J)
      (b.level (fun a I ↦ f a I + g a I) (a+r) z (I+J)) by
        intro V x y hx hy
        rw [part_iInf,Part.iInf_apply]
        exact fun z ↦ h z z.prop hx hy
    intro z h
    obtain ⟨t',ht',lt⟩ := exists_between (show z-u<t by linarith)
    apply from_product lt
    intro x y xy
    apply Product.symm
    apply from_product (show z-t'<u by linarith)
    intro v w vw
    apply Product.symm
    refine Product.up (C := b.level f (a+r) (x+v) (I+J) ⊓ b.level g (a+r) (y+w) (I+J))
      ?_ (into_add (by linarith))
    intro V x y hx hy
    rw [part_inf] at hx hy ⊢
    exact ⟨hf.convex _ _ _ _ _ _ hx.1 hy.1,hg.convex _ _ _ _ _ _ hx.2 hy.2⟩

variable (b)

def read (a : Rate) (I : Span) : b.Leaf → Score (UnderRoof (b.roof a I)) :=
  fun f ↦ f.flag a I

def flag (e : Term b.Leaf) : b.Feature :=
  fun a I ↦ e.eval (b.read a I)

lemma valid (e) : ∃ m, b.Rule (b.flag e) m := by
  induction e with
  | atom l => exact l.rule
  | const m => exact ⟨m,b.rule_const m⟩
  | add e g ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,k⟩ := jh
    exact ⟨_,rule_add h k⟩
  | inf e g ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,k⟩ := jh
    exact ⟨min m n, rule_inf (h.demote (min_le_left ..)) (k.demote (min_le_right ..))⟩
  | shift e p ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+p,?_⟩
    unfold flag; simpa only [flag,Term.eval,Score.add_const] using rule_add h (b.rule_const p)
  | scale e p ih =>
    obtain ⟨m,h⟩ := ih
    rcases le_or_gt p 0 with l|l
    · exact ⟨0,by unfold flag; simpa only [flag,Term.eval,Score.scale_of_nonpos _ l] using! b.rule_const 0⟩
    · exact ⟨_,rule_scale h l⟩

end Trays
end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
