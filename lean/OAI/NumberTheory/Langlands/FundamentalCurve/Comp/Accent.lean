module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.TuneLevels

/-! Accenting the comparison flags. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]

structure SplitWith (p : Nat.Primes) (θ : ℝ) (A : B.R.Bundle) (X U : A.Cut) : Prop where
  size : rk (U ⊓ X) = θ*rk U
  exact_meet (s : Span B) : s.r = p → s.sp A (U ⊓ X) = s.sp A U ⊓ s.sp A X

namespace SplitWith
variable {p : Nat.Primes} {θ : ℝ} {A : B.R.Bundle} {X U : A.Cut}

lemma exact_mix (k : SplitWith p θ A X U) {V} (l : U ≤ V)
    (s : Span B) (hp : s.r=p) :
    s.sp A (U ⊔ (V ⊓ X)) = s.sp A U ⊔ s.sp A (V ⊓ X) := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (s.mono _ le_sup_left) (s.mono _ le_sup_right))
  have e : s.sp A U ⊓ s.sp A (V ⊓ X) ≤ s.sp A (U ⊓ (V ⊓ X)) := by
    rw [← inf_assoc, inf_of_le_left l, k.exact_meet s hp]
    exact inf_le_inf le_rfl (s.mono _ inf_le_right)
  have h := rk_mono e
  have a := rk_sup_add_rk_inf (s.sp A U) (s.sp A (V ⊓ X))
  rw [s.size] at h ⊢
  rw [s.size A U,s.size A (V ⊓ X)] at a
  linarith only [a,h,congrArg (s.time * ·) (rk_sup_add_rk_inf U (V ⊓ X))]


lemma exact_union (k : SplitWith p θ A X U) (s : Span B) (hp : s.r=p) :
    s.sp A (U ⊔ X) = s.sp A U ⊔ s.sp A X := by
  simpa using k.exact_mix le_top s hp

end SplitWith

namespace Cable
variable {L : ℝ} (t : Cable B L)

structure Accent where
  tape : t.Screen
  slot : t.Voice
  fraction : ℝ

namespace Accent
variable {t} (X : t.Accent)

abbrev Splits (d) (U) := SplitWith t.p X.fraction (t.T d) (X.tape d) U

structure Rules (F : t.Tune) : Prop where
  early {u w} : 0 ≤ u → u ≤ w → (t.early u w).push (X.tape u) ≤ X.tape w
  late {u w} : 0 ≤ u → u ≤ w → (t.late u w).push (X.tape u) ≤ X.tape w
  head {u w} : 0 ≤ u → u ≤ w → (t.head u w).push (X.tape w) ≤ X.tape u
  steady : Steady X.slot
  marks (I) {w} : 0 ≤ w → (t.emitG I w).push (X.slot I w) ≤ X.tape w
  play {w} : 0 ≤ w → X.Splits w (Cable.play F w)
  tip {d w} : 0 ≤ d → d ≤ w → X.Splits d (Cable.tip (Cable.play F) w d)
  level {d} : 0 ≤ d → ∀ a, X.Splits d (tapeNote F d a)
  field {w} : 0 ≤ w → ∀ I a, SplitWith t.p X.fraction (t.S I w) (X.slot I w) (F a I w)


/-- Output tape flag with a bonus m on the accent. -/
def target (F : t.Tune) (m d a) :=
  tapeNote F d a ⊔ tapeNote F d (a-m) ⊓ X.tape d

/-- Input slot flag with a penalty b outside the accent. -/
def dry (F : t.Tune) (b a : ℝ) : t.Voice := fun I w =>
  F (a+b) I w ⊔ F a I w ⊓ X.slot I w

variable {F : t.Tune} {b z m d a u w : ℝ}

lemma target_anti (F : t.Tune) (m) (hd : 0 ≤ d) : Antitone (X.target F m d) := by
  intro x y h
  exact sup_le_sup (tape_anti F hd h) (inf_le_inf (tape_anti F hd (by linarith)) le_rfl)

lemma target_full (F : t.Tune) (m d) (p : a ≤ 0) : X.target F m d a = ⊤ := by
  rw [target,tape_full F _ p,top_sup_eq]

lemma target_short (f : Melodic F z) (p : 0 ≤ m) (hd : 0 ≤ d) (l : z+m<a) :
    X.target F m d a = ⊥ := by
  rw [target, f.tape_short hd (by linarith), f.tape_short hd (by linarith),bot_inf_eq,bot_sup_eq]

omit [Venue B] in
lemma dry_anti (f : Melodic F z) (b I) (hw : 0 ≤ w) :
    Antitone (fun a => X.dry F b a I w) :=
  fun _ _ h => sup_le_sup (f.anti (by linarith) _ _ hw) (inf_le_inf (f.anti h _ _ hw) le_rfl)

omit [Venue B] in
lemma dry_le (f : Melodic F z) (p : 0 ≤ b) (a I) (hw : 0 ≤ w) :
    X.dry F b a I w ≤ F a I w :=
  sup_le (f.anti (by linarith) _ _ hw) inf_le_left


namespace Rules
variable {X} (k : X.Rules F)
include k

lemma width (hw : 0 ≤ w) : rk (X.tape w) = X.fraction * (t.c*w) := by
  have h := (k.level hw 0).size
  rwa [tape_full F _ le_rfl,top_inf_eq,t.full hw] at h

lemma target_rank (p : 0 ≤ m) (hd : 0 ≤ d) (a) :
    rk (X.target F m d a) = rk (tapeNote F d a) +
      X.fraction * (rk (tapeNote F d (a-m)) - rk (tapeNote F d a)) := by
  have h := rk_sup_add_rk_inf (tapeNote F d a) (tapeNote F d (a-m) ⊓ X.tape d)
  rw [←inf_assoc,inf_of_le_left (tape_anti F hd (by linarith)),
    (k.level hd a).size,(k.level hd (a-m)).size] at h
  unfold target
  linarith

lemma dry_lft (f : Melodic F z) (b a I) (p : 0 ≤ u) (l : u ≤ w) :
    (t.lft I u w).push (X.dry F b a I w) = X.dry F b a I u := by
  unfold dry
  rw [Mor.push_sup,(t.la I p l).monic.push_inf,
      k.steady.lft_eq I p l,(f.smooth a).lft_eq I p l,(f.smooth _).lft_eq I p l]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Accent.Rules
