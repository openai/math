module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Task

/-!
# Commuting catalog extracted from pairwise answers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

variable {F : Frame g mass} {x y z : g.Actor} {m n : Mark μ}

def Task.dyeTarget (d : Task μ) := mark d.aim.target

def SplitSpec.token (s : SplitSpec μ) : Task μ := .token ⟨s.x, s.r, s.hx, s.pos.le⟩

structure Cut (F : Frame g mass) (s : SplitSpec μ) (k : ℕ)
    (x y : g.Actor) : Prop where
  keeps : Keeps y
  left (u) : y.image (F.atMark u) ≤ s.span F u (Finset.range (k + 1))
  right (u) : (x - y).image (F.atMark u) ≤ s.span F u (Finset.Icc k (s.d + 1))

/-- Chosen witnesses, translations, and cuts, in a single commuting ring. -/
structure Catalog (F : Frame g mass) where
  house : House g
  op : Task μ → house.r
  token (a) : Witness F (dye a.f a.r) (op (.token a) : g.Actor)
  point (i r h) : Witness F (tag (point i r)) (op (.translate i r h) : g.Actor)
  cut (s k) : Cut F s k.val (op s.token : g.Actor) (op (.dial s k) : g.Actor)

namespace Answers

variable {w : Task μ → Couple g} (h : Answers F Task.aim 0 w) [Finite μ]

include h

lemma witness (d) : Witness F d.dyeTarget (w d false) :=
  (h.1 d).witness d.vol_target

omit [Finite μ] in
private lemma fan (d) (u) (i : Part) :
    ((w d).part i).image (F.atMark u) ≤
      (d.aim.set i).sup (fun j => F.atMark (u + mark (d.aim.mark i j))) := by
  induction u
  rename_i v
  rcases v with ⟨p, t⟩
  simpa only [add_zero] using! (h.1 d).hit p t i

private lemma adjust (s) (k) :
    ∃ y ∈ bounded g, Cut F s k.val (w s.token false) y ∧
      ∀ z, (∀ b, Commute z (w (.dial s k) b)) →
        Commute z (w s.token false) → Commute z y := by
  let d := Task.dial s k
  obtain ⟨a, e, v⟩ := (h.witness d).div (v' := 0) (y := w s.token false) (by
    rw [zero_add]
    exact h.witness s.token)
  refine ⟨w d true * a, (bounded g).mul_mem ((h.1 d).bounded _) v.fit.bounded,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c y hy
    rw [Actor.mul_apply]
    exact (h.1 d).wall true c (v.keeps c hy)
  · intro u
    rw [Actor.image_mul, v.box, add_zero]
    exact h.fan d u .lhs
  · intro u
    rw [← e, ← sub_mul, Actor.image_mul, v.box, add_zero]
    exact h.fan d u .rhs
  · intro z z1 z2
    rw [← e] at z2
    exact (z1 _).mul_right (commute_div (h.witness d).inj (z1 _) z2)

theorem catalog : Nonempty (Catalog F) := by
  choose y yb yc yz using h.adjust
  let p : Task μ → g.Actor
    | .token a => w (.token a) false
    | .translate i r e => w (.translate i r e) false
    | .dial s k => y s k
  have b d : p d ∈ bounded g := by
    cases d with
    | token | translate => exact (h.1 _).bounded _
    | dial => exact yb _ _
  have ww d e : Commute (w d false) (w e false) := by
    by_cases ne : d = e
    · subst e; exact Commute.refl _
    · exact h.2 d e ne _ _
  have wy s k d (ne : d ≠ .dial s k) : Commute (w d false) (y s k) :=
    yz _ _ _ (h.2 d _ ne _) (ww _ _)
  have yd s k t i (ne : Task.dial s k ≠ .dial t i) b :
      Commute (y s k) (w (.dial t i) b) :=
    (yz _ _ _ (h.2 _ _ ne.symm _) (h.2 _ _ (by unfold SplitSpec.token; simp) _ _)).symm
  have pp d e : Commute (p d) (p e) := by
    by_cases ne : d = e
    · subst e; exact Commute.refl _
    cases d with
    | token | translate =>
      cases e with
      | token | translate => exact ww _ _
      | dial => exact wy _ _ _ ne
    | dial =>
      cases e with
      | token | translate => exact (wy _ _ _ (Ne.symm ne)).symm
      | dial => exact yz _ _ _ (yd _ _ _ _ ne) (wy _ _ _ (by simp [SplitSpec.token])).symm
  obtain ⟨H, hp⟩ := House.exists_with p b pp
  exact ⟨⟨H, fun d => ⟨p d, hp d⟩,
    fun a => h.witness (.token a),
    fun i r e => h.witness (.translate i r e), yc⟩⟩

end Answers
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
