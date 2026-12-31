module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope

/-!
# Fulfilling a motion request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith} {X : R.Bundle} {F : GField} {p : Nat.Primes}

namespace Target

/-- Decreasing target levels of affine rank, with midpoint rank the designated mass. -/
structure Good (q : Target F X) : Prop where
  anti k h : AntitoneOn (q.level k h) (.Icc 0 1)
  affine : ∃ b : ℝ, ∀ k h s, s ∈ Set.Icc (0:ℝ) 1 →
    R.rank (q.level k h s).obj = q.mass + (s-1/2)*b

/-- Pushforward, decreasing mass by kernel rank (for projecting
levels that all contain the kernel). -/
def push (q : Target F X) (Z : R.Bundle) (f : Mor X.obj Z.obj) : Target F Z where
  mass := q.mass - R.rank (X.map Z f).ker.obj
  level k h s := (X.map Z f).push (q.level k h s)

theorem Good.push {q : Target F X} (hq : q.Good) {Z : R.Bundle} {f}
    (hc : ∀ k h s, s ∈ Set.Icc (0:ℝ) 1 → (X.map Z f).ker ≤ q.level k h s) :
    (q.push Z f).Good where
  anti k h _ ha _ hb hab := Mor.push_mono _ (hq.anti k h ha hb hab)
  affine := by
    obtain ⟨b, hb⟩ := hq.affine
    refine ⟨b, fun k h s hs => ?_⟩
    have H : R.rank ((X.map Z f).push (q.level k h s)).obj +
        R.rank (q.level k h s ⊓ (X.map Z f).ker).obj = R.rank (q.level k h s).obj :=
      (len R.G).sb_push_add _ _
    rw [inf_eq_right.mpr (hc k h s hs), hb k h s hs] at H
    dsimp only [Target.push]
    rw [eq_sub_of_add_eq H, add_sub_right_comm]

end Target

namespace Stream

variable [LMS.RevalueAPI.{0}] {v : R.Place}

/-- The stream fulfills the given targets at this evaluation.
Not including any visibility. -/
structure Fulfills (s : Stream p v X) (e : v.Eval) (ι : F →+* Cp p) (r : Request F)
    (q : Target F X) : Prop where
  pos : 0 < X.rank
  good : q.Good
  meets a : s.Meets e pos ι r q a 0

namespace Fulfills

variable {s : Stream p v X} {e : v.Eval} {ι : F →+* Cp p} {r : Request F}
  {q : Target F X} (g : s.Fulfills e ι r q) {y : AinfC p} {t : ℝ}
include g

theorem value (hy : IsRoot y) (ht : 0 ≤ t) :
    e.value (s.Y y t) = t * q.mass := by
  rw [← s.rk_display _ g.pos]
  exact Contact.all_rank g.meets hy ht

theorem rank (hy : IsRoot y) (ht : 0 ≤ t) :
    rk (s.act e g.pos y t) = t * q.mass / X.rank := by
  rw [act, e.rank_pt, g.value hy ht]
  rfl

theorem close {y' d} (hy : IsRoot y) (hy' : IsRoot y') (ht : 0 ≤ t)
    (hc : r.Close ι y y' d) (hv : t ≤ r.rate p * d) :
    s.act e g.pos y t = s.act e g.pos y' t :=
  congrArg Weight.val (Contact.all_close g.meets hy hy' ht hc hv)

theorem strip_le {k h d} (hy : IsRoot y) (ht : 0 ≤ t)
    (hi : r.Hits ι k h y d) (hv : t ≤ r.rate p * d)
    {u} (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    e.pt (A := X.row g.pos) (v.canSpec.strip 0 (u*t) X (q.level k h u)) ≤
      s.act e g.pos y t :=
  Contact.all_touch g.meets hy ht hi hv hu

end Fulfills
end Stream

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
