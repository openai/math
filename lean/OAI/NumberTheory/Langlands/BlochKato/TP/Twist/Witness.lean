module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Aim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Mark

/-!
# Witnesses

A witness realizes a shift/marking on all boxes and reflects anchors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

def Keeps (x : g.Actor) : Prop := ∀ e, ∀ ⦃y⦄, y ∈ wall g e → x y ∈ wall g e

def Sees (x : g.Actor) : Prop := ∀ e, ∀ ⦃y⦄, x y ∈ wall g e → y ∈ wall g e

structure Witness (F : Frame g mass) (v : Mark μ) (x : g.Actor) : Prop where
  inj : Function.Injective x
  box (u) : x.image (F.atMark u) = F.atMark (u + v)
  keeps : Keeps x
  sees : Sees x

lemma Answer.witness {F : Frame g mass} {a : Aim μ} {w : Couple g}
    (h : Answer F a 0 w)
    (hv : ∀ c : Context A μ, vol (c.move a.target.1) = vol c) :
    Witness F (mark a.target) (w false) := by
  have hit (p t) : (w false).image (F.box (p, t)) ≤
      F.box (p + a.target.1, t + a.target.2) := by
    simpa only [add_zero] using! h.hit_target p t
  refine ⟨h.inj, ?_, h.wall false, ?_⟩
  · apply Mark.ind
    rintro ⟨p, t⟩
    change (w false).image (F.box (p, t)) = F.box (p + a.target.1, t + a.target.2)
    refine Slice.eq_of_rank_le (hit p t) ?_
    rw [F.rank, Actor.rank_image_eq h.inj, F.rank, ← hv p.full]
    exact le_rfl

  · intro e y hy
    obtain ⟨c, hc⟩ := g.exists_incl y
    let p := c.base
    have hx : y ∈ F.box (p, 0) := by
      rw [F.empty]
      exact g.piece_mono c.le_full hc
    have ht : (w false).image (F.rect.cut e (F.box (p, 0))) =
        F.rect.cut e (F.box (p + a.target.1, 0 + a.target.2)) := by
      apply Slice.eq_of_rank_le
      · exact Actor.image_le_iff.mpr fun _ hz =>
          ⟨hit p 0 ((w false).image_mem hz.1), h.wall false e hz.2⟩
      · rw [Actor.rank_image_eq h.inj, F.rank_cut, F.rank_cut, ← hv (p.attach e)]
        exact le_rfl
    have hmem : w false y ∈ (w false).image (F.rect.cut e (F.box (p, 0))) := by
      rw [ht]
      exact ⟨hit p 0 ((w false).image_mem hx), hy⟩
    obtain ⟨z, hz, he⟩ := hmem
    rw [← h.inj he]
    exact hz.2

namespace Witness

variable {F : Frame g mass} {x y : g.Actor} {v v' : Mark μ}

lemma mul (hx : Witness F v x) (hy : Witness F v' y) :
    Witness F (v + v') (x * y) where
  inj := fun _ _ hz => hy.inj (hx.inj (by simpa only [Actor.mul_apply] using hz))
  box u := by rw [Actor.image_mul, hy.box, hx.box, add_assoc, add_comm v]
  keeps e _ hz := by rw [Actor.mul_apply]; exact hx.keeps e (hy.keeps e hz)
  sees e _ hz := hy.sees e (hx.sees e (by rwa [← Actor.mul_apply]))

lemma one (F : Frame g mass) : Witness F 0 1 where
  inj := fun _ _ hz => by simpa only [Actor.one_apply] using hz
  box u := by rw [Actor.image_one, add_zero]
  keeps _ _ hz := by simpa only [Actor.one_apply] using hz
  sees _ _ hz := by simpa only [Actor.one_apply] using hz

lemma div_le (hx : Witness F v x) (hy : Keeps y)
    (h : ∀ u, y.image (F.atMark u) ≤ F.atMark (u + v' + v)) :
    ∃ z : g.Actor, x * z = y ∧ Keeps z ∧ ∀ u, z.image (F.atMark u) ≤ F.atMark (u + v') := by
  obtain ⟨z, rfl⟩ := Actor.divide (a := y) hx.inj fun c => by
    use F.atMark (tag c.base + v')
    rw [hx.box]
    refine (y.image_mono ?_).trans (h _)
    rw [F.atTag]
    exact g.piece_mono c.le_full
  refine ⟨z, rfl, fun e _ hz => hx.sees e (by rw [← Actor.mul_apply]; exact hy e hz), fun u => ?_⟩
  rw [← Actor.image_le_image hx.inj, hx.box, ← Actor.image_mul]
  exact h u

lemma div (hx : Witness F v x) (hy : Witness F (v' + v) y) :
    ∃ z, x * z = y ∧ Witness F v' z := by
  obtain ⟨z, rfl, hk, _⟩ := hx.div_le (v' := v') hy.keeps fun u =>
    (add_assoc u v' v).symm ▸ (hy.box u).le
  refine ⟨z, rfl, (fun _ _ h => hy.inj (by rw [Actor.mul_apply, Actor.mul_apply, h])),
    fun u => ?_, hk, fun e _ hz => hy.sees e (by rw [Actor.mul_apply]; exact hx.keeps e hz)⟩
  apply Actor.image_injective hx.inj
  rw [hx.box, ← Actor.image_mul, hy.box, add_assoc]

end Witness

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
