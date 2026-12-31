module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Witness
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Shift

/-!
# Box shifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

variable {F : Frame g mass} {x y z : g.Actor} {m n : Mark μ}

lemma mark_bound (p : Base μ) (t : Tw μ) : mark (p, t) ≤ tag (p + cost t) := by
  apply mark_le
  rintro _ _ _ _ _ _ F ⟨q, u⟩
  change F.box (q + p, u + t) ≤ F.box (q + (p + _), u + 0)
  rw [add_zero, ← add_assoc]
  exact F.drop_tw ..

/-- An actor fitting a specified box shift and preserving anchors. -/
structure Fit (F : Frame g mass) (x : g.Actor) (m : Mark μ) : Prop where
  keeps : Keeps x
  maps (u) : x.image (F.atMark u) ≤ F.atMark (u + m)

lemma Witness.fit (h : Witness F m x) : Fit F x m :=
  ⟨h.keeps, fun u => (h.box u).le⟩

lemma Fit.mono (h : Fit F x m) (e : m ≤ n) : Fit F x n :=
  ⟨h.keeps, fun u => (h.maps u).trans (F.atMono (add_le_add le_rfl e))⟩

lemma Fit.shift {p} (h : Fit F x (tag p)) : Shift x p := by
  rintro ⟨⟨q, a⟩, b⟩ y hy
  let u : Base μ := (q, b)
  obtain ⟨v, w⟩ := (F.rect.mem_attach (p := u) (a := a)).mp hy
  refine (F.rect.mem_attach (p := u + p)).mpr ⟨?_, h.keeps a w⟩
  have r := h.maps (tag u)
  rw [← map_add, F.atTag, F.atTag] at r
  exact r (x.image_mem v)

lemma Fit.bounded (h : Fit F x m) : x ∈ bounded g := by
  induction m with
  | step u =>
    rcases u with ⟨p, t⟩
    exact ⟨_, (h.mono (mark_bound p t)).shift⟩

lemma Answer.fit {a : Aim μ} {w : Couple g} (h : Answer F a 0 w)
    (b : Bool) (p : Base μ)
    (hp : ∀ j ∈ a.set (.pick b), (a.mark (.pick b) j).1 + cost (a.mark (.pick b) j).2 ≤ p) :
    Fit F (w b) (tag p) where
  keeps := h.wall b
  maps u := by
    induction u with
    | step v =>
      rcases v with ⟨q, t⟩
      change _ ≤ F.box (q + p, t + 0)
      rw [add_zero]
      simpa only [add_zero] using! h.hit_bound q t b hp

lemma Answer.bounded {a : Aim μ} {w : Couple g} (h : Answer F a 0 w)
    (b : Bool) : w b ∈ bounded g :=
  let ⟨p, k⟩ := a.exists_bound (.pick b)
  (h.fit b p k).bounded

omit [Measured C]
lemma actor_reg (h : Function.Injective x) : IsLeftRegular x := by
  intro y z e
  apply Actor.ext
  intro u
  apply h
  dsimp only at e
  rw [← Actor.mul_apply, ← Actor.mul_apply, e]

lemma commute_div (h : Function.Injective x) (ex : Commute z x) (e : Commute z (x * y)) :
    Commute z y := by
  apply actor_reg h
  dsimp only
  rw [← mul_assoc, ← ex.eq, mul_assoc, e.eq, mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
