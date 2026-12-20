module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Watch
public import OAI.NumberTheory.EllipticRank.LEX.Multi

/-! Carrying to a multi-shot. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}
open Spectrum
variable {v : FinPlace K} [World.Rules S v.1]
variable [Finite Ω] [Nonempty Ω]
variable {R : Arena C v.2}

lemma Sees.carries_graft [Finite β]
    {y : Clock → Session S v Ω} {k} {b : Ω → β}
    {u : World S v.1 β} {w : World S v.1 α} (hy : Sees R y k b u)
    (light : Light y) (n : ℕ) {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t u', Sees R (fun s => y (graft n t s)) k b u' → w.Carries f u' g) :
    w.Carries f u g := by
  induction n generalizing y u with
  | zero => exact step 0 u hy
  | succ n ih =>
    exact hy.carries_cons light fun a _ z =>
      ih z (light.partial_left a) (fun t => step (cons a t))

namespace Reel

lemma Multi.Booked.carries
    {m : Multi C α β} {x : Reel C Ω α} (h : m.Booked x)
    {w u} (wx : x.Watches R w) (wy : (m.emit x).Watches R u) :
    w.Carries m.out u id := by
  have := h.emit.finite
  apply wy.carries_graft h.emit.bare_light m.n
  intro t _ z
  refine wx.carries z (g := id) (m := -m.depth t) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id]
  simp only [bare,Multi.emit,Multi.pre,rebase_shot, Pi.neg_apply, h.depth.graft_eq, drop_graft,
    Shot.cfg_shift, Shot.cfg_add, map_add]
  exact ⟨_,rfl⟩

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
