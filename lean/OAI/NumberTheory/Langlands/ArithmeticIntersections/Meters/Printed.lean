module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Photo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shadow

/-!
# Photo witnesses at a preview
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch
variable {A B : Lab o.kit} {T : PlaceTower}

namespace Photo

def Spacing (c : Crown U o.proto) (f : Filter (Lantern p)) (x y : Photo p A) (r : ℝ) : Prop :=
  ∀ t, Tendsto (fun j => dist (gleam c t x j) (gleam c t y j)^2) f (𝓝 (t.val * r))

variable {f : Filter (Lantern p)} {c : Crown U o.proto} {x y x' y' : Photo p A} {r : ℝ}

lemma Spacing.symm (h : Spacing c f x y r) : Spacing c f y x r :=
  fun t => (h t).congr (fun _ => congrArg (· ^ 2) (dist_comm ..))

lemma Spacing.shadow (h : Spacing c f x y 0) (t) : Shadow f (gleam c t x) (gleam c t y) := by
  unfold Shadow
  simpa [Real.sqrt_sq dist_nonneg] using (h t).sqrt

lemma Spacing.congr (h : Spacing c f x y r)
    (k : Spacing c f x x' 0) (u : Spacing c f y y' 0) :
    Spacing c f x' y' r :=
  fun t => (k.shadow t).square (u.shadow t) (h t)

lemma Spacing.refl : Spacing c f x x 0 := by
  intro t
  simp
  exact tendsto_const_nhds

lemma Spacing.mono (h : Spacing c f x y r) {f'} (k : f' ≤ f) : Spacing c f' x y r :=
  fun t => (h t).mono_left k

end Photo

namespace Preview
variable {σ : Script o.kit} {c : Crown U o.proto} {l : Look T U p} {t : PosReal}
variable {a : Tailor o.loom c σ} (w : Preview a l t)

open Photo

structure Printed (x : w.X A) (α : Photo p A) : Prop where
  soft : α.Soft U
  near : ∃ b, w.W x b ∧ Shadow l.f b (α.gleam c t)

variable {w} {x : w.X A} {y : w.X B} {α α' : Photo p A} {β : Photo p B}

lemma printed (h : w.W x (gleam c t α)) (k : α.Soft U) : w.Printed x α :=
  ⟨k, _, h, .refl _⟩

namespace Printed

lemma like (h : w.Printed x α) (k : α'.Soft U) (e : Spacing c l.f α α' 0) :
    w.Printed x α' := by
  obtain ⟨_,n,b⟩ := h.near
  exact ⟨k, _, n, b.trans (e.shadow _)⟩

lemma gate (h : w.Printed x α) {g : Gate A B} (e : Sent l g α β)
    (k : β.Soft U) : w.Printed (w.P.push g x) β := by
  obtain ⟨_,n,b⟩ := h.near
  obtain ⟨_,i,j⟩ := b.link (turn_links c t l e k)
  exact ⟨k, _, w.gate g n i, j⟩

lemma prod (h : w.Printed x α) (k : w.Printed y β) :
    w.Printed (w.P.tens x y) (α.pair β) := by
  obtain ⟨_,n,b⟩ := h.near
  obtain ⟨_,N,u⟩ := k.near
  obtain ⟨_,i,j⟩ := (b.couple u).link (mix_links c t l h.soft k.soft)
  exact ⟨h.soft.pair k.soft, _, w.prod n N i, j⟩

lemma score (h : w.Printed x α) {x' : w.X A} (k : w.Printed x' α') {r}
    (e : Spacing c l.f α α' r) : w.dist A x x' ^ 2 = t.val * r := by
  obtain ⟨_,n,b⟩ := h.near
  obtain ⟨_,N,u⟩ := k.near
  exact w.length n N (b.symm.square u.symm (e _))

end Printed
end Preview
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
