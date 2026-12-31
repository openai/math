module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern.SpotLink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PreviewDress

/-!
# Per-label photos and their gloss
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

abbrev Photo (p : Nat.Primes) (A : Lab o.kit) :=
  ∀ j : Lantern p, j.Image (A.seq j.n)

open Epoch

namespace Photo
variable {A B C : Lab o.kit} (c : Crown U o.proto)

def Soft (U : UFrame ℕ) (x : Photo p A) :=
  ∀ᶠ j in sky U p, Bright (x j)

def gleam (t : PosReal) (x : Photo p A) : Gleam p (slot o.loom c t A) :=
  fun j => j.portrait (c.belt j.n) (Rollup t j.n) (x j)

def pair (x : Photo p A) (y : Photo p B) : Photo p (A.prod B) :=
  fun j d => bothClip (x j d) (y j d)

variable {x : Photo p A} {y : Photo p B}

lemma Soft.pair (hx : Soft U x) (hy : Soft U y) : Soft U (pair x y) :=
  (hx.and hy).mono fun _ hj d => (hj.1 d).pair (hj.2 d)

lemma Soft.crop (hx : Soft U x) :
    Crop o.loom c (fun t => gleam c t x) := by
  intro s
  filter_upwards [(sky_n U p).eventually (c.tie_show s A),sky_shines U p,hx] with j k J hj
  obtain ⟨ok,hok⟩ := k
  exact ⟨_,hok,J.split (c.belt _) s ok hj⟩

variable (t : PosReal) {T : PlaceTower} (l : Look T U p)

/-- Represented gate relation. -/
def Sent (g : Gate A B) (x : Photo p A) (y : Photo p B) :=
  ∃ f, A.Reps B g f ∧ ∀ᶠ j in l.f, ∃ e : Gate _ _, (∀ z, f j.n z = e z) ∧
    ∀ d, pull (fun _ => e.toEquiv) (y j d) = x j d

lemma turn_links {g : Gate A B} (h : Sent l g x y) (hy : Soft U y) :
    l.links (turn o.loom c t g) (gleam c t x) (gleam c t y) := by
  obtain ⟨f,r,k⟩ := h
  filter_upwards [k,l.sky hy,l.sky (sky_shines U p),
    l.sky ((sky_n U p).eventually (c.turn_show t g r))] with j k hj J hw
  obtain ⟨e,ef,he⟩ := k
  refine ⟨_,hw e ef,J.step (c.belt _) _ (hj.whirl _) (fun d => ?_)⟩
  exact ((Rollup t j.n).spin_gate _ _ e (y j d)).trans (congrArg _ (he d))

lemma mix_links (hx : Soft U x) (hy : Soft U y) :
    l.links (mix o.loom c t A B) ((gleam c t x).pair (gleam c t y))
      (gleam c t (pair x y)) := by
  apply l.sky
  filter_upwards [hx,hy,hx.pair hy,sky_shines U p,
    (sky_n U p).eventually (c.mix_show t A B)] with j hj kj h J w
  exact ⟨_, w,J.merge (c.belt _) _ (hj.whirl _) (kj.whirl _) (h.whirl _)
    (fun _ => Wheel.spin_prod ..)⟩

end Photo
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
