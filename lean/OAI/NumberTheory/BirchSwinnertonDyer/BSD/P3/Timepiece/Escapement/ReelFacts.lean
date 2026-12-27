module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Exit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Grow

/-!
# Changing blocks

Bring in growth. This gives stability of single-axis `play` as spectators
are added or permuted, and access to the row and column readings of `Enlarge`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 Category

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} {I J : Type}

theorem mount_wider (e : I ↪ J) (w : J → Wet R p)
    {x : I → Act} {y : J → Act} (d : Pad e passive x y) :
    Wider R e (State.mount (w ∘ e) x) (State.mount w y) :=
  ⟨fun i => congrArg (Rim.act (w (e i))) (d.at_e i), fun {j} h =>
    (congrArg (Rim.act (w j)) (d.away j h)).trans (Rim.act_passive _),
    fun _ _ => rfl⟩

namespace Drama

variable [R.World] [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
variable (A : Drama R z c p n)

def enlarge (e : I ↪ J) {B : Block z I} {C : Block z J}
    (h : B.Sub e C) (w : J → Wet R p) :
    Enlarge e (A.production B (w ∘ e)) (A.production C w) where
  go d := (A.grow e h (mount_wider e w d)).hom
  natural a b f := A.grow_naturality e h (mount_wider e w a) (mount_wider e w b)
    (State.mount_mono _ f) (State.mount_mono _ (a.le b f))
  home := by
    change ((A.pass B).hom ≫ A.arr B (State.mount_lull (w ∘ e)).ge) ≫
      (A.grow e h (mount_wider e w (Pad.lull e))).hom =
        (A.pass C).hom ≫ A.arr C (State.mount_lull w).ge
    rw [assoc, A.grow_naturality _ _ (.base ..)
      _ _ (State.mount_lull w).ge, ← assoc, A.grow_pass]

section

variable (B : Block z I) (w : I → Wet R p)

theorem production_play (i : I) :
    (A.production B w).play i = A.play (B.k i) (w i) :=
  (A.enlarge _ (blockAt_sub B i) w).play ()

variable (s : I → Seg) (i : I) (a b : ℝ) (j : I → ℤ)

theorem pane_read :
    A.pane B w s i a b ≫ A.read B w s j =
      A.read B w s j ≫ A.part (B.k i) (w i) (j i) a b := by
  rw [← play_band, ← A.production_play B w i]
  exact Show.pane_read _

theorem send_pane :
    A.send B w s j ≫ A.pane B w s i a b =
      A.part (B.k i) (w i) (j i) a b ≫ A.send B w s j := by
  rw [← play_band, ← A.production_play B w i]
  exact Show.send_pane _

end

variable (B : Block z Bool) (w : Bool → Wet R p)

theorem shutter_pair (s : Bool → Seg) (j : Bool → ℤ) :
    (A.production B w).shutter s j =
      A.partSeg (B.k true) (w true) (j true) (s true) ≫
        A.partSeg (B.k false) (w false) (j false) (s false) := by
  rw [Show.shutter, Show.run_pair _ true false (by decide)]
  rw [production_play, play_band, production_play, play_band]

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
