module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal.Lube
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness.Cushion
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal.Shorter

/-!
# Taking a half turn

Smudged zoom version of the Gear test. First half of the
Gear-to-REC comparison. At the middle of a turn we have full
composite-zoom seats satisfying the rounding tolerance and
a seam test at zoom modulus with smudged error.
This compares *directly* to gear, in both desired directions,
because the low pulses are pro images, and because of slack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio Filter Amp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (U : Zoom T.target)
  (I : ℕ → Type) [∀ n, Finite (I n)] {J : Type} [Fintype J]
  (s : ℕ → Signal K) (r : Echo.Radar K J)

open Harness
open scoped TargetRingTC

local notation "left" => (fun n => Braid.bass B (Signal.a (s n)))
local notation "right" => (fun n => Braid.bass B (Signal.b (s n)))

lemma runs (p : Signal K) (m : ℕ) [NeZero m] (b : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    Runs T (B.bass p.a) (B.bass p.b) b (p.beam r dye m t) :=
  ⟨ProLattice.fiber_stone .., ProLattice.fiber_stone ..,
    ProLattice.disk_compact .., ProLattice.disk_compact ..,
    stable ((B.bass_ok _).compact _ ht).stable⟩

def HalfTurn (w : HZ) (price : HR)
    (x : Arrays T U I left J) (y : Arrays T U I right J) : Prop :=
  ∃ u v,
    Cushion T U I left w x u ∧
    Cushion T U I right w y v ∧
    Link (T.zoom U) s r u v (Slide dye I _ _ price)

abbrev Ignited (a : ℕ → ℕ) (b : ℕ → ℝ)
    (m : ℕ → ℕ) [∀ n, NeZero (m n)] (t : ℕ → ℝ)
    (x : Arrays T U I left J) (y : Arrays T U I right J) : Prop :=
  Rolls T U left right a b (fun n => (s n).beam r dye (m n) (t n)) x y

variable {B T U I s r}
  {a : ℕ → ℕ} {b : ℕ → ℝ}
  {m : ℕ → ℕ} [∀ n, NeZero (m n)] {t : ℕ → ℝ}
  {w z : HZ} {price : HR}
  {x : Arrays T U I (fun n => B.bass (s n).a) J}
  {y : Arrays T U I (fun n => B.bass (s n).b) J}

private lemma ignited_iff (ht : ∀ᶠ n in uf.f, 1 ≤ t n) :
    Ignited B T U I s r a b m t x y ↔
    ∃ (u : J → Hold (T.zoom U) I (fun n => (s n).a))
      (v : J → Hold (T.zoom U) I (fun n => (s n).b)),
      Covers T U left a b x (fun j => T.assocPi U I _ (u j)) ∧
      Covers T U right a b y (fun j => T.assocPi U I _ (v j)) ∧
      Received (T.zoom U) s r dye m t u v := by
  exact rolls_iff T U left right a b (fun n => (s n).beam r dye (m n) (t n))
    (fun _ => Cardinal.mk (ℚ × D.E.M))
    (.of_forall fun _ => TanShift.zoom_big_card T.target)
    (.of_forall fun _ => TanShift.zoom_small_card D.E)
    (Eventually.mono ht fun _ h => runs B T r _ _ _ h) x y

lemma start
    (ha : (uf.cls fun n => (a n : ℤ)) * z = w * drone)
    (hb : ∀ n, 0 ≤ b n) (below : uf.cls b ≤ w.intReal)
    (ht : ∀ᶠ n in uf.f, 1 ≤ t n) (low : uf.cls t ≤ price)
    (hm : ∀ᶠ n in uf.f, mg n ∣ m n)
    (h : Ignited B T U I s r a b m t (U.hz _ z x) (U.hz _ z y)) :
    HalfTurn B T U I s r w price x y := by
  obtain ⟨u,v,c,d,recv⟩ := (ignited_iff ht).mp h
  exact ⟨u,v,c.cushion ha hb below,d.cushion ha hb below, link_slide B hm ht low recv⟩

lemma finish
    (ha : (uf.cls fun n => (a n : ℤ)) = w * drone)
    (hb : ∀ n, 0 ≤ b n) (above : ∀ c, QP c → c * w.intReal ≤ uf.cls b)
    (ht : ∀ᶠ n in uf.f, 1 ≤ t n) (high : ∀ c, QP c → c * price ≤ uf.cls t) (hp : 1 ≤ price)
    (hm : Headroom m)
    (h : HalfTurn B T U I s r w price x y) :
    Ignited B T U I s r a b m t x y := by
  obtain ⟨u,v,c,d,link⟩ := h
  exact (ignited_iff ht).mpr
    ⟨u,v,c.covers ha hb above,d.covers ha hb above, received_slide B hm hp high link⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
