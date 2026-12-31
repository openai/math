module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Traces.Trace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Paddle.Paddle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Bump
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Leaf properties in palette

External summaries for applying warp surgery.

* Merit: warp flatness, loom and boost.
* Traces: relation for pairs and forests.
* Repair: additionally a paddle and synchronized pin guards for edges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

namespace Warp

/-- The unary patch retains merit, with some extra rug. -/
structure Merit (p : ℕ) (X : Warp R (Paint K)) (t : Bed (Pole K) (Seam K) ℝ) : Prop where
  flat : X.Flat p
  loom (m : ℕ) : (X.F m).Loom t (shortRoad K)
  boost (m : ℕ) : (X.F m).Boost t (shortRoad K)

def Traces (X Y : Warp R (Paint K)) : Prop :=
  ∀ m, (X.F m).Traces (Y.F m)

theorem Traces.refl (X : Warp R (Paint K)) : X.Traces X :=
  fun _ => Fabric.Traces.refl _

theorem Traces.trans {X Y Z : Warp R (Paint K)} (h : X.Traces Y) (k : Y.Traces Z) :
    X.Traces Z := fun m => (h m).trans (k m)

end Warp

/-- Along seams the endpoint timers eventually guard one another. -/
def Fabric.Cotuned (p : ℕ) [Fact p.Prime] (F : Fabric R (Paint K)) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃e : Seam K⦄, 0 ≤ e → HasCompactSupport e →
    ∀ a : ℝ, 0 ≤ a → ∃ b : ℝ, 0 ≤ b ∧
      F.Guard {timer p (tack K i) a, seam i j e} (timer p (tack K j) b)

/-- Inputs sufficient for transferring merit and guards by unary surgery. -/
structure Warp.Repair (p : ℕ) [Fact p.Prime] (X : Warp R (Paint K))
    (t : Bed (Pole K) (Seam K) ℝ) : Prop extends Warp.Merit p X t where
  paddle (m : ℕ) : (X.F m).Paddle t (shortRoad K)
  cotuned (m : ℕ) : (X.F m).Cotuned p

variable {p : ℕ} [Fact p.Prime] {F G : Fabric R (Paint K)}
  {t : Bed (Pole K) (Seam K) ℝ}

theorem Fabric.Traces.timer_seam (h : F.Traces G)
    {i j : ℕ} (ne : i ≠ j) {e : Seam K} (he : 0 ≤ e) (hc : HasCompactSupport e)
    {a : ℝ} (ha : 0 ≤ a) {k : ℕ} {g}
    (hg : F.Guard {timer p (tack K k) a, seam i j e} g) :
    G.Guard {timer p (tack K k) a, seam i j e} g :=
  h.mark_seam ne he hc
    (mark_nonneg.mp (map_nonneg (timer p (tack K k)) ha)) hg

theorem Fabric.Traces.cotuned (h : F.Traces G)
    (s : F.Cotuned p) : G.Cotuned p := by
  intro i j ne e he hc a ha
  obtain ⟨b, hb, hg⟩ := s ne he hc a ha
  exact ⟨b, hb, h.timer_seam ne he hc ha hg⟩

theorem Fabric.Traces.paddle (h : F.Traces G)
    (s : F.Paddle t (shortRoad K)) : G.Paddle t (shortRoad K) := by
  intro i j e ne he hc a ha
  obtain ⟨_, _, _, _, hp, hq, x, y, m, hg, hh⟩ := s ne he hc a ha
  exact ⟨_, _, _, _, hp, hq, x, y, m, h.mark_seam ne he hc hp hg, h.mark_seam ne he hc hq hh⟩

theorem Fabric.Traces.covered (h : F.Traces G) (s : F.Covered) : G.Covered :=
  fun i _ _ m => h.crt (s i m)

theorem Fabric.Paddle.bump (h : F.Paddle t (shortRoad K))
    (x : ℕ) (b : ℝ) : F.Paddle (t.bump x b) (shortRoad K) := h

theorem Packets.bed_timer_shift (P : Packets K) (w : ℕ → ℝ) (x : ℕ) (b : ℝ) :
    (P.bed w).shift (timer p (tack K x) b) x = b * Real.log p := by
  simp [timer_apply, tack_eq, Spot.tick_top_width]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
