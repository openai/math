module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Tune

/-!
# Splitting a spectator

Here we establish the geometry of steps, in particular the box split
at each active page.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Gait Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Complementary steps as in the splitting law. -/
structure Tripod (D : Cadre K) (S : Finset (Place ℚ)) (A : Finset ℕ) (z : ℕ)
    (d d' e : Desk K) : Prop where
  left : Step D S A z d e
  right : Step D S A z d' e
  cut : REC.Split (D.b z) (d.v z) (d'.v z) (e.v z)

variable {D : Cadre K} {S : Finset (Place ℚ)}
  {A : Finset ℕ} {z : ℕ} {d d' e : Desk K} {x : ℕ}

theorem page_high (h : d.Plays D S) (x k : ℕ) : BoxHigh D.b (d.page x k) := by
  rw [← h.b]
  exact h.pad_box x (d.nice_run k).1

private theorem stamp (d : Desk K) (h : x ≠ z) (k : ℕ) : d.page x k z = d.v z := by
  simp [Desk.page, Desk.pad, Desk.zero, h]

namespace Step
variable (s : Step D S A z d e)
include s

theorem ne (hx : x ∈ A) : x ≠ z := ne_of_mem_of_not_mem hx s.idle

theorem shared (hx : x ∈ A) : d.Shared x e where
  pins := s.src.seats.trans s.dst.seats.symm
  basis := s.src.b.trans s.dst.b.symm
  le i := by
    rcases eq_or_ne i z with rfl | h
    · exact s.le
    exact (s.off i h).le
  keep := s.off _ (s.ne hx)

private theorem tune : e.tune z (d.v z) = d := by
  change Desk.mk e.b e.S _ = Desk.mk d.b d.S d.v
  refine Desk.mk.injEq .. |>.mpr ⟨s.dst.b.trans s.src.b.symm,
    s.dst.seats.trans s.src.seats.symm, Finsupp.ext fun i => ?_⟩
  rcases eq_or_ne i z with rfl | h
  · simp
  simp [h, s.off i h]

theorem form :
    ∃ (o : Desk K), o.Plays D S ∧ ∃ a c : Pole K,
      a ≤ c ∧ d = o.tune z a ∧ e = o.tune z c :=
  ⟨e, s.dst, _, _, s.le, s.tune.symm, (e.tune_self z).symm⟩

private theorem owns (hx : x ∈ A) (k : ℕ) :
    d.page x k = e.page x k - Finsupp.single z (e.v z - d.v z) := by
  have a := e.tune_page (s.ne hx) (d.v z) k
  rw [s.tune] at a
  rw [a]
  ext i : 1
  rcases eq_or_ne i z with rfl | hi
  · simp [stamp e (s.ne hx)]
  simp [hi]

end Step

namespace Tripod
variable (s : Tripod D S A z d d' e)
include s

theorem swap : Tripod D S A z d' d e where
  left := s.right
  right := s.left
  cut := {
    apart := s.cut.apart.symm
    zero := s.cut.zero.trans (add_comm ..)
    left := s.cut.right
    right := s.cut.left }

theorem form :
    ∃ (o : Desk K), o.Plays D S ∧ ∃ a b c : Pole K,
      REC.Split (o.b z) a b c ∧ d = o.tune z a ∧ d' = o.tune z b ∧ e = o.tune z c :=
  ⟨e, s.left.dst, d.v z, d'.v z, e.v z, by rw [s.left.dst.b]; exact s.cut,
    s.left.tune.symm, s.right.tune.symm, (e.tune_self z).symm⟩

theorem pages (hx : x ∈ A) (k : ℕ) :
    BoxSplit D.b z (e.v z - d.v z) (e.v z - d'.v z)
      (e.page x k) (d.page x k) (d'.page x k) where
  high := page_high s.left.src x k
  v_eq := by rw [s.left.owns hx, sub_add_cancel]
  w_eq := s.right.owns hx k
  inf := s.cut.apart
  width := by
    rw [boxWidth, stamp d (s.left.ne hx)]
    have m : D.b z + Pole.width (e.v z) =
        Pole.width (e.v z - d.v z) + Pole.width (e.v z - d'.v z) := s.cut.zero
    rw [map_sub] at m
    linarith

end Tripod

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
