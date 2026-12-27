module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Fast

/-!
# Playing sharply supplies `Reads`
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

open Phase (wave)

/-- Precise shifts for all keys. -/
def Vocal (k : Keys (Cp p) M W) (i) (a : Actor p (W.V i)) :=
  ∀ μ rev, ∃ (u : Pitch) (c : Console _ _ u), Sounds k i μ rev c ∧ a.Sharp c

variable {B I J : Band} {j : ℤ} {l r : ℝ}

lemma bounds {x} (hx : x ∈ times B) :
    slow p B j ≤ wave p j x ∧ wave p j x ≤ ((p : ℕ) : ℝ)^j * B.snd :=
  ⟨mul_le_mul_of_nonneg_left hx.1 (by positivity), mul_le_mul_of_nonneg_left hx.2 (by positivity)⟩

lemma Lands.flight (h : Lands p B j I J l r) (hr : r ≤ slow p B j) :
    ∀ x ∈ times B, Actor.Flight I J r (wave p j x) := by
  obtain ⟨-, -, -, -, hw, hl, hu⟩ := h
  intro x hx
  have ⟨h1, h2⟩ := bounds (p:=p) (j:=j) hx
  exact ⟨hw, hr.trans h1, hl.trans (add_le_add le_rfl h1), (add_le_add le_rfl h2).trans hu⟩

lemma Vocal.reads {a} (h : Vocal k i a) (van : a.Vanishes i.dur) :
    Reads k i (hear a) where
  commute x μ b t := by
    obtain ⟨u,c,s,g⟩ := h μ b
    cases x with
    | inl S => exact g.time S _ (s.mem t)
    | inr x => exact g.scalar x _ (s.mem t)
  fast μ rev B _ j I J hl b := by
    obtain ⟨u,c,s,g⟩ := h μ rev
    rw [residue_eq,s.H,s.taylor,s.jet]
    refine sends_push.mp (g.fast van (s.span.mp hl.1) (s.span.mp hl.2.1)
      (hl.flight (sub_le_self _ (le_max_right ..))) (fun x hx => ?_) b)
    refine le_trans ?_ (bounds hx).1
    linarith [J.length_nonneg,hl.2.2.2.2.1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
