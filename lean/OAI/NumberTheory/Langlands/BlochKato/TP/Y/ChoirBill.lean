module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.EncoreSeal
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Border
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Ready

/-!
# Charge for a seam-wall interpolation at wide widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

open Light Slot Filter
open scoped NNReal
variable {x y M : ℕ} {e : Profile K}


def lyricSurcharge (χ : Chime K d) (g : Turn (d → GaussRat)) (M : ℕ) (e : Profile K) :=
  Nat.card (J M) * Real.log (Nat.card (J M)) *
    χ.charge e (GaussRat.toComplex ∘ g.u) (GaussRat.toComplex ∘ g.v)

namespace Scene
variable {R W} (s : Scene R W) [NeZero M] {g : Turn (d → GaussRat)}
include s

theorem queue_fin (D) : W.E.length (queue W M D) ≠ ⊤ :=
  ((s.flick_lit (M := M) zero_ne_one).small D).finite

private theorem lineout_add (he : Gentle e) (D) :
    (lineout R W M x y e D).toAddSubgroup =
      R.catalog.seam (W.B.pulse (J M)) x y e D := by
  rw [s.lineout_eq he, notchSeam, (s.gallery.sound x y he).slot_add,
    s.gallery.pulse _ _ he,Real.toNNReal_one,one_smul]

variable [RadAPI] {τ : ℝ} {D : Costs K}

theorem choir_bill (du : Duet w g) (hit : Paint χ.weight M g.w) (fair : Fair R e τ)
    (deck : Decked g.x g.y D) (i j : Place ℚ) :
    ∀ᶠ t : ℝ in atTop,
      let D' := D + t • breeze K g.x g.y i j
      let U := queue W M D'
      let N := net R W g M e D'
      (∑ k, W.E.drop U (N k)) - W.E.drop U (⨅ k, N k) ≤ lyricSurcharge χ g M e := by
  have ch := du.charge hit deck i j i τ 0 (r := 0) zero_lt_one (by simp)
  rw [zero_smul,add_zero,add_zero] at ch
  let q := Slot.Rate.mixed R χ e g.u g.v τ
  filter_upwards [ch] with t bill
  intro D' U N

  let f := Real.log (Nat.card (J M))
  let r := g.rim (sky K) w χ.weight f D'
  obtain ⟨ok,rf⟩ : Permit r (Fintype.card (J M)) q.τ 0 1 1 ∧ r.f = f := bill f
  have wide : r.Wide q.τ := by simpa [Slot.Rim.after] using ok.single.1
  let Z := lineout R W M g.x g.y e D'
  let wall (η) := ((g.wall W.m).shape W.B η).pulse (J M) D'
  have he := fair.1.gentle
  have len : Global W.E.dime U.toAddSubgroup Z.toAddSubgroup wall r q := by
    rw [show U.toAddSubgroup = _ from Budget.slot_add W.excellent.radial.closed D',
      show Z.toAddSubgroup = _ from s.lineout_add he D']
    exact (s.slot.pulse (J M) g hit.pos D').seam
      (ready_mixed s.triangular s.sound fair.2 fair.1 _ _) wide

  have price : lyricSurcharge χ g M e = Fintype.card (J M) * r.f * q.q false := by
    rw [rf,← Nat.card_eq_fintype_card]
    rfl
  rw [price]
  refine border len ok (J.into M) ?_ (s.queue_fin D') (s.lineout_le he D')
    (s.net_le hit he D') (s.net_detect du hit fair (deck.raise i j t))
  intro k
  dsimp only [N,net,noteWall]
  rw [Submodule.sup_toAddSubgroup,(s.note_wall_sound hit k).slot_add]
  rfl

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
