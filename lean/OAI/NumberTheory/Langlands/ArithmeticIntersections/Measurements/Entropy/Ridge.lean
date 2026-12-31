module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Stocked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.PanesLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep

/-!
# N ridge for literal K
Statement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false


open Horiz (Sweep Forecast Bins)
variable [VerticalSystem]

variable {V : Venue}

/-- Ridge conclusion for all venues.
`Selection`: **any** choice of the specials; `Stocked` asks
that the relevant palette can issue them. In particular
take `special U` for a palette set U containing w.P. -/
def Ridge (w : Sweep) (F : Forecast) (b : Fin w.J → Bins) : Prop :=
  ∀ (V : Venue) (_ : w.P.F ∈ V.fields) (P : File V → Prop),
    Selection P → Stocked P w.P →
    ∀ (l : Law P) (h), l.MinimalHeight h →
      ∃ x : ∀ j, Suite V P l.rigid (w.req b j),
        w.total b (fun j => showings (x j) h) < w.J * w.target F

/-- We can always use lanes in the boxes starting at 0, at all resolutions. -/
lemma Bundle.Registers.reset_box [SaveAPI] {u : Bundle V} {r : Leaf} {n : ℕ}
    (h : u.Registers r n) :
    ∃ y : Fin n → u.file.L → 𝓞 r.P.F,
      u.port.code = ⨆ i, info (y i) ∧
      (∀ ρ, u.file.A.Realizes ρ → ∀ i, r.Writes (u.page ρ) (y i)) ∧
      ∀ i a j, r.P.basis.repr (y i a) j ∈ Set.Ico (0:ℤ) r.N := by
  obtain ⟨y,e,w⟩ := h
  choose c g using fun i => (w _ u.file.A.realizes_pick i).box.translate
  let z i := y i - fun _ => c i
  have hz (i) : info (z i) = info (y i) :=
    Setoid.ext fun _ _ => sub_left_inj
  exact ⟨z, by simp_rw [hz]; exact e,
    fun _ r i => ⟨(g i).box,fun v => (hz i).symm ▸ (w _ r i).typed v,
      fun v => ((w _ r i).tag v).sub (View.tag_const _)⟩,
    g⟩

end Literal

namespace Horiz

variable {lens : Unit} [Observer lens]
variable [VerticalSystem]

/-- N:ridge comparison theorem in a fixed vertical price theory. -/
def RidgeLaw (F : Forecast) : Prop :=
  ∀ w : Sweep, w.Valid F → ∃ b, w.Good b ∧ Literal.Ridge w F b

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
