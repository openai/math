module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent

/-!
# The spread at a sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Filter Topology Lab
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {i : G.Pad U} {S : J → Type} {Z : ∀ j, UFrame (S j)}
variable (l : D.BasicLaw) (s : v.Sound) (hp : p.Short)
include l s hp

namespace Bonus

variable {B C : Bonus D v} (hb : B.Regular p A) (hc : C.Regular p A)
variable (π : (V.bind Z).Reindex U) (d ν : I → Multiplier)
variable (t : ∀ j, Tempo (Z j))
variable (ci : V.CI) (bij : Function.Bijective π)
variable (hi : G.Works p A i)
variable (hj : ∀ᶠ j in V.f, G.Works p A (i.piece (π.piece j) (t j)))
variable (sy : ∀ᶠ j in V.f, i.tempo.Sync (π.piece j) (t j))

include hb ci hj

lemma Regular.solvent :
    Venue.Solvent V (D.crowd (v.years d) π p.face i.data).A
      (fun j => B.read (d ∘ π.piece j) (ν ∘ π.piece j) p A (i.piece (π.piece j) (t j))) := by
  obtain ⟨M,m⟩ := hb.honest
  exact ⟨⟨ci,inferInstance, p.face.light g.dimensions,
    hj.mono fun j h => s.bench l hp (d ∘ π.piece j) h⟩,
    ⟨hj.mono fun j h => m.charge (d ∘ π.piece j) (ν ∘ π.piece j) h,
      M,hj.mono fun j h => m.funds (d ∘ π.piece j) (ν ∘ π.piece j) h⟩⟩

include hc bij hi sy

lemma spread_samples [BookLaw] (f : ℂ →L[ℝ] ℝ) :
    let R := D.crowd (v.years d) π p.face i.data
    ∃ w : R.book.C.Obj → ℝ,
      IsCharge (C := R.book.C.triCat) w ∧
      (∀ X : R.bup.pre.Obj,
        Tendsto (fun j =>
          B.spread C f (d ∘ π.piece j) (ν ∘ π.piece j) p A
            (i.piece (π.piece j) (t j)) (X.1 j)) V.f (𝓝 (w (R.bup.ob X)))) ∧
      (D.scan (v.years d) π p.face i.data).pull w = B.spread C f d ν p A i := by
  have u := hb.solvent l s hp π d ν t ci hj
  have v' := hc.solvent l s hp π d ν t ci hj
  refine ⟨_, diff_charge f u.charge v'.charge, fun X => ?_, ?_⟩
  · exact (f.continuous.tendsto _).comp
      ((u.summable.tendsto u.valid X).sub (v'.summable.tendsto v'.valid X))
  unfold spread
  rw [hb.samples π d ν t ci bij hi hj sy, hc.samples π d ν t ci bij hi hj sy]
  rfl

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
