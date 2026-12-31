module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Ray.Sightline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Wake

/-!
# Gazing through a fixed ray
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Ramp g.clock I}
    {t t' : Ray g d} {c : Face} {i j : R.Pad U}


abbrev width (m : Multiplier) := Draw.width (fun _ : I => m)

lemma width_far (U : UFrame I) (m : Multiplier) : (Draw.after U).Far (width m) :=
  .of_forall (Draw.tendsto U _)


variable [Serre.Available.{0}] {r : Q.RHitch R} {q : Fuel} {m : Multiplier}

abbrev arrow (r : Q.RHitch R) (U : UFrame I) (m : Multiplier) :=
  Q.rEnd r (Draw.after U) (width m)

/-- Shared promotion inputs. -/
structure Primed (r : Q.RHitch R) (q : Fuel) : Prop where
  up : RUp R q
  standing : Q.Standing d q
  ovation : Q.ROvation d r

namespace Primed

theorem finale (h : Primed r q) (v : t.Legal p c) (U : UFrame I) (m : Multiplier) :
    Q.film.Finale ⊤ ⊤ (R.coupon I) Q.dials g.dimensions
      (p.plate R (t.copy c I)) c (fun _ => t.terrain Q) (width m)
      (arrow r U m) (slotScale (t.cost p.vista)) :=
  h.ovation.finale (v.arrives ..) (v.offset U) (width_far U m)

theorem wake (h : Primed r q) (v : t.Legal p c) (U : UFrame I) :
    Q.film.Wake r (Service.tail (Draw.after U)) ⊤ (R.coupon I) g.dimensions c
      (p.plate R (t.copy c I)) (fun _ => t.terrain Q) where
  rise := (h.up.dawn (v.wax.eligible (stage (Draw.frame U)))).sunrise ⊤
  passage over := by
    obtain ⟨_,s⟩ := h.ovation.promo
    have supply := s.passage (v.arrives Q (.id (stage (Draw.frame U)))) over.toUnder
    exact supply

end Primed
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
