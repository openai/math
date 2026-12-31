module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Gaze

/-!
# Full-palette unary salaried station aimed along a ray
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


/-- Aimed through the given plan and one unary slot. -/
structure Look (t : Ray g d) (p : AbsPlan g K) (R : RGov g K L)
    (n : ℕ) (x : Ramp g.clock I) (i : R.Pad U) : Prop extends p.Stand R x i where
  here : t.Here p U x
  slots : x.shape.slots = {n}

variable {n : ℕ}

namespace Look

variable (h : Look t p R n x i)
include h

lemma legal : t.Legal p x.shape := h.here.legal h.eligible
lemma ne : x.shape.Nonempty := h.eligible.nonempty

lemma fits {q} (u : RUp R q) :
    (p.plate R (t.copy x.shape I)).Apt x.shape x.shape i :=
  (h.toStand.wall u h.here.still).apt

lemma via {q} (u : RUp R q) (k : Look t p R n y j)
    (le : Ramp.LE U.f x y) :
    (p.plate R (t.copy y.shape I)).Apt x.shape y.shape i :=
  (p.noon u h.eligible.ok U).expand h.eligible.toVariegated
    (k.legal.wax.eligible U).toVariegated (le.trans k.here.still.same) h.apt

variable [Serre.Available.{0}] {D : Depot L} [Theme.GrowLaw]

lemma walk {q} (u : RUp R q) (k : Look t p R n y j) (le : Ramp.LE U.f x y)
    (pace : i.tempo ≤ j.tempo) (l : D.BasicLaw) :
    D.walk (R.years I) (p.plate R y) x.shape y.shape i j =
      D.walk (R.years I) (p.plate R (t.copy y.shape I)) x.shape y.shape i j := by
  have a := p.noon u h.eligible.ok U
  have b := a.stretch k.eligible.toVariegated
    (k.legal.wax.eligible U).toVariegated k.here.still.same h.ne le.sub
  have e := a.expand h.eligible.toVariegated k.eligible.toVariegated le h.apt
  exact b.walk l e (Theme.Patch.fits ⟨le.sub.trans k.apt.pal.1,k.apt.pal.2⟩
    k.apt.in_time k.apt.works) pace

end Look
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
