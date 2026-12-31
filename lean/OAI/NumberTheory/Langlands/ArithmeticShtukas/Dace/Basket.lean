module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Braided
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Reed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Flush
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Waveless
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler

/-!
# Braiding via stitched rulers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

open Projector
variable {t : Twin} {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

variable (W : u.Awake t.face (joint r))

abbrev quoteAt (p : Tracer a t d s) (z) := (slot p z).val.tag.width

private lemma high {p : Tracer a t d s} {σ : Strait t}
    (w : ∀ v, ∀ᶠ z in probeHigh d, σ.Wide (costAt p v z)) :
    (atelier a t).High p := by
  intro i
  obtain ⟨c, rfl⟩ := (a.bow.nameEquiv t.face (joint r)).surjective i
  exact (w c.y).mono fun z h => (day_iff (slot p z) c).mp h.1

private lemma held {p : Tracer a t d s} {q : Tracer o t d s}
    (eq : ∀ z, quoteAt q z = quoteAt p z) :
    HoldsOn W p q := by
  intro c z h
  change t.face.White (0 + c.1.1.width + quoteAt q z)
  rw [eq]; exact h

variable [DayLaw] [CastLaw] [CanvasLaw] [Test.OperatorLaw]

lemma fits {p : Tracer a t d s} (i : Reed p) (ok : Rigged a t) : (rigOf i).Fits := by
  have k := flush ok
  obtain ⟨_, h⟩ := ok
  obtain ⟨_,_,_,h⟩ := h.age
  intro x z
  obtain ⟨c,rfl⟩ := (a.bow.nameEquiv _ _).surjective x
  intro l
  have v := k.buoy ((day_iff (slot p z) c).mpr l)
  exact (Brine.short_iff _).mp (v.mini (steady_of_age h))

variable {σ : Strait t}

/-- Ruler pencil. -/
structure Straw (a : Room K r) (t : Twin) {ι : Type} [Fintype ι]
    (d : ι → ℕ) (s : Lab.Stencil ι t.face) where
  ruler : Ruler a.bow.M Idle (Probe.Line ℚ d)
  ok : ruler.Calibrated (book a t).edict s

variable (x : Straw a t d s) (y : Straw o t d s)

abbrev Straw.p : Tracer a t d s := x.ok.pencil
abbrev Straw.reed : Reed x.p := x.ruler.reel.map

omit [CanvasLaw] [Test.OperatorLaw] in
lemma Straw.read (ok : Rigged a t) : Reads x.reed := by
  obtain ⟨_,h⟩ := ok
  obtain ⟨_,_,_,h⟩ := h.age
  intro i z z' f hz hz'
  exact h.prod.toStocked.cast.map i (x.ok.go f) hz hz'

theorem basket (cov : s.Covers t.face.cone)
    (en : s.route.Enters (Lab.orthant ι) t.face.cone)
    (a₀ : Rigged a t) (o₀ : Rigged o t)
    (eq : ∀ z, (y.ruler.tag z).width = (x.ruler.tag z).width)
    (wide : ∀ v, ∀ᶠ z in probeHigh d, σ.Wide (costAt x.p v z))
    (b : (beam e t).Sync (rigOf x.reed) (rigOf y.reed)) :
    Braided W σ x.p y.p where
  cover := cov
  enters := en
  high := high wide
  cost v z := congrArg (v.width + ·) (eq z)
  wide := wide
  lace v z hz n := by
    obtain ⟨b⟩ := b.splice (plugged_beam t u).whole
    exact sew W (x.read a₀) (y.read o₀) (fits _ a₀) b n (held W eq) v z hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
