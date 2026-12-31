module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Name sighted star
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

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X Y : Col → g.clock.Color}
    {l f : Fold g.d.Leg}


lemma Aim.visit (h : Aim d l f X p R n x i) : (ray d l f X).visit.OK :=
  h.ok.visit h.here.mem

lemma Aim.fits (h : Aim d l f X p R n x i) (a) (ha : a ∈ x.shape) :
    (ray d l f X).visit.Fits (X a) :=
  (h.look.legal.wax.fits a ha).visit h.here.mem

lemma Aim.chamber (h : Aim d l l X p R n x i) (a) (ha : a ∈ x.shape) :
    g.clock.Chamber d.p l (X a) :=
  or_self_iff.mp (h.fits a ha)

lemma Aim.same (h : Aim d l f X p R n x i) (h' : Aim d l f Y p R n x i)
    (a) (ha : a ∈ x.shape) : X a = Y a :=
  let ⟨_,e,e'⟩ := ((h.here.still a ha).and (h'.here.still a ha)).exists
  e.symm.trans e'

lemma Aim.star (h : Aim d l f X p R n x i) :
    Function.Surjective (g.clock.polar fun a : x.shape => X a) := by
  have s : Paints mainU 0 x.toRamp X := by
    intro a ha
    simp only [Pi.zero_apply, neg_zero, ClockData.shift_zero]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm (h.here.still a ha))
  intro v
  obtain ⟨z,e⟩ := s.spans h.pal.stars le_rfl v
  exact ⟨_, e⟩

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
