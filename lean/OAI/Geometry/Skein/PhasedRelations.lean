import OAI.Algebra.BigradedComplex.DGAlgebra
import OAI.Geometry.Skein.SeparatingCut.Grading
import OAI.Geometry.Skein.SeparatingCut.PhasedGluing

/-!
The generating relations on phased fillings retain the reparametrizations and supported isotopies
realizing each change. Their differences lie in the free complex vector space on fillings.
-/

/-! The choice of degreewise linear sections will allow comparison homotopies (additive
bookkeeping, through **geometric** generators) for all positions of a cut. -/

namespace OAI.Geometry.Skein.RelativeFilling

noncomputable section
open OAI.Algebra.BigradedComplex

abbrev FreeModule (A : Type) := A →₀ ℂ

namespace FreeModule
open Finsupp
variable {A B M N : Type}
  [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]
variable (w : A → Degree)

def basisVector (a : A) : FreeModule A := single a 1

def linearCombination (f : A → M) : FreeModule A →ₗ[ℂ] M := Finsupp.linearCombination ℂ f

@[simp] lemma linearCombination_basisVector (f : A → M) (a : A) : linearCombination f (basisVector a) = f a := by simp [linearCombination, basisVector]

/-- Rewrite from *any* value of the coefficient. -/
theorem single_eq_smul_basisVector (a : A) (x : ℂ) : single a x = x • basisVector a := by
  simp [basisVector]

@[elab_as_elim]
theorem induction {p : FreeModule A → Prop} (x : FreeModule A)
    (_zero : p 0)
    (_single : ∀ (a : A), p (basisVector a))
    (_smul : ∀ (c : ℂ) (z), p z → p (c • z))
    (_add : ∀ z w, p z → p w → p (z+w)) : p x := by
  induction x using Finsupp.induction_linear with
  | single a x => rw [single_eq_smul_basisVector a]; exact _smul _ _ (_single a)
  | zero => exact _zero
  | add _ _ h g => exact _add _ _ h g

theorem ext_basisVector {f g : FreeModule A →ₗ[ℂ] M} (h : ∀ a, f (basisVector a) =
      g (basisVector a)) :
    f = g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)

end FreeModule

end

end OAI.Geometry.Skein.RelativeFilling

/-! ## Elementary relative transitions -/

namespace OAI.Geometry.Skein.RelativeFilling

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph Skein SeparatingCut
open OAI.Algebra.BigradedComplex
noncomputable section

variable {S : Ambient}

namespace GeneratingRelation

inductive SlotReparametrization : List (Slot S) → List (Slot S) → Type where
  | nil : SlotReparametrization [] []
  | cons {x y : Slot S} {l r} (f : LinkEquiv x.link y.link)
      (h : x.port.Reparametrization y.port f.map)
      (e : y = ⟨y.port, y.link, x.deg, S.ballData.reparam f x.deg x.label⟩)
      (t : SlotReparametrization l r) : SlotReparametrization (x::l) (y::r)

namespace SlotReparametrization
variable {l r : List (Slot S)}

theorem forall₂_reparametrized (p : SlotReparametrization l r) : List.Forall₂ Slot.Reparam l r := by
  induction p with
  | nil => exact .nil
  | cons f h e _ g => exact .cons ⟨f,h,e⟩ g

theorem nonempty_of_forall₂ (p : List.Forall₂ Slot.Reparam l r) :
    Nonempty (SlotReparametrization l r) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons e _ ih =>
    obtain ⟨f, h, e⟩ := e
    obtain ⟨t⟩ := ih
    exact ⟨.cons f h e t⟩

end SlotReparametrization

structure SupportedIsotopy (m : PositiveDiffeomorph S) (U : Set S.X) where
  isotopy : Isotopy m.f
  supported : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, isotopy.step t y = y

namespace SupportedIsotopy
variable {m : PositiveDiffeomorph S} {U : Set S.X}

theorem isotopic (g : SupportedIsotopy m U) : m.IsotopicIn U := ⟨g.isotopy, g.supported⟩

end SupportedIsotopy

end GeneratingRelation

variable {a b : Boundary S}

inductive GeneratingRelation (α : PhasedBoundary a) (β : PhasedBoundary b) : Type where
  | linearity {r s : ℂ} {F G K : PhasedFilling α β} (h : RelativeFilling.LinearAt r s F.rep G.rep K.rep)
      (e : F.AgreeOnSlab G) (d : F.AgreeOnSlab K)
  | swap {F G : PhasedFilling α β} (h : RelativeFilling.SwapAt F.rep G.rep) (e : F.AgreeOnSlab G)
  | reparametrize {F G : PhasedFilling α β} (index : GeneratingRelation.SlotReparametrization F.rep.slots G.rep.slots)
      (frame : EqOn F.rep.frame G.rep.frame (exterior a b F.rep.slots)) (e : F.AgreeOnSlab G)
  | substitute {F G : PhasedFilling α β} (h : RelativeFilling.PlugAt F.rep G.rep) (e : F.AgreeOnSlab G)
  | isotopy (F : PhasedFilling α β) (m : PositiveDiffeomorph S) (h : GeneratingRelation.SupportedIsotopy m (S.gap a.time b.time))
  | changePhase {F G : PhasedFilling α β} (h : PhasedFilling.PhaseChange F G)

namespace GeneratingRelation
open FreeModule
variable {α : PhasedBoundary a} {β : PhasedBoundary b}

def source : GeneratingRelation α β → PhasedFilling α β
  | .linearity (F:=F) .. | .swap (F:=F) .. | .reparametrize (F:=F) .. | .substitute (F:=F) .. | .isotopy F .. |
    .changePhase (F := F) .. => F

def difference : GeneratingRelation α β → FreeModule (PhasedFilling α β)
  | .linearity (r:=r) (s:=s) (F:=F) (G:=G) (K:=K) .. => basisVector F - (r • basisVector G + s • basisVector K)
  | .swap (F:=F) (G:=G) h _ => basisVector F - h.sign • basisVector G
  | .reparametrize (F:=F) (G:=G) .. | .substitute (F:=F) (G:=G) .. | .changePhase (F:=F) (G:=G) .. =>
    basisVector F - basisVector G
  | .isotopy F m h => basisVector F - basisVector (F.push m h.isotopic.within)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Equivalent test, on individual edits. -/
theorem respects_of_vanishes (f : PhasedFilling α β → M) (v : ∀ p : GeneratingRelation α β,
      PhasedModule.total f p.difference = 0) :
    PhasedFilling.Respects f where
  linear h e d := sub_eq_zero.mp (by
    simpa only [difference, map_sub, map_add, map_smul,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using v (.linearity h e d))
  swap h e := sub_eq_zero.mp (by
    simpa only [difference, map_sub, map_smul,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using v (.swap h e))
  reparam h e := sub_eq_zero.mp (by
    simpa only [difference, map_sub,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using
      v (.reparametrize (Classical.choice (SlotReparametrization.nonempty_of_forall₂ h.slots)) h.frame e))
  plug h e := sub_eq_zero.mp (by
    simpa only [difference, map_sub,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using v (.substitute h e))
  phaseChange h := sub_eq_zero.mp (by
    simpa only [difference, map_sub,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using v (.changePhase h))
  move F m h := sub_eq_zero.mp (by
    simpa only [difference, map_sub,
      show (@basisVector (PhasedFilling α β)) = PhasedFilling.word from rfl, PhasedModule.total_word] using
      v (.isotopy F m ⟨h.choose, h.choose_spec⟩))

variable (Q : GradingRule S)

/-- On the boundary of the homotopy (no −1 yet). -/
def degree (p : GeneratingRelation α β) := Q.deg p.source.rep

end GeneratingRelation

end

end OAI.Geometry.Skein.RelativeFilling
