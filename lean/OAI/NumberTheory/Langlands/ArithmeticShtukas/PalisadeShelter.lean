module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Deficit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boundary

/-!
# Shelter

Epic specialization of the ceiling; if matched with Actual, the cut
must be a summand. Indeed the Actual cut is a summand, and stays such
both under loading into the Episode room, and forming the Era.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

def Shelter {C : Ac.{0}} [Abel C] {X : C} (p : Sb X) :=
  ∃ f : Mor X X, f.Idem ∧ p = f.range

lemma shelter_era {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    [Serre.Available.{0}]
    (m : ULPlan U C) (X : m.cat) (q : ∀ i, Sb (X.rep i)) (h : ∀ i, Shelter (q i)) :
    Shelter (m.sub X q) := by
  choose f i e using h
  refine ⟨m.map X X f, ?_, ?_⟩
  · rw [Mor.Idem, ← ULPlan.map_seq]
    exact m.map_congr _ _ i
  rw [← ULPlan.sub_range]
  exact m.sub_congr _ e

lemma Shelter.time_taut
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {A : I → Cloud}
    [∀ i, QLinear (A i).C] [∀ i, (A i).Central]
    {W} {m : Sky A U W}
    {X : m.plan.cat} {p : Sb X} (hp : Shelter p) (r) :
    Taut (time m r X) p := by
  obtain ⟨f, i, rfl⟩ := hp
  exact taut_projector i (time_nat ..)

namespace Pad.Fits

variable {C : Ac.{0}} [Abel C] {X Y : C} {p : Pad X Y} {q} (h : p.Fits q)
include h

lemma top : q.hi = p.pad.range := by
  rw [Sq.hi, h.pull, lift, Mor.pull_top, inf_top_eq]

lemma shelter : Shelter q.hi :=
  ⟨_,h.pad_idem,h.top⟩

end Pad.Fits

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G] {R : Graded N G} (c : Coat R)

def cameoPad (g) := splitPad (c.π.app g) (c.i.app g) (c.σ g) (c.ρ g)

theorem cameo_fit {C : Ac.{0}} [Abel C] (F : AF N C) (g) :
    ((cameoPad c g).map F).Fits (c.cameo F g) :=
  splitPad_fits _ _ _ _ (c.σπ g) (c.iρ g) _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open Cloud Vista
open scoped Ac
variable [Wires.ExtensionKit.{0,0}]

lemma Hull.Ferry.shelter {q : Hull} {w} (s : q.Ferry w)
    (X : q.N) (p : q.Bags w X) (h : ∀ i, Shelter (p i)) :
    Shelter (s.ship X p) := by
  choose f i e using h
  refine ⟨s.load X X f, ?_, ?_⟩
  · rw [Mor.Idem, ← s.seq]
    exact congrArg _ (funext i)
  rw [← Mor.push_top, ← s.top, ← s.push]
  exact congrArg _ (funext (fun j => (e j).trans (Mor.push_top _).symm))

lemma Fleet.shelter_rootHiA (q : Fleet) (w g) :
    Shelter (q.rootHiA w g) :=
  (q.ferry w).shelter (q.coeff g) _ fun _ => (cameo_fit ..).shelter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
