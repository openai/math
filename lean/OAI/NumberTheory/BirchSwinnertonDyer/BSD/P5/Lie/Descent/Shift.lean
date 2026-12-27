module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Domain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Move

/-!

# Digit transport

For a matrix of columns, membership in its rationality domain at a
single-letter input just means that the corresponding column on that letter
gives only rational entries. We transport this across a mask test by providing
a square over the slice operators.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Log P3 Module
open scoped ENNReal

variable {r : Realization} {U : r.sat.C} {p : Nat.Primes}

abbrev OneWire (r : Realization) (p : Nat.Primes) := (Raw.unit r.A).finite p

variable {X : Raw (r.F p)}

def pushLetter (r : Realization) (p : Nat.Primes) :=
  Frac.ι none r.W.disc ≫ r.W.toAdic p

/-- This column returns a rational answer on this letter. -/
def Accept (c : OneWire r p ⟶ X) (x : r.W.disc U) :=
  ∀ i, (r.fc p (c.matrix i ())).coeHom (pushLetter r p x) ∈ rationalInputs r U p

lemma accept_axis {j : Type} [Finite j]
    (M : Matrix X.shape j (r.F p)) (a : j) (c : OneWire r p ⟶ X)
    (h : ∀ i, M i a = c.matrix i ()) (x : r.W.disc U) :
    domain M (axis r a x) ↔ Accept c x := by
  have e (i) : vfin M (ad r p j (axis r a x)) i =
      (r.fc p (c.matrix i ())).coeHom (pushLetter r p x) := by
    change coord _ i _ = _
    rw [← comp_apply,← comp_apply,← comp_apply,axis,into,ad,
      Category.assoc,basis_vecMap_assoc,basis_vecMap_assoc,vfin_ext,h]
    rfl
  rw [domain_iff]
  constructor
  · rintro ⟨y,hy⟩ i
    exact ⟨_,(congrFun hy i).trans (e i)⟩
  · intro h'
    choose y hy using h'
    exact ⟨y,funext fun i => (hy i).trans (e i).symm⟩

lemma Accept.move {X : Raw r.AQ} {c : OneWire r p ⟶ X.toFinite p} {x : r.W.disc U}
    (h : Accept c x) (t : BaseOp r U) (g : Bridge U X X)
    (sq : (nearFunctor r U p).map c ≫ g.face p =
      perform p ((r.gaugeUnit U 0).hom ≫ t.coeHom ≫ (r.gaugeUnit U 0).inv) ≫
        (nearFunctor r U p).map c) :
    Accept c (t.coeHom (𝟙 U) x) := by
  let F := nearFunctor r U p
  let σ := sectionAction r U p
  have act : pushLetter r p (t.coeHom (𝟙 U) x) = σ (enter r U p t) (pushLetter r p x) :=
    SliceR.congr_apply (enter_disc r U p t).symm (𝟙 U) x
  intro i
  have e := congrArg (fun a => a.matrix i ()) sq
  simp only [Proj.Hom.matrix_comp,Matrix.mul_apply] at e
  let : Unique ((F.obj (OneWire r p)).shape) := inferInstanceAs (Unique Unit)
  conv_rhs at e => rw [Fintype.sum_unique,show (default : (F.obj (OneWire r p)).shape) = () from rfl,
      perform_unit]
  rw [act]
  change σ ((F.map c).matrix i () * enter r U p t) _ ∈ _
  erw [← e,map_sum,AddMonoidHom.finsetSum_apply]
  exact (rationalInputs r U p).sum_mem fun j _ => g.keeps p i j (h j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
