module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transfer

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Action of shifts on the union module
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.SharedCat

namespace BSD.P2.Sheet
open FM

variable {P C : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Category* C] [Abelian C]
variable (S : Sheet P C) {d p q : P}

private theorem emb_app (f : Sat S.toFunctor S.toFunctor d) (h : p+d ≤ q) (x) :
    S.emb q (ap (f.app p q h) x) =
    S.emb (p+d) (ap (f.app p _ le_rfl) x) := by
  rw [← f.post le_rfl (homOfLE h), ap_comp, ← S.emb_incl h]
  rfl

private def actSat (f : Sat S.toFunctor S.toFunctor d) : Module.End (R C) S.Union :=
  S.lift (fun p => (S.emb (p+d)).comp (ap (f.app p _ le_rfl))) (by
    intro p q h x
    rw [LinearMap.comp_apply, ← ap_comp, incl, f.pre, S.emb_app]
    rfl)

private theorem actSat_emb (f : Sat S.toFunctor S.toFunctor d) (h : p+d ≤ q) (x) :
    S.actSat f (S.emb p x) = S.emb q (ap (f.app p q h) x) := by
  rw [S.emb_app, actSat, S.lift_emb]; rfl

/-- Action of motions on the union module. -/
def actMotion : Motion S.toFunctor S.toFunctor →+* Module.End (R C) S.Union := by
  refine Motion.liftRing (fun _ => S.actSat) ?_ ?_ ?_ ?_
  · intro d e h f; apply S.ext_union; intro p x
    rw [S.actSat_emb _ le_rfl, S.actSat_emb _ (add_le_add_right h p)]; rfl
  · intro d f g; apply S.ext_union; intro p x
    simp [S.actSat_emb _ le_rfl]
  · apply S.ext_union; intro p x
    rw [Module.End.one_apply, S.actSat_emb _ (add_zero p).le, Sat.id_app]
    exact S.emb_incl _ _
  · intro d e f g; apply S.ext_union; intro p x
    rw [Module.End.mul_apply, S.actSat_emb _ (add_assoc p d e).ge, S.actSat_emb _ le_rfl,
      S.actSat_emb _ le_rfl, Sat.comp_app', ap_comp]

theorem actMotion_emb (f : Sat S.toFunctor S.toFunctor d) (h : p+d ≤ q) (x) :
    S.actMotion f.motion (S.emb p x) = S.emb q (ap (f.app p q h) x) :=
  S.actSat_emb f h x

theorem actMotion_injective : Function.Injective S.actMotion := by
  intro f g
  induction f,g using Motion.inductionOn₂ with | motion d f g =>
  intro h
  apply congrArg Sat.motion
  apply Sat.ext
  intro p q le
  apply ap_ext
  intro x
  apply S.emb_injective q
  rw [← S.actMotion_emb f le, ← S.actMotion_emb g le, h]

end BSD.P2.Sheet

namespace BSD.P2.Realization

open BSD.P3 Jets Log

variable (R : Realization) [R.World] (x : ℝ)

section
variable (m : ℕ) [NeZero m]

open FM hiding R

def testTransfer : Sat.Transfer (fun d => d) (R.sWire x) (R.stage x m).W.toFunctor :=
  Sat.Transfer.map (R.sWire x) (RawOver.forget _ ⋙ R.bitTest m)

/-- Test an operator on global sections in a finite modulus. -/
def perform : R.Operator x →+* (R.stage x m).Action :=
  (R.stage x m).W.actMotion.comp (R.testTransfer x m).action

theorem perform_emb {d p q}
    (f : Sat (R.sWire x) (R.sWire x) d) (h : p + d ≤ q) (z) :
    R.perform x m f.motion ((R.stage x m).W.emb p z) =
      (R.stage x m).W.emb q (ap ((R.bitTest m).map (f.app p q h).raw) z) :=
  (R.stage x m).W.actMotion_emb ((R.testTransfer x m).app f) h z

end

omit [R.World] in
theorem bitTest_ext {X Y : Raw R.A} {f g : X ⟶ Y}
    (h : ∀ (m : ℕ) [NeZero m], (R.bitTest m).map f = (R.bitTest m).map g) : f = g := by
  apply Proj.Hom.ext_matrix
  ext j i
  apply R.reduce_joint Nat.succ (fun k => ⟨k,Nat.lt_succ_self k⟩)
  intro m
  let M := CoeffMod.cyc (m+1)
  have e : (R.evalFrame M X).map (R.evalFrame M Y) f =
      (R.evalFrame M X).map (R.evalFrame M Y) g :=
    congrArg TestCat.Hom.hom (h (m+1))
  exact ((R.evalFrame M X).incl_map_proj (R.evalFrame M Y) f i j).symm.trans
    ((congrArg (fun k => _ ≫ k ≫ _) e).trans
      ((R.evalFrame M X).incl_map_proj (R.evalFrame M Y) g i j))

theorem perform_ext {f g : R.Operator x}
    (h : ∀ (m : ℕ) [NeZero m], R.perform x m f = R.perform x m g) : f = g := by
  induction f,g using Motion.inductionOn₂ with | motion d f g =>
  apply congrArg Sat.motion
  apply Sat.ext
  intro p q le
  apply (RawOver.forget _).map_injective
  apply R.bitTest_ext
  intro m hm
  apply FM.ap_ext
  intro z
  apply (R.stage x m).W.emb_injective q
  exact (R.perform_emb x m f le z).symm.trans
    ((congrArg (fun F : (R.stage x m).Action => F _) (h m)).trans (R.perform_emb x m g le z))

@[expose] section

/-- Tests asking whether a splitting is possible. -/
def JetSplit (A B : Job) (d : Pole) : Prop :=
  ∀ (m : ℕ) [NeZero m], (R.stage x m).Split A B d

def JetFactors (f : R.Operator x) (A B : Job) : Prop :=
  ∀ (m : ℕ) [NeZero m], (R.stage x m).Factors (R.perform x m f) A B

variable {R x} {A B : Job} {d : Pole}

theorem JetFactors.unique {f g : R.Operator x}
    (h : R.JetFactors x f A B) (h' : R.JetFactors x g A B) : f = g :=
  R.perform_ext x (fun m _ => (h m).ext (h' m))

theorem JetSplit.symm (h : R.JetSplit x A B d) : R.JetSplit x B A d :=
  fun m _ => (h m).symm

end

/-- Splitting and tameness tests. -/
structure JetLift : Prop where
  admits_iff {x : ℝ} (f : R.Operator x) (d : Pole) :
    f.Admits d ↔ ∀ (m : ℕ) [NeZero m], (R.stage x m).Allows (R.perform x m f) d
  factors {x : ℝ} {A B d} (h : R.JetSplit x A B d) : ∃ f, R.JetFactors x f A B
  tidy {ι : Type} {b : Budget ι} {x : ι → ℝ} {A B : ι → Job}
      {f g : ∀ i, R.Operator (x i)} {d : ι → Pole}
      (hf : ∀ i, R.JetFactors (x i) (f i) (A i) (B i))
      (hg : TidyMotion R.plot b g)
      (hd : WidthOK b (fun i => (d i)⁺))
      (ha : ∀ i, (f i * g i).Admits (d i)) :
    TidyMotion R.plot b (fun i => f i * g i)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
