module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.CospanComp
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Model

/-!
# Constant étale cochain bank of a model and its formal disks
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel
open Cx

section etBank
variable {X Y : Scheme.{0}} {D E : Bool → Scheme.{0}}
variable (d : ∀ v, D v ⟶ X) (e : ∀ v, E v ⟶ Y)

abbrev etBank (R : Type) [AddCommGroup R] : Bank where
  U := Et.cochain R X
  L v := Et.cochain R (D v)
  res v := Et.pull R (d v)

namespace etBank
variable {R S : Type} [AddCommGroup R] [AddCommGroup S]

abbrev post (α : R →+ S) : (etBank d R).Hom (etBank d S) where
  U := Et.post _ α
  L _ := Et.post _ α
  res _ := (Et.post_pull _ _).symm

abbrev pull (R : Type) [AddCommGroup R]
    (u : Y ⟶ X) (l : ∀ v, E v ⟶ D v) (h : ∀ v, l v ≫ d v = e v ≫ u) :
    (etBank d R).Hom (etBank e R) where
  U := Et.pull _ u
  L v := Et.pull _ (l v)
  res v := by
    dsimp only [etBank]
    rw [← Et.pull_comp, ← Et.pull_comp, h]

lemma post_pull (α : R →+ S)
    (u : Y ⟶ X) (l : ∀ v, E v ⟶ D v) (h : ∀ v, l v ≫ d v = e v ≫ u) :
    (post e α).comp (pull d e R u l h) =
      (pull d e S u l h).comp (post d α) :=
  Bank.Hom.ext (Et.post_pull _ _) (fun _ => Et.post_pull _ _)

lemma pull_comm (R : Type) [AddCommGroup R]
    {u : Y ⟶ X} {l : ∀ v, E v ⟶ D v} {h}
    {x : X ⟶ X} {a : ∀ v, D v ⟶ D v} {hx}
    {y : Y ⟶ Y} {b : ∀ v, E v ⟶ E v} {hy}
    (hu : u ≫ x = y ≫ u) (hl : ∀ v, l v ≫ a v = b v ≫ l v) :
    (pull d e R u l h).comp (pull d d R x a hx) =
      (pull e e R y b hy).comp (pull d e R u l h) := by
  refine Bank.Hom.ext ?_ fun v => ?_
  · dsimp only [Bank.Hom.comp, pull]
    rw [← Et.pull_comp, ← Et.pull_comp, hu]
  · dsimp only [Bank.Hom.comp, pull]
    rw [← Et.pull_comp, ← Et.pull_comp, hl]

end etBank
end etBank

namespace Coast
open Shore

variable {k : Type} [Field k] {U V : Scheme.{0}} {C : Coast k U} {g : V ⟶ U}
variable {R S : Type} [AddCommGroup R] [AddCommGroup S]

namespace Model
variable (M : C.Model g)

abbrev XD (v : Bool) := pullback M.f (C.disk v)
abbrev xd (v : Bool) : M.XD v ⟶ M.X := pullback.fst ..

abbrev bank (R : Type) [AddCommGroup R] := etBank M.xd R

abbrev post (α : R →+ S) : (M.bank R).Hom (M.bank S) := etBank.post M.xd α

end Model

namespace Sail
variable {M : C.Model g} {σ : k →+* k} {m : C.Motion σ} (s : Sail M m)

def XD (v : Bool) : M.XD v ⟶ M.XD v :=
  pullback.map _ _ _ _ s.total (rot σ) m.total s.total_comm (m.disk v)

@[reassoc] lemma XD_fst (v : Bool) :
    s.XD v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ s.total := by
  rw [XD, pullback.map, pullback.lift_fst]

@[reassoc] lemma XD_snd (v : Bool) :
    s.XD v ≫ pullback.snd _ _ = pullback.snd _ _ ≫ rot σ := by
  rw [XD, pullback.map, pullback.lift_snd]

abbrev pull (R : Type) [AddCommGroup R] : (M.bank R).Hom (M.bank R) :=
  etBank.pull M.xd M.xd R s.total s.XD s.XD_fst

abbrev post (α : R →+ S) : (M.bank R).Hom (M.bank S) :=
  (M.post α).comp (s.pull R)

end Sail
end Coast
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
