module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.LabelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RelabelDefs

/-!
## Symmetries of the Stone labels

We bundle a relabeling and an action on the Stone spaces.
These symmetry bundles form a group, though only multiplication
is needed here; actions are homomorphisms into this monoid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe u

namespace BSD.Probe.Stone

variable {P : Probe.{u}} (B : P.Stone)

structure Sym where
  relabel : P.Relabel
  homeo (U) : B.X U ≃ₜ B.X (relabel.obj U)
  natural {U V} (a : U ⟶ V) (u) :
    homeo V (B.fwd a u) = B.fwd (relabel.map a) (homeo U u)

namespace Sym

variable {B} (s t : B.Sym) {U V : P.C}

/-- Action on labels. -/
def act {A : Type*} : B.L U A ≃ B.L (s.relabel.obj U) A :=
  LocallyConstant.congrLeft (s.homeo U)

/-- Compatibility with privacy fields. -/
def Maps (p q : B.Privacy) : Prop :=
  ∀ ⦃U⦄ (x : B.L U Bool), q.read (s.act x) ↔ p.read x

theorem ext {s t : B.Sym}
    (hr : s.relabel = t.relabel)
    (hx : ∀ U u, s.homeo U u = B.fwd (eqToHom (by rw [hr])) (t.homeo U u)) :
    s = t := by
  cases s
  cases t
  cases hr
  congr
  exact funext fun U => Homeomorph.ext fun u => by simpa [B.fwd_id] using hx U u

instance : One B.Sym :=
  ⟨{ relabel := 1
     homeo := fun _ => Homeomorph.refl _
     natural := fun _ _ => rfl }⟩

instance : Mul B.Sym :=
  ⟨fun s t =>
    { relabel := s.relabel * t.relabel
      homeo := fun _ => (t.homeo _).trans (s.homeo _)
      natural := fun a u =>
        (congrArg (s.homeo _) (t.natural a u)).trans (s.natural _ _) }⟩

@[simp] theorem one_relabel : (1 : B.Sym).relabel = 1 := rfl
@[simp] theorem mul_relabel : (s * t).relabel = s.relabel * t.relabel := rfl

@[simp] theorem one_homeo (x : B.X U) : (1 : B.Sym).homeo U x = x := rfl
theorem mul_homeo (x : B.X U) : (s * t).homeo U x = s.homeo _ (t.homeo U x) := rfl

instance : Monoid B.Sym where
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
    (by intros; rw [eqToHom_refl, B.fwd_id]; rfl)
  one_mul _ := ext (one_mul _) (by intros; rw [eqToHom_refl, B.fwd_id]; rfl)
  mul_one _ := ext (mul_one _) (by intros; rw [eqToHom_refl, B.fwd_id]; rfl)

end Sym

def relabelHom : B.Sym →* P.Relabel := ⟨⟨Sym.relabel, rfl⟩, fun _ _ => rfl⟩

end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
