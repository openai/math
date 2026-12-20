module
public import OAI.NumberTheory.EllipticRank.Inv.API.Scene

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open Gems OAI.NumberTheory.RankCircuits.Flow
set_option synthInstance.maxSize 4096

variable {W : Type} {α : W → Type}

/-- Source channels with decoding giving additive start tests. -/
structure Slab (α : W → Type) where
  c : Ctx α
  A : Type
  [group : AddCommGroup A]
  code : c.Ω → A
  peel : A → c.Ω
  left : Function.LeftInverse peel code
  s : c.I → ℝ
  additive (P : Ports) : ((c.reveals (P := P) s).pull peel).Additive

attribute [instance] Slab.group

namespace Slab
variable {P Q : Ports}
variable (x y : Slab α)

/-- Start test on group (decoding then reveals). -/
def dawn : Test P x.A := (x.c.reveals x.s).pull x.peel

@[simp] theorem dawn_additive : (x.dawn (P := P)).Additive := x.additive _

@[simp] theorem dawn_read :
    (x.dawn (P := P)).pull x.code = x.c.reveals x.s := by
  rw [dawn,Test.pull_pull,x.left.comp_eq_id,Test.pull_id]

abbrev Hom := x.A →+ y.A

/-- Start-test compatibility: source dawn recovers target dawn on mapped values. -/
def Timely (f : x.Hom y) := ∀ P, (y.dawn (P := P)).pull f ≤ x.dawn

def Clamp (H : ℝ) := ∀ i, |x.s i| ≤ H

variable {x y}

theorem Clamp.dawn {H} (h : x.Clamp H) :
    (x.dawn (P := P)).Bounded H := by
  simpa [Slab.dawn,Ctx.reveals] using fun i => (abs_le.mp (h i)).2

theorem Clamp.mono {H K} (h : x.Clamp H) (l : H ≤ K) :
    x.Clamp K := fun i => (h i).trans l

variable (x y)

@[implicit_reducible] def prod : Slab α where
  c := x.c.prod y.c
  A := x.A × y.A
  code p := (x.code p.1, y.code p.2)
  peel p := (x.peel p.1, y.peel p.2)
  left p := Prod.ext (x.left _) (y.left _)
  s := Sum.elim x.s y.s
  additive p := by
    rw [Ctx.reveals_prod]
    simpa [dawn,Function.comp_def] using
      ((x.dawn_additive (P := p)).pull (AddMonoidHom.fst x.A y.A)).add
        (y.dawn_additive.pull (AddMonoidHom.snd x.A y.A))

@[simp] theorem dawn_prod :
    (x.prod y).dawn (P := P) = x.dawn.pull Prod.fst + y.dawn.pull Prod.snd := by
  simp [dawn,prod,Ctx.reveals_prod]
  rfl

@[simp] theorem code_prod (p) :
    (x.prod y).code p = (x.code p.1, y.code p.2) := rfl

variable {I : Type} [Fintype I]

theorem reveals_pi (c : I → Ctx α) (s : (i : I) → (c i).I → ℝ) :
    (Ctx.pi c).reveals (P := P) (fun j => s j.1 j.2) =
      ∑ i, ((c i).reveals (s i)).pull (fun t => t i) := by
  simp [Ctx.reveals,Ctx.pi,Fintype.sum_sigma]; rfl

variable (u : I → Slab α)

@[implicit_reducible] def pi : Slab α where
  c := .pi fun i => (u i).c
  A := (i : I) → (u i).A
  code p i := (u i).code (p i)
  peel p i := (u i).peel (p i)
  left _ := funext fun i => (u i).left _
  s j := (u j.1).s j.2
  additive p := by
    rw [reveals_pi _ (fun i => (u i).s),Test.sum_pull]
    apply Test.additive_sum
    intro i _
    simpa [dawn,Function.comp_def] using
      ((u i).dawn_additive (P := p)).pull (Pi.evalAddMonoidHom (fun j => (u j).A) i)

@[simp] theorem dawn_pi :
    (pi u).dawn (P := P) = ∑ i, (u i).dawn.pull (fun t => t i) := by
  simp [dawn,pi,reveals_pi _ (fun i => (u i).s)]
  rfl

@[simp] theorem code_pi (p) (i) :
    (pi u).code p i = (u i).code (p i) := rfl

theorem reveals_shift (c : Ctx α) (s : c.I → ℝ) (d : ℝ) :
    c.reveals (P := P) (fun i => s i + d) = (c.reveals s).shift d := by simp [Ctx.reveals]

@[implicit_reducible] def late (d : ℝ) : Slab α :=
  { x with s := fun i => x.s i + d
           additive := fun p => by
            rw [reveals_shift,← Test.pull_shift]
            exact (x.additive p).shift _ }

@[simp] theorem dawn_late (d : ℝ) :
    (x.late d).dawn (P := P) = x.dawn.shift d := by simp [dawn,late,reveals_shift]

/-- Testing a slab. -/
def play (t : Test P x.A) : Tape x.c P := ⟨x.s,t.pull x.code⟩

@[simp] theorem scene_play (t : Test P x.A) :
    (x.play t).scene = x.c.reveals x.s + t.pull x.code := rfl

theorem scene_late (t : Test P x.A) (d) :
    ((x.late d).play (t.shift d)).scene = (x.play t).scene.shift d := by
  simp [late,reveals_shift]

theorem play_prod (t : Test P x.A) (u : Test P y.A) :
    (x.prod y).play (t.pull Prod.fst + u.pull Prod.snd) = (x.play t).prod (y.play u) := by
  simp [play,Tape.prod]
  exact ⟨rfl,rfl⟩
