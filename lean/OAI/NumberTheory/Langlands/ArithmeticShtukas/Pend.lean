module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Clinker
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nautical

/-! Clock powers follow from both sides. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac _root_.Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

namespace Boat
variable (q : Boat) (w : Height) (X : q.N)

def InStep (f : Mor (q.dv w X) (q.dv w X)) (g : q.Lines w X X) :=
  (q.wash w X).Follows (q.wash w X) f (q.load w X X g)

lemma step_id : q.InStep w X (aid _) (fun _ => aid _) := by
  rw [InStep,load,(q.ferry w).id]
  exact Wash.follows_aid _

lemma InStep.seq {q w X} {f g f' g'} (h : InStep q w X f g) (k : InStep q w X f' g') :
    InStep q w X (f ≫ₐ f') (fun i => g i ≫ₐ g' i) := by
  rw [InStep,load,(q.ferry w).seq]
  exact Wash.Follows.seq h k

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}

variable (k) (i : I) (X : (k.shore i).N)

private lemma base (j : x.Season) :
    let q := k.shore i
    let w := j.level i
    (q.wash w X).Follows (q.wash w X)
      ((j.lamp t i).τ.app _)
      (q.load w X X (fun _ => (j.τ m.toPodium i).app _)) := by
  cases j with
  | bare =>
    let q := k.shore i
    let w := (Rise.Season.bare (x := x)).level i
    have e := (q.ferry w).zero X X
    change (q.wash w X).Follows (q.wash w X) 0 ((q.ferry w).load X X (fun _ => 0))
    rw [e]; exact Wash.follows_zero _ _
  | paid H =>
    let c := k.twins i
    exact (t.seesD_tick c.valid (x.host i).1.a (x.host i).2 c.z
      (Cloud.normalize (H i)) (Cloud.normalize (x.W₀ i)) X).follows

def pendulum (i : I) (g : Grade) (n : ℕ) :=
  (k.shore i).load (a.j.level i) ((k.shore i).coeff g) ((k.shore i).coeff g)
    (fun j => (k.office.ink ⟨i,j⟩).force _ n)

lemma pend (n : ℕ) :
    (k.shore i).InStep (a.j.level i) X ((a.office.ink i).force _ n)
      (fun j => (k.office.ink ⟨i,j⟩).force _ n) := by
  induction n with
  | zero => simpa only [Film.force] using! (k.shore i).step_id (a.j.level i) X
  | succ n ih =>
    simp only [Film.force]
    refine Yard.Boat.InStep.seq ?_ ih
    exact k.base i X a.j

private def tick (p : Film) (n : ℕ) : Scalar p.C where
  app X := p.force X n
  natural f := p.force_natural f n

variable {k}

lemma Loan.boot (w : k.Safety A μ)
    {H : a.Deeds A} {T : k.Titles A} (h : k.Loan μ H T)
    (r : Booted a.old.st a.office.lamp μ H) :
    Booted k.edict.st k.office.lamp (fun v => μ v.1) T := by
  obtain ⟨n,r⟩ := r
  let γ i := k.pendulum i (deg (A i)) n
  have d : (a.dTariff μ).Fits (fun i => (γ i).push (k.dPrice (A := A) (fun _ => ⊤) i))
      (k.dPrice H) :=
    r.cost.down fun i => (k.shore i).clockD (a.j.level i) (deg (A i)) (tick (a.office.ink i) n) (γ i)
      (k.pend i ((k.shore i).coeff (deg (A i))) n) (H i)
  exact ⟨n,(w.echo.cheap fun i => (k.shore i).clockA (a.j.level i) (deg (A i))
      (fun j => tick (k.office.ink ⟨i,j⟩) n) (γ i) rfl (k.stack T i)).mpr
      (((w.hi.ge.push γ).trans d).trans h.le)⟩

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
