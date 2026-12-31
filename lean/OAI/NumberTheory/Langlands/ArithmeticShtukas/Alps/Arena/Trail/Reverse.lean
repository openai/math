module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Dyad

/-! Extending mirrors to the band and to the relief tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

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
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail
variable (k : a.Trail)


@[instance_reducible]
def level (n : ℕ) : k.Play (levelMotion a.engine n) where
  act i _ _ _ j := Ent.id (k.engine.R ⟨i,j⟩) _ (Atom.unit ..)

lemma level_mirrors (n : ℕ) : (k.level n).Mirrors := by
  refine .of_forall fun i _ _ _ => ?_
  exact ((k.twins i).fleet.echo_id (a.j.level i) (tUnit _)).regrade (sub_self (0 : Grade)).symm

namespace Play
variable {k} {q : Motion a.engine n}

@[instance_reducible]
def extend (b : k.Play q) : k.Play (band q) where
  act i {v w} h := b.act i (show Fin.tail v ≤ Fin.tail w from fun _ => h _)

lemma Mirrors.extend {b : k.Play q} (h : b.Mirrors) (stands : b.Stands)
    (sound : Sound a.old.st q) :
    b.extend.Mirrors := by
  have e := U.eventually_bind.mp stands

  filter_upwards [h, e, sound] with i echo id s v w g
  obtain ⟨_,_,_,p⟩ | ⟨d,_⟩ := Payroll.split_edge g
  · have r {v w} (e : v = w) (p : v ≤ w) :
        (k.twins i).fleet.Echo (a.j.level i)
          ((q i).walk (a.office.mask i) p) (b.act i p) := by
      subst w
      rw [s.id]
      exact (((k.twins i).fleet.echo_id (a.j.level i) _).regrade (sub_self _).symm).ae
        (id.mono (fun _ h => (h v).symm))
    exact r p (fun _ => g.le _)
  · exact echo _ _ d

end Play
end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
