module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Sense

/-!
# Projective sensor functor for integral model plots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log

variable {α I : Type}

/-- Projective category for integral lifts on a plot. -/
abbrev House (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :=
  VP R.plot b (fun i => R.live (B i).s)

namespace Sonde

variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable (s : Sonde R b B)

/-- Sensor test functor at the projective level. -/
@[instance_reducible]
def change : House R b B ⥤ s.sense.P :=
  (R.refine s.p).sense b (fun i => (B i).map phy) s.n s.i

instance : s.change.Additive :=
  (R.refine s.p).senseAdditive ..

instance : Vec.Push s.change :=
  (R.refine s.p).sensePush ..

instance : Vec.SpanPush s.change :=
  (R.refine s.p).senseSpanPush ..

variable {X Y : House R b B} {f g : X ⟶ Y}

theorem jointly_prime (p : Nat.Primes)
    (h : ∀ i n, (mk i p n).change.map f = (mk i p n).change.map g) :
    f = g :=
  (R.refine p).jointly_sense b (fun i => (B i).map phy) (fun n i => h i n)

theorem jointly (h : ∀ s : Sonde R b B, s.change.map f = s.change.map g) :
    f = g :=
  jointly_prime ⟨2,Nat.prime_two⟩ (fun _ _ => h _)

end Sonde
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
