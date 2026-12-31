module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Vote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor

/-!
# Gimbal sponsorship contract

* Ballot already explicit.
* Every-playback criterion: to back a proposed motion, it suffices on
  every trail to have an authorized mirror of it.
* Ditto band washes.
-/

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
variable [VelocityKit.{0}]
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


@[instance_reducible]
def Rise.repeatFee (x : Rise l y I) (fee : Entry I D) : Entry x.Rows D where
  width := fee.width
  year i := fee.year i.1
  yaw := fee.yaw

namespace Arena

abbrev beta (a : Arena x t s U f D ι) [AddCommGroup D] : a.Ballot :=
  a.vase.beta a.rd a.v

namespace Trail
variable (k : a.Trail)

abbrev gimbal := a.vase.gimbal a.rd a.v k.e k.spin

abbrev dose := a.vase.dose a.rd a.v k.e k.spin

/-- Mirror script. -/
structure Play (q : Motion a.engine n) where
  act (i) {v w : Cube.Vtx n} (h : v ≤ w) :
    (k.twins i).fleet.ACar ((q i).gain w - (q i).gain v) (q i).ped (q i).ped

namespace Play
variable {k} {q : Motion a.engine n} (replay : k.Play q)

@[instance_reducible]
def motion : Motion k.engine n := fun i => {
  ped := (k.twins i.1).fleet.each (q i.1).ped i.2
  gain := (q i.1).gain
  act _ _ _ h := (replay.act i.1 h) i.2
}

/-- Across Epic edges it suffices to match echoes for single-step
edges. -/
def Mirrors :=
  ∀ᶠ i in U.f, ∀ v w (h : Cube.Edge v w),
    (k.twins i).fleet.Echo (a.j.level i)
      ((q i).walk (a.office.mask i) h.le) (replay.act i h.le)

/-- In late band comparisons, we also need identity agreement. -/
def Stands :=
  ∀ᶠ i in (x.burst U).f, ∀ v,
    (replay.motion i).walk (k.office.mask i) (le_refl v) = Ent.id _ _ _

end Play
end Trail

variable [AddCommGroup D]

/-- Sponsor obligations and capabilities. -/
structure Sponsor (a : Arena x t s U f D ι) : Prop where
  tent : a.vase.Tent a.rd a.v a.H a.beta
  backs {n : ℕ} {fee} {q : Motion a.engine n} :
    (∀ k : a.Trail, ∃ g : k.Play q, g.Mirrors ∧
      k.edict.motion (x.repeatFee fee) g.motion) →
    a.beta.allows fee q
  backsEndorsed {n : ℕ} {fee} {q : Motion a.engine n} :
    (∀ k : a.Trail, ∃ g : k.Play q, g.Mirrors ∧
      k.office.endorsed k.edict.st k.edict.st.Open k.edict.head (x.repeatFee fee) g.motion) →
    a.beta.allows fee q
  late {l : Launch a.engine D} {d z} :
    (∃ b c, l.OK (a.edict a.beta) b c) →
    a.old.head.eff d → a.office.Washes a.old.st a.old.head d z l →
    (∀ k : a.Trail, ∃ g : k.Play l.q, g.Mirrors ∧ g.Stands ∧
      k.office.Washes k.edict.st k.edict.head d z
        ⟨l.n, x.repeatFee l.fee, g.motion⟩) →
    ∀ R, a.crew R → R.Late (a.edict a.beta) d z l

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
