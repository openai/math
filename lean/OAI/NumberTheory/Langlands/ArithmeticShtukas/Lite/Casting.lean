module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Anthem

/-!
# Casting pose rosters

Pick a finite list from a wide Radio; receiver criterion, one sensor
at a time. Sets up the Band of that Radio.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
open Emission Lab
variable {Λ H : Type}
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}
variable {b : Spark g} {Pose : Type}

abbrev Spokes.select {C : TriCat.{0}} {W : C} (A : Spokes Pose W) (k : Λ → Pose) : Spokes Λ W :=
  ⟨A.J ∘ k, fun l => A.u (k l)⟩

namespace Radio

section
variable {s : Stage g.d.N} {q : Donor K}
variable (r : Radio D o s q b Pose)

abbrev select (k : Λ → Pose) : Radio D o s q b Λ where
  here := r.here.select k
  listen x i := (r.listen x i).select k

abbrev atOne (a : Pose) := r.select (fun _ : Unit => a)

def Receives (valid : Pose → Prop) : Prop :=
  ∀ a, valid a → ∀ᶠ n in atTop, Receiver (r.atOne a) n

lemma assemble (k : Λ → Pose) {n} (h : ∀ j, Receiver (r.atOne (k j)) n) :
    Receiver (r.select k) n where
  adjusts ni a l := (h l).adjusts ni a ()
  sample f peg l := (h l).sample f peg ()
  air ni ji peg l := (h l).air ni ji peg ()
  joint e := by
    intro i j d tile u v
    choose Z h₁ h₂ using (fun l => (h l).joint e tile u v)
    exact ⟨⟨fun l => (Z l).J (), fun l => (Z l).u ()⟩,
      fun peg l => h₁ l peg (), fun peg l => h₂ l peg ()⟩

lemma Receives.select [Finite Λ] {r : Radio D o s q b Pose} {valid : Pose → Prop}
    (h : r.Receives valid) (k : Λ → Pose) (hk : ∀ j, valid (k j)) :
    ∀ᶠ n in atTop, Receiver (r.select k) n :=
  (eventually_all.mpr (fun j => h _ (hk j))).mono fun _ => r.assemble k

end

/-- Spokes in award coordinates. -/
abbrev rig {C : TriCat.{0}} {W : C} (A : Spokes Pose W)
    {Voice : Type} (sp : Voice → (W ⟶ W)) : Aero.Rig C Pose where
  seed := C.pack W
  voice := Voice
  sp i := C.packMor (sp i)
  box i := C.pack (A.J i)
  rx i := C.packMor (A.u i)

abbrev band {q : Aero.Pole g K} (r : Radio D o (.last g.N_pos) q.d b Pose)
    (valid : Pose → Prop) : Aero.Band (straight D o).D D.R q b where
  pose := Pose
  valid := valid
  rig x i := rig (r.listen x i) (Arch.chant (D.R.years _) mainU o b.face i.data)

end Radio

def PrizeSensors (E : Estate (straight D o)) (q : Aero.Pole g K) (b : Spark g)
    (c : Multiplier) : Prop :=
  ∃ (Pose : Type) (valid : Pose → Prop) (r : Radio D o (.last g.N_pos) q.d b Pose),
    r.Receives valid ∧ Aero.Awards (r.band valid) E c
