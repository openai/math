module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Setup
public import OAI.MathematicalPhysics.NewtonianGravity.One.SpeedSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Encounter

/-!
# Installing the train

Paper I, first use of Input T. We use one installation at each station.
The allowed speed requests are in a positive compact interval provided
by the collinear comparison geometry. Common virtual machine across all
stations so a single program can compile on all of them.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Three Filter

-- Junk witness so the choices can be total.
lemma nonempty_installation (D : Dim) : Nonempty (Installation D) :=
  let s : Two.Final.Stage D.d :=
    ⟨0, ∅, ⟨∅, ∅, ∅, 0⟩, 0, 0, 0, 0, ⟨.A, 0, 0⟩, 0, 0, fun _ _ => 1,
      default, default, default, 0, 0⟩
  let t : TerminalSite D :=
    ⟨⟨s, 0, 0, 0, 0⟩, default, fun _ => ⟨∅, []⟩, 0, 0⟩
  haveI : Inhabited (Processor D) := ⟨⟨0, 0, fun _ => ∅⟩⟩
  ⟨⟨⟨t, ⟨0, 0⟩, 0, fun _ _ => ⟨0, 0⟩, 0⟩, default, default⟩⟩

attribute [local instance] nonempty_installation

variable (P : Problem)

def speeds (k : Knobs) := Set.Icc (P.col k).B⁻¹ (P.col k).B

structure GoodFarm (k : Knobs) (v : Virtual P.D) (t : Option P.D.Ext → Installation P.D) :
    Prop where
  virtual : VirtualFor k v
  spec (i) : (t i).Spec (P.setup i) k (P.speeds k) v

irreducible_def farm (k : Knobs) : Virtual P.D × (Option P.D.Ext → Installation P.D) :=
  select (fun x => P.GoodFarm k x.1 x.2)

def virtual (k : Knobs) := (P.farm k).1

def install (k : Knobs) := (P.farm k).2

abbrev InstalledAt (k : Knobs) := P.GoodFarm k (P.virtual k) (P.install k)

def Installed : Prop :=
  ∀ᶠ k in hierarchy, P.InstalledAt k

theorem installed (hT : EncounterTheorem) (hp : P.Profiles) : P.Installed := by
  filter_upwards [hp, hT P.D] with k hk h
  obtain ⟨V, hv, h⟩ := h
  choose t ht using fun i => h (P.setup i) (P.speeds k) isCompact_Icc
    (fun _ hx => lt_of_lt_of_le (inv_pos.mpr hk.col.pos) hx.1)
  have hs : ∃ x : Virtual P.D × (Option P.D.Ext → Installation P.D), P.GoodFarm k x.1 x.2 :=
    ⟨(V, t), hv, ht⟩
  unfold InstalledAt virtual install
  rw [farm_def]
  exact select_spec hs

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
