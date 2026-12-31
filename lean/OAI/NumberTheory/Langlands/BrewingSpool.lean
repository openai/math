module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.ThroughBasic
public import OAI.NumberTheory.Langlands.NSASpool

/-!
# Bounded wires for repetitions

Preparation for brewing clouds (a bounded ultralimit step).

For `P : I → Cloud`, `U.Spool P` is sequences of wires of bounded rank (eventually).
Morphisms are raw sequences, no identification. Use `U.pass P i` for the projection,
`U.feed P` for the constructor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Spool data of a cloud. -/
@[instance_reducible]
def Cloud.wireMass (B : Cloud) : SpoolData B.N where
  mass := B.W.rank
  nonneg := B.W.rank_nonneg
  zero := B.W.rank_zero
  add := B.W.rank_bip
  one := B.R.rank_unit
  mul := B.R.rank_tensor

namespace UFrame

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable {I : Type} (U : UFrame I) (P : I → Cloud)

abbrev spoolSub : FullSub (Ac.pi fun i => (P i).N) := U.spoolSub' fun i => (P i).wireMass

/-- Bounded sequences of wires. -/
abbrev Spool : Ac := (U.spoolSub P).cat

/-- Projection to a cell. Strictly preserves tensor and bip. -/
@[instance_reducible]
def pass (i : I) : AF (U.Spool P) (P i).N :=
  (U.spoolSub P).incl.seq (Ac.eval _ i)

theorem pass_bdd (X : U.Spool P) : ∃ c, ∀ᶠ i in U.f, (P i).W.rank (U.pass P i X) ≤ c :=
  X.2

/-- Wire from a sequence of bounded rank. -/
@[instance_reducible]
def feed (X : ∀ i, (P i).N) (h : ∃ c, ∀ᶠ i in U.f, (P i).W.rank (X i) ≤ c) : U.Spool P :=
  ⟨Ac.piObj X,h⟩

@[simp] theorem pass_feed (X : ∀ i, (P i).N) (h) (i : I) :
    U.pass P i (U.feed P X h) = X i := rfl

theorem pass_ext {X Y : U.Spool P} (h : ∀ i, U.pass P i X = U.pass P i Y) : X = Y :=
  Subtype.ext (funext h)

/-- Wire morphism from a sequence. -/
def feedMor (X Y : U.Spool P) (f : ∀ i, Mor (U.pass P i X) (U.pass P i Y)) : Mor X Y :=
  (U.spoolSub P).liftMor (Ac.piMor f)

@[simp] theorem pass_feedMor (X Y : U.Spool P) (f : ∀ i, Mor (U.pass P i X) (U.pass P i Y))
    (i : I) : (U.pass P i).map (U.feedMor P X Y f) = f i := rfl

theorem spoolMor_ext {X Y : U.Spool P} {f g : Mor X Y}
    (h : ∀ i, (U.pass P i).map f = (U.pass P i).map g) : f = g :=
  (U.spoolSub P).incl_faithful (Mor.pi_ext h)

/-- Stepped rank. -/
@[instance_reducible]
def spoolRank (X : U.Spool P) : ℝ :=
  limUnder U.f fun i => (P i).W.rank (U.pass P i X)

theorem tendsto_spoolRank (X : U.Spool P) :
    Tendsto (fun i => (P i).W.rank (U.pass P i X)) U.f (𝓝 (U.spoolRank P X)) :=
  U.tendsto_spool (fun i => (P i).wireMass) X

/-- Constant wires for a constant family, viewed as tensor functor. -/
@[instance_reducible]
def bconst (B : Cloud) : TFun B.N (U.Spool fun _ => B) where
  obj X := U.feed (fun _ => B) (fun _ => X) ⟨_, .of_forall fun _ => le_rfl⟩
  map f := U.feedMor _ _ _ fun _ => f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

@[simp] theorem pass_bconst (B : Cloud) (X : B.N) (i : I) :
    U.pass _ i (U.bconst B X) = X := rfl

@[simp] theorem pass_bconst_map (B : Cloud) {X Y : B.N} (f : Mor X Y) (i : I) :
    (U.pass _ i).map ((U.bconst B).map f) = f := rfl

end UFrame
end OAI.NumberTheory.Langlands
