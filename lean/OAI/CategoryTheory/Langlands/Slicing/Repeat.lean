module

public import OAI.CategoryTheory.Langlands.Slicing.Tube
public import OAI.CategoryTheory.Langlands.Skew.Light
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Diagonal of a replicated model
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : Model} {U : UFrame I}

abbrev replicate (M : Model) (J : I → Type) := fun (i : I) (_ : J i) => M

abbrev EchoBatch (M : Model) (J : I → Type) [∀ i, Fintype (J i)] :=
  Batch (replicate M J)

omit [∀ i, Fintype (J i)] in
abbrev constant (X : M.C) (i : I) : Batch.Stage (replicate M J) i :=
  Ac.piObj fun _ => X

/-- Mean-preservation on constant families. -/
def Reflects (U : UFrame I) (B : EchoBatch M J) : Prop :=
  ∀ X, Tendsto (fun i => B.mean i (constant X i)) U.f (𝓝 (len M.C X))

variable {B : EchoBatch M J} [Serre.Available.{0}] (L : B.Limit U)

namespace Repeat

lemma ok (X : M.C) : L.P.ok (constant X) := by
  obtain ⟨t,ht⟩ := M.w.torsion X
  obtain ⟨b,hb⟩ := M.w.bound X
  let d : ℝ≥0 := ⟨max t 0, le_max_right ..⟩
  exact (L.ok _).mpr (moderate _ _ _ d b
    (fun _ _ e => (M.w.ev e).profile_killed (ht.mono (le_max_left t 0)))
    (fun _ _ e => ((M.w.ev e).profile_zero_le_iff X b).mpr (hb e)))

@[implicit_reducible]
def liftObj (X : M.C) : L.P.cat :=
  L.P.obj (constant X) (ok L X)

@[implicit_reducible]
def lift : AF M.C L.P.cat where
  obj := liftObj L
  map f := L.P.mapPi _ _ (fun _ _ => f)
  map_aid _ := L.P.mapPi_aid _
  map_seq {X Y Z} f g := L.P.mapPi_seq (liftObj L X) (liftObj L Y) (liftObj L Z)
    (fun _ _ => f) (fun _ _ => g)
  map_add {X Y} f g := L.P.mapPi_add (liftObj L X) (liftObj L Y) (fun _ _ => f) (fun _ _ => g)

lemma exact_lift : (lift L).Exact :=
  fun _ _ _ _ _ h =>
    ⟨L.P.mapPi_monic _ _ (fun _ _ => h.monic),
      L.P.mapPi_exact _ _ _ (fun _ _ => h.exact),
      L.P.mapPi_epic _ _ (fun _ _ => h.epic)⟩

lemma sub_lift {X : M.C} (V : Sb X) :
    (lift L).sub V = L.P.subPi (lift L X) (fun _ _ => V) := rfl

lemma trace (e : L.data.Ω) :
    ∃ e₀, ∀ X, L.data.ev e (lift L X) = M.w.ev e₀ X := by
  let read : Batch.Sample (replicate M J) → M.w.Ω := fun z => z.2.2
  obtain ⟨e₀,-,he⟩ :=
    isCompact_univ.ultrafilter_le_nhds' ((L.read e).1.map read) univ_mem
  have t : Tendsto read (L.read e).f (𝓝 e₀) := he
  exact ⟨e₀,fun X => tendsto_nhds_unique (L.tendsto_ev e (lift L X))
    (((M.w.continuous X).tendsto e₀).comp t)⟩

end Repeat

open Repeat

/-- The diagonal, the literal inclusion of constant families and their
maps (when constants have the right mean lengths). -/
@[implicit_reducible]
def diagonal (h : Reflects U B) : Diag M L.N where
  F := lift L
  exact := exact_lift L
  depth X t := (sub_lift L _).trans (L.subPi_D (lift L X) t)
  length X := tendsto_nhds_unique (L.tendsto_mean (lift L X)) (h X)
  point e := (Repeat.trace L e).choose
  trace e := (Repeat.trace L e).choose_spec

variable (h : Reflects U B)
variable (s : Shift M) (t : Shift L.N)
  (ht : ∀ (X : L.P.cat) i j, (show L.P.cat from t.F X).rep i j = s.F (X.rep i j))

include ht in
lemma diagonal_shift (X : M.C) :
    (diagonal L h).F (s.F X) = t.F ((diagonal L h).F X) :=
  L.P.obj_ext fun i => funext fun j => (ht ((diagonal L h).F X) i j).symm

/-- For `Light.old_shift`. -/
def link (ht : ∀ (X : L.P.cat) i j, (show L.P.cat from t.F X).rep i j = s.F (X.rep i j))
    (X : Bundle M) (d : ℝ≥0) :
    IsoA ((diagonal L h).F (s.F (win d X))) (t.F (win d ((diagonal L h).B X))) :=
  IsoA.ofEq (diagonal_shift L h s t ht (win d X))

end OAI.CategoryTheory.Langlands.Slicing
