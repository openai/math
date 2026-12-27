module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cadence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Receivers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.EvalMH

/-!
# Mixed Hodge theory data via smooth direct image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

namespace Cadence

abbrev dataAt := (K.broadcast r).rayMH

@[instance_reducible]
def mh : (Cadence r).MH where
  W := {
    step := fun i => {
      obj K := (dataAt K r).W i
      pull_mem u := ((broadcast_morphism r u).maps_w i).RΓ _
    }
    mono := fun _ _ h K => Sheaf.Sub.RΓ_mono ((K.broadcast_regular r).w_mono h)
  }
  F p := {
    obj K := (dataAt K r).F p
    pull_mem u := ((broadcast_morphism r u).maps_f p).RΓ _
  }
  G p := {
    obj K := (dataAt K r).G p
    pull_mem u := ((broadcast_morphism r u).maps_g p).RΓ _
  }
  linear_w i := ⟨fun K => DG.MH.linear_w (dataAt K r) i⟩
  linear_f i := ⟨fun K => DG.MH.linear_f (dataAt K r) i⟩
  linear_g i := ⟨fun K => DG.MH.linear_g (dataAt K r) i⟩

theorem mh_obj : (mh r).obj K = dataAt K r := rfl

variable (D : Dia (SNC R))

abbrev c := (bar r).eval D

theorem c_invol : Function.Involutive (c r D) := by
  intro a
  rw [c, ← DG.Hom.comp_apply, ← Theory.Hom.eval_comp, bar_invol, Theory.Hom.eval_id]
  rfl

theorem c_w (i) : ∀ a ∈ ((mh r).eval D).W i, c r D a ∈ ((mh r).eval D).W i :=
  (bar r).eval_weight D (fun j => (((D.X j).broadcast r).bar_w (i + D.deg j)).RΓ)

theorem c_f (i a) : c r D a ∈ ((mh r).eval D).F i ↔ a ∈ ((mh r).eval D).G i :=
  have u : ∀ b ∈ ((mh r).eval D).F i, c r D b ∈ ((mh r).eval D).G i :=
    (bar r).eval_sub D (fun j => (((D.X j).broadcast r).bar_fg i).RΓ)
  have v : ∀ b ∈ ((mh r).eval D).G i, c r D b ∈ ((mh r).eval D).F i :=
    (bar r).eval_sub D (fun j => (((D.X j).broadcast r).bar_gf i).RΓ)
  ⟨fun h => c_invol r D a ▸ u _ h, v a⟩

theorem isMHC_of_band
    (h : ∀ i n, (((D.X i).broadcast r).band n).Pure n) :
    ((mh r).eval D).IsMHC :=
  (mh r).isMHC_eval D fun i =>
    ((D.X i).broadcast r).isMHC ((D.X i).broadcast_regular r) (h i)

end Cadence

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
