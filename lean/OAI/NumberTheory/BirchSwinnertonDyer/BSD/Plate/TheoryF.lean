module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.TheorySub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair.RLayerPair

/-!
# Filtrations

The Hodge filtration and the weight filtration by number of log factors are
subcomplexes even of the derived sections via exactness. This file provides
subtheory wrappers where used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic
variable {R S : Type} [CommRing R] [CommRing S]


namespace Boundary

variable {X : QP R} (D : Boundary X) (v : View R)

lemma rF_exists_bot :
    ∃ i, ((D.forms v).tail i).RΓ = ⊥ := by
  obtain ⟨n,h⟩ := D.forms_exists_le v
  refine ⟨n+1, ?_⟩
  rw [Sheaf.tail_eq_bot.mpr (by simpa using h), Sheaf.Sub.RΓ_bot]

lemma rW_exists_top :
    ∃ i, (D.W v i).RΓ = ⊤ := by
  obtain ⟨n,h⟩ := D.forms_exists_le v
  refine ⟨n, ?_⟩
  rw [D.W_top v h, Sheaf.Sub.RΓ_top]

end Boundary

namespace AlgLog

variable (R)

/-- Filtration by form degree. -/
@[instance_reducible]
def F (i : ℤ) : (AlgLog R).Sub where
  obj X := ((X.D.forms .alg).tail i).RΓ
  pull_mem {X _} f := ((X.D.formsPull _ .alg _ f.mapsTo).maps_tail₀ i).RΓ _

lemma F_obj (i X) : (F R i).obj X = ((X.D.forms .alg).tail i).RΓ := rfl

instance (i) : (F R i).Linear R where
  obj X := (inferInstance : ((X.D.forms .alg).tail i).RΓ.Linear R)

lemma F_anti : Antitone (F R) :=
  fun _ _ h X => Sheaf.Sub.RΓ_mono ((X.D.forms .alg).tail_anti h)

lemma F_zero : F R 0 = ⊤ :=
  Theory.Sub.ext fun X =>
    (congrArg Sheaf.Sub.RΓ (Sheaf.tail_eq_top.mpr (X.D.forms_ge .alg))).trans
      Sheaf.Sub.RΓ_top

lemma F_bounded (X) : ∃ i, (F R i).obj X = ⊥ :=
  X.D.rF_exists_bot .alg

lemma cup_F (i j) : (cup R).Respects (F R i) (F R j) (F R (i+j)) :=
  fun X => ((X.D.mul .alg).maps_tail i j).RΓ

end AlgLog

namespace HolLog

/-- Filtration by form degree. -/
@[instance_reducible]
def F (i : ℤ) : HolLog.Sub where
  obj X := ((X.D.forms .analytic).tail i).RΓ
  pull_mem {X _} f := ((X.D.formsPull _ .analytic _ f.mapsTo).maps_tail₀ i).RΓ _

lemma F_obj (i X) : (F i).obj X = ((X.D.forms .analytic).tail i).RΓ := rfl

instance (i) : (F i).Linear ℂ where
  obj X := (inferInstance : ((X.D.forms .analytic).tail i).RΓ.Linear ℂ)

lemma F_anti : Antitone F :=
  fun _ _ h X => Sheaf.Sub.RΓ_mono ((X.D.forms .analytic).tail_anti h)

lemma F_zero : F 0 = ⊤ :=
  Theory.Sub.ext fun X =>
    (congrArg Sheaf.Sub.RΓ (Sheaf.tail_eq_top.mpr (X.D.forms_ge .analytic))).trans
      Sheaf.Sub.RΓ_top

lemma F_bounded (X) : ∃ i, (F i).obj X = ⊥ :=
  X.D.rF_exists_bot .analytic

lemma cup_F (i j) : cup.Respects (F i) (F j) (F (i+j)) :=
  fun X => ((X.D.mul .analytic).maps_tail i j).RΓ

end HolLog

namespace AlgLog

lemma bc_F (a : R →+* S) (i) :
    (bc a).Respects (F R i) ((F S i).pre (SNC.baseChange a)) :=
  fun X => ((X.D.formsBC a).maps_tail₀ i).RΓ

lemma toHol_F (i) : toHol.Respects (F ℂ i) (HolLog.F i) :=
  fun X => ((X.D.formsHol (.id ℂ)).maps_tail₀ i).RΓ

end AlgLog

namespace HolLog

/-- Weight filtration. -/
@[instance_reducible]
def W : HolLog.Weight where
  step i := {
    obj X := (X.D.W .analytic i).RΓ
    pull_mem {X _} f := ((X.D.actsPull _ .analytic _ f.mapsTo).maps_W i).RΓ _
  }
  mono _ _ h X := Sheaf.Sub.RΓ_mono (X.D.W_mono .analytic h)

lemma W_obj (i X) : (W i).obj X = (X.D.W .analytic i).RΓ := rfl

instance (i) : (W i).Linear ℂ where
  obj X := (inferInstance : (X.D.W .analytic i).RΓ.Linear ℂ)

lemma W_neg {i} (h : i < 0) : W i = ⊥ :=
  Theory.Sub.ext fun X =>
    (congrArg Sheaf.Sub.RΓ (X.D.W_neg .analytic h)).trans Sheaf.Sub.RΓ_bot

lemma W_bounded (X) : ∃ i, (W i).obj X = ⊤ :=
  X.D.rW_exists_top .analytic

lemma cup_W (i j) : cup.Respects (W i) (W j) (W (i+j)) :=
  fun X => (X.D.mul_W .analytic i j).RΓ

lemma one_W (X) : one X ∈ (W 0).obj X :=
  fun x => Sheaf.Sub.η_mem_R.mpr (X.D.one_mem_W .analytic x)

end HolLog
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
