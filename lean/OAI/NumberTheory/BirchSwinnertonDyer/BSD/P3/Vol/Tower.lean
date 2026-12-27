module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Bounded products of flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol

open Probe Probe.RAb

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} {I : Type}

namespace Ban

variable {X Y : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i}

theorem Isometric.bpi (h : ∀ i, Isometric (f i)) (hf : CanMapPi f) :
    Isometric (bmapPi _ hf) := by
  intro r
  ext V x
  exact forall_congr' fun i => (h i).iff

-- Local countable choice gives lifts in each coordinate, as used in `P6.Koszul.Strict.product`.
theorem Fills.bpi [P.Saturated] [Countable I] {c : ℝ}
    (h : ∀ i, Fills (f i) c) (hf : CanMapPi f) :
    Fills (bmapPi _ hf) c := by
  intro r s hr hs
  rw [← Part.image_le_image_iff (Bounded.incl _), ← Part.image_comp,
    show (bmapPi _ hf).hom ≫ Bounded.incl _ =
      Bounded.incl _ ≫ piMap (fun i => (f i).hom) from rfl,
    Part.image_comp, image_bpi_ball, image_bpi_ball, Part.image_piMap]
  exact Part.pi_mono fun i => h i hr hs

end Ban

namespace FlagBan

variable [P.Saturated] [Countable I] (W : I → FlagBan 𝕜 P)

open Ban

@[instance_reducible]
def bpi : FlagBan 𝕜 P where
  obj := Ban.bpi fun i => (W i).obj
  flag := {
    A := Ban.bpi fun i => (W i).A
    Y := Ban.bpi fun i => (W i).Y
    ι := bmapPi _ (canMapPi_of_ocost_zero (fun i => (W i).ocost_ι))
    π := bmapPi _ (canMapPi_of_ocost_zero (fun i => (W i).ocost_π))
    isometric := Isometric.bpi (fun i => (W i).isometric) _
    ocost_π := (ocost_bmapPi_eq_zero _).mpr (fun i => (W i).ocost_π)
    fills := Fills.bpi (fun i => (W i).fills) _ }

def bπ (i : I) : bpi W ⟶ W i where
  hom := Ban.bπ _ i
  restr := Ban.bπ _ i
  minor := Ban.bπ _ i
  sqι := rfl
  sqπ := rfl

def bι (i : I) : W i ⟶ bpi W where
  hom := Ban.bι (fun j => (W j).obj) i
  restr := Ban.bι (fun j => (W j).A) i
  minor := Ban.bι (fun j => (W j).Y) i
  sqι := Ban.bι_bmapPi ..
  sqπ := Ban.bι_bmapPi ..

theorem tight_bpi (h : ∀ i, (W i).Tight) : (bpi W).Tight :=
  Fills.bpi h _

theorem lift_contractions {X : FlagBan 𝕜 P} (f : ∀ i, X ⟶ W i)
    (h : ∀ i, ocost (f i) 0 = 0) :
    ∃ g : X ⟶ bpi W, ocost g 0 = 0 ∧ ∀ i, g ≫ bπ W i = f i := by
  have h₁ (i) : ocost (f i).hom 0 = 0 := h i
  have h₂ (i) : ocost (f i).restr 0 = 0 := bot_unique ((ocost_restr_le ..).trans (h i).le)
  have h₃ (i) : ocost (f i).minor 1 = 0 := bot_unique ((ocost_minor_le ..).trans (by simp [h]))
  exact ⟨⟨bliftPi _ (canLiftPi_of_ocost_zero h₁),
      bliftPi _ (canLiftPi_of_ocost_zero h₂),
      bliftPi _ (canLiftPi_of_ocost_zero h₃),
      Ban.bpi_ext fun i => (f i).sqι,
      Ban.bpi_ext fun i => (f i).sqπ⟩,
    (ocost_bliftPi_eq_zero _).mpr h₁, fun _ => hom_ext rfl⟩

open Depth

instance : HasTower (FlagBan 𝕜 P) where
  obj X := bpi X.obj
  π X := bπ X.obj
  inj X := bι X.obj
  self _ i := hom_ext (Ban.bι_bπ_self _ i)
  ne _ _ _ h := hom_ext (Ban.bι_bπ_ne _ h)
  ext _ _ _ _ h := hom_ext (Ban.bpi_ext fun i => congrArg Hom.hom (h i))

instance : TowerCost (FlagBan 𝕜 P) where
  proj X := Ban.ocost_bπ (fun i => (X.obj i).obj)
  lift X := lift_contractions X.obj

end FlagBan

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
