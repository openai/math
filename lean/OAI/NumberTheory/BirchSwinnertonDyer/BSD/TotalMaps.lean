module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HomTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore

/-!
# Maps and pullbacks of total spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open _root_.Topology Topology

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {B C D : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

namespace Plate.Param

variable (σ : Param R B)

lemma continuous_val : Continuous σ :=
  continuous_ringHom_iff.mpr σ.continuous

@[reducible]
def universal (R : Type) [CommRing R] : Param R (R →+* ℂ) :=
  .of (fun r => r) continuous_eval_ringHom

@[reducible]
def post (i : ℂ →+* ℂ) (hi : Continuous i) : Param R B :=
  .of (fun b => i.comp (σ b)) (fun r => hi.comp (σ.continuous r))

open scoped ComplexConjugate

@[reducible]
def conjugate : Param R B := σ.post conj Complex.continuous_conj

end Plate.Param

namespace Common.Sch

/-- Any `σ : Param R B` pulls back the absolute family via this assignment. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Param.absolute (σ : Param R B) (b : B) :
    (spec (Int.castRingHom R)).pt (Int.castRingHom ℂ) :=
  ⟨σ b, Subsingleton.elim ..⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Param.continuous_absolute (σ : Param R B) :
    Continuous σ.absolute :=
  continuous_spec_iff.mpr σ.continuous

variable (X : Sch R)

lemma topPB_backTotal (σ : Param R B) :
    TopPB (X.backTotal σ) (X.projTotal σ)
      ((X.projRestrict (Int.castRingHom R)).app (Int.castRingHom ℂ)) σ.absolute where
  continuous_fst := X.continuous_backTotal σ
  continuous_snd := X.continuous_projTotal σ
  continuous_right := NatHom.continuous_app _ _
  continuous_bottom := σ.continuous_absolute
  w _ := rfl
  exists_lift := by
    rintro ⟨a,x⟩ b h
    obtain rfl : a = σ.absolute b := h
    exact ⟨⟨b,x⟩, rfl, rfl⟩
  ext h k := (X.isEmbedding_total σ).injective (Prod.ext k h)
  continuous h k := X.continuous_total_mk σ k h

lemma topPB_pullTotal (σ : Param R B) (g : C → B) (hg : Continuous g) :
    TopPB (X.pullTotal σ g hg) (X.projTotal (σ.pull g hg)) (X.projTotal σ) g :=
  TopPB.of_right (X.topPB_backTotal (σ.pull g hg)) (X.topPB_backTotal σ) hg (fun _ => rfl)

variable {σ : Param R B} {τ : Param R C} {ρ : Param R D}

@[instance_reducible]
def mapTotal (g : B → C) (i : ℂ →+* ℂ) (h : ∀ b, i.comp (σ b) = τ (g b))
    (x : X.total σ) : X.total τ :=
  ⟨g x.1, X.map i (h _) x.2⟩

variable (g : B → C) (i : ℂ →+* ℂ)
  (h : ∀ b, i.comp (σ b) = τ (g b))

lemma back_mapTotal (x : X.total σ) :
    X.backTotal τ (X.mapTotal g i h x) =
      (X.restrict _).map i (Subsingleton.elim _ _) (X.backTotal σ x) :=
  X.along_ext _ (Subtype.ext (h _).symm) ((probe_map ..).trans (probe_map ..).symm)

lemma mapTotal_naturality {Y : Sch R} (u : X ⟶ Y) (x : X.total σ) :
    u.total τ (X.mapTotal g i h x) = Y.mapTotal g i h (u.total σ x) :=
  congrArg (Sigma.mk _) (u.naturality _ _ _)

lemma mapTotal_id (x : X.total σ) :
    X.mapTotal id (.id _) (τ := σ) (fun _ => rfl) x = x :=
  congrArg (Sigma.mk _) (X.map_id _)

lemma mapTotal_comp (g' : C → D) (j : ℂ →+* ℂ)
    (k : ∀ b, j.comp (τ b) = ρ (g' b))
    (x : X.total σ) :
    X.mapTotal g' j k (X.mapTotal g i h x) =
      X.mapTotal (g' ∘ g) (j.comp i)
        (fun b => by rw [RingHom.comp_assoc, h]; exact k _) x :=
  congrArg (Sigma.mk _) (X.map_map ..)

lemma continuous_mapTotal (hg : Continuous g) (hi : Continuous i) :
    Continuous (X.mapTotal g i h) :=
  X.continuous_total_mk τ (hg.comp (X.continuous_projTotal σ))
    (((X.restrict _).continuous_map i _ hi).comp (X.continuous_backTotal σ) |>.congr
      (fun x => (X.back_mapTotal g i h x).symm))

lemma inv_complex (hi : Continuous i) : i.comp i = RingHom.id _ := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hi with rfl|rfl
  · rfl
  · ext x; simp

section

variable {ω : Param R B}

lemma mapTotal_inv (hi : Continuous i) (h : ∀ b, i.comp (σ b) = ω b)
    (k : ∀ b, i.comp (ω b) = σ b) (x : X.total σ) :
    X.mapTotal id i k (τ := σ) (X.mapTotal id i h (τ := ω) x) = x :=
  congrArg (Sigma.mk _) <| (X.map_map_eq (inv_complex i hi) _).trans (X.map_id _)

@[instance_reducible]
def mapTotalHomeo (hi : Continuous i) (h : ∀ b, i.comp (σ b) = ω b) :
    X.total σ ≃ₜ X.total ω where
  toFun := X.mapTotal id i h
  invFun := X.mapTotal id i fun b => by rw [← h, ← RingHom.comp_assoc, inv_complex i hi]; rfl
  left_inv := X.mapTotal_inv i hi h _
  right_inv := X.mapTotal_inv i hi _ h
  continuous_toFun := X.continuous_mapTotal _ i _ continuous_id hi
  continuous_invFun := X.continuous_mapTotal _ i _ continuous_id hi

end

lemma topPB_mapTotal (hg : Continuous g) (hi : Continuous i) :
    TopPB (X.mapTotal g i h) (X.projTotal σ) (X.projTotal τ) g :=
  (TopPB.of_isHomeomorph (X.continuous_projTotal (τ.pull g hg))
      (X.mapTotalHomeo i hi (σ := σ) (ω := τ.pull g hg) h).isHomeomorph
      .id (fun _ => rfl)).paste_horiz (X.topPB_pullTotal τ g hg)

lemma topPB_incl (σ : Param R B) (b : B) :
    TopPB (X.incl σ b) (fun _ => ()) (X.projTotal σ) (fun _ => b) where
  continuous_fst := X.continuous_incl σ b
  continuous_snd := continuous_const
  continuous_right := X.continuous_projTotal σ
  continuous_bottom := continuous_const
  w _ := rfl
  exists_lift := by
    rintro ⟨c,x⟩ _ (h : c = b)
    subst b
    exact ⟨x,rfl,rfl⟩
  ext h _ := (X.isEmbedding_incl σ b).injective h
  continuous h _ := (X.isEmbedding_incl σ b).continuous_iff.mpr h

variable {X} {Y : Sch R}

namespace NatHom

lemma topPB_mapTotal (u : X ⟶ Y) (hg : Continuous g) (hi : Continuous i) :
    TopPB (X.mapTotal g i h) (u.total σ) (u.total τ) (Y.mapTotal g i h) := by
  refine TopPB.of_bot ?_ (Y.topPB_mapTotal g i h hg hi)
    (u.continuous_total τ) (X.mapTotal_naturality g i h u)
  exact X.topPB_mapTotal g i h hg hi

lemma topPB_incl (u : X ⟶ Y) (σ : Param R B) (b : B) :
    TopPB (X.incl σ b) (u.app _) (u.total σ) (Y.incl σ b) :=
  TopPB.of_bot (X.topPB_incl σ b) (Y.topPB_incl σ b)
    (u.continuous_total σ) (fun _ => rfl)

lemma topPB_pullTotal (u : X ⟶ Y) (σ : Param R B) (g : C → B) (hg : Continuous g) :
    TopPB (X.pullTotal σ g hg) (u.total (σ.pull g hg)) (u.total σ)
      (Y.pullTotal σ g hg) := by
  refine TopPB.of_bot ?_ (Y.topPB_pullTotal σ g hg) (u.continuous_total σ) (fun _ => rfl)
  exact X.topPB_pullTotal σ g hg

lemma topPB_backTotal (u : X ⟶ Y) (σ : Param R B) :
    TopPB (X.backTotal σ) (u.total σ)
      ((u.restrict (Int.castRingHom R)).app (Int.castRingHom ℂ)) (Y.backTotal σ) := by
  refine TopPB.of_bot ?_ (Y.topPB_backTotal σ) (continuous_app _ _) (fun _ => rfl)
  exact X.topPB_backTotal σ

end NatHom

variable {A : Sch k} (p : A.PointMap R) (η : Param k B)

namespace PointMap

lemma continuous_app_total (r : R) :
    Continuous fun z : A.total η => p.app _ z.2 r := by
  rw [continuous_iff_totalPlot]
  intro Z _ x
  refine (p.app _ x.2 r).continuous.congr (fun z => ?_)
  exact DFunLike.congr_fun (p.naturality _ (η.ev x.1 z) x.2) r

@[instance_reducible]
def paramTotal : Param R (A.total η) where
  val z := p.app _ z.2
  continuous := p.continuous_app_total η
  plot Z _ := Σ q : η.plot Z, A.pt (η.eval q)
  param x := ⟨_, A.continuous_totalPlot η x⟩
  eval x := p.app _ x.2
  ev x z := p.naturality _ (η.ev x.1 z) x.2
  lift _ hf z := by
    obtain ⟨U,hU,h⟩ := A.exists_totalPlot_nhds η
      ((A.continuous_projTotal η).comp hf)
      ((A.continuous_backTotal η).comp hf) z
    exact ⟨U,hU, fun V hV => (h V hV).imp (fun _ => congrFun)⟩

end PointMap

variable (X)

@[instance_reducible]
def alongTotal : (X.along p).total η ≃ₜ X.total (p.paramTotal η) where
  toFun z := ⟨⟨z.1,z.2.1⟩, z.2.2⟩
  invFun z := ⟨z.1.1,z.1.2,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_iff_totalPlot ..).mpr
    (fun z => X.continuous_totalPlot (p.paramTotal η) ⟨⟨z.1,z.2.1⟩,z.2.2⟩)
  continuous_invFun := (continuous_iff_totalPlot ..).mpr
    (fun z => (X.along p).continuous_totalPlot η ⟨z.1.1,z.1.2,z.2⟩)

end Common.Sch
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
