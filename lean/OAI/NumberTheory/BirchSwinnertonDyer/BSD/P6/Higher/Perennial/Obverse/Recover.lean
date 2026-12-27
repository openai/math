module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Obverse.Obverse

/-!
# Recover a smooth projective from projector equations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Common CategoryTheory AlgebraicGeometry LineBundle Incidence

namespace Perennial.Obverse

variable {K : Type} [Field K]
  {A I : Type} [CommRing A] [Fintype I]

local notation "Mat" => Sch.affineSpace K (I × I)

omit [Fintype I] in
lemma closed (ι : K →+* A) (e : I → I → A)
    (he : Subring.closure (Set.range ι ∪ {z | ∃ i j, z = e i j}) = ⊤) :
    IsClosedImmersion ((Mat).ofPt (a := ι) (Function.uncurry e)).scheme.left := by
  let f := MvPolynomial.eval₂Hom ι (Function.uncurry e)
  have : ⊤ ≤ f.range := by
    rw [← he, Subring.closure_le]
    rintro z (⟨x, rfl⟩ | ⟨i, j, rfl⟩)
    · exact ⟨_, MvPolynomial.eval₂Hom_C ..⟩
    · exact ⟨_, MvPolynomial.eval₂Hom_X' _ _ (i, j)⟩
  exact GeoOps.generates_closed _ fun z => this (show z ∈ (⊤ : Subring A) from trivial)

local notation "s" => PS.coord K (ι := I)
local notation "J" => plane s

def toMat : J ⟶ Mat where
  app _ x := Function.uncurry (entry x)
  naturality j h x := funext fun i => (pairing s i.2 i.1).naturality j h x

lemma closed_toMat : IsClosedImmersion (toMat : J ⟶ Mat).scheme.left := by
  have hp := PS.presents K I
  have := Incidence.affine s hp.generated fun _ => hp.isVeryAmpleClosed.isAffineOpen _
  obtain ⟨c, hc⟩ := GeoOps.exists_top_chart J
  have e : c.hom ≫ toMat = (Mat).ofPt (Function.uncurry (matrix c.hom)) :=
    Sch.hom_ext fun a x => funext fun i => (eval_matrix c.hom x.val x.prop i.1 i.2).symm
  have := (Sch.isIso_scheme_iff c.hom).mpr hc
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion) c.hom.scheme.left,
    ← Over.comp_left, ← Sch.scheme_comp, e]
  exact closed _ _ (generates_matrix _ hc hp)

local notation "k" => RingHom.id K

lemma realize (u v : I → K) (h : ∑ i, u i * v i = 1) :
    ∃ z : (J).pt k, (∀ i j, entry z i j = u i * v j) ∧
      ∀ y : (J).pt k, (proj s).app k y = (proj s).app k z →
        ∃ w : I → K, (∑ i, u i * w i) = 1 ∧ ∀ i j, entry y i j = u i * w j := by
  have hu : Ideal.span (Set.range u) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (h ▸ Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨x, hx, -⟩ := (PS.presents K I).lift (f := k) u hu fun _ e => e.elim
  obtain ⟨f, g⟩ := fiber x u (congrFun hx)
  obtain ⟨z, hz, he⟩ := g v h
  exact ⟨z, he, fun y hy => f y (hy.trans hz)⟩

theorem recover [IsAlgClosed K] (ι : K →+* A) (hi : ι.Smooth)
    (e : I → I → A) (he : Subring.closure (Set.range ι ∪ {z | ∃ i j, z = e i j}) = ⊤)
    (h : ∀ x : A →+* K, x.comp ι = k →
      ∃ u v : I → K, (∑ i, u i * v i) = 1 ∧ (∀ i j, x (e i j) = u i * v j) ∧
        ∀ w : I → K, (∑ i, u i * w i) = 1 →
          ∃ y : A →+* K, y.comp ι = k ∧ ∀ i j, y (e i j) = u i * w j) :
    ∃ (Y : QP K) (q : QP.spec ι hi ⟶ Y) (n : ℕ), Y.Proj ∧ QP.LocallyProd q (QP.affine K (Fin n)) := by
  let X := QP.spec ι hi
  let f : X.space ⟶ Mat := (Mat).ofPt (Function.uncurry e)
  let g : J ⟶ Mat := toMat
  have : IsClosedImmersion g.scheme.left := closed_toMat
  have sat (x : X.space.pt k) :
      ∃ z, g.app k z = f.app k x ∧
        ∀ y, (proj s).app k y = (proj s).app k z → g.app k y ∈ Set.range (f.app k) := by
    obtain ⟨u, v, hv, e, hu⟩ := h x.val x.prop
    obtain ⟨z, hz, same⟩ := realize u v hv
    refine ⟨z, funext fun i => (hz i.1 i.2).trans (e _ _).symm, fun y eq => ?_⟩
    obtain ⟨w, hw, hy⟩ := same y eq
    obtain ⟨a, ha, h⟩ := hu w hw
    exact ⟨⟨a, ha⟩, funext fun i => (h i.1 i.2).trans (hy _ _).symm⟩
  have := SmoothIntegral.reduced X.space.scheme.hom
  obtain ⟨j, hj⟩ := Sch.lift_closed_ac g f fun x =>
    let ⟨z, hz, _⟩ := sat x
    ⟨z, hz⟩
  have jc : IsClosedImmersion (j.scheme.left ≫ g.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, hj]
    exact closed _ _ he
  have := IsClosedImmersion.of_comp j.scheme.left g.scheme.left
  have js (x) (y) (eq : (proj s).app k (j.app k x) = (proj s).app k y) :
      y ∈ Set.range (j.app k) := by
    have h a : g.app k (j.app k a) = f.app k a := congr(($hj).app k a)
    obtain ⟨z, hz, lift⟩ := sat x
    have ez := g.app_injective_of_mono k (hz.trans (h x).symm)
    subst z
    obtain ⟨a, ha⟩ := lift _ eq.symm
    exact ⟨a, g.app_injective_of_mono k ((h a).trans ha)⟩
  have gen : Generated s := PS.generated K I
  have full : Pull.Full (proj s) := by
    intro R _ _ a x
    obtain ⟨i, hi⟩ := gen.exists_spansAt x
    obtain ⟨z, hz, -⟩ := exists_coords s i x hi 0
    exact ⟨z, hz⟩
  obtain ⟨Y, q, h⟩ := Pull.extract _ ((QP.ps K I).incidence_locallyProd s gen)
    full (QP.ps_proj ..) j js
  exact ⟨Y, q, _, h⟩

end Perennial.Obverse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
