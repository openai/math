import OAI.Geometry.Skein.FramedFamily.RegularFamilies

/-!
Derivatives of band parametrizations detect tangent directions to framed curves.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily

variable {k l m : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
variable {x : A.X} {v : ModelSpace A} {w : ModelSpace B}
variable {f : A.X → B.X}

/-- Smooth at a point with a direction. Use to compute derivatives by chaining terms. -/
structure MapsTangent (A : OpenManifold k) (x : A.X) (v : ModelSpace A) (B : OpenManifold l)
    (f : A.X → B.X) (w : ModelSpace B) : Prop where
  smoothAt : SmoothAt A B f x
  deriv_eq : derivAt A B f x v = w

lemma mapsTangent_id (A : OpenManifold k) (x : A.X) (v : ModelSpace A) :
    MapsTangent A x v A (fun z => z) v :=
  ⟨smoothAt_id, DFunLike.congr_fun d_id v⟩

lemma mapsTangent_const (B : OpenManifold l) (b : B.X) :
    MapsTangent A x v B (fun _ => b) 0 :=
  ⟨smoothAt_const _, DFunLike.congr_fun (d_const b) v⟩

lemma mapsTangent_self (h : SmoothAt A B f x) :
    MapsTangent A x v B f (derivAt A B f x v) :=
  ⟨h, rfl⟩

namespace MapsTangent

lemma revise (h : MapsTangent A x v B f w) {w'} (e : w = w') :
    MapsTangent A x v B f w' :=
  ⟨h.smoothAt, h.deriv_eq.trans e⟩

lemma congr (h : MapsTangent A x v B f w) {g} (e : f =ᶠ[𝓝 x] g) :
    MapsTangent A x v B g w :=
  ⟨h.smoothAt.congr e, by rw [← d_congr e, h.deriv_eq]⟩

lemma comp (h : MapsTangent A x v B f w) {g : B.X → C.X} {u}
    (j : MapsTangent B (f x) w C g u) :
    MapsTangent A x v C (fun y => g (f y)) u := by
  refine ⟨j.smoothAt.comp h.smoothAt, ?_⟩
  erw [j.smoothAt.d_comp h.smoothAt, ContinuousLinearMap.comp_apply, h.deriv_eq, j.deriv_eq]

lemma test (h : MapsTangent A x v B f w) {g : B.X → C.X} (j : SmoothAt B C g (f x)) :
    MapsTangent A x v C (fun y => g (f y)) (derivAt B C g (f x) w) :=
  h.comp (mapsTangent_self j)

lemma fst {f : A.X → B.X × C.X} {w} (h : MapsTangent A x v (B.prod C) f w) :
    MapsTangent A x v B (fun y => (f y).1) w.1 :=
  h.comp ⟨smoothAt_fst, DFunLike.congr_fun d_fst w⟩

lemma snd {f : A.X → B.X × C.X} {w} (h : MapsTangent A x v (B.prod C) f w) :
    MapsTangent A x v C (fun y => (f y).2) w.2 :=
  h.comp ⟨smoothAt_snd, DFunLike.congr_fun d_snd w⟩

lemma pair (h : MapsTangent A x v B f w) {g : A.X → C.X} {u} (j : MapsTangent A x v C g u) :
    MapsTangent A x v (B.prod C) (fun y => (f y, g y)) (w, u) := by
  refine ⟨h.smoothAt.pair j.smoothAt, ?_⟩
  rw [h.smoothAt.d_pair j.smoothAt, ← h.deriv_eq, ← j.deriv_eq]
  rfl

variable {a b : A.X → ℝ} {a' b' : ℝ}

lemma add (h : MapsTangent A x v R a a') (j : MapsTangent A x v R b b') :
    MapsTangent A x v R (fun y => a y + b y) (show ℝ from a' + b') := by
  refine ⟨h.smoothAt.add j.smoothAt, ?_⟩
  rw [h.smoothAt.d_add j.smoothAt, ← h.deriv_eq, ← j.deriv_eq]
  rfl

lemma sub (h : MapsTangent A x v R a a') (j : MapsTangent A x v R b b') :
    MapsTangent A x v R (fun y => a y - b y) (show ℝ from a' - b') := by
  refine ⟨h.smoothAt.sub j.smoothAt, ?_⟩
  rw [h.smoothAt.d_sub j.smoothAt, ← h.deriv_eq, ← j.deriv_eq]
  rfl

lemma mul (h : MapsTangent A x v R a a') (j : MapsTangent A x v R b b') :
    MapsTangent A x v R (fun y => a y * b y) (show ℝ from a x * b' + a' * b x) := by
  refine ⟨h.smoothAt.mul j.smoothAt, ?_⟩
  erw [h.smoothAt.d_smul j.smoothAt, ← h.deriv_eq, ← j.deriv_eq]
  rfl

lemma scale (h : MapsTangent A x v R a a') (r : ℝ) :
    MapsTangent A x v R (fun y => r * a y) (show ℝ from r * a') :=
  ((mapsTangent_const R r).mul h).revise (by change r * a' + 0 * a x = r * a'; ring)

lemma less (h : MapsTangent A x v R a a') (r : ℝ) :
    MapsTangent A x v R (fun y => a y - r) a' :=
  (h.sub (mapsTangent_const R r)).revise (sub_zero _)

end MapsTangent

lemma recover_smoothAt {g : B.X → C.X} (H : LocalDiffeoAt B C g (f x)) (hi : Injective g)
    (h : SmoothAt A C (fun y => g (f y)) x) :
    SmoothAt A B f x :=
  (H.localDiffeoAt_inv.smoothAt.comp (f := fun y => g (f y)) h).congr
    ((h.continuous.eventually H.right).mono fun _ e => hi e)

lemma recover_mapsTangent {g : B.X → C.X} {u} (H : LocalDiffeoAt B C g (f x)) (hi : Injective g)
    (i : MapsTangent B (f x) w C g u) (h : MapsTangent A x v C (fun y => g (f y)) u) :
    MapsTangent A x v B f w := by
  have j := recover_smoothAt H hi h.smoothAt
  refine ⟨j, H.bij.1 ?_⟩
  rw [i.deriv_eq]
  exact ((mapsTangent_self j).test H.smoothAt).deriv_eq.symm.trans h.deriv_eq

section Numbers
open Manifold.TangentOrientation

/-- Jacobian of the chart at its center. -/
lemma d_chart_self {A : OpenManifold k} (x : A.X) :
    derivAt A (.self (ModelSpace A) A.atlas.dim) (extChartAt A.atlas.I x) x = .id ℝ _ :=
  mfderiv_extChartAt_self

lemma band_localDiffeoAt (x : Band) : LocalDiffeoAt openBand R Subtype.val x :=
  localDiffeo_val (-1) 1 x

lemma band_mapsTangent (x : Band) {r : ℝ} : MapsTangent openBand x r R Subtype.val r :=
  ⟨(band_localDiffeoAt x).smoothAt, DFunLike.congr_fun (d_chart_self (A := openBand) x) r⟩

lemma MapsTangent.band {f : A.X → Band} {r} (h : MapsTangent A x v openBand f r) :
    MapsTangent A x v R (fun y => (f y).val) r :=
  h.comp (band_mapsTangent _)

lemma smoothAt_band {f : A.X → Band} :
    SmoothAt A openBand f x ↔ SmoothAt A R (fun y => (f y).val) x :=
  ⟨fun h => (band_localDiffeoAt _).smoothAt.comp h, recover_smoothAt (band_localDiffeoAt _)
      Subtype.val_injective⟩

lemma mapsTangent_band {f : A.X → Band} {r} (h : MapsTangent A x v R (fun y => (f y).val) r) :
    MapsTangent A x v openBand f r :=
  recover_mapsTangent (band_localDiffeoAt _) Subtype.val_injective (band_mapsTangent _) h

lemma pos_localDiffeoAt (x : OpenUnit) : LocalDiffeoAt openUnitInterval R Subtype.val x :=
  localDiffeo_val 0 1 x

lemma pos_mapsTangent (x : OpenUnit) {r : ℝ} : MapsTangent openUnitInterval x r R Subtype.val r :=
  ⟨(pos_localDiffeoAt x).smoothAt, DFunLike.congr_fun (d_chart_self (A := openUnitInterval) x) r⟩

lemma MapsTangent.pos {f : A.X → OpenUnit} {r} (h : MapsTangent A x v openUnitInterval f r) :
    MapsTangent A x v R (fun y => (f y).val) r :=
  h.comp (pos_mapsTangent _)

lemma smoothAt_pos {f : A.X → OpenUnit} :
    SmoothAt A openUnitInterval f x ↔ SmoothAt A R (fun y => (f y).val) x :=
  ⟨fun h => (pos_localDiffeoAt _).smoothAt.comp h, recover_smoothAt (pos_localDiffeoAt _)
      Subtype.val_injective⟩

lemma mapsTangent_pos {f : A.X → OpenUnit} {r} (h : MapsTangent A x v R (fun y => (f y).val) r) :
    MapsTangent A x v openUnitInterval f r :=
  recover_mapsTangent (pos_localDiffeoAt _) Subtype.val_injective (pos_mapsTangent _) h

end Numbers

/-- Computation in the two-plane. -/
def pair : (ℝ × ℝ) ≃L[ℝ] Skein.Euclidean 2 :=
  ((EuclideanSpace.equiv _ _).trans (.finTwoArrow ℝ ℝ)).symm

lemma pair_fst (z : ℝ × ℝ) : pair z 0 = z.1 := rfl

lemma pair_snd (z : ℝ × ℝ) : pair z 1 = z.2 := rfl

lemma smoothAt_pack {a b : A.X → ℝ} (ha : SmoothAt A R a x) (hb : SmoothAt A R b x) :
    SmoothAt A (TangleCategory.Euclidean 2) (fun y => pair (a y, b y)) x :=
  (ha.prodVec hb).post pair pair.contDiff (TangleCategory.Euclidean 2).atlas.dim

lemma MapsTangent.pack {a b : A.X → ℝ} {a' b' : ℝ}
    (ha : MapsTangent A x v R a a') (hb : MapsTangent A x v R b b') :
    MapsTangent A x v (TangleCategory.Euclidean 2)
      (fun y => FramedInsertion.pair (a y, b y)) (FramedInsertion.pair (a', b')) := by
  refine ⟨smoothAt_pack ha.smoothAt hb.smoothAt, ?_⟩
  have e := (ha.smoothAt.prodVec hb.smoothAt).d_post FramedInsertion.pair.toContinuousLinearMap
    (TangleCategory.Euclidean 2).atlas.dim
  rw [ha.smoothAt.d_prodVec hb.smoothAt] at e
  rw [← ha.deriv_eq, ← hb.deriv_eq]
  exact DFunLike.congr_fun e v

lemma localDiffeoAt_factors {n} {D : OpenManifold n} {f : A.X → C.X} {g : B.X → D.X} {x : A.X × B.X}
    (h : LocalDiffeoAt (A.prod B) (C.prod D) (Prod.map f g) x) :
    LocalDiffeoAt A C f x.1 ∧ LocalDiffeoAt B D g x.2 := by
  have f' : SmoothAt A C f x.1 := h.smoothAt.slice_left.fst
  have g' : SmoothAt B D g x.2 := h.smoothAt.slice.snd
  have work : Bijective (Prod.map (derivAt A C f x.1) (derivAt B D g x.2)) := by
    have e : ⇑(derivAt (A.prod B) (C.prod D) (Prod.map f g) x) =
        Prod.map (derivAt A C f x.1) (derivAt B D g x.2) := by
      funext v
      have i := mapsTangent_id (A.prod B) x v
      exact ((i.fst.test f').pair (i.snd.test g')).deriv_eq
    exact e ▸ h.bij
  obtain ⟨hf, hg⟩ := Prod.map_bijective.mp work
  exact ⟨f'.localDiffeoAt hf, g'.localDiffeoAt hg⟩

def bandDerivative (g : Band → Band) (x : Band) : ℝ :=
  derivAt openBand openBand g x (1 : ℝ)

lemma d_bandDerivative (g : Band → Band) (x : Band) (r : ℝ) :
    derivAt openBand openBand g x r = bandDerivative g x * r := by
  rw [mul_comm]
  have e := map_smul (derivAt openBand openBand g x) r (1 : ℝ)
  rw [show r • (1 : ℝ) = r from mul_one _] at e
  exact e

lemma bandDerivative_ne {g : Band → Band} {x} (h : LocalDiffeoAt openBand openBand g x) :
    bandDerivative g x ≠ 0 :=
  fun e => (show (1 : ℝ) ≠ 0 from one_ne_zero) (h.bij.1 (e.trans (map_zero _).symm))

end

end OAI.Geometry.Skein.FramedInsertion
