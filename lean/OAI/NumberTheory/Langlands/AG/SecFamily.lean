module

public import OAI.NumberTheory.Langlands.AG.SecFlat
import OAI.NumberTheory.Langlands.AG.Small
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Families of section modules

For `f : X ⟶ Y` and `M : QC X`, take sections on the base change along each
affine point of Y. When these sections are small, we get a family of modules
with semilinear maps (not necessarily QC). If each such base change has a short
presentation, flat base change holds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}


variable {A B C D : CommAlgCat.{0} k}

/-- All base changes to affines have a short presentation. -/
def ShortOver (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (y : Y A), Nonempty (ShortPresentation (pb f (ofPoint y)))

lemma FpqcSurj.shortOver {f : X ⟶ Y} [Mono f] (hf : FpqcSurj f) :
    ShortOver f := by
  intro A y
  let sq := pb.isPullback f (ofPoint y)
  let := sq.mono_snd_of_mono
  exact ShortPresentation.exists_of_surj _ (hf.base sq)

namespace QC

/-- Modules of sections over all affine points of the base -/
structure SecFamily (f : X ⟶ Y) (M : QC X) where
  model {A : _} (y : Y A) : SecModel (pb.snd f (ofPoint y))
    ((pull (pb.fst f (ofPoint y))).obj M)

namespace SecFamily

open Langlands

variable {f : X ⟶ Y} {M : QC X}

lemma nonempty (hf : ShortOver f) (M : QC X) : Nonempty (SecFamily f M) := by
  have (A) (y : Y A) : HasSmallCover (pb f (ofPoint y)) :=
    let ⟨P⟩ := hf y
    ⟨_, _, _, P.joint⟩
  exact ⟨⟨fun y => (SecModel.nonempty ..).some⟩⟩

variable (S : SecFamily f M) {y : Y A} {z : Y B}

abbrev P (y : Y A) : ModuleCat.{0} A := (S.model y).P

/-- Evaluation at a point above y -/
def eval (φ : A ⟶ B) (x : X B) (e : f.app x = Y.map φ y) :
    S.P y →ₛₗ[φ.hom.toRingHom] M.obj x :=
  (S.model y).eval ⟨(x, φ), e⟩

lemma eval_congr {φ ψ : A ⟶ B} {x : X B} {p : S.P y} {e e'}
    (h : φ = ψ) : S.eval φ x e p = S.eval ψ x e' p := by cases h; rfl

lemma ext {p q : S.P y}
    (h : ∀ ⦃B⦄ (φ : A ⟶ B) (x : X B) (e), S.eval φ x e p = S.eval φ x e q) :
    p = q := (S.model y).ext fun _ w => h _ _ w.property

lemma map_eval (φ : A ⟶ B) (x : X B) (e : f.app x = Y.map φ y)
    {x' : X C} (ψ : B ⟶ C) (h : X.map ψ x = x') (p : S.P y) :
    M.map ψ h (S.eval φ x e p) =
      S.eval (φ ≫ ψ) x' (by rw [← h, f.naturality, e, Y.map_comp]) p := by
  subst x'
  exact (S.model y).map_eval (x := ⟨(x, φ), e⟩) ψ rfl p

def atPoint (x : X A) : S.P (f.app x) →ₗ[A] M.obj x :=
  S.eval (𝟙 A) x (Y.map_id _).symm

def pbMap (f : X ⟶ Y) (φ : A ⟶ B) (h : Y.map φ y = z) :
    pb f (ofPoint z) ⟶ pb f (ofPoint y) :=
  pb.lift (pb.fst ..) (pb.snd _ _ ≫ Spec.map φ)
    (by rw [pb.condition, Category.assoc, ← ofPoint_map, h])

lemma pbMap_sq (f : X ⟶ Y) (φ : A ⟶ B) (h : Y.map φ y = z) :
    IsPullback (pbMap f φ h) (pb.snd ..) (pb.snd ..) (Spec.map φ) := by
  refine IsPullback.of_right ?_ rfl (pb.isPullback ..)
  rw [← ofPoint_map, h]
  exact pb.isPullback ..

def map (φ : A ⟶ B) (h : Y.map φ y = z) :
    S.P y →ₛₗ[φ.hom.toRingHom] S.P z :=
  (S.model y).restrict (S.model z) (pbMap_sq f φ h).w

lemma isBC_flat (hf : ShortOver f) (φ : A ⟶ B) (h : Y.map φ y = z)
    (flat : φ.hom.toRingHom.Flat) :
    IsBC (S.map φ h) :=
  (S.model y).isBC_restrict (u := pbMap f φ h) (S.model z) (pbMap_sq f φ h) flat (hf y).some

lemma eval_map (φ : A ⟶ B) (h : Y.map φ y = z) (p : S.P y)
    (ψ : B ⟶ C) (x : X C) (e : f.app x = Y.map ψ z) :
    S.eval ψ x e (S.map φ h p) =
      S.eval (φ ≫ ψ) x (by rw [e, Y.map_comp, h]) p :=
  (S.model y).eval_restrict (a := pbMap f φ h) (S.model z) (pbMap_sq f φ h).w ⟨(x, ψ), e⟩ p

lemma map_id (y : Y A) (p : S.P y) : S.map (𝟙 _) (Y.map_id _) p = p :=
  S.ext fun _ _ _ _ => by rw [eval_map]; rfl

lemma map_map {t : Y C} (φ : A ⟶ B) (ψ : B ⟶ C)
    (h : Y.map φ y = z) (h' : Y.map ψ z = t) (p : S.P y) :
    S.map ψ h' (S.map φ h p) = S.map (φ ≫ ψ) (by rw [Y.map_comp, h, h']) p :=
  S.ext fun _ _ _ _ => by rw [eval_map, eval_map, eval_map]; rfl

lemma map_atPoint {x : X A} {x' : X B} (φ : A ⟶ B) (h : X.map φ x = x')
    (p : S.P (f.app x)) :
    M.map φ h (S.atPoint x p) =
      S.atPoint x' (S.map φ (by rw [← f.naturality, h]) p) := by
  unfold atPoint
  erw [map_eval, eval_map]
  rfl

/-- Base change even for non-flat maps, if it holds whenever
the starting point belongs to a dense family. -/
lemma isBC_of_dense
    (hf : ShortOver f) (good : ∀ {A}, Y A → Prop)
    (cover : ∀ {A} (y : Y A), FLocal A fun φ => good (Y.map φ y))
    (base : ∀ {A B} {y : Y A} {z} (φ : A ⟶ B) (h : Y.map φ y = z),
      good y → IsBC (S.map φ h))
    (φ : A ⟶ B) (h : Y.map φ y = z) :
    IsBC (S.map φ h) := by
  refine IsBC.descend fun p => ?_
  obtain ⟨C, α, q, e, flat, g⟩ := (cover y).exists_flat (primeMap φ p)
  obtain ⟨D, u, v, sq⟩ : ∃ (D : _) (u : B ⟶ D) (v : C ⟶ D), IsPushout φ α u v :=
    ⟨_, _, _, IsPushout.of_hasPushout ..⟩
  have uf := sq.flip.ring_flat flat
  obtain ⟨r, hr, _⟩ := sq.exists_prime e.symm
  let : RingHomCompTriple φ.hom.toRingHom u.hom.toRingHom
      (u.hom.toRingHom.comp φ.hom.toRingHom) := ⟨rfl⟩
  refine ⟨_, _, _, uf, ⟨r, hr⟩, _, _, _, S.map u (y := z) rfl, S.isBC_flat hf _ _ uf, ?_⟩
  have hv : Y.map v (Y.map α y) = Y.map u z := by
    rw [← Y.map_comp, ← sq.w, Y.map_comp, h]
  let σ := u.hom.toRingHom.comp φ.hom.toRingHom
  let : RingHomCompTriple α.hom.toRingHom v.hom.toRingHom σ :=
    ⟨congrArg (fun a => a.hom.toRingHom) sq.w.symm⟩
  have eq : ((S.map u rfl).comp (S.map φ h) : _ →ₛₗ[σ] _) =
      (S.map v hv).comp (S.map α rfl) := by
    ext m
    simp only [LinearMap.comp_apply, map_map]
    exact S.ext fun _ _ _ _ => by
      rw [eval_map, eval_map]
      apply S.eval_congr
      rw [sq.w]
  exact eq.symm ▸ (base v hv g).comp (ρ := σ) (S.isBC_flat hf _ rfl flat)

variable [Mono f]

lemma bijective_atPoint (x : X A) : Function.Bijective (S.atPoint x) := by
  have w {B} (φ : A ⟶ B) (x' : X B) (e : f.app x' = Y.map φ (f.app x)) :
      X.map φ x = x' :=
    (mono_iff_injective f).mp inferInstance _ ((f.naturality ..).trans e.symm)
  constructor
  · intro m n h
    refine S.ext fun B φ x' e => ?_
    have E := congrArg (M.map φ (w φ x' e)) h
    unfold atPoint at E
    erw [map_eval, map_eval] at E
    exact E
  · intro m
    let t : ((pull (pb.fst f (ofPoint (f.app x)))).obj M).Sec := {
      eval := fun z => M.map _ (w _ _ z.property) m
      naturality := by
        intro B C z z' φ h
        subst z'
        exact M.map_map _ φ (w _ _ z.property) rfl m }
    refine ⟨(S.model _).sec.symm t, ((S.model _).eval_of_sec
      ⟨(x, 𝟙 _), (Y.map_id _).symm⟩ t).trans (M.map_id ..)⟩

lemma isBC_of_surj (hf : FpqcSurj f) (φ : A ⟶ B) (h : Y.map φ y = z) :
    IsBC (S.map φ h) := by
  refine S.isBC_of_dense hf.shortOver (fun y => ∃ x, f.app x = y) (fun y => hf y) ?_ φ h
  rintro C D _ t α e ⟨x, rfl⟩
  let x' := X.map α x
  obtain rfl : f.app x' = t := (f.naturality α x).trans e
  let i := LinearEquiv.ofBijective _ (S.bijective_atPoint x')
  have E : S.map α (f.naturality α x).symm =
      i.symm.toLinearMap.comp ((M.mapL α (x := x) rfl).comp (S.atPoint x)) := by
    ext p
    exact i.eq_symm_apply.mpr (S.map_atPoint α rfl p).symm
  rw [E]
  exact (IsBC.bijective_iff.mpr i.symm.bijective).comp
    ((M.isBC α rfl).comp (IsBC.bijective_iff.mpr (S.bijective_atPoint x)))

/-- Extend from a dense subfunctor. -/
def extend (hf : FpqcSurj f) : QC Y :=
  QC.mk' (@S.P) (@S.map) (@S.map_id) (@S.map_map) (fun φ e => S.isBC_of_surj hf φ e)

def fromExtend (hf : FpqcSurj f) : (pull f).obj (S.extend hf) ⟶ M :=
  Hom.mk' S.atPoint (fun φ e p => (S.map_atPoint φ e p).symm)

end SecFamily
end QC
end OAI.NumberTheory.Langlands.AG
