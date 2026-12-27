module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spreadable.SpreadComposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SliceEtale

/-!
# Multisections covering by étale slices
For f : X → Y, by an étale cover for f we mean a lift through f of
an étale surjection to Y (with a finite presentation proviso).
For finitely presented schemes, existence of such a cover spreads out,
and descends through algebraic extensions of fields in characteristic zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


open Filter
namespace Sch
variable {X Y Z : Sch R} {u : X ⟶ Y}

def HasEtaleCover (u : X ⟶ Y) :=
  ∃ (W : Sch R) (v : W ⟶ X), W.FP ∧
    Etale (v ≫ u).scheme.left ∧ Surjective (v ≫ u).scheme.left

namespace HasEtaleCover

lemma of_factor (v : Z ⟶ X) : HasEtaleCover (v ≫ u) → HasEtaleCover u := by
  rintro ⟨W, f, hp, he, hs⟩
  exact ⟨W, f ≫ v, hp, he, hs⟩

lemma bc (h : HasEtaleCover u) (a : R →+* S) : HasEtaleCover (u.bc a) := by
  obtain ⟨W, v, hp, he, hs⟩ := h
  exact ⟨_, v.bc a, hp.bc a,
    prop_bc (@Etale) (v ≫ u) he a, prop_bc (@Surjective) (v ≫ u) hs a⟩


lemma spread {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    (hX : X.FP) (hY : Y.FP) (h : HasEtaleCover (u.bc a)) :
    ∀ᶠ i in atTop, HasEtaleCover (u.bc (b.of i)) := by
  obtain ⟨W, v, p, h⟩ := h
  refine ((spreadable_etale.inf spreadable_surjective).eventually_composite b hX hY p u v h).mono ?_
  rintro i ⟨Z, v, p, h, _⟩
  exact ⟨Z, v, p, h⟩

lemma of_map (hY : Y.FP) {W : Scheme} (p : W ⟶ X.scheme.left)
    (e : Etale (p ≫ u.scheme.left)) (s : Surjective (p ≫ u.scheme.left)) :
    HasEtaleCover u := by
  have := hY.qc
  have := QuasiCompact.compactSpace_of_compactSpace Y.scheme.hom
  obtain ⟨A, q, h, k⟩ := LocalLift.refine_affine (@Etale) _ e (.inr (Scheme.Hom.isOpenMap _))
  obtain ⟨a, x, hx⟩ := exists_probe (q ≫ p)
  have cover (P : MorphismProperty Scheme) [P.RespectsIso] (hp : P (q ≫ p ≫ u.scheme.left)) :
      P (X.ofPt x ≫ u).scheme.left := by
    rwa [ofPt_comp, ← prop_probe_iff P, probe_app, hx, Category.assoc]
  have := cover (@Etale) h
  refine ⟨_, X.ofPt x, ?_, cover (@Etale) h, cover (@Surjective) k⟩
  have : IsAffineHom (spec a).scheme.hom :=
    (prop_model_iff (@IsAffineHom) (specModel _) _).mp (inferInstanceAs (IsAffineHom (spMap a)))

  have := hY.lfp
  exact ⟨by rw [← Over.w (X.ofPt x ≫ u).scheme]; infer_instance, inferInstance, inferInstance⟩

lemma of_points (hY : Y.FP)
    (h : ∀ y : Y.scheme.left, ∃ (A : Type) (_ : CommRing A) (a : R →+* A) (x : X.pt a),
      Etale (Y.probe (u.app a x)) ∧ y ∈ Set.range (Y.probe (u.app a x))) :
    HasEtaleCover u := by
  choose A ring a x e r using h
  let p := Sigma.desc (fun i => X.probe (x i))
  have hp : p ≫ u.scheme.left = Sigma.desc (fun i => Y.probe (u.app _ (x i))) := by
    unfold p
    ext1; rw [← Category.assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, probe_app]
  refine of_map hY p ?_ ?_
  · rw [hp]
    exact IsZariskiLocalAtSource.sigmaDesc e
  · rw [hp]
    constructor
    intro y
    obtain ⟨z, hz⟩ := r y
    exact ⟨Sigma.ι (fun i => Spec (.of (A i))) y z, by rw [← Scheme.Hom.comp_apply, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, hz]⟩


lemma descend (hY : Y.FP) {a : R →+* S} (e : Etale (spMap a)) (s : Surjective (spMap a))
    (h : HasEtaleCover (u.bc a)) :
    HasEtaleCover u := by
  obtain ⟨W, v, _, hv, hvs⟩ := h
  have : Etale (Y.bcProj a) := MorphismProperty.of_isPullback (Y.isPullback_bc a).flip e
  have : Surjective (Y.bcProj a) := MorphismProperty.of_isPullback (Y.isPullback_bc a).flip s
  apply of_map hY (v.scheme.left ≫ X.bcProj a) <;>
    rw [Category.assoc, ← bcProj_naturality, ← Category.assoc, ← Over.comp_left, ← scheme_comp] <;>
    infer_instance

lemma descend_field {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
    [Algebra.IsAlgebraic K L] {X Y : Sch K} {u : X ⟶ Y}
    (hX : X.FP) (hY : Y.FP) (h : HasEtaleCover (u.bc (algebraMap K L))) :
    HasEtaleCover u := by
  obtain ⟨i, hi⟩ := (spread (RingNet.finFieldBase K L) hX hY h).exists
  have := i.finite
  refine descend hY (a := algebraMap K i.field) ?_ ?_ hi
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (show Algebra.Etale K i.field from
        ⟨.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩))
  · constructor
    exact Function.surjective_to_subsingleton _


end HasEtaleCover

section
variable {K : Type} [Field K] {X : Sch K} {G : GS K}

local instance {a : K →+* S} : AddCommGroup (G.space.pt a) := inferInstanceAs (AddCommGroup (G.pt a))

def pairAdd (u : X ⟶ G.space) : X.prod X ⟶ G.space where
  app a z := (u.app a z.1 : G.pt a) + u.app a z.2
  naturality i h z := by
    change (u.app _ (X.map i h z.1) : G.pt _) + u.app _ (X.map i h z.2) = _
    rw [u.naturality, u.naturality]
    exact (map_add (G.map _ h) _ _).symm

variable [IsAlgClosed K]


private lemma shift_into [LocallyOfFiniteType X.scheme.hom]
    {u : X ⟶ G.space} (h : IsDominant u.scheme.left) (y : G.space.pt (.id K))
    {U : Set G.space.scheme.left} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ z, G.space.support (y - u.app (.id K) z) ∈ U := by
  let g := (-(𝟙 G)).space ≫ G.translate y
  have : IsIso g := (isIso_iff_app _).mpr (by
    intro S _ a
    refine ((isIso_iff_app (G.translate y)).mp inferInstance a).comp ?_
    exact neg_involutive.bijective)
  have := (isIso_scheme_iff g).mpr inferInstance
  have d := g.scheme.left.surjective.denseRange.dense_image g.scheme.left.continuous
    (h.denseRange.dense_image u.scheme.left.continuous dense_support)
  obtain ⟨_, hp, _, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩ := d.inter_open_nonempty _ ho hn
  rw [← support_app, ← support_app] at hp
  refine ⟨z, ?_⟩
  convert hp using 2
  rw [comp_app, G.translate_app]
  erw [G.map_id y, add_comm, sub_eq_add_neg]
  rfl

theorem hasEtaleCover_pairAdd [CharZero K]
    [AlgebraicGeometry.IsIntegral G.space.scheme.left] [IsSeparated G.space.scheme.hom]
    (hX : X.FP) (hG : G.space.FP)
    {u : X ⟶ G.space} (h : IsDominant u.scheme.left) :
    HasEtaleCover (pairAdd u) := by
  have := hX.lfp
  have := hG.lfp
  obtain ⟨S, _, a, x, _, et⟩ := slice_etale hX hG u h
  refine HasEtaleCover.of_points hG ?_
  intro p
  obtain ⟨y, hpy⟩ := G.space.exists_support_specializes p
  let q := G.space.probe (u.app a x)
  obtain ⟨z, t, ht⟩ := shift_into h y q.isOpenMap.isOpen_range (Set.range_nonempty _)
  let v := u.app (.id K) z
  let x' : (X.prod X).pt a := (x, X.map a rfl z)
  have eq : (pairAdd u).app a x' = (G.translate v).app a (u.app a x) := by
    change _ + u.app a (X.map a _ z) = _
    rw [u.naturality]
    rfl
  have hp : Etale (G.space.probe ((pairAdd u).app a x')) := by
    have := (isIso_scheme_iff (G.translate v)).mpr inferInstance
    rw [eq, probe_app]
    infer_instance
  refine ⟨S, _, a, x', hp, hpy.mem_open (Scheme.Hom.isOpenMap _ |>.isOpen_range) ?_⟩
  rw [eq, probe_app]
  refine ⟨t, ?_⟩
  rw [Scheme.Hom.comp_apply, ht, G.translate_scheme, sub_add_cancel]

end
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
