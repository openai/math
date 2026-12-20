module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Integrator
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBFro
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.EulerBasis
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Euler integration

Over a strictly henselian ring with unit p-basis, an invariant tangent
for pAction in a smooth group is the logarithmic derivative of a point.

We integrate first at the universal point of an affine patch of the group.
This gives a smooth ring A extending our strictly henselian ring R and
an extension E of the Euler derivation. Because of pAction invariance,
the p-th power E^p has the same property, hence equals E uniquely.
Thus the constants of E form a Frobenius descent of A. Smoothness descends,
so there is a point in that descent, giving the desired solution.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB

open CategoryTheory Limits CommRingCat _root_.AlgebraicGeometry IsLocalRing DualNumber
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] [StrictHenselian R]

section
variable {p : ℕ} [Fact p.Prime] {t : R} (h : PB p t)

private lemma solution {A : Type} [CommRing A] (i : R →+* A) [Smooth (Sp.map i)]
    (cover : closedPoint R ∈ Set.range (Sp.map i))
    (E : Derivation ℤ A A) (c : ∀ a, E (i a) = i (h.δ a))
    (iter : ∀ x, E^[p] x = E x) :
    ∃ r : A →+* R, r.comp i = .id R ∧ ∀ x, h.δ (r x) = r (E x) := by
  let F := fro p h.char
  let j := (constants E).subtype
  let u : R →+* constants E := (i.comp F).codRestrict _ (by
    intro a; change E (i (fro p h.char a)) = 0
    rw [c, fro_apply, h.δ_pow, map_zero])
  have po : IsPushout (ofHom F) (ofHom u) (ofHom i) (ofHom j) := by
    suffices IsPushout (ofHom u) (ofHom F) (ofHom j) (ofHom i) from this.flip
    apply (h.ringBasis.pushout_iff (show j.comp u = i.comp F from rfl)).mpr
    simp only [Function.comp_def, map_pow]
    exact euler_basis (fro_char i h.char) E (h.unit.map i) (by rw [c, h.δ_t]) iter
  have pb : IsPullback (Sp.map i) (Sp.map j) (Sp.map F) (Sp.map u) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ po
  have : Smooth (Sp.map u) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) pb h.fpqc_fro inferInstance
  have mem : (𝟙 (Sp R)) (closedPoint R) ∈ Set.range (Sp.map u) := by
    obtain ⟨x,hx⟩ := cover
    refine ⟨Sp.map j x,?_⟩
    rw [← Scheme.Hom.comp_apply, ← pb.w, Scheme.Hom.comp_apply, hx]
    exact h.sp_fro_apply _
  obtain ⟨s,hs⟩ := Hensel.smooth_strict_lift (Sp.map u) (𝟙 _) mem
  let v := F.comp (Sp.pre s)
  have su : (Sp.pre s).comp u = .id _ := by
    rw [← Sp.pre_map ((Sp.pre s).comp u), Sp.map_comp, Sp.map_pre, hs, ← Sp.map_id, Sp.pre_map]
  obtain ⟨r,ri,rj⟩ : ∃ r : A →+* R, r.comp i = .id R ∧ r.comp j = v := by
    have eq : (RingHom.id R).comp F = v.comp u := by
      unfold v; rw [RingHom.comp_assoc, su]; rfl
    exact ⟨(po.desc (ofHom (.id R)) (ofHom v) (hom_ext eq)).hom,
      congrArg Hom.hom (po.inl_desc ..), congrArg Hom.hom (po.inr_desc ..)⟩
  suffices ofHom (h.δ.edge.comp r) = ofHom ((mapCoeff r).comp E.edge) from
    ⟨r,ri,fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (congrArg Hom.hom this) x)⟩
  apply po.hom_ext
  · refine hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext rfl ?_)
    have ri' (x) : r (i x) = x := DFunLike.congr_fun ri x
    change h.δ (r (i x)) = r (E (i x))
    rw [c, ri', ri']
  · refine hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext rfl ?_)
    change h.δ (r (j x)) = r (E (j x))
    rw [show E (j x) = 0 from x.2, map_zero, ← RingHom.comp_apply, rj]
    change h.δ (fro p h.char _) = _
    rw [fro_apply, h.δ_pow]

end

private lemma patch_lift {Y : Scheme} {A : Type} [CommRing A] (j : Y.pt A)
    [IsOpenImmersion j.hom] (z : Y.pt A[ε]) (hz : z.map (red A) = j) :
    ∃ f, j.map f = z := by
  have surj : Function.Surjective (Sp.map (red A)) := by
    change Function.Surjective (PrimeSpectrum.comap (red A))
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ red_surjective,
        PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    obtain ⟨n, hn⟩ := red_nilpotent (k := A)
    have h := Ideal.pow_mem_pow (I := RingHom.ker (red A)) hx n
    rw [hn] at h
    exact ⟨n,h⟩
  have hs : Set.range z.hom ⊆ Set.range j.hom := by
    rw [← hz]
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨y,rfl⟩
  refine ⟨Sp.pre (IsOpenImmersion.lift j.hom z.hom hs), Scheme.pt.ext ?_⟩
  rw [Scheme.pt.hom_map, Sp.map_pre, IsOpenImmersion.lift_fac]

private lemma patch {Y : Scheme} (y : Y) :
    ∃ (A : Type) (_ : CommRing A) (j : Y.pt A),
      IsOpenImmersion j.hom ∧ y ∈ Set.range j.hom := by
  obtain ⟨i,x,e⟩ := Y.affineCover.exists_eq y
  exact ⟨_, _, ⟨Y.affineCover.f i⟩, show IsOpenImmersion (Y.affineCover.f i) by infer_instance,
    ⟨x,e⟩⟩

lemma integrate {p : ℕ} [Fact p.Prime] {t : R} (h : PB p t)
    {S : Scheme} {G : AGp S} [Smooth G.alg.π] {s : S.pt R} (k : h.δ.Fixed s)
    (v : G.Tan s) (fixed : G.pAction p h.char s h.δ k v = v) :
    ∃ a, G.dlogD s h.δ k a = v := by
  have pb := IsPullback.of_hasPullback G.alg.π s.hom
  let q := pullback.snd G.alg.π s.hom
  let z := pb.lift (0 : G.pt s).val.hom (𝟙 _) (by
    rw [Category.id_comp]; exact congrArg Scheme.pt.hom (0 : G.pt s).property)
  obtain ⟨A, _, j, _, y, hy⟩ := patch (z (closedPoint R))
  let i := (q.pt j).toRingHom
  have base : q.pt j = Sp.pt i := (Sp.pt_toRingHom _).symm
  have bi : Sp.map i = j.hom ≫ q := congrArg Scheme.pt.hom base.symm
  obtain ⟨x,lift⟩ := integrate_patch k pb j base (patch_lift j)
  obtain ⟨E,⟨c,hx⟩,uniq⟩ := lift (G.tanMap i rfl v)
  have char := fro_char i h.char
  have iter : E.frobIter p char = E := by
    refine uniq _ ⟨?_, ?_⟩
    · intro a
      rw [h.δ.frobIter_map h.char E char i c, h.δ_frobIter]
    rw [← AGp.pAction_dlogD char (k.map i c), hx,
        AGp.pAction_map h.char k char _ i rfl c, fixed]
  have : Smooth (Sp.map i) := by rw [bi]; infer_instance
  have mem : closedPoint R ∈ Set.range (Sp.map i) := by
    have zq : z ≫ q = 𝟙 _ := pb.lift_snd ..
    refine ⟨y,?_⟩
    rw [bi, Scheme.Hom.comp_apply, hy]
    change (z ≫ q) (closedPoint R) = closedPoint R
    rw [zq]
    rfl
  obtain ⟨r,ri,d⟩ := h.solution i mem E c (DFunLike.congr_fun iter)
  have e : (s.map i).map r = s := by rw [s.map_map, ri, s.map_id]
  exact ⟨G.map r e x, (AGp.dlogD_map r e (k.map i c) k d x).trans
    (by rw [hx, AGp.tanMap_left_inv _ _ ri])⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
