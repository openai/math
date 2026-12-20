module

public import Mathlib.RingTheory.Flat.TorsionFree
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Polynomial

private theorem perturb {A : Type} [CommRing A] [IsLocalRing A] (x : A) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B)
      (f : A →+* B) (g : B →+* A) (y : B), g.comp f = .id A ∧ g y = x ∧ IsRegular y := by
  let P := Ideal.comap (evalRingHom x) (IsLocalRing.maximalIdeal A)
  let B := Localization.AtPrime P
  have h (y : P.primeCompl) : IsUnit (evalRingHom x y) := IsLocalRing.notMem_maximalIdeal.mp y.2
  refine ⟨B, inferInstance, inferInstance, (algebraMap A[X] B).comp C, IsLocalization.lift h,
    algebraMap A[X] B X, RingHom.ext fun a => ?_, ?_, ?_⟩
  · simp [IsLocalization.lift_eq]
  · simp [IsLocalization.lift_eq]
  · exact (IsLocalization.toLocalizationMap P.primeCompl B).map_isRegular isRegular_X

theorem regular_of_perturb {X : Scheme.{0}} {s : X.Raw} {x : X} {B : Type}
    [CommRing B] [IsLocalRing B] (g : B →+* X.Os x) [IsLocalHom g]
    (w : X.pt B) (hw : w.map g = X.ptOs x) (h : IsRegular (w.eval s)) :
    IsRegular (s x) := by
  have hs : w.support = x := by rw [← w.support_map g, hw, Scheme.pt.support_ptOs]
  let f := w.evalOs' x hs
  have : g.comp f = .id _ := by
    apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, w.ptOs_map_evalOs' x hs, hw, Scheme.pt.map_id]
  have hf : Function.LeftInverse g f := DFunLike.congr_fun this
  rw [← w.ptOs_map_evalOs' x hs, Scheme.pt.eval_map, Scheme.pt.eval_ptOs] at h
  rw [← isLeftRegular_iff_isRegular]
  intro a b e
  apply hf.injective
  exact h.left (by simpa [map_mul] using congrArg f e)

/-- Every coordinate is a regular element on relative projective space.
Proof: through any local point perturb that coordinate. -/
theorem regular_coordinate (S : Scheme.{0}) {ι : Type} (i : ι) (x : ↥(S ⨯ PSpace ι : Scheme)) :
    IsRegular ((prod.snd : S ⨯ PSpace ι ⟶ _).rawMap (PSpace.X i) x) := by
  classical
  let X := S ⨯ PSpace ι
  let p : X ⟶ S := prod.fst
  let q : X ⟶ PSpace ι := prod.snd
  let z := X.ptOs x
  let u := fun j => (q.pt z).eval (PSpace.X j)
  have hu : PSpace.Rep (q.pt z) u := PSpace.rep_eval_X _
  obtain ⟨B, _, _, f, g, y, hgf, hy, hr⟩ := perturb (u i)
  have : IsLocalHom g := .of_surjective _ fun a => ⟨f a, DFunLike.congr_fun hgf a⟩
  let v := Function.update (fun j => f (u j)) i y
  have hvu : (fun j => g (v j)) = u := by
    ext j
    by_cases h : j = i
    · simpa [v, h]
    · simp only [v, Function.update_of_ne h]; exact DFunLike.congr_fun hgf (u j)
  have hv : PSpace.Unimod v := by
    obtain ⟨j, h⟩ := hu.unimod.exists_isUnit
    rw [← hvu] at h
    exact PSpace.unimod_of_isUnit ((isUnit_map_iff g _).mp h)
  obtain ⟨a, ha⟩ := hv.exists_pt
  let w : X.pt B := ⟨prod.lift ((p.pt z).map f).hom a.hom⟩
  have hwp : p.pt w = (p.pt z).map f := Scheme.pt.ext (prod.lift_fst ..)
  have hwq : q.pt w = a := Scheme.pt.ext (prod.lift_snd ..)
  have hp : p.pt (w.map g) = p.pt z := by
    rw [Scheme.pt.pt_map, hwp, Scheme.pt.map_map, hgf, Scheme.pt.map_id]
  have hq : q.pt (w.map g) = q.pt z := by
    rw [Scheme.pt.pt_map, hwq]
    apply (ha.map g).unique
    rwa [show g ∘ v = u from hvu]
  apply regular_of_perturb g w
  · exact Scheme.pt.ext (prod.hom_ext (congrArg Scheme.pt.hom hp) (congrArg Scheme.pt.hom hq))
  rw [← Scheme.pt.eval_pt, hwq]
  obtain ⟨b, hb⟩ := (ha.eq_iff (PSpace.rep_eval_X a)).mp rfl
  rw [← congrFun hb i]
  change IsRegular (b.val * v i)
  rw [show v i = y by simp [v]]
  exact b.isUnit.isRegular.mul hr

end OAI.AlgebraicGeometry.FunctionFieldBSD

theorem RingHom.Flat.map_regular {R A : Type*} [CommRing R] [CommRing A] {f : R →+* A}
    (hf : f.Flat) {r : R} (hr : IsRegular r) : IsRegular (f r) := by
  let := f.toAlgebra
  have : Module.Flat R A := hf
  exact isLeftRegular_iff_isRegular.mp
    (Module.Flat.isSMulRegular_of_isRegular (M := A) hr)

theorem AlgebraicGeometry.Scheme.Hom.regular_rawMap_of_flat
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f]
    {s : Y.Raw} (hs : ∀ y, IsRegular (s y)) (x : X) : IsRegular (f.rawMap s x) := by
  have : (f.mapOs x).Flat := Flat.stalkMap ..
  exact this.map_regular (hs _)

theorem AlgebraicGeometry.PSpace.HasCoords.regular_of_flat
    {T S : Scheme.{0}} {ι : Type}
    {f : T ⟶ S ⨯ PSpace ι} [Flat f] {s : ι → T.Raw}
    (h : PSpace.HasCoords (f ≫ prod.snd) s)
    (i : ι) (x : T) : IsRegular (s i x) := by
  obtain ⟨u, hu⟩ := h
  rw [← hu i, Pi.mul_apply, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  exact (u.isUnit.apply x).isRegular.mul
    (f.regular_rawMap_of_flat (OAI.AlgebraicGeometry.FunctionFieldBSD.regular_coordinate S i) x)
