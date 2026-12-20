module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.SmallArc
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Linear
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid

/-!
# Cartier direction test

Perturb the LR point along a unary elliptic direction. Earlier walls
can be kept fixed when the direction is killed by their rows; later
ones can be cut when the direction moves them with unit speed.

It need not work to let the perturbed point live over the whole
power series ring (the LR coefficient ring need not be Noetherian,
and a primitive series need not be regular). See also SmallArc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Kernel

open CategoryTheory Space

variable {A : Type} [CommRing A] {E : Curve} [E.Smooth A] {X : Space A} [X.Group]
variable {R S : LR A}

/-- Good arc point: along this direction, z on any unit-speed translate
evaluates to a nonzerodivisor after perturbation. -/
def Clean (c : R →ₐ[A] S) (T : E.X A S) : Prop :=
  ∀ (P : E.Proj R) (n : ℤ), IsUnit (n : R) →
    IsRegular (P.map c.toRingHom + n • T).z

section
open PowerSeries IsLocalRing

/-- The arc multiplied by n cannot equal a constant local point if n a unit. -/
private theorem not_constant {B : Type} [CommRing B] [IsLocalRing B]
    {E : Curve} [E.Smooth B]
    (P : E.Proj B) (n : ℤ) (hn : IsUnit (n : B)) :
    P.map C + n • E.arc B ≠ 0 := by
  intro h
  have h0 := congrArg (fun Q : E.Proj B⟦X⟧ => Q.map constantCoeff) h
  have : P = 0 := by
    simpa [Curve.Proj.map_map] using h0
  rw [this, Curve.Proj.map_zero, zero_add] at h
  have hz := E.coeff_one_arc_zsmul B n
  rw [h, Curve.Proj.z_zero, map_zero] at hz
  exact hn.ne_zero hz.symm

private theorem clean_small
    {B D : Type} [CommRing B] [CommRing D] [IsLocalRing B] [IsLocalRing D]
    (E : Curve) [E.Smooth B] [E.Smooth D]
    {c : B →+* D} {i : D →+* B⟦X⟧} {T : E.Proj D}
    (hc : i.comp c = C) (hT : T.map i = E.arc B)
    (hr : ∀ s : D, PowerSeries.map (residue B) (i s) ≠ 0 → IsRegular s)
    (P : E.Proj B) (n : ℤ) (hn : IsUnit (n : B)) :
    IsRegular (P.map c + n • T).z := by
  have := E.smooth_map (residue B)
  apply hr
  rw [← RingHom.comp_apply, Curve.Proj.map_z]
  refine mul_ne_zero ?_ (Units.ne_zero _)
  have e : (PowerSeries.map (residue B)).comp C = C.comp (residue B) :=
    RingHom.ext fun x => PowerSeries.map_C (residue B) x
  rw [Ne, Curve.Proj.z_eq_zero, ← Curve.Proj.map_map,
    Curve.Proj.map_add, Curve.Proj.map_zsmul, Curve.Proj.map_map, hc, hT,
    Curve.Proj.map_add, Curve.Proj.map_zsmul, Curve.Proj.map_map, e, ← Curve.Proj.map_map,
    Curve.map_map_arc]
  exact not_constant _ _ (by simpa using hn.map (residue B))

private theorem exists_clean (E : Curve) [E.Smooth A] (R : LR A) :
    ∃ (S : LR A) (c : R →ₐ[A] S) (f : S →ₐ[A] R) (T : E.X A S),
      f.comp c = .id _ _ ∧ IsLocalHom f ∧ (E.X A).mapOne f T = 0 ∧ Clean c T := by
  obtain ⟨D,_,_,c,i,T,hc,hi,hT,hr⟩ := SmallArc.exists_small_arc R E
  let := (c.comp (algebraMap A R)).toAlgebra
  have he (x) : constantCoeff (i (c x)) = x := by
    rw [← RingHom.comp_apply i c, hc, constantCoeff_C]
  let f : D →ₐ[A] R :=
    ⟨constantCoeff.comp i, fun _ => he _⟩
  refine ⟨.of A D, ⟨c,fun _ => rfl⟩, f, T, AlgHom.ext he, ?_, ?_, ?_⟩
  · exact ⟨fun x hx => isUnit_of_map_unit i x (isUnit_iff_constantCoeff.mpr hx)⟩
  · change T.map (constantCoeff.comp i) = 0
    rw [← Curve.Proj.map_map, hT, Curve.map_constantCoeff_arc]
  · have := E.smooth_map c
    exact clean_small E hc hT hr

end

/-- Equation is unchanged up to unit along a direction. -/
def Held (d : E.X A ⟶ X) (u : X.Fn) : Prop :=
  ∀ ⦃R S : LR A⦄ (c : R →ₐ[A] S) (T : E.X A S) (x : X R),
    Associated (u (X.mapOne c x + d T)) (c (u x))

/-- Equation becomes regular along a direction. -/
def Moved (d : E.X A ⟶ X) (u : X.Fn) : Prop :=
  ∀ ⦃R S : LR A⦄ (c : R →ₐ[A] S) (T : E.X A S), Clean c T →
    ∀ x : X R, IsRegular (u (X.mapOne c x + d T))

theorem CanCut.direction {I : Type} {u : I → X.Fn} {t : Finset I} {i : I}
    {d : E.X A ⟶ X} (hd : d.Additive) (hi : Moved d (u i))
    (ht : ∀ j ∈ t, Held d (u j)) :
    CanCut u t i := by
  intro R x hx
  obtain ⟨S,c,f,T,e,hf,h0,hT⟩ := exists_clean E R
  refine ⟨S,X.mapOne c x + d T,f,hf, ?_, ?_, hi c T hT x⟩
  · rw [mapOne_add, ← Hom.natural_one, h0, hd.map_zero, add_zero,
      ← mapOne_comp, e, mapOne_id]
  · intro j hj
    exact (ht j hj c T x).eq_zero_iff.mpr (by rw [hx j hj, map_zero])

variable {d : E.X A ⟶ X} {u v : X.Fn}

namespace Held

omit [E.Smooth A] in
theorem pow (h : Held d u) (n : ℕ) : Held d (u^n) := by
  intro R S c T x
  rw [Fn.pow_apply,Fn.pow_apply,map_pow]
  exact (h c T x).pow_pow

omit [E.Smooth A] in
theorem of_associated (e : Associated u v) (h : Held d v) : Held d u :=
  fun _ _ c T x =>
    (e.map (Fn.eval _)).trans <| (h c T x).trans ((e.symm.map (Fn.eval x)).map c)

omit [E.Smooth A] in
/-- In particular holds when v projects away from the moving coordinate. -/
theorem comap {Y : Space A} [Y.Group] {v : X ⟶ Y}
    (hv : v.Additive) (h : d ≫ v = 0) {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects) :
    Held d (v.comap s) := by
  intro R S c T x
  rw [Hom.comap_apply, Hom.comap_apply, hv.map_add, ← comp_apply, h,
    Hom.zero_apply, add_zero, Hom.natural_one]
  rw [L.map_sect_one hs]
  exact .symm ⟨_, mul_comm _ _⟩

end Held
namespace Moved

theorem of_associated (e : Associated u v) (h : Moved d v) : Moved d u := by
  intro R S c T hT x
  obtain ⟨k,hk⟩ := e.symm.map (Fn.eval (X.mapOne c x + d T))
  simp only [Fn.eval_apply] at hk
  rw [← hk]
  exact (h c T hT x).mul k.isUnit.isRegular

theorem one : Moved d 1 :=
  fun _ _ _ _ _ _ => isUnit_one.isRegular

theorem mul (hu : Moved d u) (hv : Moved d v) : Moved d (u*v) :=
  fun _ _ c T hT x => (hu c T hT x).mul (hv c T hT x)

theorem pow (h : Moved d u) (n : ℕ) : Moved d (u^n) :=
  fun _ _ c T hT x => (h c T hT x).pow n

theorem prod {ι : Type*} {u : ι → X.Fn} {s : Finset ι} (h : ∀ i ∈ s, Moved d (u i)) :
    Moved d (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem zAt [IsLocalRing A] {v : X ⟶ E.X A} (hv : v.Additive)
    {n : ℤ} (h : d ≫ v = n • 𝟙 _) (hn : IsUnit (n:A)) (P : E.Proj A) :
    Moved d (v.comap (E.zAt P)) := by
  intro R S c T hT x
  have := hT (v x - P.map (algebraMap A R)) n
    (by simpa using hn.map (algebraMap A R))
  rw [Curve.Proj.map_sub, Curve.Proj.map_map,
    show c.toRingHom.comp (algebraMap A R) = _ from c.comp_algebraMap] at this
  rw [Hom.comap_apply, Curve.zAt_apply, hv.map_add, ← comp_apply, h, Hom.zsmul_apply,
    id_apply, Hom.natural_one]
  simpa only [sub_add_eq_add_sub, Curve.mapOne_X] using this

theorem zAt_id [IsLocalRing A] {v : X ⟶ E.X A} (hv : v.Additive)
    (h : d ≫ v = 𝟙 _) (P : E.Proj A) :
    Moved d (v.comap (E.zAt P)) :=
  zAt hv (n := 1) (by simpa) (by simp) P

end Moved
end OAI.NumberTheory.BSD.RADCOM.AG.Kernel
