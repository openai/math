module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Pond
public import Mathlib.RingTheory.DedekindDomain.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Covariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SpecTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Algebraize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.AffineCurve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational

/-!
# Rational modular curve via packets

The fixed field under marking changes is ℚ(j), while the invariant
holomorphic functions are ℚ[j]. Hence our packet ring is Dedekind
of finite type; also all its complex points come from evaluation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y

open BSD.Modular GF Auto Polynomial
open scoped UpperHalfPlane

variable {D : ℕ} [NeZero D]

namespace Pond

private lemma gal (f : Pond D) (σ : ℂ ≃+* ℂ) (M) :
    F.gal σ (entry M f) = entry (M * (dmat D σ).gl) f :=
  Weight.gal_of (f.weight.congr' (fun _ => (mer_entry ..).symm))
    (GL2.gl.symm M) σ

private lemma invariant (f : Pond D) (h : ∀ g : Label D, pull g f = f) :
    (entry 1 f).Level 1 ∧ ∀ σ, F.gal σ (entry 1 f) = entry 1 f := by
  have e (M) : entry M f = entry 1 f := by
    simpa [h] using (entry_pull M 1 f).symm
  exact ⟨F.level_one.mpr (fun γ => (slash ..).trans (e _)),
    fun σ => (gal ..).trans (e _)⟩

end Pond

namespace Shore

private lemma map_aeval {A : Type} [CommRing A] [Algebra ℚ A] (g : Shore D →+* A)
    (p : ℚ[X]) : g (aeval (j D) p) = aeval (g (j D)) p :=
  (aeval_algHom_apply (⟨g, DFunLike.congr_fun (Subsingleton.elim (g.comp _) _)⟩ : Shore D →ₐ[ℚ] A) _ _).symm

private lemma cast_j (p : ℚ[X]) :
    Pond.entry (D := D) 1 (cast (aeval (j D) p)) = aeval F.j p :=
  (map_aeval (entry 1) p).trans (by rw [entry_j])

public lemma transcendental_j : Transcendental ℚ (j D) := by
  rintro ⟨p,n,h⟩
  exact F.transcendental_j.of_tower_top ℚ
    ⟨p,n,by rw [← cast_j (D := D),h,map_zero,map_zero]⟩

private lemma hol_entry (f : Shore D) (M) :
    (Pond.entry M (cast f)).Hol := by
  rw [F.Hol,Pond.mer_entry]
  exact hol f M

public lemma polynomial (f : Shore D) (h : ∀ g : Label D, pull g f = f) :
    ∃ p : ℚ[X], aeval (j D) p = f := by
  obtain ⟨l,e⟩ := Pond.invariant (cast f)
    (fun g => by rw [← cast_pull,h])
  obtain ⟨p,r⟩ := F.polynomialQ l (hol_entry _ _) e
  exact ⟨p,injective ((Pond.entry 1).injective (by rw [cast_j,r]))⟩

private lemma rational (f : Pond D) (h : ∀ g : Label D, Pond.pull g f = f) :
    ∃ p q : ℚ[X], f = cast (aeval (j D) p) / cast (aeval (j D) q) := by
  obtain ⟨l,e⟩ := Pond.invariant f h
  obtain ⟨r,k⟩ := F.rational l e
  exact ⟨r.num,r.denom,(Pond.entry 1).injective (by
    rw [map_div₀,cast_j,cast_j,← k,F.baseQ_num])⟩

private lemma integral (f : Pond D) (h : IsIntegral (Shore D) f) :
    ∃ a, cast a = f := by
  refine of_hol f (fun M => ?_)
  rw [← Pond.mer_entry]
  exact F.hol_of_integral_map h (Pond.entry M) (fun a => hol_entry _ _)

local instance : MulSemiringAction (Label D)ᵐᵒᵖ (Shore D) where
  smul g f := pull g.unop f
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  one_smul := pull_one
  mul_smul _ _ _ := pull_mul ..
  smul_one _ := map_one _
  smul_mul _ := map_mul _

local instance : MulSemiringAction (Label D)ᵐᵒᵖ (Pond D) where
  smul g f := Pond.pull g.unop f
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  one_smul := Pond.pull_one
  mul_smul _ _ _ := Pond.pull_mul ..
  smul_one _ := map_one _
  smul_mul _ := map_mul _

local instance : Finite (Label D)ᵐᵒᵖ :=
  Finite.of_equiv (Label D) MulOpposite.opEquiv

private lemma facts :
    IsDedekindDomain (Shore D) ∧ (¬ IsField (Shore D)) ∧ IsFractionRing (Shore D) (Pond D) ∧
      Algebra.FiniteType ℚ (Shore D) :=
  affine_line_cover (Label D)ᵐᵒᵖ injective (aeval (j D)).toRingHom
    (transcendental_iff_injective.mp transcendental_j)
    (fun p g => by
      change Pond.pull g.unop (cast (aeval (j D) p)) = _
      rw [← cast_pull,map_aeval,pull_j]
      rfl)
    (fun a h => polynomial a (fun g => h (.op g)))
    (fun f h => rational f (fun g => h (.op g)))
    integral

public section

instance : IsDedekindDomain (Shore D) := facts.1

lemma not_isField : ¬ IsField (Shore D) := facts.2.1

instance : IsFractionRing (Shore D) (Pond D) := facts.2.2.1

instance : Algebra.FiniteType ℚ (Shore D) := facts.2.2.2

lemma surjective (x : Shore D →+* ℂ) :
    ∃ (M : Label D) (z : ℂ), 0 < z.im ∧ eval M z = x := by
  obtain ⟨w,e⟩ := F.j_surjective (x (j D))
  obtain ⟨g,h⟩ := deck_orbit (Label D)ᵐᵒᵖ x (eval 1 w) (fun a h => by
    obtain ⟨p,rfl⟩ := polynomial a (fun g => h (.op g))
    rw [map_aeval,map_aeval,eval_j,e])
  exact ⟨_,_,w.im_pos,RingHom.ext fun a =>
    (eval_pull g.unop 1 w a).symm.trans (h a).symm⟩

open AlgebraicGeometry CategoryTheory Filter Topology BSD.Common
open scoped BSD.Common.Analytic

abbrev curve (D : ℕ) [NeZero D] := Sch.spec (algebraMap ℚ (Shore D))

lemma smooth : SmoothOfRelativeDimension 1 (curve D).scheme.hom :=
  smooth_spec _ _ not_isField

@[expose] def point (M : Label D) (z : ℂ) : (curve D).pts ℂ :=
  ⟨eval M z,Subsingleton.elim _ _⟩

lemma point_surj (x : (curve D).pts ℂ) :
    ∃ (M : Label D) (z : ℂ), 0 < z.im ∧ point M z = x := by
  obtain ⟨M,z,hz,e⟩ := surjective x.val
  exact ⟨M,z,hz,Subtype.ext e⟩

lemma point_switch (γ : Mob) (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    point (tag γ M) (mz γ z) = point M z :=
  Subtype.ext (eval_switch γ M hz)

lemma continuousAt_point (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (point M) z :=
  Sch.tendsto_spec_iff.mpr (fun f => (analytic M f hz).continuousAt)

/-- Algebraizing a packet into a proper variety. -/
lemma param {E : Sch ℚ} [IsProper E.scheme.hom] {f : Label D → ℂ → E.pts ℂ}
    (hf : Garden.Covariant E _ f) :
    ∃ φ : curve D ⟶ E, ∀ M (z : ℂ), 0 < z.im → φ.onPts ℂ (point M z) = f M z := by
  obtain ⟨c,hc⟩ := hf.mer
  choose g hw he using hc
  let p (M : Label D) (τ : ℍ) : Probe (Shore D) c (fun b => Pond.mk (g b) (hw b)) :=
    { τ := τ
      val := fun x z => Pond.mer M x (UpperHalfPlane.ofComplex z)
      val_one := by simp
      val_zero := by simp
      val_add x y := by rw [map_add]; exact Mer.add_germ ..
      val_mul x y := by rw [map_mul]; exact Mer.mul_germ ..
      src := point M
      cont_src := continuousAt_point M τ.im_pos
      src_eval a := Eventually.of_forall fun z => (eval_eq M z a).symm
      dst := f M
      cont_dst := hf.cont M τ.im_pos
      dst_eval b := by
        rw [Pond.mer_mk]
        exact (he b M τ τ.im_pos).mono (fun z hz => ⟨hz.1,hz.2.symm⟩) }
  obtain ⟨x,hx,-⟩ := algebraize not_isField (p 1 UpperHalfPlane.I)
  exact ⟨_,fun M z hz => hx (p M ⟨z,hz⟩)⟩

end
end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y
