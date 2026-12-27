module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLogClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLogLoop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual

/-!
# Logarithmic differential of a unit

On smooth varieties:

* A unit's logarithmic differential belongs to the first Hodge filtration
  **on the nose**, as a smooth form in `directF` for any chosen compactification.
  Clear denominators locally on the compactification to express the unit
  as a quotient; the resulting difference of log differentials of
  interior-invertible functions is allowed by the definition.
* Positive winding class on Gm times `2πi` is represented by the
  logarithmic differential. And pulled-back version.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Filter Set
open scoped _root_.Topology

variable {R S : Type} [CommRing R] [CommRing S] {X Y : QP R}

/-- Regular, nowhere vanishing function. -/
structure AlgUnit (X : QP R) (f : X.space.All → ℂ) : Prop where
  alg (x) : Sch.AlgAt f x
  nz (x) : f x ≠ 0

/-- Map to the affine line as function on all points. -/
def Hom.allFn (f : X ⟶ ga R) (x : X.space.All) : ℂ :=
  f.hom.app x.r x.pt

lemma Hom.allFn_value (f : X ⟶ ga R) (c : X.space.AffChart)
    {x} (hx : x ∈ c.region) :
    f.allFn x = c.value (f.hom.app c.a c.pt) x := by
  have e := f.hom.naturality _ (c.lift_a hx) c.pt
  rw [c.map_lift] at e
  rw [c.value_eq hx]
  exact e

lemma Hom.algAt_allFn (f : X ⟶ ga R) (x) : Sch.AlgAt f.allFn x := by
  obtain ⟨c,hx,-⟩ := Sch.AffChart.exists_region (x:=x) (eventually_true _)
  exact ⟨_, _, hx, (c.region_mem hx).mono (fun _ => f.allFn_value c)⟩

theorem gm_algUnit (R : Type) [CommRing R] :
    (gm R).AlgUnit (fun x => x.pt.toMul.val) :=
  ⟨(gmIncl R).algAt_allFn, fun x => x.pt.toMul.ne_zero⟩

namespace AlgUnit

variable {f : X.space.All → ℂ}
variable (hf : X.AlgUnit f)
include hf

theorem pull (u : Y ⟶ X) :
    Y.AlgUnit (f ∘ u.hom.allApp) :=
  ⟨fun _ => (hf.alg _).comp _, fun _ => hf.nz _⟩

theorem bc (a : R →+* S) :
    (X.bc a).AlgUnit (f ∘ X.space.allProj a) :=
  ⟨fun _ => (hf.alg _).proj _, fun _ => hf.nz _⟩

variable (s : R →+* ℂ)

theorem hol : (X.scene s).Hol (Salon ℂ) (fun x => f ⟨s,x⟩) :=
  fun x => X.holAt_of_algAt _ (hf.alg ⟨s,x⟩)

theorem smooth : (X.scene s).SmoothUnit (fun x => f ⟨s,x⟩) :=
  ⟨(hf.hol s).smooth, fun _ => hf.nz _⟩

theorem high : (X.scene s).High 1 (hf.smooth s).omega.val :=
  (X.scene s).high_iff_forall.mpr
    fun x => (hf.hol s x).both_df.left.high.smul _

end AlgUnit

/-- On a boundary chart, the interior is distinguished affine. -/
private theorem exists_distinguished (D : Boundary X) (x : X.space.All) :
    ∃ (c : X.space.AffChart) (t : c.S), x ∈ c.region ∧
      (c.away t).region = c.region ∩ D.Inner := by
  let := Fintype.ofFinite D.I
  obtain ⟨p,h⟩ := D.exists_plaque x
  refine ⟨p.c, ∏ i, p.param i, h.mem, ext fun y => ?_⟩
  rw [mem_inter_iff, p.c.mem_region_away]
  by_cases hy : y ∈ p.c.region
  · rw [and_iff_right hy, p.mem_inner hy, p.c.value_eq hy, map_prod]
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const,
      Boundary.Plaque.eqn, p.c.value_eq hy]
  · rw [p.c.value_out hy]
    exact iff_of_false (not_not.mpr rfl) (mt And.left hy)

/-- A regular unit on the interior is locally a quotient of regular functions,
both of which are units on the interior. -/
private theorem clear [GoodBase R] (D : Boundary X)
    (f : X.space.All → ℂ) (hf : ∀ x ∈ D.Inner, Sch.AlgAt f x ∧ f x ≠ 0)
    (x : X.space.All) :
    ∃ g h, D.Clears g x ∧ D.Clears h x ∧
      ∀ᶠ y in 𝓝 x, y ∈ D.Inner → f y = g y / h y := by
  obtain ⟨c,t,hx,eq⟩ := exists_distinguished D x
  obtain ⟨a,ha⟩ := (c.away t).exists_value f (fun y hy => (hf y (eq.subset hy).2).1)
  obtain ⟨n,b,hb⟩ := c.extend_away t a
  have ct : D.Clears (c.value t) x :=
    ⟨c.algAt hx _, (D.eventually_punct .alg).mpr <| (c.region_mem hx).mono
      fun y hy k => (c.mem_region_away _ _).mp (eq.symm.subset ⟨hy,k⟩)⟩
  refine ⟨_, _, ⟨c.algAt hx b, (D.eventually_punct .alg).mpr ?_⟩, ct.pow n, ?_⟩
  · exact (c.region_mem hx).mono fun y hy k => by
      have e := eq.symm.subset ⟨hy,k⟩
      change c.value b y ≠ 0
      rw [← hb _ e, ← ha e]
      exact mul_ne_zero (hf _ k).2 (pow_ne_zero _ ((c.mem_region_away _ _).mp e))
  · exact (c.region_mem hx).mono fun y hy k => by
      have e := eq.symm.subset ⟨hy,k⟩
      rw [ha e, Pi.pow_apply, eq_div_iff (pow_ne_zero _ ((c.mem_region_away _ _).mp e))]
      exact hb y e

theorem dLog_directF [GoodBase R] (K : SNC R) {f}
    (hf : K.U.AlgUnit f) (s : R →+* ℂ) :
    (hf.smooth s).omega ∈ K.directF s 1 := by
  let j := K.j.hom
  let F := Function.extend j.allApp f 0
  have eq : F ∘ j.allApp = f := funext (j.injective_allApp.extend_apply f 0)
  have hF : ∀ x ∈ K.D.Inner, Sch.AlgAt F x ∧ F x ≠ 0 := by
    rw [K.good.inner_eq]
    rintro _ ⟨x,rfl⟩
    change Sch.AlgAt F (j.allApp x) ∧ (F ∘ j.allApp) x ≠ 0
    rw [← Sch.AlgAt.comp_open_iff, eq]
    exact ⟨hf.alg x, hf.nz x⟩
  refine ⟨hf.high s, fun x => ?_⟩
  obtain ⟨g,h,hg,hh,e⟩ := clear K.D F hF ⟨s,x⟩
  have k : ∀ᶠ y in K.skyline s x, f ⟨s,y⟩ = g (K.sky s y) / h (K.sky s y) :=
    ((K.sky_tendsto s x).eventually e).mono fun y hy =>
      (congrFun eq.symm _).trans (hy (K.rise_mem s y))
  apply ((K.spiral_hook _ hg).sub (K.spiral_hook _ hh)).congr
  filter_upwards [CMap.near k, K.sky_hol s hg.algAt, K.sky_hol s hh.algAt,
      K.sky_nz s hg, K.sky_nz s hh] with y eqy a b c d
  exact ((K.air s).dLog_congr eqy).trans (a.smooth.dLog_div b.smooth c d) |>.symm

theorem AlgUnit.directF {f} (hf : X.AlgUnit f)
    (s : R →+* ℂ) (K : (X.bc s).Wrap) :
    (hf.smooth s).omega ∈ K.snc.directF (.id ℂ) 1 :=
  dLog_directF K.snc (hf.bc s) (.id ℂ)

variable (s : R →+* ℂ)

/-- The smooth unit on Gm. -/
theorem gm_smoothUnit :
    ((gm R).scene s).SmoothUnit (fun x => x.toMul.val) :=
  (gm_algUnit R).smooth s

theorem gm_dLog_directF (K : ((gm R).bc s).Wrap) :
    (gm_smoothUnit s).omega ∈ K.snc.directF (.id ℂ) 1 :=
  (gm_algUnit R).directF s K

open scoped unitInterval
open Sing Real

theorem gm_dLog_per :
    ((gm R).scene s).per (gm_smoothUnit s).cl =
      (2 * π * Complex.I) • (gmMark s).winding ℂ := by
  rw [(gmMark s).smul_winding]
  apply (gmMark s).winding_ext
    (((gm R).scene s).per.deg₀ (gm_smoothUnit s).degree)
    ((gmMark s).deg_wind _)
  rw [(gmMark s).evalLoop_wind]
  let p := (gmMark s).turnPath 1
  let q : I → ℂ := fun t => (t:ℝ) * (2 * π * Complex.I)
  have e : ∀ t, (p t).toMul.val = Complex.exp (q t) := fun t => by
    simpa only [Int.cast_one, one_mul] using turnPath_val s 1 t
  exact ((gm_smoothUnit s).evalLoop p q (by unfold q; fun_prop) e).trans (by simp [q])

namespace Hom

variable (u : X ⟶ gm R)

theorem smoothUnit :
    (X.scene s).SmoothUnit (fun x => (u.hom.app s x).toMul.val) :=
  (gm_smoothUnit s).pull (u.hol_pt s).smooth

theorem omega_directF (K : (X.bc s).Wrap) :
    (u.smoothUnit s).omega ∈ K.snc.directF (.id ℂ) 1 :=
  ((gm_algUnit R).pull u).directF s K

theorem dLog_per :
    (X.scene s).per (u.smoothUnit s).cl =
      (2 * π * Complex.I) • bPull (u.hom.continuous_app s) ℂ ((gmMark s).winding ℂ) := by
  have e := (gm_smoothUnit s).pull_cl (u.hol_pt s).smooth
  refine (congrArg _ e.symm).trans ?_
  rw [Stage.per_dRPull, gm_dLog_per]
  exact (bPull_linear (u.hom.continuous_app s) ℂ ℂ).map_smul _ _

end Hom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
