module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale

/-!
# Units on powers

Given a linear combination of fiber variables with marked translation,
and a marking h with nonzero double, consider W: the difference of
cubic x-coordinates. On any open avoiding 0 and ±h it gives a morphism
to the multiplicative group. All tests may be performed with complex
charts only.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Common.Cubic

namespace BSD.P6.Esis.Y

open Edge

/-! ### Testing on complex points -/

section

variable {k K : Type} [Field k] [Field K] [IsAlgClosed K] {U V : Sch k}
  [LocallyOfFiniteType U.scheme.hom]
variable (a : k →+* K)

lemma specializes_to (p : U.scheme.left) : ∃ x : U.pt a, p ⤳ U.support x := by
  have : LocallyOfFiniteType (U.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (U.isPullback_bc a) inferInstance
  have : Surjective (U.bcProj a) := MorphismProperty.of_isPullback
    (U.isPullback_bc a).flip ⟨fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  obtain ⟨q,rfl⟩ := (U.bcProj a).surjective p
  obtain ⟨x,hx⟩ := Sch.specializes_support_ac q
  have h := hx.map (U.bcProj a).continuous
  rw [Sch.support_bc] at h
  exact ⟨x,h⟩

variable {S : Type} [CommRing S] {b : k →+* S}

lemma contains_test (c : V.AffChart) (f : U ⟶ V)
    (h : ∀ x, c.contains (f.app a x)) (y : U.pt b) :
    c.contains (f.app b y) := by
  rw [Sch.AffChart.contains, Sch.probe_app, Set.range_subset_iff]
  intro p
  obtain ⟨x,hx⟩ := specializes_to a (U.probe y p)
  have h' := hx.map f.scheme.left.continuous
  rw [← Sch.support_app] at h'
  exact h'.mem_open c.opens.isOpen ((c.contains_iff _).mp (h x))

lemma unit_test (g : U.Func) (h : ∀ x : U.pt a, U.eval x g ≠ 0) (y : U.pt b) :
    IsUnit (U.eval y g) := by
  by_contra nh
  obtain ⟨I,hI,mem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr nh)
  let p : Spec (.of S) := ⟨I,inferInstance⟩
  obtain ⟨x,hx⟩ := specializes_to a (U.probe y p)
  have hs : spMap (U.eval y) p ⤳ spMap (U.eval x) (IsLocalRing.closedPoint K) := by
    rw [Sch.spMap_eval,Sch.spMap_eval]
    exact hx.map U.funcProbe.continuous
  have hz : spMap (U.eval x) (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen g :=
    IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_ne_zero.mpr (h x))
  exact (PrimeSpectrum.mem_basicOpen ..).mp (hs.mem_open (PrimeSpectrum.basicOpen g).isOpen hz) mem

lemma gm_of_ne (g : U.Func) (h : ∀ x : U.pt a, U.eval x g ≠ 0) :
    ∃ u : U ⟶ (GS.Gm k).space, ∀ {R} [CommRing R] {f} (y : U.pt (S := R) f),
      ((u.app f y).toMul.val) = U.eval y g := by
  refine ⟨⟨fun _ y => Additive.ofMul (unit_test a g h y).unit,
    fun i hi y => Additive.toMul.injective (Units.ext ?_)⟩,fun _ => rfl⟩
  exact Sch.eval_map_apply i hi y g

end


variable {D t : ℕ} [NeZero D] {A : Type} [CommRing A] [Algebra ℚ A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable {U : Sch ℚ} [LocallyOfFiniteType U.scheme.hom]

open Cubic.Plane

abbrev chart : (C W).AffChart :=
  (xy.chart W).restrict _

variable {W}

lemma chart_xy {S : Type} [CommRing S] {s : ℚ →+* S} (b : (base A).pt s) (x y : S) (h) :
    let p : (C W).pt s := ⟨b,aff W b.val x y h⟩
    (chart W).contains p ∧ (chart W).coord (xy.x W) p = x ∧
      (chart W).coord (xy.y W) p = y := by
  intro p
  have hp := (xy_contains W p.2).mpr ⟨x,y,h,rfl⟩
  have hp' : (chart W).contains p := (Sch.AffChart.restrict_contains ..).mpr hp
  rw [(chart W).coord_of_contains hp',(chart W).coord_of_contains hp',
    Sch.AffChart.restrict_lift]
  exact ⟨hp',xy.lift_xy W hp (Point.coords_affine x y h)⟩

namespace Leaf
variable (L : Leaf D W)

/-- Cubic uniformization chart. -/
@[expose] def chC (M : Label D) (z : ℂ) (x : Tor) : (C W).pts ℂ :=
  ⟨L.pt M z,L.fib M z x⟩

lemma chC_onto (q : (C W).pts ℂ) :
    ∃ M z x, 0 < z.im ∧ L.chC M z x = q := by
  obtain ⟨q,a⟩ := q
  obtain ⟨M,z,hz,rfl⟩ := L.pt_onto q
  obtain ⟨x,rfl⟩ := (L.fib_bij M hz).2 a
  exact ⟨M,z,x,hz,rfl⟩

lemma chC_xy (M) {z : ℂ} (hz : 0 < z.im) {x : Tor} (hx : x ≠ 0) :
    let p := L.chC M z x
    (chart W).contains p ∧ (chart W).coord (xy.x W) p = L.x M z x ∧
      (chart W).coord (xy.y W) p = L.y M z x := by
  obtain ⟨_,e⟩ := L.fib_aff M hz hx
  rw [chC,e]
  apply chart_xy

lemma pull_x (f : U ⟶ C W)
    (h : ∀ y : U.pts ℂ, ∃ M z x, 0 < z.im ∧ x ≠ 0 ∧ f.app (algebraMap ℚ ℂ) y = L.chC M z x) :
    ∃ g : U.Func, ∀ y M (z : ℂ) x, 0 < z.im → x ≠ 0 →
      f.app (algebraMap ℚ ℂ) y = L.chC M z x → U.eval y g = L.x M z x := by
  have hf : ∀ y, (chart W).contains (f.app (algebraMap ℚ ℂ) y) := by
    intro y
    obtain ⟨M,z,x,hz,hx,e⟩ := h y
    exact e.symm ▸ (L.chC_xy M hz hx).1
  obtain ⟨g,hg⟩ := U.exists_func
    (fun y => (chart W).coord (xy.x W) (f.app _ y)) (fun i hi y => by
      rw [f.naturality]; exact (chart W).coord_map (contains_test _ _ _ hf y) i hi _)
  exact ⟨g,fun y M z x hz hx e =>
    (hg y).trans (e.symm ▸ (L.chC_xy M hz hx).2.1)⟩

variable (P : Row (ZMod D))

@[expose] def secMap : base A ⟶ C W :=
  (C W).ofPt ⟨Sch.specId _,L.sec P⟩

lemma secMap_pt (M) {z : ℂ} (hz : 0 < z.im) :
    (L.secMap P).onPts ℂ (L.pt M z) = L.chC M z (spot M P) :=
  congrArg (Sigma.mk (L.pt M z)) (L.sec_eval M hz P)

/-- Difference of cubic abscissas. -/
@[expose] def Wfn (M : Label D) (z : ℂ) (x : Tor) :=
  L.x M z x - L.x M z (spot M P)

variable {P}

lemma frame_Wfn (hP : P + P ≠ 0) (M) : Frame (spot M P) (L.Wfn P M) :=
  L.frame M (by rw [← map_add]; exact (map_ne_zero_iff _ (spot_injective M)).mpr hP)

lemma gm_Wfn (hP : P + P ≠ 0) (f : U ⟶ C W)
    (h : ∀ y, ∃ M z x, 0 < z.im ∧ ord (spot M P) x = 0 ∧
      f.onPts ℂ y = L.chC M z x) :
    ∃ u : U ⟶ (GS.Gm ℚ).space, ∀ y M (z : ℂ) x, 0 < z.im → x ≠ 0 →
      f.onPts ℂ y = L.chC M z x →
      (u.onPts ℂ y).toMul.val = L.Wfn P M z x := by
  have hp M : spot M P ≠ 0 :=
    (map_ne_zero_iff _ (spot_injective M)).mpr (fun h => hP (by rw [h,zero_add]))
  let g := f ≫ (space W).projRestrict _ ≫ L.secMap P
  have hg y M (z : ℂ) x (hz : 0 < z.im) (e : f.onPts ℂ y = L.chC M z x) :
      g.onPts ℂ y = L.chC M z (spot M P) := by
    change (L.secMap P).onPts ℂ (f.onPts ℂ y).1 = _
    rw [e]
    exact L.secMap_pt P M hz
  obtain ⟨a,ha⟩ := L.pull_x f (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := h y
    exact ⟨M,z,x,hz,(ord_eq_zero.mp hx).1,e⟩)
  obtain ⟨b,hb⟩ := L.pull_x g (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := h y
    exact ⟨M,z,_,hz,hp M,hg y M z x hz e⟩)
  have hv y M (z : ℂ) x (hz : 0 < z.im) (hx : x ≠ 0)
      (e : f.onPts ℂ y = L.chC M z x) : U.eval y (a - b) = L.Wfn P M z x := by
    rw [map_sub,ha y M z x hz hx e,hb y M z _ hz (hp M) (hg y M z x hz e)]
    rfl
  obtain ⟨u,hu⟩ := gm_of_ne (algebraMap ℚ ℂ) (a - b) (fun y => by
    obtain ⟨M,z,x,hz,hx,e⟩ := h y
    rw [hv y M z x hz (ord_eq_zero.mp hx).1 e]
    exact (L.frame_Wfn hP M).ne_zero hz hx)
  exact ⟨u,fun y M z x hz hx e => (hu y).trans (hv y M z x hz hx e)⟩

lemma alg_Wfn (hP : P + P ≠ 0) (v : Fin t → ℤ) (Q : Row (ZMod D)) (f : U ⟶ X W t)
    (h : ∀ y M q, 0 < q.1.im → f.onPts ℂ y = L.ch M q →
      ord (spot M P) ((∑ i, v i • positions q.2 i) + spot M Q) = 0) :
    ∃ u : U ⟶ (GS.Gm ℚ).space, ∀ y M q, 0 < q.1.im → f.onPts ℂ y = L.ch M q →
      (u.onPts ℂ y).toMul.val =
        L.Wfn P M q.1 ((∑ i, v i • positions q.2 i) + spot M Q) := by
  obtain ⟨u,hu⟩ := L.gm_Wfn hP (f ≫ L.rowMap v Q) (fun y => by
    obtain ⟨M,q,hq,e⟩ := L.ch_onto (f.onPts ℂ y)
    exact ⟨M,q.1,_,hq,h y M q hq e.symm,
      (congrArg _ e.symm).trans (L.rowMap_ch v Q M hq)⟩)
  exact ⟨u,fun y M q hq e => hu y M q.1 _ hq
    (ord_eq_zero.mp (h y M q hq e)).1 ((congrArg _ e).trans (L.rowMap_ch v Q M hq))⟩

end Leaf

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
