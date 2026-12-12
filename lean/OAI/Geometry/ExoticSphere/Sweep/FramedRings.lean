import OAI.Geometry.ExoticSphere.CrossingBounds.HeightProfile
import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Parametrize rings with constant position and frame on the annulus and torus.
-/

/-! ## Constant-position constant-frame rings -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

structure FramedRing where
  x : ℝ
  s : ℝ
  p : Skein.Euclidean 2
  q : Skein.Euclidean 2

namespace FramedRing

abbrev ann := AnnularWords.models.annulus

abbrev tor := AnnularWords.models.torus

abbrev A := ann.cylinder.inside.toOpenManifold

abbrev T := tor.cylinder.inside.toOpenManifold

lemma ext {g h : FramedRing} (x : g.x = h.x) (s : g.s = h.s) (p : g.p = h.p) (q : g.q = h.q) :
    g = h := by
  cases g; cases h; congr

def det (g : FramedRing) : ℝ :=
  g.p 0 * g.q 1 - g.p 1 * g.q 0

def lin (g : FramedRing) : ℝ × ℝ →L[ℝ] Skein.Euclidean 2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight g.p +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight g.q

lemma lin_apply (g : FramedRing) (x s : ℝ) : g.lin (x, s) = x • g.p + s • g.q := rfl

open Manifold.SupportedIsotopy (axes)

abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

def mat (g : FramedRing) : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2 :=
  g.lin.comp axes.toContinuousLinearMap

lemma mat_apply (g : FramedRing) (v : Skein.Euclidean 2) :
    g.mat v = v 0 • g.p + v 1 • g.q := rfl

lemma mat_zero (g : FramedRing) : g.mat (e 0) = g.p := by simp [mat_apply, e]

lemma mat_one (g : FramedRing) : g.mat (e 1) = g.q := by simp [mat_apply, e]

lemma det_cols (m : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2) : m.det =
    m (e 0) 0 * m (e 1) 1 - m (e 0) 1 * m (e 1) 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, e, mul_comm]

lemma mat_det (g : FramedRing) : g.mat.det = g.det := by
  rw [det_cols, mat_zero, mat_one]; rfl

lemma lin_bij {g : FramedRing} (h : g.det ≠ 0) : Bijective g.lin := by
  have j : Bijective g.mat :=
    (g.mat.toLinearMap.equivOfDetNeZero (show g.mat.det ≠ 0 from (mat_det g).trans_ne h)).bijective
  exact (Function.Bijective.of_comp_iff _ axes.bijective).mp j

structure Annular (g : FramedRing) : Prop where
  x : g.x ∈ Band
  s : g.s ∈ Band
  det : g.det ≠ 0

structure Toroidal (g : FramedRing) : Prop where
  s : g.s ∈ Band
  det : g.det ≠ 0

def onAnnulus (g : FramedRing) (z : A.X) : Prop :=
  z.1.2.val = g.x ∧ z.2.val = g.s

open ContinuousLinearMap in
def annularDerivative : ModelSpace A →L[ℝ] ℝ × ℝ :=
  ((snd ℝ _ _).comp (fst ℝ _ _)).prod (snd ℝ _ _)

open scoped Classical in
def annularFrame (g : FramedRing) : Frame A := fun z =>
  if g.onAnnulus z then g.lin.comp annularDerivative else 0

section
variable {g : FramedRing} {z : A.X}

lemma evalA (hz : g.onAnnulus z) (v : ModelSpace A) :
    g.annularFrame z v = (show ℝ from v.1.2) • g.p + (show ℝ from v.2) • g.q := by
  rw [annularFrame, ite_eq_left hz]
  rfl

end

def onTorus (g : FramedRing) (z : T.X) : Prop :=
  z.1.2 = spin g.x ∧ z.2.val = g.s

open ContinuousLinearMap in
def torusDerivative (z : T.X) : ModelSpace T →L[ℝ] ℝ × ℝ :=
  ((angularCoord z.1.2).toContinuousLinearMap.comp
    ((snd ℝ _ _).comp (fst ℝ _ _))).prod (snd ℝ _ _)

open scoped Classical in
def torusFrame (g : FramedRing) : Frame T := fun z =>
  if g.onTorus z then g.lin.comp (torusDerivative z) else 0

section
variable {g : FramedRing} {z : T.X}

lemma evalT (hz : g.onTorus z) (v : ModelSpace T) :
    g.torusFrame z v = angularCoord z.1.2 v.1.2 • g.p + (show ℝ from v.2) • g.q := by
  rw [torusFrame, ite_eq_left hz]
  rfl

end

section
variable {g : FramedRing} {z : A.X}

lemma surjA (h : g.det ≠ 0) (hz : g.onAnnulus z) : Surjective (g.annularFrame z) := by
  intro d
  obtain ⟨⟨x, s⟩, rfl⟩ := (lin_bij h).2 d
  refine ⟨((0, x), s), ?_⟩
  rw [evalA hz, lin_apply]

lemma memA (h : g.det ≠ 0) : z ∈ TangleCategory.support g.annularFrame ↔ g.onAnnulus z :=
  ⟨fun ne => by_contradiction fun hz => ne (by rw [annularFrame, ite_eq_right hz]),
   fun hz => surjective_nonzero (surjA h hz)⟩

def Annular.pos (h : g.Annular) (y : Circle) : A.X :=
  ((y, ⟨_, h.x⟩), ⟨_, h.s⟩)

lemma Annular.hit (h : g.Annular) (y : Circle) : g.onAnnulus (h.pos y) := ⟨rfl, rfl⟩

lemma Annular.mem (h : g.Annular) (y : Circle) : h.pos y ∈ TangleCategory.support g.annularFrame :=
  (memA h.det).mpr (h.hit y)

lemma Annular.supp (h : g.Annular) : TangleCategory.support g.annularFrame = range h.pos := by
  ext z
  exact ⟨fun hz => let ⟨e, f⟩ := (memA h.det).mp hz
                   ⟨z.1.1, Prod.ext (Prod.ext rfl (Subtype.ext e.symm)) (Subtype.ext f.symm)⟩,
    fun ⟨y, e⟩ => e ▸ h.mem y⟩

end

section
variable {g : FramedRing} {z : T.X}

lemma surjT (h : g.det ≠ 0) (hz : g.onTorus z) : Surjective (g.torusFrame z) := by
  intro d
  obtain ⟨⟨x, s⟩, rfl⟩ := (lin_bij h).2 d
  refine ⟨((0, (angularCoord z.1.2).symm x), s), ?_⟩
  rw [evalT hz, lin_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]

lemma memT (h : g.det ≠ 0) : z ∈ TangleCategory.support g.torusFrame ↔ g.onTorus z :=
  ⟨fun ne => by_contradiction fun hz => ne (by rw [torusFrame, ite_eq_right hz]),
   fun hz => surjective_nonzero (surjT h hz)⟩

def Toroidal.pos (h : g.Toroidal) (y : Circle) : T.X :=
  ((y, spin g.x), ⟨_, h.s⟩)

lemma Toroidal.hit (h : g.Toroidal) (y : Circle) : g.onTorus (h.pos y) := ⟨rfl, rfl⟩

lemma Toroidal.mem (h : g.Toroidal) (y : Circle) : h.pos y ∈ TangleCategory.support g.torusFrame :=
  (memT h.det).mpr (h.hit y)

lemma Toroidal.supp (h : g.Toroidal) : TangleCategory.support g.torusFrame = range h.pos := by
  ext z
  exact ⟨fun hz => let ⟨e, f⟩ := (memT h.det).mp hz
                   ⟨z.1.1, Prod.ext (Prod.ext rfl e.symm) (Subtype.ext f.symm)⟩,
    fun ⟨y, e⟩ => e ▸ h.mem y⟩

end

lemma deck {g h : FramedRing} (x : spin g.x = spin h.x) (s : g.s = h.s)
    (p : g.p = h.p) (q : g.q = h.q) : g.torusFrame = h.torusFrame := by
  funext z
  have r : g.onTorus z ↔ h.onTorus z := by rw [onTorus, onTorus, x, s]
  simp only [torusFrame, lin, p, q]
  split_ifs with a b c
  · rfl
  · exact (b (r.mp a)).elim
  · exact (a (r.mpr c)).elim
  · rfl

/-! ## Smooth families -/

variable {k l : ℕ} {P : OpenManifold k} {M : OpenManifold l} {K : Set P.X}

structure RegularFamily (P : OpenManifold k) (K : Set P.X) (g : P.X → FramedRing) : Prop where
  x : ∀ i ∈ K, SmoothGermWithin P R (fun i => (g i).x) K i
  s : ∀ i ∈ K, SmoothGermWithin P R (fun i => (g i).s) K i
  p : ∀ i ∈ K, SmoothGermWithin P (TangleCategory.Euclidean 2) (fun i => (g i).p) K i
  q : ∀ i ∈ K, SmoothGermWithin P (TangleCategory.Euclidean 2) (fun i => (g i).q) K i

lemma RegularFamily.const (a : FramedRing) : FramedRing.RegularFamily P K (fun _ => a) := by
  constructor <;> exact fun _ _ => (smoothAt_const _).smoothGermWithin

variable {g : P.X → FramedRing}

private lemma joint {n : ℕ} {B : OpenManifold n} {f : P.X → B.X} {z : P.X × M.X}
    (hz : z.1 ∈ K) (h : SmoothGermWithin P B f K z.1) :
    SmoothGermWithin (P.prod M) B (f ∘ Prod.fst) (Prod.fst ⁻¹' K) z :=
  h.comp smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin

/-- Joint cuts by local transverse coordinates. -/
private lemma RegularFamily.regularWire (w : P.X → Frame M)
    (hg : FramedRing.RegularFamily P K g) {z : P.X × M.X} (hz : z.1 ∈ K)
    (x s : M.X → ℝ) (hx : SmoothAt M R x z.2) (hs : SmoothAt M R s z.2)
    (h : ∀ᶠ y in fiberNhds K z, (g y.1).det ≠ 0 ∧
      (y.2 ∈ TangleCategory.support (w y.1) ↔ x y.2 = (g y.1).x ∧ s y.2 = (g y.1).s) ∧
      (y.2 ∈ TangleCategory.support (w y.1) → Surjective (w y.1 y.2) ∧
        ∀ v : ModelSpace M, w y.1 y.2 v =
          (show ℝ from derivAt M R x y.2 v) • (g y.1).p + (show ℝ from derivAt M R s y.2 v) • (g y.1).q)) :
    RegularFamilyAt P M K w z := by
  let F (y : P.X × M.X) :=
    (x y.2 - (g y.1).x) • (g y.1).p + (s y.2 - (g y.1).s) • (g y.1).q
  have hf : SmoothGermWithin (P.prod M) (TangleCategory.Euclidean 2) F (Prod.fst ⁻¹' K) z :=
    (((hx.comp smoothAt_snd).smoothGermWithin.sub (joint hz (hg.x _ hz))).smul (joint hz (hg.p _ hz))).add
      (((hs.comp smoothAt_snd).smoothGermWithin.sub (joint hz (hg.s _ hz))).smul (joint hz (hg.q _ hz)))
  obtain ⟨f, hf, e⟩ := hf
  refine ⟨f, hf, ?_⟩
  apply (eventually_nhdsWithin_iff (s := Prod.fst ⁻¹' K)).mp
  have tend : Tendsto Prod.snd (fiberNhds K z) (𝓝 z.2) :=
    continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
  have en : ∀ᶠ y in fiberNhds K z, f =ᶠ[fiberNhds K y] F := by
    apply nhdsWithin_le_nhds
    filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)]
      with y h using eventually_nhdsWithin_iff.mpr h
  filter_upwards [e, en, tend.eventually hx.near, tend.eventually hs.near, h,
      self_mem_nhdsWithin] with y ey eny X S h hy
  constructor
  · rw [ey, h.2.1]
    change (g y.1).lin (x y.2 - (g y.1).x, s y.2 - (g y.1).s) = 0 ↔ _
    rw [map_eq_zero_iff _ (lin_bij h.1).1]
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
  intro m
  obtain ⟨b, t⟩ := h.2.2 m
  refine ⟨b, ContinuousLinearMap.ext fun v => ?_⟩
  have e : (fun z => f (y.1, z)) =ᶠ[𝓝 y.2] (fun z => F (y.1, z)) :=
    EventuallyEq.comp_tendsto eny (tends_slice hy)
  erw [t, d_congr e]
  dsimp only [F]
  have c (r : ℝ) : SmoothAt M R (fun _ => r) y.2 := smoothAt_const _
  have a (r : Skein.Euclidean 2) : SmoothAt M (TangleCategory.Euclidean 2) (fun _ => r) y.2 :=
    smoothAt_const _
  erw [((X.sub (c _)).smul (a _)).d_add ((S.sub (c _)).smul (a _)),
    (X.sub (c _)).d_smul (a _), (S.sub (c _)).d_smul (a _),
    X.d_sub (c _), S.d_sub (c _)]
  simp only [d_const, smul_zero, sub_zero, zero_add]
  rfl

lemma RegularFamily.annularFamily (hg : FramedRing.RegularFamily P K g)
    (h : ∀ i ∈ K, (g i).Annular) :
    FramedFamily.RegularFamily P A K (fun i => (g i).annularFrame) := by
  intro z hz
  have f := TangentMap.self (A := A) z.2 0
  refine hg.regularWire _ hz _ _ f.fst.snd.scalar.smooth f.snd.scalar.smooth ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have d := (h y.1 hy).det
  refine ⟨d, memA d, fun m => ?_⟩
  have r := (memA d).mp m
  refine ⟨surjA d r, fun v => ?_⟩
  have f := TangentMap.self (A := A) y.2 v
  erw [evalA r, f.fst.snd.scalar.speed, f.snd.scalar.speed]

private def mer (z : T.X) : Circle := z.1.2

lemma RegularFamily.torusFamily (hg : FramedRing.RegularFamily P K g)
    (h : ∀ i ∈ K, (g i).Toroidal) :
    FramedFamily.RegularFamily P T K (fun i => (g i).torusFrame) := by
  intro z hz
  have f := TangentMap.self (A := T) z.2 0
  have b : SmoothAt T smoothCircle mer z.2 := f.fst.snd.smooth
  have snd : Tendsto Prod.snd (fiberNhds K z) (𝓝 z.2) :=
    continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
  have r : Tendsto (fun y => (g y.1).x) (fiberNhds K z) (𝓝 (g z.1).x) :=
    (joint hz (hg.x _ hz)).continuous hz
  by_cases e : mer z.2 = spin (g z.1).x
  · have j : LocalDiffeoAt R smoothCircle spin (g z.1).x := Skein.FramedCurve.spin_here _
    let x := j.inv ∘ mer
    have tx : SmoothAt T R x z.2 := (show SmoothAt smoothCircle R j.inv (mer z.2) by
      rw [e]; exact j.localDiffeoAt_inv.smoothAt).comp b
    have eq : spin ∘ x =ᶠ[𝓝 z.2] mer := j.right.comp_tendsto (by rw [← e]; exact b.continuous)
    refine hg.regularWire _ hz x _ tx f.snd.scalar.smooth ?_
    have n : ∀ᶠ u in 𝓝 z.2, spin ∘ x =ᶠ[𝓝 u] mer :=
      eventually_eventually_nhds.mpr eq
    filter_upwards [self_mem_nhdsWithin, snd.eventually tx.near, snd.eventually n,
        r.eventually j.left] with y hy tx eq el
    have dy := (h y.1 hy).det
    have m : mer y.2 = spin (g y.1).x ↔ x y.2 = (g y.1).x :=
      ⟨fun a => (congrArg j.inv a).trans el,
       fun a => eq.eq_of_nhds.symm.trans (congrArg spin a)⟩
    refine ⟨dy, (memT dy).trans (and_congr m .rfl), fun a => ?_⟩
    have mt := (memT dy).mp a
    refine ⟨surjT dy mt, fun v => ?_⟩
    have f := TangentMap.self (A := T) y.2 v
    have dx : derivAt T R x y.2 v = angularCoord y.2.1.2 v.1.2 := by
      rw [← tx.dθ_wrap, dθ_congr eq]
      exact congrArg (angularCoord _) f.fst.snd.speed
    erw [evalT mt, dx, f.snd.scalar.speed]
  · refine regularFamilyAt_blank ?_
    have tend : Tendsto (fun y => (mer y.2, spin (g y.1).x)) (fiberNhds K z)
        (𝓝 (mer z.2, spin (g z.1).x)) :=
      (b.continuous.tendsto.comp snd).prodMk_nhds ((smoothAt_spin _).continuous.tendsto.comp r)
    have U : IsOpen {y : Circle × Circle | y.1 ≠ y.2} := isOpen_ne_fun continuous_fst continuous_snd
    filter_upwards [self_mem_nhdsWithin, tend (U.mem_nhds e)] with y hy ne m
    exact ne ((memT (h _ hy).det).mp m).1

lemma RegularFamily.annularCompact (hg : FramedRing.RegularFamily P K g) (c : IsCompact K)
    (h : ∀ i ∈ K, (g i).Annular) :
    CompactFamily P A K (fun i => (g i).annularFrame) := by
  let f (z : K × Circle) := (h z.1 z.1.property).pos z.2
  have x : Continuous (fun z : K × Circle => (g z.1).x) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun i => (g i).x) K from fun i hi => (hg.x i hi).continuous hi)).comp continuous_fst
  have s : Continuous (fun z : K × Circle => (g z.1).s) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun i => (g i).s) K from fun i hi => (hg.s i hi).continuous hi)).comp continuous_fst
  have ct : Continuous f :=
    (continuous_snd.prodMk (x.subtype_mk _)).prodMk (s.subtype_mk _)
  have := isCompact_iff_compactSpace.mp c
  refine ⟨hg.annularFamily h, _, isCompact_range ct, fun i hi => ?_⟩
  rw [(h i hi).supp]
  rintro _ ⟨y, rfl⟩
  exact ⟨(⟨i, hi⟩, y), rfl⟩

lemma RegularFamily.torusCompact (hg : FramedRing.RegularFamily P K g) (c : IsCompact K)
    (h : ∀ i ∈ K, (g i).Toroidal) :
    CompactFamily P T K (fun i => (g i).torusFrame) := by
  let f (z : K × Circle) := (h z.1 z.1.property).pos z.2
  have x : Continuous (fun z : K × Circle => (g z.1).x) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun i => (g i).x) K from fun i hi => (hg.x i hi).continuous hi)).comp continuous_fst
  have s : Continuous (fun z : K × Circle => (g z.1).s) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun i => (g i).s) K from fun i hi => (hg.s i hi).continuous hi)).comp continuous_fst
  have a : Continuous spin := continuous_iff_continuousAt.mpr fun _ => (smoothAt_spin _).continuous
  have ct : Continuous f :=
    (continuous_snd.prodMk (a.comp x)).prodMk (s.subtype_mk _)
  have := isCompact_iff_compactSpace.mp c
  refine ⟨hg.torusFamily h, _, isCompact_range ct, fun i hi => ?_⟩
  rw [(h i hi).supp]
  rintro _ ⟨y, rfl⟩
  exact ⟨(⟨i, hi⟩, y), rfl⟩

end FramedRing
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
