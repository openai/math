import OAI.Geometry.Skein.SignedMovie.CrossingCount

/-!
Transverse mixed crossings persist under smooth deformations. Their signed sum computes the negative
linking degree of two disjoint framed links.
-/

/-! ## Persistence with signs for mixed crossings -/

open OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical

open Set Filter

open scoped _root_.Manifold ContDiff
open Manifold.PartialDiffeomorph Function
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

structure Deformation (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] where
   map : T→ Space→Space
   smooth : ContDiff ℝ ∞ (uncurry map)
   map_zero : map 0 = id

namespace Deformation
omit [FiniteDimensional ℝ T]
variable (L M : FramedCurve) (f g : Deformation T)

def crossings (t : T) : Set PointPair :=
   {p|p.1∈L.support ∧ p.2∈M.support ∧ xy (f.map t p.1)=xy (g.map t p.2)}

def tangent (L : FramedCurve) (f : Deformation T) (t : T) (x : Space) :=
  fderiv ℝ (f.map t) x (Projection.tangent (L.conormal x))

def weight (t : T) (p : PointPair) :=
    crossingDet (f.map t p.1) (g.map t p.2)
       (Deformation.tangent L f t p.1) (Deformation.tangent M g t p.2)

lemma at_zero : crossings L M f g 0 = mixedCrossings L M ∧ weight L M f g 0 = mixedDet L M :=
   ⟨by rw [crossings, f.map_zero, g.map_zero]; rfl, by funext; rw [weight, Deformation.tangent, Deformation.tangent, f.map_zero, g.map_zero, fderiv_id, fderiv_id];rfl⟩

/-- Smooth dependence along the sheet. -/
lemma smooth_fderiv (f : Deformation T) :
    ContDiff ℝ ∞ (fun s : T×Space => fderiv ℝ (f.map s.1) s.2) :=
  contDiff_iff_contDiffAt.mpr (fun ⟨s, x⟩ => (show ContDiffAt ℝ ∞ (fiberDeriv (uncurry f.map))
        (s, x) from continuous_fiberDeriv f.smooth.contDiffAt))

lemma continuousOn_tangent (L : FramedCurve) (l : L.regular) :
    ContinuousOn (fun x => Projection.tangent (L.conormal x)) L.support := by
  intro y h
  have k : ContinuousWithinAt L.conormal L.support y := by
     obtain ⟨u, n, _, j⟩ := (l.2 y).form h
     let G := fun x => fiberDeriv u ((0 : ℝ), x)
     have s : ContDiffAt ℝ ∞ G y := (continuous_fiberDeriv n.self_of_nhds).comp _
         (contDiffAt_const.prodMk contDiffAt_id)
     refine s.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
         (j.self_of_nhds h).symm
     exact (((continuousWithinAt_const.prodMk continuousWithinAt_id).eventually j).and
        self_mem_nhdsWithin).mono fun _ p => (p.1 p.2).symm
  have : Continuous (Projection.tangent:Frame→Space) := by unfold Projection.tangent vx vy vz Projection.det; fun_prop
  exact this.continuousAt.comp_continuousWithinAt k

lemma continuousOn_weight (l : L.regular) (m : M.regular) :
    ContinuousOn (uncurry (weight L M f g)) (univ ×ˢ L.support ×ˢ M.support) := by
  let S := (univ : Set T) ×ˢ L.support ×ˢ M.support
  let u (s : T×PointPair) := (s.1, s.2.1)
  let v (s : T×PointPair) := (s.1, s.2.2)
  have h:Continuous u:=by unfold u;fun_prop
  have k:Continuous v:=by unfold v;fun_prop
  have lf := (f.smooth.continuous.comp h).continuousOn (s := S)
  have mg := (g.smooth.continuous.comp k).continuousOn (s := S)
  have x := (((smooth_fderiv f).continuous.comp h).continuousOn (s := S)).clm_apply
       ((continuousOn_tangent _ l).comp (continuous_snd.fst.continuousOn (s := S)) (fun _ i => i.2.1))
  have y := (((smooth_fderiv g).continuous.comp k).continuousOn (s := S)).clm_apply
       ((continuousOn_tangent _ m).comp (continuous_snd.snd.continuousOn (s := S)) (fun _ i => i.2.2))
  exact (lf.snd.snd.sub mg.snd.snd).mul ((x.fst.mul y.snd.fst).sub (y.fst.mul x.snd.fst))

def detRight (b : Space) : Space→L[ℝ]ℝ := {
    toFun x := Framing.det (xy x) (xy b)
    map_add' _ _:=by simp [Framing.det];ring
    map_smul' _ _:=by simp [Framing.det];ring
    cont:=by unfold Framing.det;fun_prop }

private lemma first_tangent_eq_zero {F G : Frame} {w z : Space}
    (h : F w = 0) (k : G z = 0) (n : Framing.det (xy (Projection.tangent F))
        (xy (Projection.tangent G)) ≠ 0)
    (j : xy w = xy z) : w = 0 := by
  let m := detRight (Projection.tangent G); let p := detRight (Projection.tangent F)
  have c : m w = m z := congrArg (fun r => Framing.det r (xy (Projection.tangent G))) j
  have d : m (Projection.tangent G) = 0 := sub_self _
  have i : p (Projection.tangent G) ≠ 0 := by
    intro v
    apply n
    change Framing.det _ _ = 0 at v
    unfold Framing.det at *
    grind
  have e := congrArg m (ker_vector_parallel k p)
  rw[map_smul, map_smul, d, smul_zero] at e
  have v := ker_vector_parallel h m
  rw[c, (smul_eq_zero.mp e).resolve_left i, zero_smul] at v
  exact (smul_eq_zero.mp v).resolve_left n

lemma tangents_eq_zero {F G : Frame} {w z : Space}
    (h : F w = 0) (k : G z = 0) (n : Framing.det (xy (Projection.tangent F))
        (xy (Projection.tangent G)) ≠ 0)
    (j : xy w = xy z) : w = 0 ∧ z = 0 := by
  have m : Framing.det (xy (Projection.tangent G)) (xy (Projection.tangent F))≠0 := by unfold Framing.det at *; grind
  exact ⟨first_tangent_eq_zero h k n j, first_tangent_eq_zero k h m j.symm⟩

lemma persistentRoot_of_invertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : T→Set PointPair} {x : PointPair} (m : x ∈ s 0) {u : T×PointPair→E}
    (h : ∀ᶠw : T×PointPair in 𝓝 (0, x), w.2 ∈ s w.1 ↔ u w = 0)
    (p : IsLocalDiffeomorphAt 𝓘(ℝ, T×PointPair) 𝓘(ℝ, T×E) ∞ (fun z : T×PointPair => (z.1, u z))
        (0, x)) :
    PersistentRoot s 0 x := by
  obtain ⟨d, q, e⟩ := p
  have c : d (0, x) = (0, 0) := by
    simp only [←e q, h.self_of_nhds.mp m]
  let j : T→T×PointPair := fun z => d.symm (z, 0)
  have v : j 0 = (0, x) := by
    dsimp only [j]; rw[←c]; exact d.toPartialEquiv.left_inv q
  have t : (0, 0) ∈ d.target := c ▸ d.toPartialEquiv.map_source q
  have a : ContinuousAt j 0 :=
    (contMDiffAt_iff_contDiffAt.mp (d.symm.contMDiffAt t)).continuousAt.comp (f := fun s => (s, (0 : E)))
      (continuousAt_id.prodMk continuousAt_const)
  refine ⟨fun z => (j z).2, congrArg Prod.snd v, a.snd, ?_, ?_⟩
  · have r := a.tendsto
    rw[v] at r
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (d.open_target.eventually_mem t), r.eventually h] with z i w

    have u : d (j z) = (z, 0) := d.toPartialEquiv.right_inv i
    obtain ⟨k, v⟩ := Prod.ext_iff.mp
       ((e (show j z ∈ d.source from d.toPartialEquiv.map_target i)).trans u)
    exact Eq.mp (congrArg (fun r => (j z).2 ∈ s r) k) (w.mpr v)
  filter_upwards [h, d.open_source.eventually_mem q] with ⟨t, x⟩ u i v
  have b : d (t, x) = (t, 0) := (e i).symm.trans (Prod.ext rfl (u.mp v))
  exact congrArg Prod.snd (show (t, x) = j t by dsimp only [j];rw [←b];exact (d.toPartialEquiv.left_inv i).symm)

lemma exists_local_equations (L : FramedCurve) (l : L.regular) (x : Space) (v : x ∈ L.support) :
    ∃G : Space→TransversePlane, SmoothNear G x ∧ HasFDerivAt G (L.conormal x) x ∧
        ∀ᶠy in 𝓝 x, y ∈ L.support ↔ G y = 0 := by
   obtain ⟨w, j, k, d⟩ := (l.2 _).form v
   have h : ∀ᶠy : Space in 𝓝 x, ContDiffAt ℝ ∞ (fun p => w ((0 : ℝ), p)) y :=
     ((continuousAt_const.prodMk continuousAt_id).eventually j).mono
       fun _ t => t.comp _ (contDiffAt_const.prodMk contDiffAt_id)
   exact ⟨_, h, (show fiberDeriv w (0, x) = L.conormal x from d.self_of_nhds v) ▸
       (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,
     (continuousAt_const.prodMk continuousAt_id).eventually k⟩

end Deformation
namespace Deformation
variable (L M : FramedCurve) (f g : Deformation T)

lemma persistent_crossing (l : L.regular) (m : M.regular)
    (p : PointPair) (v : p ∈ mixedCrossings L M) (n : mixedDet L M p ≠ 0) :
    PersistentRoot (crossings L M f g) 0 p := by
   obtain ⟨G, h, k, u⟩ := exists_local_equations L l p.1 v.1
   obtain ⟨F, i, d, w⟩ := exists_local_equations M m p.2 v.2.1
   let r : T×PointPair→TransversePlane := fun x => xy (f.map x.1 x.2.1)-xy (g.map x.1 x.2.2)

   let A := ContinuousLinearMap.fst ℝ T PointPair
   let B := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ T PointPair)
   let C := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ T PointPair)
   have cr : ContDiff ℝ ∞ r := (xy.contDiff.comp
         (f.smooth.comp (contDiff_fst.prodMk contDiff_snd.fst))).sub
      (xy.contDiff.comp (g.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)))
   refine persistentRoot_of_invertible ((at_zero L M f g).1 ▸ v)
     (u := fun z => (G (B z), F (C z), r z)) ?_ ?_
   · filter_upwards [(B.continuous.continuousAt (x := (0, p))).eventually u,
         (C.continuous.continuousAt (x := (0, p))).eventually w] with z u w
     simp only [Prod.ext_iff (x := (G _, _, _)), Prod.ext_iff (x := (F _, _))]
     exact u.and (w.and sub_eq_zero.symm)
   let x : T×PointPair := (0, p)
   have dr := (cr.differentiable (by simp) x).hasFDerivAt
   refine Khovanov.DoublePoints.trans_near ?_ ?_
     (A.hasFDerivAt.prodMk ((k.comp x B.hasFDerivAt).prodMk
       ((d.comp x C.hasFDerivAt).prodMk dr))) (fun z t => ?_)
   · simp [PointPair, Module.finrank_prod]
   · exact (((B.continuous.continuousAt (x := (0, p))).eventually h).and
         ((C.continuous.continuousAt (x := (0, p))).eventually i)).mono
       fun _ y => A.contDiff.contDiffAt.prodMk ((y.1.comp _ B.contDiff.contDiffAt).prodMk
         ((y.2.comp _ C.contDiff.contDiffAt).prodMk cr.contDiffAt))

   obtain ⟨t, j⟩ := Prod.ext_iff.mp t
   obtain ⟨s, d⟩ := Prod.ext_iff.mp j
   obtain ⟨b, c⟩ := Prod.ext_iff.mp d
   rcases z with ⟨a, y⟩
   cases t
   have h : xy y.1 = xy y.2 := by
     let D := xy.comp (ContinuousLinearMap.fst ℝ Space Space) -
         xy.comp (ContinuousLinearMap.snd ℝ Space Space)
     have h : fiberDeriv r x = D := by
       have q : (fun v => r (x.1, v)) = D := funext fun u => by
         dsimp [x, r];rw[f.map_zero, g.map_zero];rfl
       rw[fiberDeriv, q, D.fderiv]
     rw[fiberDeriv_eq dr.differentiableAt] at h
     exact sub_eq_zero.mp (show D y = 0 from h ▸ c)
   exact Prod.ext rfl (Prod.ext
      ((tangents_eq_zero s b (right_ne_zero_of_mul n) h).1)
      ((tangents_eq_zero s b (right_ne_zero_of_mul n) h).2))

lemma eventually_sum_on_closed (l : L.regular) (m : M.regular)
    {U : Set PointPair} (u : IsClosed U) (n : ∀p ∈ mixedCrossings L M∩U, mixedDet L M p ≠ 0)
    (h : ∀p ∈ mixedCrossings L M∩U, U∈𝓝 p) :
    ∀ᶠt in 𝓝 (0 : T),
      ((crossings L M f g t)∩U).Finite ∧
      (∀p ∈ crossings L M f g t∩U, weight L M f g t p ≠ 0) ∧
      finiteSum (crossings L M f g t∩U) (signOfPositive ∘ weight L M f g t) =
        finiteSum (mixedCrossings L M∩U) (mixedSign L M) := by
  let s (t : T) := crossings L M f g t∩U
  rw [mixedSign, ←(at_zero L M f g).1, ←(at_zero L M f g).2]
  refine eventually_signedSum_eq (Z := s) ?_ (fun p v => ?_)
    (by dsimp only [s]; rwa [(at_zero L M f g).1, (at_zero L M f g).2])
    (fun p v => ((continuousOn_weight L M f g l m) _ ⟨trivial, v.1.1, v.1.2.1⟩).mono
       fun z w => ⟨trivial, w.1.1, w.1.2.1⟩)
  · let K := L.support ×ˢ M.support
    have j : UpperCompactAt (fun _ : T => K) 0 :=
      ⟨l.1.prod m.1, fun _ h => Eventually.of_forall (fun _ => h)⟩

    let C := {x:T×PointPair | xy (f.map x.1 x.2.1)=xy (g.map x.1 x.2.2)}
    have d : IsClosed C := isClosed_eq
       (xy.continuous.comp (f.smooth.continuous.comp (continuous_fst.prodMk continuous_snd.fst)))
       (xy.continuous.comp (g.smooth.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
    have e := j.inter C d
    have a (z) : K ∩ ((fun x => (z, x)) ⁻¹' C) = crossings L M f g z := ext fun _ => and_assoc
    simp_rw [a] at e
    exact e.inter (Prod.snd ⁻¹' U) (u.preimage continuous_snd)
  have i : p ∈ mixedCrossings L M∩U := show _ ∈ mixedCrossings _ _ ∩ U from
     ⟨(at_zero _ _ f g).1 ▸ v.1, v.2⟩
  obtain ⟨j, r, q, g, w⟩ := (persistent_crossing L M f g l m p i.1 (n _ i)).exists_continuation
  refine ⟨⟨j, r, q, g.and (q (r ▸ h _ i)), w.mono fun _ m k => m k.1⟩⟩

lemma eventually_sum (l : L.regular) (m : M.regular) (n : Framing.Transverse L M) :
    ∀ᶠt in 𝓝 (0 : T),
    (crossings L M f g t).Finite ∧ (∀p ∈ crossings L M f g t, weight L M f g t p ≠ 0) ∧
    finiteSum (crossings L M f g t) (signOfPositive ∘ weight L M f g t) =
      signedCrossingSum L M := by

  simpa only [signedCrossingSum, inter_univ] using eventually_sum_on_closed L M f g l m
    isClosed_univ (fun _ i => n _ i.1)
     (fun _ _ => univ_mem)

end Deformation

end

end OAI.Geometry.Skein.SignedMovie.Framing

/-! ## Signed mixed crossings against the moved leaf -/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical

open Set Filter

open scoped _root_.Topology ContDiff
open Function
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

structure Motion (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] extends Deformation T where
  invertible : ∀t, SmoothInvertible (map t)

namespace Motion
variable (g : Motion T)

lemma isDiffeomorphismFamily : DiffeomorphismFamily g.map := ⟨g.invertible, g.smooth⟩

def trivial : Motion T where
  map := fun _ : T => id
  smooth := DiffeomorphismFamily.id.smooth
  map_zero := rfl
  invertible := DiffeomorphismFamily.id.invertible

lemma det_pos (t) (x : Space) :
   0 < (fderiv ℝ (g.map t) x).det := by
  have h := @Deformation.smooth_fderiv T _ _ g.toDeformation
  let m (s : T) := (fderiv ℝ (g.map s) x).det
  have n : Continuous m := ContinuousLinearMap.continuous_det.comp
     (h.continuous.comp (continuous_id.prodMk continuous_const))
  have z:m 0=1:=by unfold m; rw [g.map_zero,fderiv_id]; exact LinearMap.det_id
  by_contra! v
  obtain ⟨u, p⟩ := intermediate_value_univ t (0 : T) n
      (show (0 : ℝ) ∈ Icc (m t) (m 0) from ⟨v, z ▸ zero_le_one⟩)

  exact (LocallyInvertible.det_ne_zero_iff_surjective _).mpr ((g.invertible u).surjective_fderiv x)
    p

variable [FiniteDimensional ℝ T]

def inv : Motion T where
  map := g.isDiffeomorphismFamily.inv
  smooth := g.isDiffeomorphismFamily.back.smooth
  map_zero := funext fun x => (congrFun g.map_zero _).symm.trans ((g.invertible _).right_inv x)
  invertible := g.isDiffeomorphismFamily.back.invertible

lemma apply_inv (t : T) (y) : g.map t (g.inv.map t y) = y := (g.invertible t).right_inv y

lemma inv_apply (t : T) (y) : g.inv.map t (g.map t y) = y := (g.invertible t).left_inv y

lemma inv_inv : g.inv.inv.map = g.map :=
   funext fun t => funext fun y => (g.inv.invertible t).bijective.1
      ((g.inv.apply_inv t y).trans (g.inv_apply t y).symm)

/-- Push links. -/
def move (L : FramedCurve) (t : T) : FramedCurve := L.pullback (g.inv.map t)

@[simp] lemma mem {y : Space} (L : FramedCurve) (t : T) :
    g.map t y ∈ (g.move L t).support ↔ y ∈ L.support :=
    by change g.inv.map t _ ∈ L.support ↔ _; rw[g.inv_apply]

lemma tangent_move (L : FramedCurve) (t : T) (x : Space) :
   tangent ((g.move L t).conormal (g.map t x)) =
    (fderiv ℝ (g.inv.map t) (g.map t x)).det • Deformation.tangent L g.toDeformation t x := by
  have u := Projection.tangent_pullback (fderiv ℝ (g.inv.map t) (g.map t x)) (L.conormal x)
  have eq : g.map t ∘ g.inv.map t = id := funext fun _ => apply_inv g t _
  have eq2 : g.inv.map t ∘ g.map t = id := funext fun _ => inv_apply g t _

  change tangent (L.conormal _ ∘L _) = _
  rw [inv_apply, Deformation.tangent]
  have d : Function.Injective (fderiv ℝ (g.inv.map t) (g.map t x)) :=
     LinearMap.injective_iff_surjective.mpr ((g.inv.invertible t).surjective_fderiv _)
  apply d
  rw[u, map_smul, ←ContinuousLinearMap.comp_apply,
     ←fderiv_comp x ((g.inv.invertible t).smooth.differentiable (by simp) _)
     ((g.invertible t).smooth.differentiable (by simp) _),eq2,fderiv_id]
  rfl

lemma trivial_move (L : FramedCurve) (t : T) : trivial.move L t = L :=
  show L.pullback _ = L from
    ((show trivial.inv.map t = id from funext fun _ => trivial.apply_inv ..) ▸ FramedCurve.id_eq L)

open Deformation
variable (h : Motion T)

lemma bijOn_crossings (L M : FramedCurve) (t : T) :
   BijOn (Prod.map (g.map t) (h.map t)) (crossings L M g.toDeformation h.toDeformation t)
     (mixedCrossings (g.move L t) (h.move M t)) := by
   have w (x y) : Prod.map (g.map t) (h.map t) (x, y) ∈ mixedCrossings (g.move L t) (h.move M t) ↔
       (x, y) ∈ crossings L M g.toDeformation h.toDeformation t := by
     unfold mixedCrossings crossings; simp only [Prod.map, mem_ofPred_eq, mem]
   exact ⟨fun ⟨_, _⟩ => (w _ _).mpr,
     fun _ _ _ _ => ((g.invertible t).bijective.1.prodMap (h.invertible t).bijective.1 ·),
     fun ⟨x, y⟩ d => ⟨(g.inv.map t x, h.inv.map t y),
       (w _ _).mp (by simpa only [Prod.map_apply, apply_inv]),
        Prod.ext (g.apply_inv ..) (h.apply_inv ..)⟩⟩

lemma crossingDet_smul (x y a b : Space) (t s : ℝ) :
    crossingDet x y (t•a) (s•b) = (t*s)*crossingDet x y a b := by
  simp [crossingDet, Framing.det];ring

lemma mixedDet_move (L M : FramedCurve) (t : T) (z : PointPair) :
   ∃s : ℝ, 0 < s ∧ mixedDet (g.move L t) (h.move M t) (Prod.map (g.map t) (h.map t) z) =
                 s * weight L M g.toDeformation h.toDeformation t z := by
   rcases z with ⟨x, y⟩
   rw [mixedDet]
   simp only [Prod.map_apply]
   rw [tangent_move, tangent_move, crossingDet_smul]
   exact ⟨_, mul_pos (g.inv.det_pos ..) (h.inv.det_pos ..), rfl⟩

lemma signedCrossingSum_move {L M : FramedCurve} {t : T}
    (j : (crossings L M g.toDeformation h.toDeformation t).Finite)
     (k : ∀p ∈ (crossings L M g.toDeformation h.toDeformation t),
         weight L M g.toDeformation h.toDeformation t p ≠ 0) :
     Framing.Transverse (g.move L t) (h.move M t) ∧
     signedCrossingSum (g.move L t) (h.move M t) =
       finiteSum (crossings L M g.toDeformation h.toDeformation t) (signOfPositive ∘
           weight L M g.toDeformation h.toDeformation t) := by
  constructor
  · intro p n
    obtain ⟨x, u, rfl⟩ := (bijOn_crossings ..).surjOn n
    obtain ⟨s, d, v⟩ := mixedDet_move g h L M t x
    rw [v]
    exact mul_ne_zero d.ne' (k _ u)
  refine (finiteSum.reindex j (bijOn_crossings ..) ?_).symm
  intro x _
  obtain ⟨s, d, v⟩ := mixedDet_move g h L M t x
  simp only [Function.comp_apply, mixedSign, signOfPositive, v, mul_pos_iff_of_pos_left d]

lemma regular_move {L : FramedCurve} (l : L.regular) (t : T) : (g.move L t).regular :=
  let r := g.inv.invertible t
  ⟨r.homeomorph.isCompact_preimage.mpr l.1, fun _ =>
    (l.2 _).pullback (r := fun _ : ℝ => 0) (l := fun _ => g.inv.map t)
       (Eventually.of_forall fun _ => contDiffAt_const) (Eventually.of_forall fun _ =>
           r.smooth.contDiffAt.comp _ contDiffAt_snd) (r.surjective_fderiv _)⟩

lemma disjointRegularLinks_move {L M : FramedCurve} (r : DisjointRegularLinks L M) (t : T) :
    DisjointRegularLinks (g.move L t) (g.move M t) :=
    ⟨r.left_zeroOffSupport.etch _, r.right_zeroOffSupport.etch _, regular_move _ r.left_regular _,
        regular_move _ r.right_regular _,
      disjoint_left.mpr fun _ i j => disjoint_left.mp r.disjoint i j⟩

lemma linkingDegree_move {L M : FramedCurve} (r : DisjointRegularLinks L M) (t : T) :
     linkingDegree L M = linkingDegree (g.move L t) (g.move M t) := by
  let f (s : ℝ) := g.inv.map (s•t)
  have h : DiffeomorphismFamily f := ⟨fun _ => g.inv.invertible _, g.inv.smooth.comp
      ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)⟩
  let U (L : FramedCurve) := pullbackMovie L (Function.uncurry f)
  have B (L : FramedCurve) : (U L).slice 0 = L := by
    unfold U;rw [slice_pullbackMovie _ h.smooth]
    simp [f, g.inv.map_zero]; exact FramedCurve.id_eq _
  have F (L : FramedCurve) : (U L).slice 1 = g.move L t := by
    unfold U;rw [slice_pullbackMovie _ h.smooth]
    simp [f, move]

  have b {L : FramedCurve}(z : L.ZeroOffSupport) : (U L).ZeroOffSupport :=
     fun _ n=>by dsimp [U, pullbackMovie]; rw[z _ n];rfl
  have m :
      linkingDegree ((U L).slice 0) ((U M).slice 0) = linkingDegree ((U L).slice 1)
        ((U M).slice 1) :=
    linkingDegree_invariant (b r.left_zeroOffSupport) (b r.right_zeroOffSupport)
      ((fun _ _ => regular_pullbackMovie r.left_regular h _) : regularOnSlab (U L) 0 1)
      (fun _ _ => regular_pullbackMovie r.right_regular h _)
      zero_lt_one (fun _ y => disjoint_left.mp r.disjoint y.2)
      (by rw[B, B];exact r) (by rw[F, F];exact g.disjointRegularLinks_move r _)

  rwa [B, B, F, F] at m

end Motion

lemma exists_motion_germ [FiniteDimensional ℝ T] {f : T→Space→Space}
    (h : ContDiff ℝ ∞ (uncurry f)) (j : f 0 = id) (t : ∀ᶠs in 𝓝 0, SmoothInvertible (f s)) :
    ∃g : Motion T, g.map =ᶠ[𝓝 0] f := by
  obtain ⟨δ, d, v⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨ε, i, n⟩ := exists_between d
  let u : ContDiffBump (0 : T) := ⟨ε, δ, i, n⟩
  have l (x : T) : u x•x ∈ Metric.ball (0 : T) δ := by
    by_cases j : x ∈ Metric.ball (0 : T) δ
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs] at *
      exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _)
            ((le_of_eq (abs_of_nonneg u.nonneg)).trans u.le_one))) j
    have k : u x = 0 := not_not.mp (fun i => j ((u.support_eq.symm) ▸ (show x ∈ support u from i)))
    simpa [k] using d

  refine ⟨⟨⟨fun x => f (u x • x), h.comp (((u.contDiff.smul contDiff_id).comp contDiff_fst).prodMk
          contDiff_snd),
    (by rw [smul_zero,j])⟩,fun x=>v (l x)⟩,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : T) u.rIn_pos] with x i
  show f (u x • x) = _
  rw[u.one_of_mem_closedBall i, one_smul]

theorem linkingDegree_eq_neg_sum {L M : FramedCurve} (l : L.ZeroOffSupport) (m : M.ZeroOffSupport)
    (r : L.regular) (s : M.regular)
    (n : Framing.Transverse L M) :
    linkingDegree L M = - signedCrossingSum L M := by
  let q : DisjointRegularLinks L M := ⟨l, m, r, s, disjoint_of_transverse L M n⟩
  obtain ⟨T, _, _, _, f, u, h, i, _, j⟩ :=
    FramedCurve.exists_generic_perturbation q.reg _ isOpen_univ (subset_univ _)
  obtain ⟨a, e⟩ := exists_motion_germ u h i
  let g := a.inv
  obtain ⟨t, b, k, d, x, w⟩ := ((mem_closure_iff_frequently.mp (j.dense (0 : T))).and_eventually
    (e.and (Deformation.eventually_sum L M g.toDeformation g.toDeformation r s n))).exists
  have z : (curveUnion (g.move L t) (g.move M t)).generic := by
    have eq : curveUnion (g.move L t) (g.move M t) = (curveUnion L M).pullback (a.map t) := by
      have i : g.inv.map = a.map := a.inv_inv
      unfold Motion.move; rw[i]
      refine congrArg (FramedCurve.mk _) (funext fun _ => ContinuousLinearMap.ext fun _ => rfl)
    rw [eq, k]
    exact not_not.mp b
  exact (g.linkingDegree_move q t).trans ((linkingDegree_of_regularDiagram
        (g.disjointRegularLinks_move q t) z).2.trans
    (congrArg Neg.neg ((Motion.signedCrossingSum_move g g d x).2.trans w)))

end

end OAI.Geometry.Skein.SignedMovie.Framing
