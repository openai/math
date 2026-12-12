import OAI.Geometry.Skein.SignedMovie.LinkingDegree

/-!
A normal push-off separates the double-point and twist contributions to the framing number.
-/

/-! Normal-coordinate push-off pointing in a prescribed framing direction. -/

open OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.PushOff Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

structure FrameExtension (L : FramedCurve) where
  frame : Space→Frame
  smooth : ContDiff ℝ ∞ frame
  agrees : EqOn frame L.conormal L.support
  compact_support : ∃U, IsCompact U ∧ ∀x ∉ U, frame x = 0

variable {L : FramedCurve}

lemma exists_frameExtension (r : L.regular) : Nonempty (FrameExtension L) := by
  let A (x:Space) : Set Frame := {f|x∈L.support→f=L.conormal x}
  have h : ∀x, Convex ℝ (A x) := fun _ _ i _ j _ _ _ _ b v => by
      rw [i v, j v, ←add_smul, b, one_smul]
  refine Exists.elim (exists_contMDiffMap_forall_mem_convex_of_local (n:=⊤) 𝓘(ℝ, Space) h ?_) ?_
  swap
  intro g k
  · obtain ⟨b, E, c, _, j, q, _, w⟩ := exists_cutoff r.1 (Filter.univ_mem (α := Space))
    exact ⟨fun x => b x • g x, c.smul (contMDiff_iff_contDiff.mp g.contMDiff),
      fun _ t=>by dsimp; rw [(j.filter_mono (nhds_le_nhdsSet t)).self_of_nhds,one_smul,k _ t],
      _,q,fun _ i=>by rw[w _ i, zero_smul]⟩
  intro x
  by_cases h : x ∈ L.support
  · obtain ⟨f, u, _, v⟩ := (r.2 x).form h
    let g := fun x => fiberDeriv f ((0 : ℝ), x)
    have e : ∀ᶠy in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ g y ∈ A y :=
        ((continuousAt_const.prodMk continuousAt_id).eventually (u.and v)).mono
          fun _ t => ⟨(continuous_fiberDeriv t.1).comp _ (contDiffAt_const.prodMk contDiffAt_id), t.2⟩
    exact ⟨_, e, g,
      ContDiffOn.contMDiffOn fun _ i => i.1.contDiffWithinAt,
      fun _ i => i.2⟩
  exact ⟨_, r.1.isClosed.isOpen_compl.mem_nhds h, 0, contDiffOn_const.contMDiffOn,
     fun _ t v => (t v).elim⟩

def normal (f : Frame) : Space :=
   (-(tangent f).2.1, (tangent f).1, 0)

def verticalCoeff (A : TransversePlane) (f : Frame) := Framing.det (f (normal f)) A

def normalCoeff (A : TransversePlane) (f : Frame) := Framing.det A (f e₃)

def normalLift (A : TransversePlane) (f : Frame) : Space :=
    normalCoeff A f • normal f + verticalCoeff A f • e₃

def planarSpeedSq (f : Frame) := Framing.det (xy (tangent f)) (xy (normal f))

lemma normal_det (f : Frame) :
   Framing.det (f (normal f)) (f e₃) = planarSpeedSq f := by
  have s: normal f= -(vy f) • e₁ + vx f • e₂ := by ext<;>simp[e₁,e₂,normal,tangent]
  unfold planarSpeedSq Framing.det
  rw [s, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp [tangent, vx, vy, Projection.det, e₁, e₂]
  ring

lemma frame_normalLift (A : TransversePlane) (f : Frame) :
    f (normalLift A f) = planarSpeedSq f • A := by
  rw [←normal_det, normalLift, map_add, map_smul, map_smul]
  ext<;> simp [normalCoeff, verticalCoeff, Framing.det] <;> ring

attribute [local fun_prop] ContinuousLinearMap.contDiff

def Immersed (L : FramedCurve) := ∀x ∈ L.support, xy (tangent (L.conormal x)) ≠ 0

lemma planarSpeedSq_pos {f : Frame} (h : xy (tangent f) ≠ 0) : 0 < planarSpeedSq f := by
   let x := (tangent f).1
   let y := (tangent f).2.1
   change 0 < x*x - -y*y
   rcases eq_or_ne x 0 with k|k
   · have u : y ≠ 0 := fun r => h (Prod.ext k r)
     nlinarith [mul_self_pos.mpr u]
   nlinarith [mul_self_pos.mpr k, mul_self_nonneg y]

namespace FrameExtension
variable (h : FrameExtension L) (A : TransversePlane)

def displacement := normalLift A ∘ h.frame

def normalCoeff := Framing.normalCoeff A ∘ h.frame

def verticalCoeff := Framing.verticalCoeff A ∘ h.frame

def planarNormal := normal ∘ h.frame

lemma smooth_planarNormal : ContDiff ℝ ∞ h.planarNormal :=
   ContDiff.comp (by unfold normal tangent vx vy vz Projection.det; fun_prop) h.smooth

lemma smooth_normalCoeff : ContDiff ℝ ∞ (h.normalCoeff A) :=
   ContDiff.comp (by unfold Framing.normalCoeff Framing.det;fun_prop) h.smooth

lemma smooth_verticalCoeff : ContDiff ℝ ∞ (h.verticalCoeff A) :=
   (show ContDiff ℝ ∞ (fun x => Framing.det (h.frame x (h.planarNormal x)) A) by
      have := h.smooth; have := h.smooth_planarNormal; unfold Framing.det; fun_prop)

lemma smooth_displacement : ContDiff ℝ ∞ (h.displacement A) :=
    ((h.smooth_normalCoeff A).smul h.smooth_planarNormal).add
      ((h.smooth_verticalCoeff A).smul contDiff_const)

lemma isNormalField (i : Immersed L) (a : 0 < A.1) : PushOff.NormalField L (h.displacement A) := by
  obtain ⟨K, r, c⟩ := h.compact_support
  refine ⟨⟨h.smooth_displacement A, K, r,
        fun _
        n => by simp [displacement, c _ n, normalLift, Framing.verticalCoeff, Framing.normalCoeff, Framing.det]⟩,
      ?_⟩
  intro x v
  unfold firstNormalComponent
  rw [displacement, Function.comp_apply, h.agrees v, frame_normalLift]
  exact mul_pos (planarSpeedSq_pos (i x v)) a

def normalDeriv (x : Space) :=
    fderiv ℝ (h.normalCoeff A) x (tangent (h.frame x))

def roots : Set Space :=
    {x|x∈L.support ∧ h.normalCoeff A x=0}

def rootWeight (x : Space) :=
    -(h.verticalCoeff A x * h.normalDeriv A x)

lemma projected_fderiv_displacement {x : Space} (u : h.normalCoeff A x = 0) :
   xy.comp (fderiv ℝ (h.displacement A) x) =
        ContinuousLinearMap.smulRight (fderiv ℝ (h.normalCoeff A) x) (xy (h.planarNormal x)) := by
  have r : xy ∘ h.displacement A = fun y => h.normalCoeff A y • xy (h.planarNormal y) :=
    funext fun _ =>
    show xy (_ + _) = (_ • xy (normal _)) from by
      rw [map_add, map_smul, map_smul, show xy e₃ = 0 from rfl, smul_zero, add_zero];rfl

  have t :=
    (DifferentiableAt.hasFDerivAt ((h.smooth_normalCoeff A).differentiable (by simp) x)).smul
      (xy.hasFDerivAt.comp x ((h.smooth_planarNormal.differentiable (by simp) x).hasFDerivAt))
  rw[u, zero_smul, zero_add] at t
  apply HasFDerivAt.unique (xy.hasFDerivAt.comp x (((h.smooth_displacement A).differentiable
          (by simp) x).hasFDerivAt))
  rwa [r]

def pushOff : Deformation ℝ where
  map := pushMap (h.displacement A)
  smooth := contDiff_snd.add (contDiff_fst.smul ((h.smooth_displacement A).comp contDiff_snd))
  map_zero:=funext fun _=>by simp [pushMap]

open Deformation

def stationary := (Motion.trivial (T := ℝ)).toDeformation

lemma diagonal_weight {x : Space} (u : x ∈ h.roots A) (t : ℝ) :
    weight L L (h.pushOff A) stationary t (x, x) = t^2*planarSpeedSq (L.conormal x)*h.rootWeight A
      x := by
  have e : Deformation.tangent L stationary t x = Projection.tangent (L.conormal x) := by
     change fderiv ℝ id x _ = _
     rw [fderiv_id]; rfl
  have j : xy (Deformation.tangent L (h.pushOff A) t x) =
     xy (Projection.tangent (L.conormal x)) + t • h.normalDeriv A x • xy (h.planarNormal x) := by
    have y := ((hasFDerivAt_id x).add
        (((h.smooth_displacement A).differentiable (by simp) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ ((h.pushOff A).map t) x = _ at y
    rw[Deformation.tangent, y, add_apply, smul_apply,
         map_add, map_smul]
    rw [show xy (fderiv ℝ (h.displacement A) x (Projection.tangent (L.conormal x))) =
         h.normalDeriv A x • xy (h.planarNormal x) from by
         rw[normalDeriv, h.agrees u.1, ←ContinuousLinearMap.comp_apply, projected_fderiv_displacement h A u.2]; rfl]
    rfl

  have w : (h.pushOff A).map t x = x+t • h.verticalCoeff A x • e₃ := by
     change x+t • (h.normalCoeff A x • h.planarNormal x+h.verticalCoeff A x • e₃) = _
     rw[u.2, zero_smul, zero_add]

  rw[weight];dsimp only
  rw[w, e, show stationary.map t x = x from rfl]
  rw[crossingDet, j, rootWeight]
  simp [Framing.det, planarNormal, h.agrees u.1, planarSpeedSq, e₃]
  ring

def tubularMap (p : Space×ℝ) : TransversePlane :=
    xy (p.1+p.2 • h.planarNormal p.1)

lemma locally_injOn_tubularMap {x : Space} (r : L.regular) (i : Immersed L) (u : x ∈ L.support) :
     ∃U∈𝓝 (x, 0), InjOn h.tubularMap ((Prod.fst ⁻¹' L.support)∩U) := by
   obtain ⟨G, w, k, q⟩ := exists_local_equations L r x u
   let f (p : Space×ℝ) := (h.tubularMap p, G p.1)
   have b : 0 < Framing.det (xy (Projection.tangent (L.conormal x))) (xy (h.planarNormal x)) := by
      rw[planarNormal, Function.comp_apply, h.agrees u]
      exact planarSpeedSq_pos (i x u)
   have t :
       IsLocalDiffeomorphAt 𝓘(ℝ, Space×ℝ) 𝓘(ℝ, TransversePlane×TransversePlane) ∞ f (x, 0) := by
     let a := (x, (0 : ℝ))
     have d := hasFDerivAt_snd (p := a) |>.smul
        (((h.smooth_planarNormal.differentiable (by simp) x).hasFDerivAt).comp (f := Prod.fst) a (hasFDerivAt_fst (p := a)))
     rw [show a.2 = 0 from rfl, zero_smul, zero_add] at d
     let y := hasFDerivAt_fst (p := a) |>.add d
     have e : ContDiff ℝ ∞ h.tubularMap := xy.contDiff.comp
       (contDiff_fst.add (contDiff_snd.smul (h.smooth_planarNormal.comp contDiff_fst)))
     refine Khovanov.DoublePoints.trans_near ?_ ?_
        ((xy.hasFDerivAt.comp a y).prodMk (k.comp a hasFDerivAt_fst)) (fun v n => ?_)
     · simp
     · exact (continuousAt_fst.eventually w).mono
         fun _ p => e.contDiffAt.prodMk (p.comp _ contDiffAt_fst)
     obtain ⟨t, c⟩ := Prod.ext_iff.mp n
     change xy (v.1+v.2 • h.planarNormal x) = 0 at t
     let m := detRight (h.planarNormal x)
     have g : m (v.1+v.2 • h.planarNormal x) = 0 := by
       unfold m detRight;change Framing.det _ _ = 0;rw[t];simp [Framing.det]
     rw[map_add, map_smul, show m (h.planarNormal x) = 0 from sub_self _, smul_zero, add_zero] at g
     have l := ker_vector_parallel c m
     change m (Projection.tangent (L.conormal x)) • v.1 = m v.1 • _ at l
     rw[g, zero_smul] at l
     have v₁ : v.1 = 0 := (smul_eq_zero.mp l).resolve_left b.ne'
     rw[v₁, zero_add, map_smul] at t
     have v₂ : v.2 = 0 := (smul_eq_zero.mp t).resolve_right (fun p =>
        b.ne' (by rw[p];simp [Framing.det]))
     exact Prod.ext v₁ v₂
   obtain ⟨d, p, v⟩ := t
   refine ⟨_, (d.open_source.eventually_mem p).and
         (continuousAt_fst.eventually q),
         fun z n y r g => d.toPartialEquiv.injOn n.2.1 r.2.1 ?_⟩
   exact (v n.2.1).symm.trans ((Prod.ext g
        ((n.2.2.mp n.1).trans (r.2.2.mp r.1).symm) : f z = f y).trans (v r.2.1))

def diagonalPair (x : Space) : PointPair := (x, x)

lemma crossings_near_diagonal {x : Space} (r : L.regular) (i : Immersed L) (u : x ∈ L.support) :
   ∀ᶠp : ℝ×PointPair in 𝓝 (0, (x, x)),
   p.2 ∈ crossings L L (h.pushOff A) stationary p.1 → p.2 ∈ diagonalPair '' {v| v∈L.support ∧ p.1*h.normalCoeff A v=0} := by
   obtain ⟨U, q, n⟩ := h.locally_injOn_tubularMap r i u
   let a(p : ℝ×PointPair) := (p.2.1, p.1*h.normalCoeff A p.2.1)
   let b(p : ℝ×PointPair) := (p.2.2, (0 : ℝ))
   have v : Continuous a := continuous_snd.fst.prodMk
      (continuous_fst.mul ((h.smooth_normalCoeff A).continuous.comp continuous_snd.fst))
   have w : Continuous b := continuous_snd.snd.prodMk continuous_const
   have j : U∈𝓝 (a (0,(x,x))) := by simpa [a]
   filter_upwards [v.continuousAt j, w.continuousAt (x := (0, (x, x))) q] with p d y m

   have eq : h.tubularMap (a p) = h.tubularMap (b p) := by
      have e := m.2.2
      change xy (p.2.1+p.1 • (h.normalCoeff A p.2.1 • h.planarNormal p.2.1 +
            h.verticalCoeff A p.2.1 • e₃)) = xy p.2.2 at e
      rw [smul_add, ←add_assoc, ←mul_smul, map_add, map_smul, map_smul, show xy e₃ = 0 from rfl,
          smul_zero, smul_zero, add_zero] at e
      unfold tubularMap a b; dsimp only; rw[zero_smul, add_zero, e]
   obtain ⟨t, c⟩ := Prod.ext_iff.mp (n ⟨m.1, d⟩ ⟨m.2.1, y⟩ eq)
   exact ⟨_, ⟨m.1, c⟩, Prod.ext rfl t⟩

end FrameExtension

end

end OAI.Geometry.Skein.SignedMovie.Framing

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.PushOff Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

open Deformation FrameExtension
variable {L : FramedCurve}

def doublePoints (L : FramedCurve) := mixedCrossings L L \ diagonal Space

lemma pushOff_sum_split
    (h : FrameExtension L) (A : TransversePlane) (l : L.regular) (i : Immersed L)
    (p : (doublePoints L).Finite) (n : ∀x ∈ doublePoints L, mixedDet L L x ≠ 0)
    (q : (h.roots A).Finite) (v : ∀x ∈ h.roots A, h.rootWeight A x ≠ 0) :
   ∀ᶠt in 𝓝[>] (0 : ℝ),
     (crossings L L (h.pushOff A) stationary t).Finite ∧
     (∀x ∈ crossings L L (h.pushOff A) stationary t, weight L L (h.pushOff A) stationary t x ≠ 0) ∧
     finiteSum (crossings L L (h.pushOff A) stationary t) (signOfPositive ∘
         weight L L (h.pushOff A) stationary t)
       = finiteSum (doublePoints L) (mixedSign L L) + finiteSum (h.roots A) (signOfPositive ∘
           h.rootWeight A) := by
   obtain ⟨U, S, u, j, b, g, k⟩ := normal_separation isClosed_diagonal p.isClosed
      (disjoint_left.mpr fun _ r m => m.2 r)
   let W := closure S
   have dis : Disjoint (diagonal Space) W := (k.closure_right u).mono_left b
   have eq : mixedCrossings L L ∩ W = doublePoints L := ext fun _ =>
      ⟨fun t => ⟨t.1, disjoint_right.mp dis t.2⟩, fun t => ⟨t.1, subset_closure (g t)⟩⟩
   have m :=
     Deformation.eventually_sum_on_closed L L (h.pushOff A) stationary l l (U := W) isClosed_closure
     (eq ▸ n) (fun _ t => mem_of_superset (j.mem_nhds (g (eq ▸ t))) subset_closure)
   rw [eq] at m
   let z := crossings L L (h.pushOff A) stationary
   have sn : UpperCompactAt (fun t => L.support ×ˢ L.support) (0 : ℝ) :=
      ⟨l.1.prod l.1, fun _ h => Eventually.of_forall fun _ => h⟩
   have r : ∀ᶠt in 𝓝 (0 : ℝ), ∀x ∈ z t,
       x∈W ∨ x∈FrameExtension.diagonalPair '' {v|v∈L.support ∧ t*h.normalCoeff A v=0} := by
      suffices ∀ᶠt in 𝓝 (0 : ℝ), ∀x ∈ L.support ×ˢ L.support, x ∈ z t→
       x∈W ∨ x∈FrameExtension.diagonalPair '' {v|v∈L.support ∧ t*h.normalCoeff A v=0} from
         this.mono fun t w x y => w x ⟨y.1, y.2.1⟩ y
      refine sn.through ?_
      rintro ⟨x, y⟩ t
      by_cases w : x = y
      · subst y
        exact (crossings_near_diagonal h A l i t.1).mono fun _ d _ v => Or.inr (d v)
      by_cases d : xy x = xy y
      · exact ((continuousAt_snd (p := ((0 : ℝ), (x, y)))).eventually (j.eventually_mem
          (g ⟨⟨t.1, t.2, d⟩, w⟩))).mono fun _ a _ _ => Or.inl (subset_closure a)
      have e : ∀ᶠp : ℝ×PointPair in 𝓝 (0, (x, y)), xy ((h.pushOff A).map p.1 p.2.1) ≠ xy p.2.2 :=
        (isOpen_ne_fun
           (xy.continuous.comp (((h.pushOff A).smooth.continuous).comp (continuous_fst.prodMk continuous_snd.fst)))
           (xy.continuous.comp continuous_snd.snd)).eventually_mem
          (show xy ((h.pushOff A).map 0 x) ≠ xy y from (h.pushOff A).map_zero ▸ d)
      exact e.mono fun _ a _ u => (a u.2.2).elim

   filter_upwards [m.filter_mono nhdsWithin_le_nhds, r.filter_mono nhdsWithin_le_nhds,
       self_mem_nhdsWithin] with t ⟨s, c, e⟩ r d
   have d' : 0 < t := d
   have r' : z t = z t ∩ W ∪ FrameExtension.diagonalPair '' h.roots A := by
     ext x
     constructor
     · intro x'
       rcases r x x' with n|⟨y,⟨v,w⟩,g⟩
       · exact Or.inl ⟨x', n⟩
       · exact Or.inr ⟨y, ⟨v, (mul_eq_zero.mp w).resolve_left d'.ne'⟩, g⟩
     rintro (n|⟨y,v,rfl⟩)
     · exact n.1
     refine ⟨v.1, v.1, ?_⟩
     change xy (y+t • (h.normalCoeff A y • h.planarNormal y + h.verticalCoeff A y • e₃)) = xy y
     rw [v.2, zero_smul, zero_add, map_add, map_smul, map_smul, show xy e₃ = 0 from rfl,
        smul_zero, smul_zero, add_zero]

   have sep : Disjoint (z t ∩ W) (FrameExtension.diagonalPair '' h.roots A) :=
      disjoint_left.mpr fun x n ⟨_, _, r⟩ => disjoint_left.mp dis
         (show x ∈ diagonal Space from r ▸ rfl) n.2
   have u (x) (w : x ∈ h.roots A) : 0 < t^2*planarSpeedSq (L.conormal x) :=
      mul_pos (by positivity) (planarSpeedSq_pos (i _ w.1))
   change (z t).Finite ∧ (∀x ∈ z t, _ ≠ _) ∧ finiteSum (z t) _ = _
   rw[r', finiteSum.union s (q.image _) sep, e]
   refine ⟨s.union (q.image _), ?_, congrArg _ (finiteSum.reindex q (Set.InjOn.bijOn_image
      (f := FrameExtension.diagonalPair) (fun _ _ _ _ g => congrArg Prod.fst g)) ?_).symm⟩
   · rintro x (n|⟨y,w,rfl⟩)
     · exact c x n
     · rw [FrameExtension.diagonalPair, h.diagonal_weight _ w]; exact mul_ne_zero (u _ w).ne' (v _ w)
   intro y w
   simp only [Function.comp_apply, FrameExtension.diagonalPair, h.diagonal_weight _ w,
       signOfPositive, mul_pos_iff_of_pos_left (u _ w)]

lemma framingNumber_formula (h : FrameExtension L) {A : TransversePlane} (y : 0 < A.1)
    (l : RegularFramedLink L)
   (i : Immersed L)
   (p : (doublePoints L).Finite) (n : ∀x ∈ doublePoints L, mixedDet L L x ≠ 0)
   (q : (h.roots A).Finite) (v : ∀x ∈ h.roots A, h.rootWeight A x ≠ 0) :
   2*L.framingNumber = finiteSum (doublePoints L) (mixedSign L L) +
        finiteSum (h.roots A) (signOfPositive ∘ h.rootWeight A) := by
   let m := h.isNormalField A i y
   obtain ⟨g, j⟩ := exists_motion_germ (h.pushOff A).smooth (h.pushOff A).map_zero m.1.shift
   obtain ⟨t, b, d, w, f, k, z⟩ := Eventually.exists ((j.filter_mono nhdsWithin_le_nhds).and
       ((eventually_disjointRegularLinks l.1 l.2 m).and ((l.framingNumber_spec _ m).and (pushOff_sum_split h A l.1 i p n q v))))
   have eq :
       crossings L L (h.pushOff A) stationary t = crossings L L g.toDeformation
         Motion.trivial.toDeformation t ∧
             weight L L (h.pushOff A) stationary t = weight L L g.toDeformation Motion.trivial.toDeformation t := by
     unfold crossings weight Deformation.tangent stationary; rw[b]; trivial
   rw[eq.1] at f k z; rw [eq.2] at k z
   have u := Motion.signedCrossingSum_move g Motion.trivial f k
   rw [Motion.trivial_move] at u
   rw[←u.2, ←neg_neg (signedCrossingSum ..), ←linkingDegree_eq_neg_sum (L := g.move L t)
       (l.2.etch _) l.2 (g.regular_move l.1 _) l.1 u.1] at z
   have m : g.move (L.pullback (pushMap (h.displacement A) t)) t = L := by
     rw [show pushMap (h.displacement A) t = g.map t from b.symm]
     let e := g.map t; let r := g.inv.map t
     have j : (L.pullback e).pullback r = L.pullback (e ∘ r) := by
       refine congrArg (FramedCurve.mk _) (funext fun x => ?_); dsimp [FramedCurve.pullback]
       rw [fderiv_comp x ((g.invertible t).smooth.differentiable (by simp) _)
          ((g.inv.invertible t).smooth.differentiable (by simp) _)]
       rfl
     exact j.trans ((show e ∘ r = id from funext fun _ => g.apply_inv ..) ▸ FramedCurve.id_eq _)
   rw [←w, pushOffDegree, g.linkingDegree_move d t, m]
   exact z

end

end OAI.Geometry.Skein.SignedMovie.Framing
