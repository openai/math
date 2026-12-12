import OAI.Geometry.Skein.FramedCurve.TubularCharts

/-!
The winding of a loop of normal maps measures the change of framing along one component.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3}

structure Reframing (o : Orientation.Field M) (f : Circle → M.X) (w v : Frame M) (k : ℤ) :
    Prop where
  before : CompactFraming M w
  after : CompactFraming M v
  axis : OrientedLoop o w f
  axis' : OrientedLoop o v f
  off : EqOn w v (range f)ᶜ
  cycle : ∃ N, FrameLoop N ∧ (∀ t, v (f t) = (N t).comp (w (f t))) ∧ FramedCurve.rotation N = -k

variable {o : Orientation.Field M} {w v u : Frame M} {k l : ℤ} {f : Circle → M.X}

namespace Reframing

lemma like (h : Reframing o f w v k) : SameOrientation w v := by
  constructor
  · ext x
    by_cases m : x ∈ range f
    · obtain ⟨t, rfl⟩ := m
      exact iff_of_true (h.axis.mem t) (h.axis'.mem t)
    change w x ≠ 0 ↔ v x ≠ 0
    rw [h.off m]
  · intro x
    by_cases m : x ∈ range f
    · obtain ⟨t, rfl⟩ := m
      exact (h.axis.head t).sameNormalOrientation (h.axis'.head t)
    rw [h.off m]
    exact SameNormalOrientation.refl _

lemma symm (h : Reframing o f w v k) : Reframing o f v w (-k) := by
  obtain ⟨N, r, e, b⟩ := h.cycle
  refine ⟨h.after, h.before, h.axis', h.axis, h.off.symm,
    _,r.inv,fun t => ?_,by rw [r.rotation_inv,b]⟩
  rw [e]
  exact DFunLike.ext _ _ fun _ => ((inverse_planeEnd (r.up t).bij).1 _).symm

lemma trans (h : Reframing o f w v k) (j : Reframing o f v u l) :
    Reframing o f w u (k+l) := by
  obtain ⟨N, r, e, b⟩ := h.cycle
  obtain ⟨P, t, i, a⟩ := j.cycle
  exact ⟨h.before, j.after, h.axis, j.axis', h.off.trans j.off,
    _,t.after r,fun x => by rw [i,e]; rfl,
    by rw [t.rotation_after r,a,b,neg_add_rev]⟩

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma exists_twist (tw : CompactFraming M w) (tv : CompactFraming M v)
    (cw : OrientedLoop o w f) (cv : OrientedLoop o v f)
    (off : EqOn w v (range f)ᶜ) : ∃ k, Reframing o f w v k := by
  obtain ⟨D, d, e⟩ := cw.tubularChart tw
  let N := accent D v
  refine ⟨-FramedCurve.rotation N, tw, tv, cw, cv, off,
    N, d.frameLoop cv tv, fun t => ?_, (neg_neg _).symm⟩
  apply DFunLike.ext
  intro x
  obtain ⟨a, rfl⟩ := (d.smoothAt_core t).bij.2 x
  rw [d.back_orientedLoop cv]
  have b := DFunLike.congr_fun (e t) a
  change w (D (t, 0)) _ = _ at b
  rw [d.center] at b
  exact congrArg (N t) b.symm

lemma diff (h : Reframing o f w v k) {D} (d : TubularChart o f D) :
    FramedCurve.rotation (accent D v) = FramedCurve.rotation (accent D w) - k := by
  obtain ⟨N, r, e, b⟩ := h.cycle
  have a : accent D v = fun t => (N t).comp (accent D w t) := by
    funext t
    rw [accent, accent, pullFrame, pullFrame]
    erw [d.center, e]
    rfl
  rw [a, r.rotation_after (d.frameLoop h.axis h.before), b]
  omega

lemma same_fit (h : Reframing o f w v k) {a : Ribbon M}
    (x : a.CompatibleFrame w) (y : a.CompatibleFrame v) : k = 0 := by
  let b (t) := w (f t) (a.v (f t))
  have m (t) : f t ∈ a.s := x.supp ▸ h.axis.mem t
  have p (t) : 0 < b t 0 := x.good _ (m t)
  have c : Continuous (unitDirection ∘ b) := by
    obtain ⟨g, q⟩ := h.before.definingMap
    have d : ContinuousOn (fun z => w z (a.v z)) a.s := by
      rw [DefiningMap, x.supp] at q
      intro z n
      have i := (a.along z n).post n (q _ n).smoothAt
      exact (i.vec.congr (mem_of_superset self_mem_nhdsWithin
        (fun _ r => DFunLike.congr_fun (q _ r).jet _))).continuous n
    exact ct_direction (d.comp_continuous h.axis.ct m) fun t e => (p t).ne
      (by change b t = 0 at e; rw [e]; rfl)
  obtain ⟨N, r, e, g⟩ := h.cycle
  have l (t) : 0 < N t (b t) 0 := by
    have := y.good _ (m t); rw [e] at this; exact this
  rw [r.rotation_fit c l, windingNumber_right c p] at g
  omega

end Reframing

lemma Ribbon.CompatibleFrame.spin_determines [T2Space M.X] [SecondCountableTopology M.X]
    {a : Ribbon M} (p : a.CompatibleFrame w)
    (tw : CompactFraming M w) (c : OrientedLoop o w f)
    {D} (d : TubularChart o f D)
    {x : Circle → ModelSpace SolidTorusChart}
    (e : ∀ t, derivAt SolidTorusChart M D (t, 0) (x t) = a.v (f t))
    (b : Continuous (fun t => unitDirection (x t).2)) :
    FramedCurve.rotation (accent D w) = -(degreeMap _ b) := by
  rw [← windingNumber_eq]
  exact (d.frameLoop c tw).rotation_fit (v := fun t => (x t).2) b fun t => by
    rw [← d.back_orientedLoop c t (x t), e]
    exact p.good _ (p.supp ▸ c.mem t)

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} {o : Orientation.Field M} {w v : Frame M}
    {f : Circle → M.X}

open Classical in
def normalMap (f : Circle → M.X) (N : Circle → PlaneEnd) (x : M.X) : PlaneEnd :=
  if x ∈ range f then N (invFun f x) else 1

lemma normalMap_at (c : OrientedLoop o w f) (N) (t) :
    normalMap f N (f t) = N t := by
  rw [normalMap, ite_eq_left (mem_range_self _), leftInverse_invFun c.inj t]

lemma normalMap_off (N) {x} (n : x ∉ range f) : normalMap f N x = 1 := ite_eq_right n

lemma normalMap_up {N} (p : ∀ t, PositiveDet (N t)) (x : M.X) :
    PositiveDet (normalMap f N x) := by
  rw [normalMap]; split; exact p _; exact .one

variable [T2Space M.X] [SecondCountableTopology M.X]
    {k : ℕ} {P : OpenManifold k} {s : Set P.X} {Q : P.X × Circle → PlaneEnd}

lemma family_normalMap (tw : CompactFraming M w) (c : OrientedLoop o w f)
    (d : ∀ x ∈ s, ∀ t, SmoothAt (P.prod smoothCircle) planeEndSpace Q (x, t))
    (u : ∀ x ∈ s, ∀ t, PositiveDet (Q (x, t))) :
    CompactFamily P M s (fun x => adjust w (normalMap f (fun t => Q (x, t)))) := by
  let L (z : P.X × M.X) := normalMap f (fun t => Q (z.1, t)) z.2
  refine adjust_family (L := L) (family_const _ tw)
    (fun _ m => (normalMap_up (u _ m.1) _).bij) ?_
  rintro ⟨x, y⟩ m
  by_cases n : y ∈ range f
  · obtain ⟨t, rfl⟩ := n
    obtain ⟨a, r, sa⟩ := c.exists_smooth_leftInverse tw
    let l (z : P.X × M.X) := (z.1, a z.2)
    have sl : SmoothAt (P.prod M) (P.prod smoothCircle) l (x, f t) :=
      smoothAt_fst.pair ((smoothAt_snd (A := P) (B := M) (z := (x, f t))).comp_smoothMap (sa t))
    refine ⟨Q ∘ l, sl.comp_smoothMap (d x m.1 _), ?_⟩
    have b : ∀ᶠ y in 𝓝 (f t), y ∈ TangleCategory.support w → y ∈ range f := by
      rw [← eventually_nhdsWithin_iff, ← c.trace tw, eventually_map]
      exact Eventually.of_forall (fun _ => mem_range_self _)
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_snd.continuousAt (x := (x, f t))).eventually b)]
      with ⟨q, y⟩ k n

    obtain ⟨t, rfl⟩ := (show y ∈ range f from n k.2)
    change Q (q, a (f t)) = normalMap _ _ _
    rw [r t, normalMap_at c]
  refine ⟨_, smoothAt_const (B := planeEndSpace) (1 : PlaneEnd), ?_⟩
  have j := (isCompact_range c.ct).isClosed.isOpen_compl.mem_nhds n
  filter_upwards [nhdsWithin_le_nhds ((continuous_snd.continuousAt (x := (x, y))) j)]
    with _ k using (normalMap_off _ k).symm

lemma OrientedLoop.reframing (tw : CompactFraming M w) (c : OrientedLoop o w f)
    {N} (r : FrameLoop N) :
    Reframing o f w (adjust w (normalMap f N)) (-FramedCurve.rotation N) := by
  have h := family_normalMap tw c (P := smoothCircle) (s := univ) (Q := N ∘ Prod.snd)
    (fun _ _ _ => smoothAt_snd.comp_smoothMap (r.smoothAt _)) (fun _ _ _ => r.up _)
  have e (t) : (adjust w (normalMap f N)) (f t) = (N t).comp (w (f t)) := by
    rw [adjust, normalMap_at c]
  refine ⟨tw, family_compactFraming h (mem_univ (1 : Circle)), c,
    ⟨c.smoothAt, c.inj, fun t => ?_⟩, ?_, N, r, e, (neg_neg _).symm⟩
  · rw [CompatibleOrientation, e]
    exact (c.head t).ribbonFamily.adjust (r.up t)
  intro x m; rw [adjust, normalMap_off _ m]; rfl

lemma Reframing.deforms (h : Reframing o f w v 0) :
    ∃ p : ℝ → Frame M, CompactFamily R M seg p ∧ p 0 = v ∧ p 1 = w ∧
      ∀ t ∈ seg, TangleCategory.support (p t) = TangleCategory.support w := by
  obtain ⟨N, r, e, b⟩ := h.cycle
  obtain ⟨g, u, l, s, n⟩ := r.contract (by rw [b, neg_zero])
  refine ⟨_, family_normalMap h.before h.axis (fun _ _ _ => s _) n, ?_, ?_,
    fun _ m => supp_adjust (fun _ _ => (normalMap_up (n _ m) _).bij)⟩
  · funext x
    by_cases m : x ∈ range f
    · obtain ⟨t, rfl⟩ := m
      rw [adjust, normalMap_at h.axis, u, e]

    rw [adjust, normalMap_off _ m, h.off m]; rfl
  funext x
  rw [adjust, normalMap]
  split
  · rw [l]; rfl
  · rfl

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

/-! Single-frame change supported in a segment of the axis. -/

namespace Winding

lemma spin_add (x y) : spin (x+y) = spin x * spin y := by
  rw [spin, mul_add, Circle.exp_add]
  rfl

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_int (k : ℤ) : spin k = 1 :=
  (spin_eq.mpr ⟨k, (zero_add _).symm⟩).trans spin_zero

lemma rotationMatrix_once {θ : ℝ → ℝ}
    (s : ∀ t, SmoothAt R R θ t)
    (a : θ =ᶠ[𝓝 0] (fun _ => 0))
    (b : θ =ᶠ[𝓝 1] (fun _ => -1)) :
    ∃ u : Circle → Circle,
      (∀ z, SmoothAt smoothCircle smoothCircle u z) ∧
      (∀ t ∈ seg, u (spin t) = spin (θ t)) ∧ windingNumber u = -1 := by
  obtain ⟨g, h⟩ := spin_loop (fun t => θ t + t) (by
    have d : Tendsto (fun x : ℝ => x + 1) (𝓝 0) (𝓝 1) :=
      by simpa [ContinuousAt] using! (continuousAt_id (x:=(0:ℝ))).add (continuousAt_const (y:=(1:ℝ)))
    filter_upwards [a, d.eventually b] with x j k
    rw [j, k]
    ring)
  let u z := spin (g z) / z
  have eq (t) (m : t ∈ seg) : u ∘ spin =ᶠ[𝓝 t] spin ∘ θ := by
    filter_upwards [h t m] with y i
    change spin ((g ∘ spin) y) / _ = _
    rw [← i, spin_add, mul_div_cancel_right]
    rfl

  have su (z) : SmoothAt smoothCircle smoothCircle u z := by
    obtain ⟨t, m, rfl⟩ := spin_bij.surjOn (mem_univ z)
    let k : LocalDiffeoAt R smoothCircle spin t := spin_here _
    have p := ((s t).comp_smoothMap (spin_here _).smoothAt).congr
      (eq _ (Ioc_subset_Icc_self m)).symm
    have q := k.localDiffeoAt_inv.smoothAt.comp_smoothMap (show SmoothAt R smoothCircle (u ∘ spin) (k.inv (spin t)) from by rw [k.at_inv]; exact p)
    exact q.congr (k.right.fun_comp u)
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun _ => (su _).continuous
  refine ⟨u, su, fun _ m => (eq _ m).eq_of_nhds, ?_⟩
  have cg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨t, m, rfl⟩ := spin_bij.surjOn (mem_univ z)
    have p := ((s t).continuous.add continuousAt_id).congr (h t (Ioc_subset_Icc_self m))
    rw [ContinuousAt, ← (spin_here t).map, tendsto_map'_iff]
    exact p
  rw [windingNumber_eq cu, eq_neg_iff_add_eq_zero, ← degreeMap_id, ← degreeMap_mul,
      degreeMap_zero]
  exact ⟨_, continuous_const.mul cg, funext fun z => (div_mul_cancel _ z).symm⟩

end Winding

end

end OAI.Geometry.Skein.FramedCurve
