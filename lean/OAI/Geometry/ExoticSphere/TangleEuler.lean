import Mathlib.Topology.Metrizable.Urysohn
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.TangleCategory
import OAI.Topology.AlexanderSpanier.EulerCharacteristic
import OAI.Topology.LinkEuler

/-!
A collared tangle has finite cohomology. Doubling shows that its Euler characteristic is half the
number of boundary points.
-/

namespace OAI

noncomputable section

open Set Function Filter _root_.Topology OAI.Geometry.Manifold.Gluing OAI.Geometry.Skein
  OAI.Geometry.Skein.TangleCategory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Convenient form with unbundled maps to ambient. -/
theorem Topology.AlexanderSpanier.Euler.localExtension_retract {s : Set X} (x : s) (f : s → Y)
    (g : Y → X)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hg : ∀ᶠ z in 𝓝 (f x), g z ∈ s ∧ ContinuousAt g z)
    (e : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (h : Topology.AlexanderSpanier.Euler.LocalExtension (f x)) :
      Topology.AlexanderSpanier.Euler.LocalExtension x := by
  classical
  let k (z : Y) : s := if h : g z ∈ s then ⟨_, h⟩ else x
  apply Topology.AlexanderSpanier.Euler.LocalExtension.retract f k hf hg
    (fun _ ht => ContinuousAt.continuousWithinAt ht) _ _ h
  · refine IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    exact (show ContinuousOn g {z | g z ∈ s ∧ ContinuousAt g z}
      from fun _ hz => hz.2.continuousWithinAt).congr
      (fun _ hz => congrArg Subtype.val (dite_eq_left hz.1))
  · filter_upwards [e] with y he
    exact (dite_eq_left (he.symm ▸ y.prop)).trans (Subtype.ext he)

theorem Topology.AlexanderSpanier.Euler.localExtension_subset {s t : Set X} (h : s ⊆ t) (x : s)
    (p : Topology.AlexanderSpanier.Euler.LocalExtension (inclusion h x)) (r : X → X)
    (hr : ∀ᶠ y in 𝓝 x.val, ContinuousAt r y ∧ (y ∈ t → r y ∈ s) ∧ (y ∈ s → r y = y)) :
    Topology.AlexanderSpanier.Euler.LocalExtension x :=
  Topology.AlexanderSpanier.Euler.localExtension_retract x (inclusion h) (r ∘ (↑))
    (Eventually.of_forall fun _ => (continuous_inclusion _).continuousAt)
    (((continuous_subtype_val.tendsto (inclusion h x)).eventually hr).mono fun y e =>
      ⟨e.2.1 y.prop, e.1.comp continuous_subtype_val.continuousAt⟩)
    (((continuous_subtype_val.tendsto x).eventually hr).mono fun y e => e.2.2 y.prop) p

theorem Topology.AlexanderSpanier.Euler.LocalExtension.homeo (e : X ≃ₜ Y) {x : X}
    (h : Topology.AlexanderSpanier.Euler.LocalExtension (e x)) :
    Topology.AlexanderSpanier.Euler.LocalExtension x :=
  Topology.AlexanderSpanier.Euler.LocalExtension.retract e e.symm univ_mem univ_mem
    e.continuous.continuousOn
    e.symm.continuous.continuousOn (Eventually.of_forall e.left_inv) h

theorem Topology.AlexanderSpanier.Euler.localExtension_plane {n : ℕ}
    (x : Geometry.Skein.Euclidean n) :
    Topology.AlexanderSpanier.Euler.LocalExtension x :=
  Topology.AlexanderSpanier.Euler.LocalExtension.homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
    (Topology.AlexanderSpanier.Euler.localExtension_of_tietze _)

theorem Geometry.ExoticSphere.SurfaceDegree.neat_localExtension {n : ℕ} {M : OpenManifold (n+2)}
    {w : Frame M} (h : Neat M w)
    (x : TangleCategory.support w) : Topology.AlexanderSpanier.Euler.LocalExtension x := by
  obtain ⟨a, hx, e⟩ := h x x.prop
  let c := a.toOpenPartialHomeomorph
  have ez (y : TangleCategory.support w) (hy : y.val ∈ c.source) : ((c y).1, 0) = c y :=
    Prod.ext rfl ((e y hy).1.mpr y.prop).symm
  let i (u : Geometry.Skein.Euclidean n) :
      Geometry.Skein.Euclidean n × Geometry.Skein.Euclidean 2 := (u, 0)
  have ci : Continuous i := continuous_id.prodMk continuous_const
  have near := (continuous_subtype_val.tendsto x).eventually
    (c.open_source.eventually_mem hx)
  refine Topology.AlexanderSpanier.Euler.localExtension_retract x (fun y => (c y).1) (c.symm ∘ i)
    (near.mono fun y hy => ((c.continuousAt hy).comp continuous_subtype_val.continuousAt).fst)
    ?_ ?_ (Topology.AlexanderSpanier.Euler.localExtension_plane _)

  · have hx' : i (c x).1 ∈ c.target := (ez x hx).symm ▸ c.map_source hx
    filter_upwards [(ci.tendsto _).eventually (c.open_target.eventually_mem hx')] with u hu
    exact ⟨(e _ (c.map_target hu)).1.mp (congrArg Prod.snd (c.right_inv hu)),
      (c.symm.continuousAt hu).comp ci.continuousAt⟩
  · exact near.mono fun y hy => (congrArg c.symm (ez y hy)).trans (c.left_inv hy)

private def Geometry.ExoticSphere.SurfaceDegree.clamp (v : AmbientSpace) : AmbientSpace :=
  max 1 ‖v‖ • (RadialCoordinates.direction v).val

private theorem Geometry.ExoticSphere.SurfaceDegree.clamp_cont {v : AmbientSpace} (hv : v ≠ 0) :
    ContinuousAt Geometry.ExoticSphere.SurfaceDegree.clamp v :=
  (continuous_const.max continuous_norm).continuousAt.smul
    (continuous_subtype_val.continuousAt.comp (RadialCoordinates.smooth_direction hv).continuousAt)

private theorem Geometry.ExoticSphere.SurfaceDegree.clamp_id {v : AmbientSpace} (h : v ∉ disk 4) :
    Geometry.ExoticSphere.SurfaceDegree.clamp v = v := by
  have hv : 1 ≤ ‖v‖ := by simpa [disk] using h
  have hp : 0 < ‖v‖ := zero_lt_one.trans_le hv
  rw [Geometry.ExoticSphere.SurfaceDegree.clamp, max_eq_right hv, RadialCoordinates.direction_val
      (norm_pos_iff.mp hp),
    smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem Geometry.ExoticSphere.SurfaceDegree.clamp_out (v : AmbientSpace) :
    Geometry.ExoticSphere.SurfaceDegree.clamp v ∉ disk 4 := by
  simp [disk, Geometry.ExoticSphere.SurfaceDegree.clamp, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < max 1 ‖v‖ from lt_max_of_lt_left zero_lt_one)]

private theorem Geometry.ExoticSphere.SurfaceDegree.clamp_mem (L : FramedLink) {v : AmbientSpace}
    (hv : v ≠ 0)
    (h : v ∈ L.cone.support) : Geometry.ExoticSphere.SurfaceDegree.clamp v ∈ L.cone.support := by
  have p : 0 < max 1 ‖v‖ := lt_max_of_lt_left zero_lt_one

  unfold Geometry.ExoticSphere.SurfaceDegree.clamp
  rw [← Real.exp_log p]
  exact (L.cone_radial ..).mpr ((L.mem_cone hv).mp h)

variable {K : BallOperations} {W : OrientedAmbient}

theorem Geometry.ExoticSphere.SurfaceDegree.near_cone (b : TangleCategory.Filling K W)
    {i : LabelledBall K W} (hi : i ∈ b.list)
    {v : AmbientSpace} (hv : v ∈ closedDisk 4) :
    ∀ᶠ u in 𝓝 v, i.c u ∈ TangleCategory.support b.w ↔ u ∈ i.lbl.boundaryLink.cone.support := by
  filter_upwards [i.c.open_source.mem_nhds (i.covers hv), b.collar i hi v hv] with u hu e
  have hf : FramedFamily.LocalDiffeoAt (TangleCategory.Euclidean 4) W.toOpenManifold i.c u :=
    (i.pos u hu).choose
  refine (FramedFamily.LocalDiffeoAt.supp_iff hf).symm.trans ?_
  change (_ ≠ _) ↔ _
  rw [e]
  exact i.lbl.boundaryLink.cone.frame_ne

theorem Geometry.ExoticSphere.SurfaceDegree.surface_localExtension [T2Space W.X]
    (b : TangleCategory.Filling K W) (x : b.exteriorSurface) :
    Topology.AlexanderSpanier.Euler.LocalExtension x := by
  have h : b.exteriorSurface ⊆ TangleCategory.support b.w := inter_subset_right
  by_cases hx : x.val ∈ balls b.list
  swap
  · exact Topology.AlexanderSpanier.Euler.localExtension_subset h x
      (Geometry.ExoticSphere.SurfaceDegree.neat_localExtension b.neat _) id
      (((balls_compact b.list).isClosed.isOpen_compl.eventually_mem hx).mono fun y hy =>
        ⟨continuousAt_id, (b.exteriorSurface_closedManifold hy).mpr, fun _ => rfl⟩)
  obtain ⟨i, hi, hb⟩ := mem_balls.mp hx
  obtain ⟨v, hv, ev⟩ := hb
  let c := i.c.toOpenPartialHomeomorph
  have ho : v ∉ disk 4 := fun t => b.exterior_avoids hi x.prop.1 ⟨v, t, ev⟩

  have hn : v ≠ 0 := by rintro rfl; exact ho (Metric.mem_ball_self zero_lt_one)
  have hs : v ∈ c.source := i.covers hv
  apply Topology.AlexanderSpanier.Euler.localExtension_subset h x
    (Geometry.ExoticSphere.SurfaceDegree.neat_localExtension b.neat _)
    (c ∘ Geometry.ExoticSphere.SurfaceDegree.clamp ∘ c.symm)
  have e : c v = x.val := ev
  rw [← e, ← c.map_nhds_eq hs, eventually_map]
  have src := c.open_source.eventually_mem hs
  have sp := Geometry.ExoticSphere.SurfaceDegree.near_cone b hi hv
  have ex := (c.continuousAt hs).eventually
    (b.exterior_eventually_labelledBall hi (show c v ∈ i.body from ⟨_, hv, rfl⟩))
  have ct : Tendsto Geometry.ExoticSphere.SurfaceDegree.clamp (𝓝 v) (𝓝 v) := by
    simpa [ContinuousAt, Geometry.ExoticSphere.SurfaceDegree.clamp_id
        ho] using Geometry.ExoticSphere.SurfaceDegree.clamp_cont hn
  filter_upwards [isOpen_ne.eventually_mem hn, src, sp, ct.eventually src, ct.eventually sp,
    ct.eventually ex] with u hu us up vs vp ve
  have l := c.left_inv us
  simp only [comp_apply, l]
  refine ⟨(c.continuousAt (by simpa only [comp_apply, l] using vs)).comp
      ((Geometry.ExoticSphere.SurfaceDegree.clamp_cont (l.symm ▸ hu)).comp
      (c.symm.continuousAt (c.map_source us))), fun hy => ?_, fun hy => ?_⟩
  · exact ⟨ve.mpr (mt (i.c_opening vs).mp (Geometry.ExoticSphere.SurfaceDegree.clamp_out u)),
      vp.mpr (Geometry.ExoticSphere.SurfaceDegree.clamp_mem _ hu (up.mp hy))⟩
  · exact congrArg c (Geometry.ExoticSphere.SurfaceDegree.clamp_id (mt (i.c_opening us).mpr
          (b.exterior_avoids hi hy.1)))

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SurfaceDegree

open Set Function Filter _root_.Topology Manifold.Gluing Skein Skein.TangleCategory
open TopologicalSpace OAI.Topology.AlexanderSpanier

variable {m n : ℕ} {K : BallOperations}

theorem supp_fst {A : OpenManifold m} {B : OpenManifold n} (w : Frame A) (p : A.X × B.X) :
    p ∈ TangleCategory.support (pullFrame (A.prod B) Prod.fst w) ↔ p.1 ∈ TangleCategory.support w :=
  not_congr (FramedFamily.cancel_d (b := w) (b' := 0) (by
    rw [FramedFamily.d_fst]
    exact fun x => ⟨(x, 0), rfl⟩))

def HasCollar (M : Manifold.Collars.CollaredPiece n) (s : Set M.inside.X) (t : Set M.bd.X) :=
  ∃ d : OpenUnit, ∀ x u, u < d → (M.body.innerCollar (x, u) ∈ s ↔ x ∈ t)

theorem collar_localDiffeomorph (M : Manifold.Collars.CollaredPiece n) (x : M.bd.X × OpenUnit) :
    FramedFamily.LocalDiffeoAt (M.bd.prod openUnitInterval) M.inside.toOpenManifold
      M.body.innerCollar x :=
  M.body.innerCollar_local x

theorem supp_collared {M : Manifold.Collars.CollaredPiece n} {w : Frame M.inside.toOpenManifold}
    {p : Frame M.bd}
    (h : Collared M w p) : HasCollar M (TangleCategory.support w) (TangleCategory.support p) := by
  obtain ⟨d, e⟩ := h
  exact ⟨d, fun x u hu =>
    ((collar_localDiffeomorph M (x, u)).same (e _ hu)).symm.trans (supp_fst ..)⟩

theorem fills_collared {M : Manifold.Collars.CollaredPiece 3} {p : Link M.orientedBoundary}
    (s : fills K M p) :
    HasCollar M s.1.exteriorSurface (TangleCategory.support p.w) := by
  obtain ⟨d, e⟩ := supp_collared s.prop.1
  obtain ⟨d', h⟩ := M.avoid (balls_compact s.1.list)
  refine ⟨min d d', fun x u hu => (s.1.exteriorSurface_closedManifold (fun t => ?_)).trans
    (e x u (lt_min_iff.mp hu).1)⟩
  have z := h _ t
  rw [M.interiorDepth_innerCollar] at z
  exact lt_asymm z (lt_min_iff.mp hu).2

theorem collared_press {M : Manifold.Collars.CollaredPiece n} {s : Set M.inside.X} {t : Set M.bd.X}
    {d : OpenUnit} (h : ∀ x v, v < d → (M.body.innerCollar (x, v) ∈ s ↔ x ∈ t))
    {u : Half} (hu : u.val < d.val) : MapsTo (M.pushIn u) s s := by
  intro x hx
  rcases le_or_gt u.val (M.interiorDepth x) with e|e
  · rwa [M.pushIn_fix e]
  obtain ⟨y, v, rfl⟩ := M.interiorDepth_low (e.trans u.prop.2)
  rw [M.interiorDepth_innerCollar] at e
  rw [M.pushIn_innerCollar]
  exact (h y (Manifold.Collars.CollaredPiece.pushInTime u v) (show max u.val v.val <
        d.val from max_lt hu (e.trans hu))).mpr
    ((h y v (e.trans hu)).mp hx)

def collarHeight (d : OpenUnit) (t : unitInterval) : Half :=
  ⟨min d.val t.val, le_min d.prop.1.le t.prop.1, (min_le_left ..).trans_lt d.prop.2⟩

theorem collarHeight_one (d : OpenUnit) : (collarHeight d 1).val = d.val :=
  min_eq_left d.prop.2.le

theorem press_start (M : Manifold.Collars.CollaredPiece n) (d : OpenUnit) (x : M.inside.X) :
    M.pushIn (collarHeight d 0) x = x :=
  M.pushIn_fix ((min_le_right ..).trans (M.interiorDepth_pos x).le)

theorem press_cont (M : Manifold.Collars.CollaredPiece n) (d : OpenUnit) :
    Continuous (fun p : unitInterval × M.inside.X => M.pushIn (collarHeight d p.1) p.2) :=
  M.pushIn_continuous.comp ((show Continuous _ from Continuous.subtype_mk
    (continuous_const.min (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd)

theorem metrizable (M : Manifold.Collars.OrientedManifold n) : MetrizableSpace M.X := by
  let : LocallyCompactSpace M.atlas.H :=
    M.atlas.toModel.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let := ChartedSpace.locallyCompactSpace M.atlas.H M.X
  exact metrizableSpace_of_t3_secondCountable _

theorem collared_finiteCohomology {M : Manifold.Collars.CollaredPiece n} {s : Set M.inside.X}
    {t : Set M.bd.X}
    (hs : RelCompact M s) (hp : ∀ x : s, Euler.LocalExtension x) (h : HasCollar M s t) :
      FiniteCohomology s := by
  have := metrizable M.inside
  obtain ⟨d, e⟩ := h
  obtain ⟨r, b⟩ := Manifold.Collars.exists_smaller d.prop.1
  have m (u) : MapsTo (M.pushIn (collarHeight r u)) s s :=
    collared_press e ((min_le_left ..).trans_lt b)
  exact Euler.finite_of_deformation hs.1 hp _ (press_cont M r) (fun x _ => press_start M r x) m
    (M.compact_deep hs.2 r.prop.1)
    (fun x hx => ⟨subset_closure ⟨_, m 1 hx, rfl⟩,
      (collarHeight_one r).symm.trans_le (M.pushIn_interiorDepth ..)⟩)

theorem fills_finiteCohomology {M : Manifold.Collars.CollaredPiece 3} {p : Link M.orientedBoundary}
    (s : fills K M p) :
    FiniteCohomology s.1.exteriorSurface := by
  have : T2Space (fillingAmbient M.inside).X := M.inside.hausdorff
  exact collared_finiteCohomology s.prop.2 (surface_localExtension s.1) (fills_collared s)

variable {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b : Tangle M p}

theorem tangle_finiteCohomology (r : Tangle M p) : FiniteCohomology (TangleCategory.support r.w) :=
  collared_finiteCohomology r.relCompact (neat_localExtension r.neat) (supp_collared r.collar)

theorem supp_interval {w : Frame (interval M.inside).toOpenManifold}
    {v : Frame M.inside.toOpenManifold} {x : M.inside.X} {t : OpenUnit}
    (e : w (x, t) = (v x).comp (.fst ..)) :
    (x, t) ∈ TangleCategory.support w ↔ x ∈ TangleCategory.support v := by
  rw [← show (x, t).1 = x from rfl, ← supp_fst (B := openUnitInterval)]
  change w (x, t) ≠ 0 ↔ _ ≠ 0
  rw [e, FramedFamily.pullFrame_fst]
  rfl

theorem film_collared (s : Films K a b) :
    ∃ d : OpenUnit,
      (∀ x t, t < d → ((x, t) ∈ s.1.exteriorSurface ↔ x ∈ TangleCategory.support a.w)) ∧
      (∀ x (t : OpenUnit), 1 - t.val < d.val → ((x, t) ∈ s.1.exteriorSurface ↔ x ∈ TangleCategory.support b.w)) ∧
      (∀ x u t, u < d → ((M.body.innerCollar (x, u), t) ∈ s.1.exteriorSurface ↔ x ∈
            TangleCategory.support p.w)) := by
  obtain ⟨δ, r, l, m⟩ := s.prop.1
  let f (x : M.inside.X × OpenUnit) := min x.2.val (min (1-x.2.val) (M.interiorDepth x.1))
  obtain ⟨ε, h⟩ := Manifold.Collars.compact_pos_bound (balls_compact s.1.list)
    (f := f) ((continuous_subtype_val.comp continuous_snd).min

      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).min
        (M.interiorDepth_continuous.comp continuous_fst))) (fun x _ =>
      lt_min x.2.prop.1 (lt_min (sub_pos.mpr x.2.prop.2) (M.interiorDepth_pos x.1)))
  let d := min δ ε
  have hd : d.val ≤ δ.val := show d ≤ δ from min_le_left ..
  have E (x) (hx : f x < d.val) :=
    s.1.exteriorSurface_closedManifold (x := x) (fun t => lt_asymm (h x t)
      (hx.trans_le (show d.val ≤ ε.val from show d ≤ ε from min_le_right ..)))
  refine ⟨d, fun x t ht => (E (x, t) ((min_le_left ..).trans_lt ht)).trans
      (supp_interval (r x t (show t.val < _ from lt_of_lt_of_le ht hd))),
    fun x t ht => (E (x, t)
      ((min_le_right ..).trans_lt ((min_le_left ..).trans_lt ht))).trans
      (supp_interval (l x t (ht.trans_le hd))), fun x u t hu => ?_⟩
  refine (E _ ((min_le_right ..).trans_lt ((min_le_right ..).trans_lt
    ((M.interiorDepth_innerCollar x u).trans_lt hu)))).trans ?_
  have e := m x u t (show u.val < _ from lt_of_lt_of_le hu hd)
  let A := M.bd.prod openUnitInterval
  have g := FramedFamily.smoothAt_fst (A := A) (B := openUnitInterval) (z := ((x, u), t))
  have k := g.pullFrame_comp (FramedFamily.smoothAt_fst (A := M.bd) (B := openUnitInterval)) p.w
  exact (((collar_localDiffeomorph M (x, u)).prod (FramedFamily.localDiffeoAt_id
          (A := openUnitInterval))).same
    (e.trans k.symm)).symm.trans ((supp_fst ..).trans (supp_fst ..))

def clip (a : Half) (v : OpenUnit) : OpenUnit :=
  ⟨max a.val (min (1-a.val) v.val),
    lt_max_of_lt_right (lt_min (sub_pos.mpr a.prop.2) v.prop.1),
    max_lt a.prop.2 ((min_le_right ..).trans_lt v.prop.2)⟩

theorem clip_start (d : OpenUnit) (t : OpenUnit) : clip (collarHeight d 0) t = t := by
  apply Subtype.ext
  have e : (collarHeight d 0).val = 0 := min_eq_right d.prop.1.le
  dsimp only [clip]
  rw [e, sub_zero, min_eq_right t.prop.2.le, max_eq_right t.prop.1.le]

theorem clip_mem {a : Half} (ha : a.val < 1/2) {d : OpenUnit} (hd : a.val < d.val)
    {P : OpenUnit → Prop} {L R : Prop}
    (l : ∀ v, v < d → (P v ↔ L))
    (r : ∀ v, 1-v.val < d.val → (P v ↔ R))
    {v : OpenUnit} (h : P v) : P (clip a v) := by
  rcases lt_or_ge v.val a.val with t|t
  · exact (l _ (show (clip a v).val < d.val from max_lt hd
      ((min_le_right ..).trans_lt (t.trans hd)))).mpr ((l v (t.trans hd)).mp h)
  rcases le_or_gt v.val (1-a.val) with u|u
  · have e : clip a v = v := Subtype.ext (by
      dsimp only [clip]; rw [min_eq_right u, max_eq_right t])
    rwa [e]
  · have e : 1 - (clip a v).val < d.val := by
      dsimp only [clip]
      rw [min_eq_left u.le, max_eq_right (by linarith)]
      linarith

    exact (r _ e).mpr ((r v (by linarith)).mp h)

theorem compact_span (a : OpenUnit) :
    IsCompact ((Subtype.val : OpenUnit → ℝ) ⁻¹' Icc a.val (1-a.val)) := by
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  rw [image_preimage_eq_of_subset]
  · exact isCompact_Icc
  · rw [Subtype.range_val]
    exact fun _ h => ⟨a.prop.1.trans_le h.1, h.2.trans_lt (sub_lt_self _ a.prop.1)⟩

theorem film_finiteCohomology (s : Films K a b) : FiniteCohomology s.1.exteriorSurface := by
  have := metrizable M.inside
  have : MetrizableSpace (interval M.inside).X :=
    inferInstanceAs (MetrizableSpace (M.inside.X × OpenUnit))
  obtain ⟨δ, l, r, h⟩ := film_collared s
  obtain ⟨d, hd⟩ :=
    Manifold.Collars.exists_smaller (lt_min δ.prop.1 (show (0 : ℝ) < 1/2 by norm_num))
  let f (q : unitInterval × (M.inside.X × OpenUnit)) :=
    (M.pushIn (collarHeight d q.1) q.2.1, clip (collarHeight d q.1) q.2.2)
  have m (u) : MapsTo (fun x => f (u, x)) s.1.exteriorSurface s.1.exteriorSurface := by
    rintro ⟨x, t⟩ hx
    have ha := lt_min_iff.mp ((show (collarHeight d u).val ≤ d.val
      from min_le_left ..).trans_lt hd)
    apply clip_mem (P := fun v => (M.pushIn (collarHeight d u) x, v) ∈ s.1.exteriorSurface) ha.2
      ha.1
      (l _) (r _)
    exact collared_press (s := {y | (y,t) ∈ s.1.exteriorSurface}) (fun z v => h z v t) ha.1 hx

  have ck := s.prop.2.2.image continuous_fst
  refine Euler.finite_of_deformation s.prop.2.1 (surface_localExtension s.1) f ?_
    (fun x _ => Prod.ext (press_start ..) (clip_start ..)) m
    ((M.compact_deep ck d.prop.1).prod (compact_span d)) ?_
  · exact ((press_cont M d).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk (by
        unfold clip collarHeight
        fun_prop)
  · rintro ⟨x, t⟩ hx
    refine ⟨⟨⟨_, subset_closure ⟨_, m 1 hx, rfl⟩, rfl⟩,
      (collarHeight_one d).symm.trans_le (M.pushIn_interiorDepth ..)⟩, ?_⟩
    change (clip _ _).val ∈ Icc _ _
    dsimp only [f, clip]
    rw [collarHeight_one]
    exact ⟨le_max_left .., max_le (by linarith [(lt_min_iff.mp hd).2]) (min_le_left ..)⟩

end SurfaceDegree

end

end OAI.Geometry.ExoticSphere

/-! Tangle Euler by doubling at positive collar depth. -/

namespace OAI

noncomputable section

open Set Function Filter _root_.Topology OAI.Geometry.Manifold.Gluing OAI.Geometry.Skein
  OAI.Geometry.Skein.TangleCategory
open TopologicalSpace OAI.Topology.AlexanderSpanier

variable {X : Type} [TopologicalSpace X]

def Geometry.ExoticSphere.SurfaceDegree.Strand (s : Set X) (x : X) : Prop :=
  ∃ (f : X → ℝ) (g : ℝ → X),
    (∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ (y ∈ s → g (f y) = y)) ∧
    (∀ᶠ z in 𝓝 (f x), ContinuousAt g z ∧ g z ∈ s ∧ f (g z) = z)

private theorem Geometry.ExoticSphere.SurfaceDegree.arc_aux (x : X) (f : X → ℝ) (g : ℝ → X)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ g (f y) = y)
    (hg : ∀ᶠ z in 𝓝 (f x), ContinuousAt g z ∧ f (g z) = z) :
    ∃ r : Topology.NeighborhoodRetract.Arc X, x ∈ r.openArc := by
  obtain ⟨U, u, o, a⟩ := mem_nhds_iff.mp hf
  obtain ⟨V, v, p, b⟩ := mem_nhds_iff.mp hg
  have cf : ContinuousOn f U := fun _ h => (u h).1.continuousWithinAt
  have cg : ContinuousOn g V := fun _ h => (v h).1.continuousWithinAt
  let c : OpenPartialHomeomorph ℝ X :=
    { toFun := g
      invFun := f
      source := V ∩ g ⁻¹' U
      target := U ∩ f ⁻¹' V
      left_inv' := fun _ h => (v h.1).2
      right_inv' := fun _ h => (u h.1).2
      map_source' := fun z h => ⟨h.2, show f (g z) ∈ V by rw [(v h.1).2]; exact h.1⟩

      map_target' := fun z h => ⟨h.2, show g (f z) ∈ U by rw [(u h.1).2]; exact h.1⟩
      open_source := cg.isOpen_inter_preimage p o
      open_target := cf.isOpen_inter_preimage o p
      continuousOn_toFun := cg.mono inter_subset_left
      continuousOn_invFun := cf.mono inter_subset_left }
  have m : x ∈ c.target := ⟨a, b⟩
  obtain ⟨r, r0, k⟩ := Metric.mem_nhds_iff.mp
    (c.open_source.mem_nhds (show f x ∈ _ from c.map_target m))
  refine ⟨⟨c, f x - r/2, f x + r/2, by linarith, ?_⟩,
    f x,⟨by dsimp; linarith,by dsimp; linarith⟩,(u a).2⟩
  rw [← Real.closedBall_eq_Icc]
  exact (Metric.closedBall_subset_ball (half_lt_self r0)).trans k

theorem Geometry.ExoticSphere.SurfaceDegree.Strand.arc {s : Set X} (x : s)
    (h : Geometry.ExoticSphere.SurfaceDegree.Strand s x.val) :
    ∃ r : Topology.NeighborhoodRetract.Arc s, x ∈ r.openArc := by
  classical
  obtain ⟨f, g, hf, hg⟩ := h
  let G (z : ℝ) : s := if h : g z ∈ s then ⟨_, h⟩ else x
  have e : (Subtype.val ∘ G) =ᶠ[𝓝 (f x)] g :=
    hg.mono fun z hz => congrArg Subtype.val (dite_eq_left hz.2.1)
  refine Geometry.ExoticSphere.SurfaceDegree.arc_aux x (f ∘ (↑)) G ?_ ?_
  · filter_upwards [(continuous_subtype_val.tendsto x).eventually hf] with y hy

    exact ⟨hy.1.comp continuous_subtype_val.continuousAt,
      (dite_eq_left ((hy.2 y.prop).symm ▸ y.prop)).trans (Subtype.ext (hy.2 y.prop))⟩
  · filter_upwards [hg, e.eventuallyEq_nhds] with z hz ez
    exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hz.1.congr ez.symm),
      (congrArg f ez.eq_of_nhds).trans hz.2.2⟩

theorem Geometry.ExoticSphere.SurfaceDegree.strand_hasEuler [MetrizableSpace X] {s : Set X}
    (cs : IsCompact s)
    (h : ∀ x ∈ s, Geometry.ExoticSphere.SurfaceDegree.Strand s x) : HasEuler s 0 := by
  have := isCompact_iff_compactSpace.mp cs
  exact Topology.NeighborhoodRetract.hasEuler_of_arcs _
    (fun x => Geometry.ExoticSphere.SurfaceDegree.Strand.arc x (h x x.prop))

theorem Geometry.ExoticSphere.SurfaceDegree.neat_strand {M : OpenManifold 3} {w : Frame M}
    (h : Neat (n := 1) M w)
    (x : M.X) (hx : x ∈ TangleCategory.support w) : Geometry.ExoticSphere.SurfaceDegree.Strand (TangleCategory.support w) x := by
  obtain ⟨a, ha, e⟩ := h x hx
  let c := a.toOpenPartialHomeomorph
  let l : Geometry.Skein.Euclidean 1 ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Geometry.Skein.Euclidean])
  let i (t : ℝ) : Geometry.Skein.Euclidean 1 × Geometry.Skein.Euclidean 2 := (l.symm t, 0)
  have ci : Continuous i := l.symm.continuous.prodMk continuous_const
  have fix (y : M.X) (hy : y ∈ c.source) (ys : y ∈ TangleCategory.support w) :
      i (l (c y).1) = c y :=
    Prod.ext (l.symm_apply_apply _) ((e y hy).1.mpr ys).symm
  refine ⟨fun y => l (c y).1, c.symm ∘ i, ?_, ?_⟩

  · filter_upwards [c.open_source.mem_nhds ha] with y hy
    exact ⟨l.continuous.continuousAt.comp (c.continuousAt hy).fst,
      fun ys => (congrArg c.symm (fix y hy ys)).trans (c.left_inv hy)⟩
  · have m : i (l (c x).1) ∈ c.target := (fix x ha hx).symm ▸ c.map_source ha
    filter_upwards [(ci.tendsto _) (c.open_target.mem_nhds m)] with z hz
    exact ⟨(c.symm.continuousAt hz).comp ci.continuousAt,
      (e _ (c.map_target hz)).1.mp (congrArg Prod.snd (c.right_inv hz)),
      (congrArg (fun p => l p.1) (c.right_inv hz)).trans (l.apply_symm_apply _)⟩

theorem Geometry.ExoticSphere.SurfaceDegree.Strand.graph {s : Set X} {D : Set (X × ℝ)} {x : X}
    (hx : x ∈ s)
    (h : Geometry.ExoticSphere.SurfaceDegree.Strand s x) {r : X → ℝ} (cr : Continuous r)
    (e : ∀ᶠ y in 𝓝 (x, r x), y ∈ D ↔ y.1 ∈ s ∧ y.2 = r y.1) :
    Geometry.ExoticSphere.SurfaceDegree.Strand D (x, r x) := by
  obtain ⟨f, g, hf, hg⟩ := h
  let i (x : X) := (x, r x)
  have ci : Continuous i := continuous_id.prodMk cr
  refine ⟨f ∘ Prod.fst, i ∘ g, ?_, ?_⟩

  · filter_upwards [e, (continuous_fst.tendsto _).eventually hf] with y ey hy
    exact ⟨hy.1.comp continuous_fst.continuousAt, fun m =>
      (congrArg i (hy.2 (ey.mp m).1)).trans (Prod.ext rfl (ey.mp m).2.symm)⟩
  · have ct : Tendsto (i ∘ g) (𝓝 (f x)) (𝓝 (i x)) := by
      nth_rw 2 [← hf.self_of_nhds.2 hx]
      exact ci.continuousAt.comp hg.self_of_nhds.1
    filter_upwards [hg, ct.eventually e] with z hz ez
    exact ⟨ci.continuousAt.comp hz.1, ez.mpr ⟨hz.2.1, rfl⟩, hz.2.2⟩

/-- Deformation retraction. -/
def Topology.AlexanderSpanier.Euler.deformation {s t : Set X} (st : t ⊆ s)
    (f : unitInterval × X → X) (cf : Continuous f)
    (init : ∀ x ∈ s, f (0, x) = x)
    (map : ∀ u x, x ∈ s → f (u, x) ∈ s)
    (stop : ∀ x ∈ s, f (1, x) ∈ t)
    (fix : ∀ x ∈ t, f (1, x) = x) : ContinuousMap.HomotopyEquiv s t where
  toFun := ⟨fun x => ⟨_, stop x x.prop⟩,
    (cf.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  invFun := ⟨inclusion st, continuous_inclusion st⟩
  left_inv := by
    let g : C(unitInterval × s, s) :=
      ⟨fun p => ⟨_, map p.1 p.2 p.2.prop⟩,

        (cf.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    exact .symm ⟨⟨g, fun x => Subtype.ext (init x x.prop), fun _ => rfl⟩⟩
  right_inv := by
    apply show ∀ {g h : C(t,t)}, g = h → g.Homotopic h from by rintro _ _ rfl; exact .refl _
    exact ContinuousMap.ext fun x => Subtype.ext (fix x x.prop)

variable {n : ℕ} {N : Geometry.Manifold.Collars.CollaredPiece n}

theorem Geometry.ExoticSphere.SurfaceDegree.compact_cut {s : Set N.inside.X} (hs : RelCompact N s)
    (r : OpenUnit) :
    IsCompact (s ∩ {x | r.val ≤ N.interiorDepth x}) :=
  (N.compact_deep hs.2 r.prop.1).of_isClosed_subset
    (hs.1.inter (isClosed_le continuous_const N.interiorDepth_continuous))
    (fun _ h => ⟨subset_closure ⟨_, h.1, rfl⟩, h.2⟩)

theorem Geometry.ExoticSphere.SurfaceDegree.hasEuler_cut {s : Set N.inside.X} {t : Set N.bd.X}
    {k : ℤ} (hs : HasEuler s k)
    {r d : OpenUnit} (rd : r < d)
    (h : ∀ x u, u < d → (N.body.innerCollar (x, u) ∈ s ↔ x ∈ t)) :
    HasEuler (s ∩ {x | r.val ≤ N.interiorDepth x} : Set N.inside.X) k :=
  have m (v) : MapsTo (N.pushIn (Geometry.ExoticSphere.SurfaceDegree.collarHeight r v)) s s :=
    Geometry.ExoticSphere.SurfaceDegree.collared_press h ((min_le_left ..).trans_lt
        (show r.val < d.val from rd))
  Euler.hasEulerChar_of_homotopyEquiv (Euler.deformation inter_subset_left _
      (Geometry.ExoticSphere.SurfaceDegree.press_cont N r)
    (fun x _ => Geometry.ExoticSphere.SurfaceDegree.press_start N r x) (fun v _ hx => m v hx)
    (fun _ hx => ⟨m 1 hx, (Geometry.ExoticSphere.SurfaceDegree.collarHeight_one r).symm.trans_le
          (N.pushIn_interiorDepth ..)⟩)
    (fun _ hx => N.pushIn_fix ((Geometry.ExoticSphere.SurfaceDegree.collarHeight_one r).trans_le hx.2))) hs

private def Geometry.ExoticSphere.SurfaceDegree.double (s : Set N.inside.X) (r : OpenUnit) :=
  {p : N.inside.X × ℝ | p.1 ∈ s ∧ |p.2| = N.interiorDepth p.1 - r.val}

theorem Geometry.ExoticSphere.SurfaceDegree.double_strand {s : Set N.inside.X} {t : Set N.bd.X}
    (hs : ∀ x ∈ s, Geometry.ExoticSphere.SurfaceDegree.Strand s x) (ht : t.Finite)
    {r d : OpenUnit} (rd : r < d)
    (h : ∀ x u, u < d → (N.body.innerCollar (x, u) ∈ s ↔ x ∈ t)) :
    ∀ p ∈ Geometry.ExoticSphere.SurfaceDegree.double s r, Geometry.ExoticSphere.SurfaceDegree.Strand
      (Geometry.ExoticSphere.SurfaceDegree.double s r) p := by
  rintro ⟨x,z⟩ ⟨hx,e : |z| = N.interiorDepth x - r.val⟩
  rcases lt_trichotomy 0 z with hz|hz|hz
  · rw [abs_of_pos hz] at e
    subst z
    apply Geometry.ExoticSphere.SurfaceDegree.Strand.graph hx (hs x hx)
      (N.interiorDepth_continuous.sub continuous_const)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with p hp
    exact and_congr_right fun _ => by rw [abs_of_pos hp]; rfl
  swap
  · rw [abs_of_neg hz, neg_eq_iff_eq_neg] at e
    subst z
    apply Geometry.ExoticSphere.SurfaceDegree.Strand.graph hx (hs x hx)
      ((N.interiorDepth_continuous.sub continuous_const).neg)

    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with p hp
    exact and_congr_right fun _ => by rw [abs_of_neg hp,neg_eq_iff_eq_neg]; rfl
  subst z
  have ex : N.interiorDepth x = r.val := sub_eq_zero.mp (e.symm.trans (abs_zero))
  obtain ⟨y, u, rfl⟩ := N.interiorDepth_low (ex.trans_lt r.prop.2)
  rw [N.interiorDepth_innerCollar] at ex
  have e' : u = r := Subtype.ext ex
  subst r

  have yt := (h y _ rd).mp hx
  let k (z : ℝ) : OpenUnit :=
    ⟨min (u.val + |z|) d.val,
      lt_min (add_pos_of_pos_of_nonneg u.prop.1 (abs_nonneg _)) d.prop.1,
      (min_le_right ..).trans_lt d.prop.2⟩
  let g (z : ℝ) := (N.body.innerCollar (y, k z), z)
  refine ⟨Prod.snd, g, ?_, ?_⟩
  · have : T2Space N.bd.X := N.orientedBoundary.hausdorff
    have j : ∀ᶠ v in 𝓝 y, v ∈ t → v = y :=
      (ht.sdiff (t := {y})).isClosed.isOpen_compl.eventually_mem
        (show y ∉ t \ {y} from fun q => q.2 rfl) |>.mono
        fun _ he vt => by_contra fun ne => he ⟨vt, ne⟩
    rw [show (N.body.innerCollar (y, u), (0 : ℝ)) = Prod.map N.body.innerCollar id ((y, u),
          0) from rfl,
      ← (N.innerCollar_embedding.prodMap IsOpenEmbedding.id).map_nhds_eq, eventually_map]

    filter_upwards [((continuous_fst.comp continuous_fst).tendsto _).eventually j,
      ((continuous_snd.comp continuous_fst).tendsto _) (gt_mem_nhds rd)] with p eq hp
    refine ⟨continuous_snd.continuousAt, fun m => ?_⟩
    have v := eq ((h _ _ hp).mp m.1)
    have b : u.val + |p.2| = p.1.2.val := by
      have a : |p.2| = N.interiorDepth (N.body.innerCollar p.1) - u.val := m.2
      rw [N.interiorDepth_innerCollar p.1.1 p.1.2] at a
      linarith
    have w : k p.2 = p.1.2 := Subtype.ext
      ((min_eq_left (b.trans_le (le_of_lt hp))).trans b)
    exact Prod.ext (congrArg N.body.innerCollar (Prod.ext v.symm w)) rfl
  · have cg : Continuous g := (N.innerCollar_embedding.continuous.comp
      (continuous_const.prodMk (show Continuous k by unfold k; fun_prop))).prodMk continuous_id
    have hn : ∀ᶠ z in 𝓝 (0 : ℝ), u.val + |z| < d.val :=
      (isOpen_lt (continuous_const.add continuous_id'.abs) continuous_const).mem_nhds
        (by simpa using show u.val < d.val from rd)
    filter_upwards [hn] with z hz
    refine ⟨cg.continuousAt, ⟨(h y (k z) (show (k z).val < d.val from
      (min_le_left ..).trans_lt hz)).mpr yt, ?_⟩, rfl⟩
    change |z| = N.interiorDepth (N.body.innerCollar _) - _
    rw [N.interiorDepth_innerCollar, show (k z).val = _ from min_eq_left hz.le, add_sub_cancel_left]

theorem Topology.AlexanderSpanier.Euler.finite_hasEuler [MetrizableSpace X] {s : Set X}
    (h : s.Finite) :
    HasEuler s (s.ncard : ℤ) := by
  have e : (↑h.toFinset : Set X) = s := h.coe_toFinset
  rw [← e, Set.ncard_coe_finset]
  exact Topology.NeighborhoodRetract.hasEuler_finset _

theorem Geometry.ExoticSphere.SurfaceDegree.double_count {s : Set N.inside.X} {t : Set N.bd.X}
    (hs : ∀ x ∈ s, Geometry.ExoticSphere.SurfaceDegree.Strand s x) (ht : t.Finite)
    (tight : RelCompact N s) (rs : FiniteCohomology s)
    (low : Geometry.ExoticSphere.SurfaceDegree.HasCollar N s t) : 2 * χ s = (t.ncard : ℤ) := by
  have := Geometry.ExoticSphere.SurfaceDegree.metrizable N.inside
  have : MetrizableSpace N.bd.X := Geometry.ExoticSphere.SurfaceDegree.metrizable N.orientedBoundary
  obtain ⟨d, h⟩ := low
  obtain ⟨r, rd⟩ := Geometry.Manifold.Collars.exists_smaller d.prop.1
  let v (x) := N.interiorDepth x - r.val
  let C := s ∩ {x | r.val ≤ N.interiorDepth x}
  have cv : Continuous v := N.interiorDepth_continuous.sub continuous_const
  let A := (fun x => (x, v x)) '' C
  let B := (fun x => (x, -v x)) '' C
  have ca : IsCompact A :=
    (Geometry.ExoticSphere.SurfaceDegree.compact_cut tight r).image (isEmbedding_graph cv).continuous
  have cb : IsCompact B :=
    (Geometry.ExoticSphere.SurfaceDegree.compact_cut tight r).image (isEmbedding_graph cv.neg).continuous
  have e : A ∪ B = Geometry.ExoticSphere.SurfaceDegree.double s r := by
    apply Subset.antisymm
    · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · exact ⟨hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)⟩
      · exact ⟨hx.1, (abs_neg _).trans (abs_of_nonneg (sub_nonneg.mpr hx.2))⟩

    · rintro ⟨x,z⟩ ⟨hx,e : |z| = v x⟩
      have xc : x ∈ C := ⟨hx, sub_nonneg.mp (show 0 ≤ v x from e ▸ abs_nonneg _)⟩
      rcases le_or_gt 0 z with hz|hz
      · exact Or.inl ⟨x, xc, Prod.ext rfl (e.symm.trans (abs_of_nonneg hz))⟩
      · exact Or.inr ⟨x, xc, Prod.ext rfl
          (neg_eq_iff_eq_neg.mpr (e.symm.trans (abs_of_neg hz)))⟩
  have u : HasEuler (A ∪ B : Set _) 0 := by
    rw [e]
    exact Geometry.ExoticSphere.SurfaceDegree.strand_hasEuler (e ▸ ca.union cb)
      (Geometry.ExoticSphere.SurfaceDegree.double_strand hs ht (show r < d from rd) h)
  have cc : HasEuler C (χ s) := Geometry.ExoticSphere.SurfaceDegree.hasEuler_cut ⟨rs, rfl⟩ rd h
  have ci : HasEuler (A ∩ B : Set _) (χ s + χ s - 0) :=
    (Euler.cover_closed ca.isClosed cb.isClosed).inter u
      (hasEuler_image (isEmbedding_graph cv) cc)
      (hasEuler_image (isEmbedding_graph cv.neg) cc)
  let k (y) := (N.body.innerCollar (y, r), (0 : ℝ))
  have ik : IsEmbedding k :=
    (isEmbedding_prodMkLeft 0).comp (N.innerCollar_embedding.isEmbedding.comp
      (isEmbedding_prodMkLeft r))
  have ie : A ∩ B = k '' t := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, w, _, ew⟩
      obtain ⟨rfl, en⟩ := Prod.mk.inj ew
      have ez : v w = 0 := by linarith

      have wh : N.interiorDepth w = r.val := sub_eq_zero.mp ez
      obtain ⟨y, v', rfl⟩ := N.interiorDepth_low (wh.trans_lt r.prop.2)
      rw [N.interiorDepth_innerCollar] at wh
      have : v' = r := Subtype.ext wh
      subst v'
      exact ⟨y, (h y r rd).mp hx.1, Prod.ext rfl ez.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      have yc : N.body.innerCollar (y, r) ∈ C :=
        ⟨(h y r rd).mpr hy, (N.interiorDepth_innerCollar y r).ge⟩
      have vz : v (N.body.innerCollar (y, r)) = 0 :=
        sub_eq_zero.mpr (N.interiorDepth_innerCollar ..)
      exact ⟨⟨_, yc, Prod.ext rfl vz⟩, ⟨_, yc, Prod.ext rfl (neg_eq_zero.mpr vz)⟩⟩
  rw [ie, sub_zero, ← two_mul] at ci
  exact ci.2.symm.trans (hasEuler_image ik (Euler.finite_hasEuler ht)).2

theorem Geometry.ExoticSphere.SurfaceDegree.tangle_double
    {M : Geometry.Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} (a : Tangle M p) :
    2 * χ (TangleCategory.support a.w) = ((TangleCategory.support p.w).ncard : ℤ) :=
  Geometry.ExoticSphere.SurfaceDegree.double_count (Geometry.ExoticSphere.SurfaceDegree.neat_strand
      a.neat)
    (by rw [FramedFamily.spot_support]; exact p.sites.finite_toSet)
    a.relCompact (Geometry.ExoticSphere.SurfaceDegree.tangle_finiteCohomology a) (Geometry.ExoticSphere.SurfaceDegree.supp_collared a.collar)

theorem Geometry.ExoticSphere.SurfaceDegree.tangle_hasEuler
    {M : Geometry.Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} (a : Tangle M p) :
    HasEuler (TangleCategory.support a.w) (((TangleCategory.support p.w).ncard : ℤ) / 2) :=
  ⟨Geometry.ExoticSphere.SurfaceDegree.tangle_finiteCohomology a, by have := Geometry.ExoticSphere.SurfaceDegree.tangle_double a; omega⟩

end

end OAI
