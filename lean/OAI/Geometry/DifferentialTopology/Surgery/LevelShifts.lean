import OAI.Geometry.DifferentialTopology.Surgery.CancellingPairs
import OAI.Geometry.DifferentialTopology.Surgery.MorseFunctions

/-!
Describe the cospan of a band between two levels and the local motions carrying points between
nearby levels.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {n m : ℕ}

lemma hom_homotopicOn {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) :
    HomotopicOn f g univ univ := by
 obtain ⟨v⟩ := h
 exact homotopicOn_of_homotopy v.continuous v.apply_zero v.apply_one

lemma ExtendsSpheres.of_homotopyEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y)
    (h : ExtendsSpheres Y n) :
    ExtendsSpheres X n :=
 h.homotopy_retract e.toFun.continuous e.invFun.continuous (hom_homotopicOn e.left_inv.symm)

lemma fill_ball : ExtendsSpheres (Ball m) n := by
 have c : ContractibleSpace (Ball m) :=
   (convex_closedBall (0 : Euclidean m) 1).contractibleSpace (by simp)
 obtain ⟨x, h⟩ := (contractible_iff_id_nullhomotopic _).mp c
 exact fun f m => ExtendsToBall.congr_homotopic
    ((hom_homotopicOn h).precomp m.continuousOn (mapsTo_univ _ _)) (.const x)

lemma fill_sphere (d : n < m) : ExtendsSpheres (Sphere m) n :=
    HasRelativeExtension.extendsSpheres (HasRelativeExtension.boundaryInclusion d)
      (continuousInjection_boundaryInclusion _).continuous fill_ball

variable {f : X → ℝ} {s : ℝ} {c : Euclidean m → X}

lemma SublevelChart.continuousInjection (h : SublevelChart f s c) : ContinuousInjection c :=
 ⟨h.embedding.continuous, h.embedding.injective⟩

lemma SublevelChart.lt_iff (h : SublevelChart f s c) (x : Euclidean m) :
    f (c x) < s ↔ ‖x‖ < 1 :=
  (show c x ∈ _ ↔ _ from h.sublevel_eq.symm ▸
    (h.embedding.injective.mem_set_image.trans mem_ball_zero_iff))

lemma SublevelChart.eq_iff (h : SublevelChart f s c) (x : Euclidean m) :
    f (c x) = s ↔ ‖x‖ = 1 :=
  (show c x ∈ _ ↔ _ from h.level_eq.symm ▸
    (h.embedding.injective.mem_set_image.trans mem_sphere_zero_iff_norm))

lemma SublevelChart.le_iff (h : SublevelChart f s c) (x : Euclidean m) :
    f (c x) ≤ s ↔ ‖x‖ ≤ 1 := by
 rw [le_iff_lt_or_eq, h.lt_iff, h.eq_iff, le_iff_lt_or_eq]

lemma SublevelChart.extends_exterior [T2Space X] (h : SublevelChart f s c) {K U : Set X}
    (k : IsCompact K)
   (a : {x | f x ≤ s} ⊆ K) (u : U = {x | s ≤ f x ∧ x ∈ K})
   (d : n < m)
   (l : ExtendsSpheres K n) : ExtendsSpheres U n := by
 subst U

 let U := {x | s ≤ f x ∧ x ∈ K}
 have o : IsOpen {x | f x < s} := h.sublevel_eq.symm ▸ h.embedding.isOpenMap _ isOpen_ball
 have : CompactSpace K := isCompact_iff_compactSpace.mp k
 have : CompactSpace U := by
    have j := (k.inter_right o.isClosed_compl)
    rw [←isCompact_iff_compactSpace]
    exact j.of_isClosed_subset
      (show IsClosed U by
         have : U = K ∩ {x | f x < s}ᶜ := by ext; simp [U,and_comm]
         exact this.symm ▸ k.isClosed.inter o.isClosed_compl)
      (by intro z q; exact ⟨q.2, q.1.not_gt⟩)
 let i : U → K := fun x => ⟨x.val, x.prop.2⟩
 let j : Ball m → K := fun x => ⟨c x.val, a ((h.le_iff _).mpr x.le)⟩
 have e (x : Sphere m) := (h.eq_iff _).mpr x.unit
 let p : Sphere m → U := fun x => ⟨_, (e x).ge, (j (boundaryInclusion x)).prop⟩
 have t : PushoutDiagram p boundaryInclusion i j := by
   refine ⟨⟨(ContinuousInjection.subtype U).codRestrict _,
         ((ContinuousInjection.subtype _).join h.continuousInjection).codRestrict _, ?_⟩,
     ((ContinuousInjection.subtype (Metric.sphere (0 : Euclidean m) 1)).join h.continuousInjection).codRestrict (K := U) (fun x => (p x).prop), continuousInjection_boundaryInclusion _, ?_⟩
   · intro x y
     constructor
     · intro v
       have y' : ¬ ‖y.val‖ < 1 := fun d =>
          x.prop.1.not_gt ((congr_arg f (Subtype.ext_iff.mp v)).trans_lt ((h.lt_iff _).mpr d))
       exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr (y.le.antisymm (not_lt.mp y'))⟩,
           Subtype.ext (Subtype.ext_iff.mp v).symm, rfl⟩
     · rintro ⟨z, rfl, rfl⟩;rfl
   · intro z
     rcases lt_or_ge (f z.val) s with t|t
     · obtain ⟨v,y,d⟩ := (h.sublevel_eq ▸ (show z.val ∈ {x | f x < s} from t))
       exact .inr ⟨⟨_, ball_subset_closedBall y⟩, Subtype.ext d⟩
     exact .inl ⟨⟨_, t, z.prop⟩, rfl⟩
 exact HasRelativeExtension.extendsSpheres (t.relativeExtension
     (HasRelativeExtension.boundaryInclusion d)) t.left_inj.continuous l

lemma SublevelChart.homeomorph_sphere {U : Set X} [T2Space X] (h : SublevelChart f s c)
     (j : U = {x | f x = s}) : Nonempty (↥U ≃ₜ Sphere m) := by
 rw [j]
 have v (x : Sphere m) : c x.val ∈ {x | f x = s} := (h.eq_iff _).mpr x.unit
 obtain ⟨e, _⟩ :=
   (((ContinuousInjection.subtype (Metric.sphere (0 : Euclidean m) 1)).join
         h.continuousInjection).codRestrict v).exists_homeomorph
    (by intro x
        obtain ⟨y,l,z⟩ := show x.val ∈ c '' Metric.sphere 0 1 by rw [←h.level_eq];exact x.prop
        exact ⟨⟨y, l⟩, Subtype.ext z⟩)
 exact ⟨e.symm⟩

lemma extendsSpheres_of_joined [Nonempty X] (j : ∀ x y : X, Joined x y) :
    ExtendsSpheres X 1 :=
   (extendsSpheres_of_pathConnected (U := univ)
       ⟨Classical.choice ‹Nonempty X›, trivial, fun y _ => joinedIn_univ.mpr (j _ _)⟩).homeomorph
     (Homeomorph.Set.univ X)

lemma PushoutDiagram.pathConnected {L Z : Type} [TopologicalSpace L] [TopologicalSpace Z]
    [Nonempty L]
    {a : L → X} {b : L → Y} {p : X → Z} {q : Y → Z}
    (h : PushoutDiagram a b p q) (u : ExtendsSpheres X 1) (v : ExtendsSpheres Y 1) :
      ExtendsSpheres Z 1 := by
 let x := Classical.choice ‹Nonempty L›
 have : Nonempty Z := ⟨p (a x)⟩
 have j (z : Z) : Joined (p (a x)) z := by
   rcases h.cover z with (⟨w,rfl⟩|⟨w,rfl⟩)
   · exact ⟨(u.joined _ _).somePath.map h.left_inj.continuous⟩
   · rw [h.comm_apply]
     exact ⟨(v.joined _ _).somePath.map h.right_inj.continuous⟩
 exact extendsSpheres_of_joined (fun a b => (j _).symm.trans (j _))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

abbrev levelSet (f : X → ℝ) (s : ℝ) := {x | f x = s}

abbrev levelBand (f : X → ℝ) (s t : ℝ) := {x | s ≤ f x ∧ f x ≤ t}

abbrev sublevelSet (f : X → ℝ) (t : ℝ) := {x | f x ≤ t}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma stabilize_graph {f : X → ℝ} {s r : ℝ}
    (e : r^2 = 1) (x : sublevelSet f s) :
    stabilize f (x.val, r * Real.sqrt (s - f x.val)) = s := by
 unfold stabilize
 rw [mul_pow, e, one_mul, Real.sq_sqrt (sub_nonneg.mpr x.prop)]
 simp

def levelToSublevel (f : X → ℝ) (s : ℝ) (x : levelSet f s) : sublevelSet f s := ⟨x.val, x.prop.le⟩

def upperGraph (f : X → ℝ) (s : ℝ) (x : sublevelSet f s) : levelSet (stabilize f) s :=
 ⟨(x.val, Real.sqrt (s - f x.val)), by simpa using stabilize_graph (r := 1) (by simp) x⟩

def lowerGraph (f : X → ℝ) (s : ℝ) (x : sublevelSet f s) : levelSet (stabilize f) s :=
 ⟨(x.val, -Real.sqrt (s - f x.val)), by simpa using stabilize_graph (r := -1) (by simp) x⟩

variable {f : X → ℝ} {a b : ℝ}

omit [SmoothRetract X] in
lemma pushout_graphs (c : Continuous f) (b : ℝ) :
    PushoutDiagram (levelToSublevel f b) (levelToSublevel f b) (upperGraph f b)
      (lowerGraph f b) := by
 have p : ContinuousInjection (levelToSublevel f b) :=
   (ContinuousInjection.subtype (levelSet f b)).codRestrict (K := sublevelSet f b)
     (fun x => x.prop.le)
 refine ⟨⟨⟨by unfold upperGraph;fun_prop, ?_⟩, ⟨by unfold lowerGraph;fun_prop, ?_⟩, ?_⟩, p, p, ?_⟩
 · exact fun x y e => Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
 · exact fun x y e => Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
 · intro x y
   constructor
   · intro e
     have ex : x = y := Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
     subst y
     have : Real.sqrt (b - f x.val) = -Real.sqrt (b - f x.val) :=
          congr_arg Prod.snd (Subtype.ext_iff.mp e)
     exact ⟨⟨x.val, by show f x.val = b; nlinarith [Real.sq_sqrt (sub_nonneg.mpr x.prop)]⟩,
       rfl, rfl⟩
   · rintro ⟨⟨x, t⟩, rfl, rfl⟩
     have : f x = b := t
     simp [upperGraph, lowerGraph, levelToSublevel, this]

 · intro z
   have eq : b - f z.val.1 = z.val.2 ^ 2 := sub_eq_of_eq_add' z.prop.symm
   let x : sublevelSet f b := ⟨z.val.1, sub_nonneg.mp (eq.symm ▸ sq_nonneg z.val.2)⟩
   rcases le_total 0 z.val.2 with l|l
   · exact .inl ⟨x, Subtype.ext (Prod.ext rfl ((congr_arg _ eq).trans (Real.sqrt_sq l)))⟩
   exact .inr ⟨x, Subtype.ext (Prod.ext rfl
      (show -Real.sqrt (b - f z.val.1) = z.val.2 from by rw [eq,Real.sqrt_sq_eq_abs,abs_of_nonpos l,neg_neg]))⟩

variable {c : Euclidean 4 → X} {n : ℕ}

lemma SphereLevelData.boundary_homeomorph_sphere (h : SphereLevelData f a b c) :
    Nonempty (↥(levelSet f b) ≃ₜ Sphere 4) :=
  h.superlevel_chart.homeomorph_sphere (by ext; simp [levelSet])

lemma SphereLevelData.lower_level_homeomorph_sphere (h : SphereLevelData f a b c) :
    Nonempty (↥(levelSet (stabilize f) a) ≃ₜ Sphere 5) :=
 h.sublevel_chart.elim fun _ p => p.homeomorph_sphere rfl

lemma SphereLevelData.upper_nonempty (h : SphereLevelData f a b c) :
    Nonempty (levelSet (stabilize f) b) := by
 obtain ⟨u⟩ := h.boundary_homeomorph_sphere
 exact ((sphere_ne (n := 4) (by decide)).map (upperGraph f b ∘ levelToSublevel f b ∘ u.symm))

variable [CompactSpace X]

lemma SphereLevelData.extends_sublevel (h : SphereLevelData f a b c) (q : n < 4)
    (d : ExtendsSpheres X n) : ExtendsSpheres (sublevelSet f b) n := by
 exact h.superlevel_chart.extends_exterior isCompact_univ (subset_univ _) (by ext; simp [Surgery.sublevelSet]) q
      (d.homeomorph (Homeomorph.Set.univ X).symm)

lemma SphereLevelData.upper_connected (h : SphereLevelData f a b c) (d : ExtendsSpheres X 1) :
    ExtendsSpheres (levelSet (stabilize f) b) 1 := by
 obtain ⟨u⟩ := h.boundary_homeomorph_sphere
 have : Nonempty (levelSet f b) := (sphere_ne (by decide)).map u.symm
 exact (pushout_graphs h.morse.cont b).pathConnected (h.extends_sublevel (by decide) d)
   (h.extends_sublevel (by decide) d)

omit [SmoothRetract X] [CompactSpace X] in
lemma extends_stabilized_sublevel
   (d : ExtendsSpheres (sublevelSet f b) n) : ExtendsSpheres (sublevelSet (stabilize f) b) n := by
 have k (z : sublevelSet (stabilize f) b) : f z.val.1 + z.val.2^2 ≤ b := z.prop
 let i : sublevelSet (stabilize f) b → sublevelSet f b := fun z =>
    ⟨_, show f z.val.1 ≤ b from by linarith [k z, sq_nonneg z.val.2]⟩
 let j : sublevelSet f b → sublevelSet (stabilize f) b := fun z =>
    ⟨(z.val, 0), show f z.val + (0 : ℝ)^2 ≤ b from by simpa using (show f z.val ≤ b from z.prop)⟩
 apply d.homotopy_retract (show Continuous i by unfold i; fun_prop)
    (show Continuous j by unfold j; fun_prop)
 let a : Time × sublevelSet (stabilize f) b → sublevelSet (stabilize f) b :=
  fun p => ⟨(p.2.val.1, (1-p.1.val)*p.2.val.2),
    show f _ + _^2 ≤ _ from (by
      have h := p.1.prop
      obtain ⟨l, r⟩ := (show 0 ≤ p.1.val ∧ p.1.val ≤ 1 from h)
      rw [mul_pow]
      exact le_trans (add_le_add_right (mul_le_of_le_one_left
        (sq_nonneg _) (by nlinarith)) _) (k _) )⟩
 exact homotopicOn_of_homotopy (show Continuous a by unfold a; fun_prop)
   (fun y => Subtype.ext (by simp [a])) (fun y => Subtype.ext (by simp [a, j, i]))

lemma SphereLevelData.extends_band (h : SphereLevelData f a b c) (q : n < 4)
    (d : ExtendsSpheres X n) : ExtendsSpheres (levelBand (stabilize f) a b) n := by
 obtain ⟨_, p⟩ := h.sublevel_chart
 exact p.extends_exterior (CompactSublevels.stabilize h.morse b) (fun _ z =>
   le_trans z h.lt.le) rfl (by omega) (extends_stabilized_sublevel (h.extends_sublevel q d))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {x : X} {f : X → ℝ} {u v : ℝ × X → X}

/-- A smooth shift of f-value by the time variable, locally at (0,x). -/
structure LevelShiftAt (f : X → ℝ) (u : ℝ × X → X) (x : X) : Prop where
 smoothAt : SmoothAt u (0, x)
 initial : (fun x => u (0, x)) =ᶠ[𝓝 x] id
 shifts : f ∘ u =ᶠ[𝓝 (0, x)] fun z => z.1 + f z.2

def LocalFlow (f : X → ℝ) (u : ℝ × X → X) (x : X) :=
 SmoothAt u (0, x) ∧ (fun x => u (0, x)) =ᶠ[𝓝 x] id ∧
    ambientDeriv (f ∘ u) (0, x) (1, 0) = 1

lemma LevelShiftAt.step (a : LevelShiftAt f u x) (s : SmoothAt f x) : LocalFlow f u x :=
    ⟨a.smoothAt, a.initial, by rw [ambientDeriv_congr a.shifts]; simp [ambientDerivProc, tangentProj_euclidean]⟩

variable {K L : Set X}

lemma exists_localFlow (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDeriv f x) :
 ∃ u : ℝ × X → X, ∀ x ∈ K, LocalFlow f u x := by
 by_cases d : Nonempty X
 swap
 · exact ⟨Prod.snd, fun x => (d ⟨x⟩).elim⟩
 let P (x : X) := {v | ambientDeriv f x v = 1}
 obtain ⟨p, c, e⟩ := smooth_selection k (P := P)
      (by intro x _ v hv w hw m n _ _ h
          show ambientDeriv f x (m • v + n • w) = 1
          erw [map_add, map_smul, map_smul,
             show ambientDeriv f x v = _ from hv, show ambientDeriv f x w = _ from hw]
          simpa [smul_eq_mul])
      (by
         intro x hx
         obtain ⟨w, r⟩ := SurjectiveDeriv.iff_surjective.mp (a _ hx) 1
         have h : SmoothAt (fun y => ambientDeriv f y w) x := (s x).ambientDeriv.clm (.away x w)
         have n : ambientDeriv f x w ≠ 0 := r ▸ one_ne_zero
         refine ⟨fun y => (ambientDeriv f y w)⁻¹ • w, by fun_prop, ?_⟩
         filter_upwards [(h.cont.eventually_ne n).filter_mono nhdsWithin_le_nhds] with y d
         change ambientDeriv f y (_ • _) = 1
         erw [map_smul, smul_eq_mul];exact inv_mul_cancel₀ d)

 let q := fun z : ℝ × X => embed z.2 + z.1 • p z.2
 refine ⟨retract ∘ q, fun x hx => ?_⟩
 have w := c x
 have r : SmoothAt q (0,x) := by unfold q;fun_prop
 have i (x) : q (0,x) = embed x := by simp [q]
 have j : SmoothAt retract (q (0, x)) := (i x).symm ▸ .retract _
 refine ⟨r.compWith j, .of_eq (funext fun x => by simp [i]), ?_⟩
 rw [d_comp (r.compWith j) (s _), d_comp r j]
 simp [i, d_retract]
 simpa [q, ambientDerivProc, tangentProj_split, tangentProj_euclidean,
     (s x).deriv_tangentProj] using (show ambientDeriv f x (p x) = 1 from e x hx)

lemma LocalFlow.interpolate_s {b : ℝ × X → ℝ} (a : LocalFlow f u x) (c : LocalFlow f v x)
   (s : ∀ x, SmoothAt f x) (p : SmoothAt b (0, x)) :
   LocalFlow f (fun z => interpolate (b z) (u z) (v z)) x := by
 let e : u (0, x) = v (0, x) := a.2.1.eq_of_nhds.trans c.2.1.eq_of_nhds.symm
 let i := interpolate_at a.1 c.1 e p
 have h := a.2.2
 have k := c.2.2
 rw [d_comp a.1 (s _)] at h
 rw [d_comp c.1 (s _)] at k
 refine ⟨i, ?_, ?_⟩
 · filter_upwards [a.2.1, c.2.1] with z r t
   rw [r, t, interpolate_self]
 · rw [d_comp i (s _), d_interpolate_at a.1 c.1 e p]
   rw [e] at h
   simp [e, h, k]

lemma LevelShiftAt.near (a : LevelShiftAt f u x) : ∀ᶠ y in 𝓝 x, LevelShiftAt f u y := by
 have c : ContinuousAt (fun y => ((0 : ℝ), y)) x := continuousAt_const.prodMk continuousAt_id
 filter_upwards [c.eventually a.smoothAt.eventually,
    eventually_eventuallyEq_nhds.mpr a.initial, c.eventually (eventually_eventuallyEq_nhds.mpr a.shifts)]
    with y b d e
 exact ⟨b, d, e⟩

lemma extend_localFlow (s : ∀ x, SmoothAt f x) (k : IsCompact K) (a : ∀ x ∈ K, SurjectiveDeriv f x)
    (l : IsCompact L) (r : ∀ x ∈ L, LevelShiftAt f v x) :
 ∃ u : ℝ × X → X, (∀ x ∈ K, LocalFlow f u x) ∧ ∀ x ∈ L, u =ᶠ[𝓝 (0, x)] v := by
 obtain ⟨w, h⟩ := exists_localFlow s k a
 obtain ⟨b, c, d, i⟩ :=
   exists_smoothCutoff l (p := fun x => LevelShiftAt f v x) fun x t => (r x t).near
 let u := fun z => interpolate (b z.2) (w z) (v z)
 refine ⟨u, fun x m => ?_, fun x t => ?_⟩
 · by_cases n : x ∈ tsupport b
   · exact LocalFlow.interpolate_s (h x m) ((i x n).step (s x)) s ((SmoothAt.snd _).compWith
         (c.smoothAt x))
   have e : u =ᶠ[𝓝 (0, x)] w :=
     (continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp n)).mono
       fun z y => by simp [u,show b z.2 = 0 from y]
   have p := h x m
   exact ⟨p.1.congr e,
       (e.comp_tendsto (continuousAt_const.prodMk continuousAt_id)).trans p.2.1,
       by rw [ambientDeriv_congr (e.fun_comp f)]; exact p.2.2⟩
 · exact (continuousAt_snd.eventually (d.filter_mono (nhds_le_nhdsSet t))).mono
      fun z y => by simp [u,y]

def levelIncrement (f : X → ℝ) (u : ℝ × X → X) (z : ℝ × X) :=
   (f (u z) - f z.2, z.2)

lemma LocalFlow.time_change_zero (a : LocalFlow f u x) :
     (fun y => levelIncrement f u (0, y)) =ᶠ[𝓝 x] (fun y => (0, y)) := by
 filter_upwards [a.2.1] with y e
 simp [levelIncrement, e]

lemma LocalFlow.regular_time_change (a : LocalFlow f u x) (s : ∀ x, SmoothAt f x) :
    DifferentialTopology.RegularAt (levelIncrement f u) (0, x) := by
 have i := a.1
 have w := a.time_change_zero.eq_of_nhds
 have c : SmoothAt (levelIncrement f u) (0,x) := by unfold levelIncrement;fun_prop
 have d : ambientDeriv (levelIncrement f u) (0, x) (1, 0) = (1, 0) := by
    have h := a.2.2
    rw [d_comp i (s _)] at h
    unfold levelIncrement; simp [ambientDerivProc, h]

 refine ImmersionAt.regular_of_dim ⟨c, ?_⟩ (by rw [w])
 rintro ⟨t, v⟩ h n
 have e : tangentProj x v = v := tangent_eq.mp (tangent_split.mp h).2
 rw [d_sum c, ambientDeriv_congr a.time_change_zero] at n
 rw [d_left c,show (t,(0:Ambient X)) = t • ((1:ℝ), (0:Ambient X)) by simp,
     map_smul, d] at n
 simpa [ambientDerivProc, e] using n

lemma LocalFlow.reparametrize {P : ℝ × X → ℝ × X} (a : LocalFlow f u x)
    (d : SmoothInverseAt (levelIncrement f u) P (0, x)) : LevelShiftAt f (u ∘ P) x := by
 have h := d.right
 have m := d.smooth_inverse
 have n := d.left_apply
 have t := a.time_change_zero.eq_of_nhds
 rw [t] at h m n
 refine ⟨m.compWith (n.symm ▸ a.1), ?_, ?_⟩
 · filter_upwards [a.time_change_zero,
        d.left.comp_tendsto (continuousAt_const.prodMk continuousAt_id),
        a.2.1] with y e q w
   change P (levelIncrement f u (0, y)) = (0, y) at q
   rw [e] at q
   rwa [comp_apply, q]
 · filter_upwards [h] with z e
   have j := congr_arg Prod.snd e
   have k := congr_arg Prod.fst e
   simp only [levelIncrement, comp_apply, id_eq] at j k ⊢
   rw [j] at k
   exact sub_eq_iff_eq_add.mp k

theorem levelShiftAt_ext (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDeriv f x)
    (l : IsCompact L) (sub : L ⊆ K) (r : ∀ x ∈ L, LevelShiftAt f v x) :
 ∃ u : ℝ × X → X, (∀ x ∈ K, LevelShiftAt f u x) ∧ ∀ x ∈ L, u =ᶠ[𝓝 (0, x)] v := by
 by_cases n : Nonempty X
 swap
 · exact ⟨v, fun x => (n ⟨x⟩).elim, fun _ _ => .rfl⟩
 obtain ⟨u, h, j⟩ := extend_localFlow s k a l r
 have p : InjectiveRegularOn (levelIncrement f u) ({0} ×ˢ K) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, x⟩ ⟨rfl, n⟩
      exact (h x n).regular_time_change s
    · rintro ⟨_, x⟩ ⟨rfl, p⟩ ⟨_, y⟩ ⟨rfl, b⟩
      rw [(h x p).time_change_zero.eq_of_nhds, (h y b).time_change_zero.eq_of_nhds]
      exact id
 obtain ⟨P, b⟩ := p.toInjectiveImmersionOn.smoothLeftInverseAt (isCompact_singleton.prod k)

 refine ⟨u ∘ P, fun x m => (h x m).reparametrize ((b (0, x) ⟨rfl, m⟩).partner
       ((h _ m).regular_time_change s).dim_eq),
    fun x m => ?_⟩
 filter_upwards [j x m, (b (0, x) ⟨rfl, sub m⟩).left, (r x m).shifts] with z i k e
 have t : levelIncrement f u z = z :=
    Prod.ext (by simp only [levelIncrement, i, show f (v z) = _ from e, add_sub_cancel_right]) rfl
 have y : P z = z := (congr_arg P t.symm).trans k
 exact (congr_arg u y).trans i

theorem exists_levelShift (s : ∀ x, SmoothAt f x) (k : IsCompact K)
    (a : ∀ x ∈ K, SurjectiveDeriv f x) :
 ∃ u : ℝ × X → X, ∀ x ∈ K, LevelShiftAt f u x :=
 (levelShiftAt_ext s k a isCompact_empty (empty_subset _) (v := Prod.snd) (by simp)).imp
   fun _ => And.left

lemma LevelShiftAt.regular_track (a : LevelShiftAt f u x) :
    DifferentialTopology.RegularAt (track u) (0, x) :=
    RegularAt.track ((SmoothInverseAt.id x).regularAt.congr a.initial) a.smoothAt

theorem levelShiftAt_injectiveRegularOn (s : ∀ x ∈ K, LevelShiftAt f u x) :
    InjectiveRegularOn (track u) ({0} ×ˢ K) := by
 refine ⟨?_, ?_⟩
 · rintro ⟨_, x⟩ ⟨rfl, n⟩
   exact (s _ n).regular_track
 · rintro ⟨_, x⟩ ⟨rfl, n⟩ ⟨_, y⟩ ⟨rfl, m⟩
   simp [track, (s x n).initial.eq_of_nhds, (s y m).initial.eq_of_nhds]

end

end OAI.Geometry.DifferentialTopology.Surgery
