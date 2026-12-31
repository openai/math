module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicBasic
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoODEAtlas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic

-- internal

/-!
# Geodesic flow

Times, shooting, velocities and exponential map.

* `Regular.geodesic_shoot` in `ST`: the canonical geodesic solves the equation
  on the whole interval of reachable times (`S.times p v`); the
  interval can include boundaries, even be a singleton. See
  `Geodesic.unique`, `Geodesic.eq_shoot`, `Regular.times_mem`.
* On segments staying in the **interior**, we also obtain openness and
  differentiability of the flow on the tangent bundle (`Shot.eventually`,
  `Shot.mapAt`).

Strategy: apply the general atlas ODE theory to the geodesic spray. The
subtlety is that a spacetime need not be open, and there is no assumption of
geodesic completeness.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set Filter Topology

variable {S : ST} {x y : ℝ → S} {w w' : ℝ → X 4} {I : Set ℝ} {p : S}
  {v : X 4} {s t a : ℝ}

/-! ## Domains and scaling -/

-- begin internal

open Mat Atlas Function

private lemma shoot_spec (ht : t ∈ S.times p v) :
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ x t = S.shoot p v t := by
  obtain ⟨x, w, h, hx, hw⟩ := ht
  exact Classical.epsilon_spec (p := fun q =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ x t = q)
    ⟨_, x, w, h, hx, hw, rfl⟩

private lemma vel_spec (ht : t ∈ S.times p v) :
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ w t = S.shootVel p v t := by
  obtain ⟨x, w, h, hx, hw⟩ := ht
  exact Classical.epsilon_spec (p := fun q =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ w t = q)
    ⟨_, x, w, h, hx, hw, rfl⟩

-- end internal

lemma time_mono (ht : t ∈ S.times p v) : uIcc 0 t ⊆ S.times p v := /-impl-/ by
  obtain ⟨x, w, h, hx, hw⟩ := ht
  exact fun s hs => ⟨x, w, h.mono (uIcc_subset_uIcc left_mem_uIcc hs), hx, hw⟩

lemma mem_of_time (ht : t ∈ S.times p v) : p ∈ S.pts := /-impl-/ by
  obtain ⟨x, w, h, rfl, _⟩ := ht
  exact h.maps left_mem_uIcc

lemma zero_mem_times : 0 ∈ S.times p v ↔ p ∈ S.pts := /-impl-/ by
  refine ⟨mem_of_time, fun hp => ⟨fun _ => p, fun _ => v, ?_, rfl, rfl⟩⟩
  rw [uIcc_self]
  exact .singleton hp

lemma shoot_zero (hp : p ∈ S.pts) (v : X 4) : S.shoot p v 0 = p := /-impl-/ by
  obtain ⟨_, _, _, hx, _, e⟩ := shoot_spec (v := v) (zero_mem_times.mpr hp)
  exact e.symm.trans hx

lemma shootVel_zero (hp : p ∈ S.pts) (v : X 4) : S.shootVel p v 0 = v := /-impl-/ by
  obtain ⟨_, _, _, _, hw, e⟩ := vel_spec (v := v) (zero_mem_times.mpr hp)
  exact e.symm.trans hw

lemma ordConnected_times : OrdConnected (S.times p v) := /-impl-/ by
  exact ordConnected_of_uIcc_subset_left fun _ => time_mono

lemma shoot_mem (ht : t ∈ S.times p v) : S.shoot p v t ∈ S.pts := /-impl-/ by
  obtain ⟨_, _, h, _, _, e⟩ := shoot_spec ht
  rw [← e]
  exact h.maps right_mem_uIcc

lemma times_zero (hp : p ∈ S.pts) : S.times p 0 = univ := /-impl-/ by
  exact eq_univ_of_forall fun _ => ⟨_, _, Geodesic.const hp, rfl, rfl⟩

-- begin internal

private lemma geo_mul (h : S.Geodesic x w (uIcc 0 (a*t))) :
    S.Geodesic (fun r => x (a*r)) (fun r => a • w (a*r)) (uIcc 0 t) := by
  refine h.comp (f := (a*·)) ?_ ?_
  · rw [mapsTo_iff_image_subset, image_const_mul_uIcc, mul_zero]
  · intro r _
    simpa using ((hasDerivAt_id' r).const_mul a).hasDerivWithinAt (s := uIcc 0 t)

private lemma time_mul (h : a*t ∈ S.times p v) : t ∈ S.times p (a • v) := by
  obtain ⟨x, w, h, rfl, rfl⟩ := h
  exact ⟨_, _, geo_mul h, by simp, by simp⟩

-- end internal

lemma times_smul : t ∈ S.times p (a • v) ↔ a*t ∈ S.times p v := /-impl-/ by
  refine ⟨fun h => ?_, time_mul⟩
  by_cases ha : a = 0
  · simpa [ha, zero_mem_times] using mem_of_time h
  rw [← inv_mul_cancel_left₀ ha t] at h
  simpa [ha] using time_mul h

lemma Geodesic.mem_times (h : S.Geodesic x w I) (hI : OrdConnected I)
    (hs : s ∈ I) (ht : t ∈ I) :
    t-s ∈ S.times (x s) (w s) := /-impl-/ by
  refine ⟨_, _, h.translate (s := s) ?_, by simp, by simp⟩
  rw [mapsTo_iff_image_subset, image_const_add_uIcc, add_zero, add_sub_cancel]
  exact hI.uIcc_subset hs ht

-- begin internal
/- Gluing a vector field characterized (at interior points) by a test on
curves. At boundary points there may be too few curves, so agreement on
overlaps is obtained by continuity. -/

section
variable {d : ℕ} {M : Atlas d} {k : ℕ∞} {q : M}

private structure Model (M : Atlas d) (k : ℕ∞) (P : (ℝ → M) → Set ℝ → ℝ → Prop)
    (c : Chart d M) (v : M → X d) : Prop where
  chart : M.IsChart (k+1) c
  reg : CNear k (c.vec v) c.box
  test (x : ℝ → M) (I : Set ℝ) (t : ℝ) (_ : t ∈ I) (_ : x t ∈ c.dom) :
    M.TangentAt x (v (x t)) I t ↔ P x I t

private lemma tang {i : ℕ∞} {c : Chart d M} {x : ℝ → M} {v : X d}
    (hM : M.Good k) (hc : M.IsChart i c) (ht : t ∈ I) (hp : x t ∈ c.dom) :
    M.TangentAt x v I t ↔
      (∀ᶠ r in 𝓝[I] t, x r ∈ c.dom) ∧
      HasDerivWithinAt (c.coord ∘ x) ((c.jac (x t)).mv v) I t :=
  ⟨fun h => ⟨h.tendsto (hc.dom_mem hp), h.in_chart hM hc ht hp⟩,
    fun h => TangentAt.of_chart hc ht h.1 h.2⟩

private lemma realize (hM : M.Good k) (hi : M.Interior q) (w : X d) :
    ∃ x, x 0 = q ∧ M.TangentAt x w univ 0 := by
  obtain ⟨c, hc, hp⟩ := hM.exists_chart hi.1
  let z := (c.jac q).mv w
  let f (r : ℝ) := c.coord q + r • z
  have init : c.pt (f 0) = q := by simpa [f] using hc.left hp
  have df : HasDerivAt f z 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add (c.coord q)
  have box : c.box ∈ 𝓝 (f 0) := by
    simpa [f] using mem_interior_iff_mem_nhds.mp ((hc.interior_iff hM hp).mp hi)
  have m : ∀ᶠ r in 𝓝 0, f r ∈ c.box := df.continuousAt box
  refine ⟨fun r => c.pt (f r), init, TangentAt.of_chart hc (mem_univ _) ?_ ?_⟩
  · rw [nhdsWithin_univ]
    exact m.mono fun _ hr => hc.inv_maps hr
  · rw [init]
    exact (df.congr_of_eventuallyEq (m.mono fun _ hr => hc.right hr)).hasDerivWithinAt

private lemma agree {P c b v v'}
    (hM : M.Good k) (a : Model M k P c v) (a' : Model M k P b v')
    (h : q ∈ c.dom) (h' : q ∈ b.dom) : v q = v' q := by
  have hc := a.chart
  have r := a.reg _ (hc.maps h)
  have r' := hc.vec_near a'.chart.toValid (hc.compat a'.chart hM) h h'
    (a'.reg _ (a'.chart.maps h'))
  apply mv_injective (hc.det _ h)
  rw [← hc.vec_coord h, ← hc.vec_coord h]
  refine tendsto_nhds_unique_of_frequently_eq
    ((r.continuousWithinAt (hc.maps h)).tendsto.comp (hc.coord_tendsto h))
    ((r'.continuousWithinAt (hc.maps h)).tendsto.comp (hc.coord_tendsto h)) ?_
  refine ((hM.frequently_interior (hc.mem h)).and_eventually
    ((eventually_mem_set.mpr (hc.dom_mem h)).and
      (eventually_mem_set.mpr (a'.chart.dom_mem h')))).mono ?_
  rintro p ⟨hi, hp, hp'⟩
  simp only [comp_apply, hc.vec_coord hp]
  congr 1
  obtain ⟨x, e, dx⟩ := realize hM hi (v p)
  subst p
  have t := (a.test _ _ _ (mem_univ _) hp).mp dx
  exact dx.unique ((a'.test _ _ _ (mem_univ _) hp').mpr t) hM (mem_univ _) uniqueDiffWithinAt_univ

private lemma model (P : (ℝ → M) → Set ℝ → ℝ → Prop) (hM : M.Good k)
    (h : ∀ p ∈ M.pts, ∃ c v, Model M k P c v ∧ p ∈ c.dom) :
    ∃ v, M.Vector k v ∧ ∀ x I t, t ∈ I → x t ∈ M.pts →
      (M.TangentAt x (v (x t)) I t ↔ P x I t) := by
  classical
  choose c w a m using h
  let v (p : M) := if hp : p ∈ M.pts then w p hp p else 0
  refine ⟨v, vector_of_local hM ?_, ?_⟩
  · intro p hp
    have hc := (a p hp).chart
    have h := m p hp
    refine ⟨_, hc, h, ((a p hp).reg _ (hc.maps h)).congr ?_⟩
    apply eventually_nhdsWithin_of_forall
    intro x hx
    have q := hc.pt_mem hx
    have e := agree hM (a _ q) (a p hp) (m _ q) (hc.inv_maps hx)
    simp only [Chart.vec, v, dite_eq_left q, e]
  · intro x I t ht hx
    rw [show v (x t) = _ from dite_eq_left hx]
    exact (a _ hx).test x I t ht (m _ hx)

end

/- Geodesic spray -/

private lemma d_append {x y : ℝ → X 4} {u v : X 4} :
    HasDerivWithinAt (fun s => (x s).append (y s)) (u.append v) I t ↔
      HasDerivWithinAt x u I t ∧ HasDerivWithinAt y v I t := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_add]
  simp only [X.append_left, X.append_right, ← hasDerivWithinAt_pi]

private def Test (S : ST) (z : ℝ → S.tan) (I : Set ℝ) (t : ℝ) : Prop :=
  S.TangentAt (fun s => (z s).base) (z t).vec I t ∧
  S.CovAt (fun s => (z s).base) (z t).vec (fun s => (z s).vec) 0 I t

private def rhs (G : X 4 → Mat 4) : X (4+4) → X (4+4) :=
  uncurry X.append ∘ Coord.spray G ∘ (fun y => (y.fst, y.snd))

private lemma rhs_reg {k : ℕ∞} {G : X 4 → Mat 4} (y : X (4+4))
    (h : MetricAt (k+1) G y.fst) : CAt k (rhs G) y := by
  have f : CAt k X.fst y := X.contDiff_fst.contDiffAt
  have s : CAt k X.snd y := X.contDiff_snd.contDiffAt
  exact X.contDiff_append.contDiffAt.comp y
    ((Coord.spray_reg (q := (y.fst, y.snd)) h).comp y (f.prodMk s))

private lemma test_equiv {z : ℝ → S.tan} {G : X 4 → Mat 4} {c : Chart 4 S}
    (hs : S.Regular 1) (hc : S.IsChart 2 c) (hg : c.RepMetric 1 S.g G)
    (ht : t ∈ I) (hp : (z t).base ∈ c.dom) :
    Test S z I t ↔
      (∀ᶠ r in 𝓝[I] t, (z r).base ∈ c.dom) ∧
      HasDerivWithinAt ((S.tanChart c).coord ∘ z) (rhs G ((S.tanChart c).coord (z t))) I t := by
  simp only [rhs, comp_def, tanChart_coord, X.fst_append, X.snd_append,
    Coord.spray, uncurry, d_append, ← and_assoc]
  unfold Test
  have e := tang (x := fun s => (z s).base) (v := (z t).vec) hs.good hc ht hp
  refine (and_congr_right ?_).trans (and_congr e Iff.rfl)
  intro dx
  rw [covAt_chart hs hc hg dx ht hp, mv_zero, Coord.CovAt, zero_sub]

private structure Spray (S : ST) (k : ℕ∞) (v : S.tan → X (4+4)) : Prop where
  dataFlow : S.tan.FlowData k v
  two : S.Good 2
  test (x : ℝ → S.tan) (I : Set ℝ) (t : ℝ) (_ : t ∈ I) (_ : x t ∈ S.tan.pts) :
    S.tan.TangentAt x (v (x t)) I t ↔ Test S x I t

private lemma spray {k : ℕ∞} (hs : S.Regular (k+1)) (hk : 1 ≤ k) :
    ∃ v, Spray S k v := by
  have h1 := hs.of_le (show 1 ≤ _ from one_le_step k)
  have h2 : S.Good 2 := h1.good
  have ht := (hs.good.tan (one_le_step k)).of_le (le_self_add (a := k) (b := 1))
  suffices h : ∀ p ∈ S.tan.pts, ∃ c v, Model S.tan k (Test S) c v ∧ p ∈ c.dom by
    obtain ⟨v, hv, e⟩ := model (Test S) ht h
    exact ⟨v, ⟨ht, hv, hk⟩, h2, e⟩
  intro z hz
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart (mem_tan.mp hz)
  have hg := hs.repMetric hc
  let G := c.repMetric (k+1) S.g
  let b := S.tanChart c
  have hb : S.tan.IsChart (k+1) b := hc.tan h2 (one_le_step k)
  let F (p : S.tan) := (b.jac p).inv.mv (rhs G (b.coord p))
  have f p (h : p ∈ b.dom) : (b.jac p).mv (F p) = rhs G (b.coord p) :=
    mv_inv_mv (hb.det _ h) _
  refine ⟨b, F, ⟨hb, ?_, ?_⟩, hp⟩
  · have r : COn k (rhs G) b.box := fun y hy => rhs_reg y (hg.metricAt hy)
    refine r.cNear.congr ?_
    intro y hy
    unfold Chart.vec
    rw [f _ (hb.inv_maps hy), hb.right hy]
  · intro x I t ht' hx
    have le := one_le_step k
    rw [test_equiv h1 (hc.of_le (by simpa only [one_add_one_eq_two] using add_le_add le (le_refl 1))) (hg.of_le le) ht' hx]
    rw [tang ht hb ht' hx, f _ hx]
    rfl

namespace Spray

variable {k : ℕ∞} {F : S.tan → X (4+4)}

private lemma sol (d : Spray S k F) (h : S.Geodesic x w I) :
    S.tan.Sol F (fun t => ⟨x t, w t⟩) I :=
  fun t ht => (d.test _ I t ht (h.maps ht)).mpr ⟨h.tangent t ht, h.parallel t ht⟩

private lemma geo (d : Spray S k F) {z : ℝ → S.tan} (h : S.tan.Sol F z I) :
    S.Geodesic (fun t => (z t).base) (fun t => (z t).vec) I := by
  have e (t) (ht : t ∈ I) := (d.test z I t ht (h.mem ht)).mp (h t ht)
  exact ⟨fun t ht => (e t ht).1, fun t ht => (e t ht).2⟩

private lemma times (d : Spray S k F) :
    t ∈ S.times p v ↔ S.tan.Flows F ⟨p, v⟩ t := by
  constructor
  · rintro ⟨x, w, h, rfl, rfl⟩
    exact ⟨_, d.sol h, rfl⟩
  · rintro ⟨z, h, e⟩
    exact ⟨_, _, d.geo h, congrArg TanPt.base e, congrArg TanPt.vec e⟩

private lemma eq (d : Spray S k F) (h : t ∈ S.times p v) :
    S.tan.flow F ⟨p, v⟩ t = S.shot ⟨p, v⟩ t := by
  have e {x w} (g : S.Geodesic x w (uIcc 0 t)) :
      S.tan.flow F ⟨x 0, w 0⟩ t = ⟨x t, w t⟩ := by
    simpa only [sub_zero] using
      d.dataFlow.flow_eq (d.sol g) ordConnected_uIcc left_mem_uIcc right_mem_uIcc
  apply TanPt.ext
  · obtain ⟨_, _, g, rfl, rfl, h⟩ := shoot_spec h
    exact (congrArg TanPt.base (e g)).trans h
  · obtain ⟨_, _, g, rfl, rfl, h⟩ := vel_spec h
    exact (congrArg TanPt.vec (e g)).trans h

private lemma interior (d : Spray S k F) (h : t ∈ S.times p v) :
    S.tan.Interior (S.tan.flow F ⟨p, v⟩ t) ↔ S.Interior (S.shoot p v t) := by
  rw [d.eq h, interior_tan_iff d.two]
  rfl

end Spray

-- end internal

/-! ## Maximal geodesics -/

lemma Geodesic.unique (h : S.Geodesic x w I) (g : S.Geodesic y w' I)
    (hS : S.Regular 2) (hI : OrdConnected I) (hs : s ∈ I)
    (hx : x s = y s) (hw : w s = w' s) :
    EqOn x y I ∧ EqOn w w' I := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  have e := d.dataFlow.unique (d.sol h) (d.sol g) hI hs (TanPt.ext hx hw)
  exact ⟨fun _ ht => congrArg TanPt.base (e ht), fun _ ht => congrArg TanPt.vec (e ht)⟩

lemma Geodesic.shoot (h : S.Geodesic x w I)
    (hS : S.Regular 2) (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    S.shoot (x s) (w s) (t-s) = x t := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  exact congrArg TanPt.base ((d.eq (h.mem_times hI hs ht)).symm.trans
    (d.dataFlow.flow_eq (d.sol h) hI hs ht))

lemma Geodesic.shootVel (h : S.Geodesic x w I)
    (hS : S.Regular 2) (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    S.shootVel (x s) (w s) (t-s) = w t := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  exact congrArg TanPt.vec ((d.eq (h.mem_times hI hs ht)).symm.trans
    (d.dataFlow.flow_eq (d.sol h) hI hs ht))

lemma Geodesic.eq_shoot (h : S.Geodesic x w I)
    (hS : S.Regular 2) (hI : OrdConnected I) (hs : 0 ∈ I) (hx : x 0 = p) (hw : w 0 = v) :
    I ⊆ S.times p v ∧ EqOn x (S.shoot p v) I ∧ EqOn w (S.shootVel p v) I := /-impl-/ by
  subst p v
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simpa using h.mem_times hI hs ht
  · simpa using (h.shoot hS hI hs ht).symm
  · simpa using (h.shootVel hS hI hs ht).symm

namespace Regular

variable (hS : S.Regular 2)
include hS

lemma geodesic_shoot (p : S) (v : X 4) :
    S.Geodesic (S.shoot p v) (S.shootVel p v) (S.times p v) := /-impl-/ by
  obtain ⟨F, d⟩ := spray hS le_rfl
  have h := d.geo (d.dataFlow.sol_flow (p := (⟨p, v⟩ : S.tan)))
  exact (h.mono (show S.times p v ⊆ _ from fun _ => d.times.mp)).congr
    (fun _ ht => congrArg TanPt.base (d.eq ht))
    (fun _ ht => congrArg TanPt.vec (d.eq ht))

lemma geodesic_to (ht : t ∈ S.times p v) :
    S.Geodesic (S.shoot p v) (S.shootVel p v) (uIcc 0 t) := /-impl-/
  (hS.geodesic_shoot p v).mono (time_mono ht)

lemma times_add (hs : s ∈ S.times p v) :
    s+t ∈ S.times p v ↔ t ∈ S.times (S.shoot p v s) (S.shootVel p v s) := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  rw [d.times, d.times, ← d.dataFlow.flows_add_iff (d.times.mp hs), d.eq hs]
  rfl

lemma shoot_add (hs : s ∈ S.times p v) (ht : s+t ∈ S.times p v) :
    S.shoot p v (s+t) = S.shoot (S.shoot p v s) (S.shootVel p v s) t := /-impl-/ by
  simpa using ((hS.geodesic_shoot p v).shoot hS ordConnected_times hs ht).symm

lemma shootVel_add (hs : s ∈ S.times p v) (ht : s+t ∈ S.times p v) :
    S.shootVel p v (s+t) = S.shootVel (S.shoot p v s) (S.shootVel p v s) t := /-impl-/ by
  simpa using ((hS.geodesic_shoot p v).shootVel hS ordConnected_times hs ht).symm

-- begin internal

private lemma shoot_mul (ht : a*t ∈ S.times p v) :
    S.shoot p (a • v) t = S.shoot p v (a*t) ∧
    S.shootVel p (a • v) t = a • S.shootVel p v (a*t) := by
  have h := geo_mul (hS.geodesic_to ht)
  have hp := mem_of_time ht
  obtain ⟨_, e, f⟩ := h.eq_shoot hS ordConnected_uIcc left_mem_uIcc (p := p) (v := a • v)
    (by simp [shoot_zero hp]) (by simp [shootVel_zero hp])
  exact ⟨(e right_mem_uIcc).symm, (f right_mem_uIcc).symm⟩

-- end internal

lemma shoot_smul (ht : a*t ∈ S.times p v) : S.shoot p (a • v) t = S.shoot p v (a*t) := /-impl-/
  (shoot_mul hS ht).1

lemma shootVel_smul (ht : a*t ∈ S.times p v) :
    S.shootVel p (a • v) t = a • S.shootVel p v (a*t) := /-impl-/
  (shoot_mul hS ht).2

lemma shoot_const (hp : p ∈ S.pts) (t : ℝ) : S.shoot p 0 t = p := /-impl-/ by
  simpa using (Geodesic.const hp).shoot hS ordConnected_univ (mem_univ 0) (mem_univ t)

lemma shootVel_const (hp : p ∈ S.pts) (t : ℝ) : S.shootVel p 0 t = 0 := /-impl-/ by
  simpa using (Geodesic.const hp).shootVel hS ordConnected_univ (mem_univ 0) (mem_univ t)

lemma exp_zero (hp : p ∈ S.pts) : S.exp p 0 = p := /-impl-/
  hS.shoot_const hp 1

lemma exp_smul (ht : t ∈ S.times p v) :
    S.exp p (t • v) = S.shoot p v t := /-impl-/ by
  simpa [exp] using hS.shoot_smul (a := t) (t := 1) (by simpa using ht)

lemma times_mem (ht : t ∈ S.times p v) (hi : S.Interior (S.shoot p v t)) :
    S.times p v ∈ 𝓝 t := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  have h := d.dataFlow.eventually_flows_end (d.times.mp ht) ((d.interior ht).mpr hi)
  exact h.mono fun _ h => d.times.mpr h

lemma isOpen_times (ho : S.Open) : IsOpen (S.times p v) := /-impl-/ by
  exact isOpen_iff_mem_nhds.mpr fun t ht => hS.times_mem ht (ho.interior hS.good (shoot_mem ht))

end Regular

/-! ## Segments staying in the interior -/

namespace Shot

lemma start (h : S.Shot p v t) : S.Interior p := /-impl-/ by
  simpa only [shoot_zero (mem_of_time h.time)] using h.interior 0 left_mem_uIcc

lemma finish (h : S.Shot p v t) : S.Interior (S.shoot p v t) := /-impl-/
  h.interior t right_mem_uIcc

lemma mono (h : S.Shot p v t) (hs : s ∈ uIcc 0 t) : S.Shot p v s := /-impl-/ by
  exact ⟨time_mono h.time hs, fun _ hu => h.interior _ (uIcc_subset_uIcc left_mem_uIcc hs hu)⟩

lemma zero (hp : S.Interior p) (v : X 4) : S.Shot p v 0 := /-impl-/ by
  refine ⟨zero_mem_times.mpr hp.1, ?_⟩
  simpa [shoot_zero hp.1]

lemma const (hS : S.Regular 2) (hp : S.Interior p) (t : ℝ) : S.Shot p 0 t := /-impl-/ by
  exact ⟨by rw [times_zero hp.1]; trivial,
    fun _ _ => by rw [hS.shoot_const hp.1]; exact hp⟩

lemma of_open (hS : S.Regular 2) (ho : S.Open) (ht : t ∈ S.times p v) : S.Shot p v t := /-impl-/ by
  exact ⟨ht, fun _ hu => ho.interior hS.good (shoot_mem (time_mono ht hu))⟩

-- begin internal

private lemma char {k : ℕ∞} {F : S.tan → X (4+4)} (d : Spray S k F) :
    S.Shot p v t ↔
      S.tan.Flows F ⟨p, v⟩ t ∧ ∀ r ∈ uIcc 0 t, S.tan.Interior (S.tan.flow F ⟨p, v⟩ r) := by
  rw [← d.times]
  exact ⟨fun h => ⟨h.time, fun r hr => (d.interior (time_mono h.time hr)).mpr (h.interior r hr)⟩,
    fun h => ⟨h.1, fun r hr => (d.interior (time_mono h.1 hr)).mp (h.2 r hr)⟩⟩

-- end internal

lemma eventually (h : S.Shot p v t) (hS : S.Regular 2) :
    ∀ᶠ q : S.tan × ℝ in 𝓝 (⟨p, v⟩, t), S.Shot q.1.base q.1.vec q.2 := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS le_rfl
  obtain ⟨ht, hi⟩ := (char d).mp h
  have e := d.dataFlow.eventually_interior ht hi
  rw [d.two.tan_open_pts.nhdsWithin_eq ht.start, ← nhds_prod_eq] at e
  exact e.mono fun _ g => (char d).mpr g

lemma mapAt (h : S.Shot p v t) {k : ℕ∞} (hS : S.Regular (k+1)) (hk : 1 ≤ k) :
    (S.tan.prod (Atlas.real univ)).MapAt S.tan k (fun q => S.shot q.1 q.2)
      (⟨p, v⟩, t) := /-impl-/ by
  obtain ⟨_, d⟩ := spray hS hk
  obtain ⟨ht, hi⟩ := (char d).mp h
  refine (d.dataFlow.mapAt_flow ht hi).congr (d.dataFlow.good.prod ?_) ⟨ht.start, trivial⟩ ?_
  · exact good_real (by simp [Thick])
  · refine (h.eventually (hS.of_le (by simpa only [one_add_one_eq_two] using add_le_add hk (le_refl 1)))).filter_mono nhdsWithin_le_nhds |>.mono ?_
    exact fun _ g => (d.eq g.time).symm

lemma cont (h : S.Shot p v t) (hS : S.Regular 2) :
    ContinuousAt (fun q : S.tan × ℝ => S.shot q.1 q.2) (⟨p, v⟩, t) := /-impl-/ by
  have hm := (h.mapAt (k := 1) hS le_rfl).cont
  apply hm.continuousAt
  exact prod_mem_nhds
    (((hS.of_le (by decide : (1 : ℕ∞) ≤ 2)).good.tan_open_pts).mem_nhds h.start.1)
    univ_mem

lemma cont_base (h : S.Shot p v t) (hS : S.Regular 2) :
    ContinuousAt (fun q : S.tan × ℝ => S.shoot q.1.base q.1.vec q.2) (⟨p, v⟩, t) := /-impl-/ by
  have h2 : S.Good 2 := (hS.of_le (by decide : (1 : ℕ∞) ≤ 2)).good
  obtain ⟨_, hc, hp⟩ := h2.exists_chart h.finish.1
  exact ((tendsto_tan_iff h2 hc hp).mp (h.cont hS)).1.mono_right nhdsWithin_le_nhds

end Shot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
