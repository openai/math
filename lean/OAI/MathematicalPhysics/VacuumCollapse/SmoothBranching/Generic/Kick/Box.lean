module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SitePortTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Privacy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Criterion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Private probe geometry

Supply PrivacyAPI. Three stages:

* Avoiding incidence: residual choices missing curves and label grazes.
* Echo misses: handle tails for uniformity, also getting quiet neighborhoods.
* Sliding vertices for private poses: put the geometry into the format
  for requesting actual narrow probes.

`Box` carries the data of an arena request and geometry. All is ordinary
except for some sequential arguments using the hyper extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

/-!
## Firing in private: avoiding incidence

Cd2, Hc3.3. At generic times in the window the point misses bridges,
observation fibers and self echoes. From such a point, generic beams miss
these curves away from that point: cone immersion suffices to avoid curves,
by dimension. Similarly for coincidences of asymptotic labels. We don't
yet address uniformity at infinity.

`Box.start`: combine the choices via residual sets, also using the
fat-filter regularity criterion for the dimension argument (`avoid_curve`).
`Box.peers`: label separation within beat pairs, in small sky caps.
-/

section

open Geometry Cal Bichar Set Filter Topology Function
open scoped Matrix ContDiff

/-- Data of a firing request. -/
structure Box [SiteCore] where
  e : Env
  s : Site
  G : Gallery
  c : Course
  head : Header e.farm (cap true) s.shell
  dag : Hb.DAG e.circuit s.P Sector.R s.i s.shell.sheet s.program.bridge
  grand : Grand e true s G
  good : c.Good e s G

namespace Box

lemma residual_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f g : X → Y) :
    ∀ᵇ x, (∀ᶠ y in 𝓝 x, ContinuousAt f y) → (∀ᶠ y in 𝓝 x, ContinuousAt g y) →
      f x = g x → f =ᶠ[𝓝 x] g := by
  let s := {y | f y = g y}
  have h : IsNowhereDense (frontier (closure s)) := by
    rw [IsNowhereDense, isClosed_frontier.closure_eq, interior_frontier isClosed_closure]
  filter_upwards [h.isMeagre] with x hx hf hg he
  have hm : x ∈ interior (closure s) := by
    by_contra hn
    exact hx ⟨subset_closure (subset_closure (show x ∈ s from he)), hn⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hm, hf, hg] with y hy hf hg
  have freq := mem_closure_iff_frequently.mp hy
  exact (show (f y, g y) ∈ diagonal Y from
    isClosed_diagonal.mem_of_frequently_of_tendsto (f := fun z => (f z, g z))
      freq (hf.prodMk_nhds hg))

lemma position {g : Met} {s e t} (h : Lives g s e t) :
    HasDerivAt (fun r => (ray g s e r).1)
      (Bichar.vel (g (tx t (ray g s e t).1)) (ray g s e t).2) t := h.deriv.fst

lemma residual_time (g : Met) {a} (ha : Periodic g (tx a 0))
    (s : ℝ) (e : Phase) (u : ℝ) (z : Phase) :
    ∀ᵇ t, Lives g s e t → Lives g u z (t+a) →
      (ray g s e t).1 = (ray g u z (t+a)).1 →
      pRay g s e t = pRay g u z (t+a) := by
  filter_upwards [residual_eq (fun t => (ray g s e t).1)
    (fun t => (ray g u z (t+a)).1)] with t h ht hu he
  have agree := h (ht.eventually_end.mono fun _ hr => (position hr).continuousAt)
    (((tendsto_id.add_const a).eventually hu.eventually_end).mono fun r hr =>
      ((position hr).comp_add_const r a).continuousAt) he
  have eq : Bichar.vel (g (tx t _)) (ray g s e t).2 =
      Bichar.vel (g (tx (t+a) _)) (ray g u z (t+a)).2 :=
    ((position ht).congr_of_eventuallyEq agree.symm).unique ((position hu).comp_add_const _ _)
  refine Prod.ext he ((vel_eq_iff ht.finish.1.sliced ht.finish.2 hu.finish.2).mp ?_)
  have hg := ha (tx t (ray g s e t).1)
  rw [← tx_add, add_zero] at hg
  rw [← he, hg] at eq
  exact eq

private lemma large_slice
    {A B E W : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : E × A → W} {p : E} {u : A}
    (hf : FatAt (fun x a => F (x, a) = 0) p u) (hd : ContDiffAt ℝ 1 F (p, u))
    {s : B →ₗ[ℝ] E} (dim : Module.finrank ℝ A < Module.finrank ℝ B) :
    ((fderiv ℝ (fun q => F (q, u)) p).toLinearMap.comp s).ker ≠ ⊥ := by
  obtain ⟨I, l, _, x, a, hx, hr, ha, he⟩ := hf
  intro hk
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let r := R.toContinuousLinearMap
  refine regular (ι := .id ℝ E) surjective_id dim
    (r.contDiff.contDiffAt.comp (p, u) hd) hx ha hr ?_ ?_
  · exact he.mono fun _ h => (congrArg r h).trans (map_zero _)
  intro v
  have h := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have hd' := (h.comp (f := fun q => (q, u)) p
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const u p))).fderiv
  have hv : r (fderiv ℝ (F ∘ (fun q => (q, u))) p (s v)) = v := LinearMap.congr_fun hR v
  refine ⟨(s v, 0), ?_⟩
  change fderiv ℝ (r ∘ F) (p, u) (s v, 0) = v
  rw [(r.hasFDerivAt.comp (p, u) h).fderiv]
  rw [hd'] at hv
  exact hv

/-- A curve won't incidentally cut generically aimed rays if sky-angle
motion gives at least two independent displacements in the equations. -/
lemma avoid_curve (F : V 3 × ℝ → V 3) :
    ∀ᵇ p, ∀ u, ContDiffAt ℝ 1 F (p, u) → F (p, u) = 0 →
      ∃ v ≠ 0, p ⬝ᵥ v = 0 ∧ fderiv ℝ (fun q => F (q, u)) p v = 0 := by
  filter_upwards [residual_fat (fun p u => F (p, u) = 0)] with p hp u hd hz
  let D := (fderiv ℝ (fun q => F (q, u)) p).toLinearMap
  let L := (dotProductB p).toLinearMap
  have dim : Module.finrank ℝ ℝ < Module.finrank ℝ L.ker := by
    have e := L.finrank_range_add_finrank_ker
    have i := L.range.finrank_le
    rw [Module.finrank_self] at *
    simp at e
    omega
  by_contra! hn
  have hk : (D.comp L.ker.subtype).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => Subtype.ext ?_
    exact not_ne_iff.mp fun e => hn v e v.property hv
  exact large_slice (hp u hz) hd dim hk

variable [SiteCore] (b : Box)

abbrev g := b.s.i
abbrev S := b.s.shell
abbrev H := b.S.sheet
abbrev nodes := b.e.circuit.nodes
abbrev bridge := b.s.program.bridgePoint b.g
abbrev period := b.s.P
abbrev arc := b.c.point b.g
abbrev span := uIcc b.c.A b.c.B
abbrev reach (w : V 4 × V 3) := ReachI b.S w.1 w.2
abbrev beam (w : V 4 × V 3) := Beam b.e.farm b.S w.1 w.2
abbrev d (k : ℤ) := (k : ℝ) * b.period
abbrev step (k : ℤ) : V 4 := tx (b.d k) 0

lemma per (k : ℤ) : Periodic b.g (b.step k) := by
  have he : b.step k = k • tx b.period 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
  rw [he]
  exact b.dag.per.zsmul k

lemma span_mem {t} (ht : t ∈ b.c.J) : t ∈ b.span :=
  Ioo_subset_Icc_self (b.good.sub ht)

lemma beam_of {w} (hw : w ∈ b.G) : b.beam w :=
  b.grand.beam (subset_closure hw)

@[simp] lemma arc_time (t) : b.arc t 0 = t := tx_zero ..

abbrev duo := (residual ℝ).curry (residual (V 3))

lemma vision [BeamAPI] {w} (hw : w ∈ b.G) : VisionI b.e.farm b.S w.1 w.2 :=
  b.head.beams.visionI (b.beam_of hw).sight

omit [SiteCore] in
lemma vert {E X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X × E → Y} {f' : X × E →L[ℝ] Y} {x p} (h : HasFDerivAt f f' (x, p)) (a : Y) (v : E) :
    fderiv ℝ (fun q => f (x, q) - a) p v = f' (0, v) :=
  DFunLike.congr_fun ((h.comp (f := fun q => (x, q)) p
    ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))).sub_const a).fderiv v

lemma straight [BeamAPI] (a : ℝ) (z : Phase) :
    ∀ᶠ w in duo, ∀ (k : ℤ), w.1 ∈ b.c.J → (b.arc w.1, w.2) ∈ b.G →
      ∀ u, Lives b.g a z u →
      b.reach (b.arc w.1, w.2) (tx u (ray b.g a z u).1 + b.step k) →
      u = w.1 + b.d (-k) ∧ b.c.path b.g w.1 = pRay b.g a z u := by
  refine eventually_countable_forall.mpr fun k => eventually_curry_iff.mpr ?_
  filter_upwards [residual_time b.g (b.per (-k)) b.c.A b.c.z a z] with t ht
  let x := sp (b.arc t)
  let s := b.arc t 0
  let F (w : V 3 × ℝ) := (ray b.g s (x, w.1) (w.2 + b.d k)).1 - (ray b.g a z w.2).1
  filter_upwards [avoid_curve F] with p hp hj hg u hu hr
  rw [step, ← tx_add, add_zero] at hr
  have through := hr.through
  have pos := hr.pos
  rw [tx_zero] at through pos
  rw [sp_tx] at pos
  have h : Lives b.g s (x, p) (u + b.d k) := through.lives
  have ht' : u + b.d k = s := by
    by_contra hn
    have cd : ContDiffAt ℝ 1 F (p, u) :=
      (h.cd1.comp (f := fun w : V 3 × ℝ => (s, (x, w.1), w.2 + b.d k)) (p, u)
        (contDiffAt_const.prodMk ((contDiffAt_const.prodMk contDiffAt_fst).prodMk
          (contDiffAt_snd.add contDiffAt_const)))).fst.sub
        (hu.cd1.comp (f := fun w : V 3 × ℝ => (a, z, w.2)) (p, u)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst
    obtain ⟨v, ne, pv, e⟩ := hp u cd (sub_eq_zero.mpr pos)
    apply ne
    apply (b.vision hg).lens through hn v pv
    exact (vert (phaseD_deriv h.cd1).fst (ray b.g a z u).1 v).symm.trans e
  have same := congrArg sp (hr.unique (b.vision hg).start (by rwa [tx_zero]))
  have hu' : u = t + b.d (-k) := by
    rw [show b.d (-k) = -b.d k by simp [d], ← sub_eq_add_neg, eq_sub_iff_add_eq, ht']
    exact b.arc_time t
  subst u
  refine ⟨rfl, ht (b.good.lives.sub (b.span_mem hj)) hu ?_⟩
  simpa only [arc, Course.point, sp_tx] using! same.symm

def Misses (w : V 4 × V 3) (y : V 4) : Prop :=
  ∀ k, ¬ b.reach w (y + b.step k)

lemma bridge_periodic [Hb.EndAPI] {n} (hn : n ∈ b.nodes) (k : ℤ) :
    Periodic (pRay b.g 0 (b.s.program.bridge n)) (b.d k) := by
  rw [d, ← zsmul_eq_mul]
  exact (b.dag.closedRay hn).periodic_pRay.zsmul k

structure Clean (t : ℝ) (p : V 3) : Prop where
  fibers (f) : f ∈ b.c.fibers → ∀ u ∈ f.times, b.Misses (b.arc t, p) (f.point b.g u)
  bridges (n) : n ∈ b.nodes → ∀ u, b.Misses (b.arc t, p) (b.bridge n u)
  slab (u) (hu : u ∈ b.span) (k) :
    b.reach (b.arc t, p) (b.arc u + b.step k) → k = 0 ∧ u = t

lemma clean [BeamAPI] [Hb.EndAPI] :
    ∀ᵇ t, ∀ᵇ p, t ∈ b.c.J → (b.arc t, p) ∈ b.G → b.Clean t p := by
  suffices ∀ᶠ w in duo, w.1 ∈ b.c.J → (b.arc w.1, w.2) ∈ b.G → b.Clean w.1 w.2 from
    eventually_curry_iff.mp this
  filter_upwards [b.straight b.c.A b.c.z,
    (Finset.eventually_all b.c.fibers).mpr (fun f _ => b.straight f.t f.z),
    (Finset.eventually_all b.nodes).mpr (fun n _ => b.straight 0 (b.s.program.bridge n))]
      with w hs hf hb hj hg
  refine ⟨?_, ?_, ?_⟩
  · intro f hm u hu k hr
    obtain ⟨rfl, eq⟩ := hf f hm k hj hg u ((b.good.fibers f hm).lives u hu) hr
    exact b.good.different _ hj f hm (-k) hu eq
  · intro n hn u k hr
    obtain ⟨rfl, eq⟩ := hb n hn k hj hg u ((b.dag.closedRay hn).complete u) hr
    exact b.good.bridge _ hj n hn (eq.trans (b.bridge_periodic hn _ _))
  · intro u hu k hr
    obtain ⟨rfl, eq⟩ := hs k hj hg u (b.good.lives.sub hu) hr
    by_cases hk : k = 0
    · exact ⟨hk, by simp [hk, d]⟩
    · exact (b.good.self _ hj (-k) (neg_ne_zero.mpr hk) hu eq).elim

/-! ### Asymptotic labels -/

abbrev label (w : V 4 × V 3) := b.H.label b.g (w.1 0) (sp w.1, w.2)
abbrev labelAt (w : V 4 × V 3) := b.H.labelAt b.g (w.1 0) (sp w.1, w.2)

variable [HeaderFace]
lemma labeling : b.H.Labeling b.g b.period b.S.κ :=
  b.head.setting.labeling b.head.gentle

section
variable [BeamAPI] [Sheet.LabelAPI]

lemma label_cd {z p} (h : (z, p) ∈ b.G) :
    ContDiffAt ℝ 1 (b.H.label b.g (z 0)) (sp z, p) :=
  (b.labeling.label_cd (b.vision h).approaches).comp (f := fun x => (z 0, x)) _
    (contDiffAt_const.prodMk contDiffAt_id)

lemma label_here {w} (h : w ∈ b.G) : b.labelAt w (w.1 0) = b.label w := by
  have ha := (b.vision h).approaches
  simpa only [ray_self] using! (b.labeling.label_ray ha (ha.lives _ le_rfl)).symm

omit [SiteCore] [HeaderFace] [BeamAPI] [Sheet.LabelAPI] in
lemma local_inj {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : E → Y} {L : E →L[ℝ] Y} {x}
    (hf : HasStrictFDerivAt f L x) (hi : ∀ v, L v = 0 → v = 0) :
    ∃ S ∈ 𝓝 x, InjOn f S := by
  obtain ⟨D, hD⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr hi)
  have h : HasStrictFDerivAt (D ∘ f) (D.toContinuousLinearMap.comp L) x :=
    D.toContinuousLinearMap.hasStrictFDerivAt.comp x hf
  obtain ⟨s, hs, t, ht, e⟩ := mem_nhds_prod_iff.mp (h.isLittleO.def (show 0 < 1/2 by norm_num))
  refine ⟨s ∩ t, inter_mem hs ht, fun y hy z hz eq => ?_⟩
  have m : ‖D (f y) - D (f z) - (D.comp L.toLinearMap) (y-z)‖ ≤ 1/2 * ‖y-z‖ :=
    e (a := (y, z)) ⟨hy.1, hz.2⟩
  rw [eq, sub_self, zero_sub, norm_neg, hD, LinearMap.id_apply] at m
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [m]))

lemma local_dir {z p} (h : (z, p) ∈ b.G) :
    ∀ᶠ q in 𝓝 (p, p), b.label (z, q.1) = b.label (z, q.2) → dir q.1 = dir q.2 := by
  let L := dotProductB p
  obtain ⟨S, hS, inj⟩ := local_inj (L.hasStrictFDerivAt.prodMk
    (((b.label_cd h).hasStrictFDerivAt one_ne_zero).comp (f := fun q => (sp z, q)) p
      ((hasStrictFDerivAt_const _ p).prodMk (hasStrictFDerivAt_id p))))
    (fun v he => (b.vision h).rank v (congrArg Prod.fst he) (congrArg Prod.snd he))
  have hp : L p ≠ 0 := fun hh => (b.beam_of h).sight.ne (dotProduct_self_eq_zero.mp hh)
  have t1 := continuous_fst.tendsto (p, p)
  have t2 := continuous_snd.tendsto (p, p)
  have h1 := L.continuous.continuousAt (x := p)
  have ht : Tendsto (fun q => L q.2 / L q.1) (𝓝 (p, p)) (𝓝 1) := by
    rw [← div_self hp]
    exact (h1.tendsto.comp t2).div (h1.tendsto.comp t1) hp
  have hs : Tendsto (fun q => (L q.2 / L q.1) • q.1) (𝓝 (p, p)) (𝓝 p) :=
    by simpa only [one_smul] using ht.smul t1
  filter_upwards [t1.eventually (h1.eventually_ne hp),
    ht.eventually (lt_mem_nhds zero_lt_one), hs hS, t2 hS]
    with q hq hr h1 h2 he
  rw [← dir_smul hr q.1]
  refine congrArg dir (inj h1 h2 (Prod.ext ?_ ?_))
  · exact (map_smul L _ _).trans (div_mul_cancel₀ _ hq)
  · exact (b.H.label_rescale b.g _ (sp z, q.1) hr).trans he

variable [HeaderWeak] [PortAPI]

lemma avoid_label (z : V 4) (w : V 4 × V 3) :
    ∀ᵇ p, ∀ k, (z, p) ∈ b.G → ¬ Grazes b.S (z, p) w k := by
  refine eventually_countable_forall.mpr fun k => ?_
  let y := b.labelAt w (z 0 + b.d k)
  filter_upwards [avoid_curve (fun q => b.label (z, q.1) - y)] with p hp h gr
  have eq : b.labelAt (z, p) (z 0) = y := (b.head.grazing.iff _ _ _ _).mp gr
  have e : b.label (z, p) - y = 0 := sub_eq_zero.mpr ((b.label_here h).symm.trans eq)
  obtain ⟨v, ne, pv, hv⟩ := hp 0 (((b.label_cd h).comp
    (f := fun q : V 3 × ℝ => (sp z, q.1)) (p, 0)
    (contDiffAt_const.prodMk contDiffAt_fst)).sub contDiffAt_const) e
  exact ne ((b.vision h).rank v pv
    ((vert ((b.label_cd h).differentiableAt one_ne_zero).hasFDerivAt y v).symm.trans hv))

lemma peers {z p} (h : (z, p) ∈ b.G) :
    ∀ᶠ q in 𝓝 (p, p), dir q.1 ≠ dir q.2 →
      Separated (cap true) b.S z q.1 z q.2 ∧
      ∀ k, ¬ Grazes b.S (z, q.1) (z, q.2) k := by
  have m := b.beam_of h
  obtain ⟨U, hU, sep⟩ := b.head.separated_nhds m (b.grand.clear (subset_closure h))
  obtain ⟨N, A, hA, B, hB, j⟩ := b.head.joints (a₀ := (z, p)) (b₀ := (z, p))
    (I := fun _ => univ) (U := fun _ => univ) m m (by simp) (by simp)
  have t1 := (tendsto_const_nhds (x := z)).prodMk_nhds (continuous_fst.tendsto (p, p))
  have t2 := (tendsto_const_nhds (x := z)).prodMk_nhds (continuous_snd.tendsto (p, p))
  have hg := b.grand.op.mem_nhds h
  filter_upwards [t1 hg, t2 hg, t1 hU, t2 hU, t1 hA, t2 hB, b.local_dir h] with
    q g1 g2 u1 u2 a d loc ne
  have m1 := (b.beam_of g1).sight
  have m2 := (b.beam_of g2).sight
  refine ⟨sep _ u1 _ u2 m1 m2, fun k gr => ?_⟩
  have e : k = 0 := b.head.grazing.self m ((j _ a _ d m1 m2).grazes gr).2
  subst k
  apply ne
  apply loc
  rw [← b.label_here g1, ← b.label_here g2]
  simpa using! (b.head.grazing.iff _ _ _ (z 0)).mp gr

end

def Tail (f : Fiber) (w : V 4 × V 3) : Prop :=
  BddBelow f.times ∨
    (∃ n ∈ b.nodes, Hb.EndsAt b.g .unstable (b.s.program.bridge n) f.t f.z) ∨
    (∃ a, b.beam a ∧ (∀ t ∈ f.times, b.reach a (f.point b.g t)) ∧
      ∀ k, ¬ Grazes b.S w a k)

def okay (t : ℝ) : Set (V 3) :=
  {p | (b.arc t, p) ∈ b.G ∧ 0 < b.c.rate b.g t p}

structure Start (t : ℝ) (p : V 3) : Prop extends Clean b t p where
  mem : t ∈ b.c.J
  ok : p ∈ interior (b.okay t)
  tail (f) : f ∈ b.c.fibers → b.Tail f (b.arc t, p)

omit [HeaderFace] in
lemma Start.gallery {b : Box} {t p} (h : b.Start t p) : (b.arc t, p) ∈ b.G :=
  (interior_subset h.ok).1

variable [BeamAPI] [Sheet.LabelAPI] [HeaderWeak] [PortAPI]

lemma tail (z : V 4) :
    ∀ᵇ p, ∀ f ∈ b.c.fibers, (z, p) ∈ b.G → b.Tail f (z, p) := by
  refine (Finset.eventually_all _).mpr fun f hf => ?_
  rcases (b.good.fibers f hf).past with h | h | ⟨v, q, m, e⟩
  · exact Eventually.of_forall fun _ _ => .inl h
  · exact Eventually.of_forall fun _ _ => .inr (.inl h)
  filter_upwards [b.avoid_label z (v, q)] with p h hg
  exact .inr (.inr ⟨(v, q), m, e, fun k => h k hg⟩)

lemma start [Hb.EndAPI] : ∃ t p, b.Start t p := by
  obtain ⟨t, ht, h⟩ :=
    (dense_of_mem_residual b.clean).inter_open_nonempty _ b.good.op b.good.ne
  let U := {p | (b.arc t, p) ∈ b.G}
  have hu : (interior U).Nonempty := by
    have o : IsOpen U := b.grand.op.preimage (continuous_const.prodMk continuous_id)
    rw [o.interior_eq]
    exact b.good.port t ht
  have f := (b.good.lives.sub (b.span_mem ht)).finish
  have ne : (b.c.path b.g t).2 ≠ 0 := dir_eq_zero.not.mpr f.2
  have ok : (interior (b.okay t)).Nonempty :=
    interior_skyRate_pos f.1.sliced ne hu
  obtain ⟨p, hp, m, n⟩ := (dense_of_mem_residual (Eventually.and h (b.tail (b.arc t))))
    |>.inter_open_nonempty _ isOpen_interior ok
  have g := (interior_subset hp).1
  exact ⟨t, p, m ht g, ht, hp, fun f hf => n f hf g⟩

end Box
end

/-!
## Echo misses

Upper semicontinuity of beam incidence modulo echo: either the limiting
point is on the limiting beam modulo echo, or it is red and the points
converging to it have a special approach (gap vanishes faster than offset).
Consequently on a finite observed ray flight — even crossing red — if
the beam misses the flight it does so stably.
-/

section
namespace Box
open Ultra.Extensions

open Cal Geometry Bichar Ultra Set Filter Topology Function

variable [SiteCore] (b : Box)

lemma step_zsmul (k : ℤ) : b.step k = k • tx b.period 0 := by
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]

lemma step_add (i j : ℤ) : b.step (i+j) = b.step i + b.step j := by
  rw [b.step_zsmul, b.step_zsmul, b.step_zsmul, add_smul]

lemma time_step (x : V 4) (k) : (x + b.step k) 0 = x 0 + b.d k := by
  rw [Pi.add_apply, step, tx_zero]

lemma d_eq (k : ℤ) : b.d k = k • b.period := (zsmul_eq_mul _ _).symm

lemma gap_periodic (k : ℤ) : Periodic b.H.gap (b.step k) := by
  have h := b.H.shift_gap b.period
  rw [b.dag.setting.periodic.sheet] at h
  rw [step_zsmul]
  exact Periodic.zsmul (fun x => (congrFun h x).symm) k

lemma phase_periodic (k : ℤ) (x) : Periodic (fun t => b.H.phase t x) (b.d k) := by
  rw [d_eq]
  exact Periodic.zsmul (fun t => b.dag.setting.periodic.phase_period t x) k

private lemma reach_limit {w : Hy (V 4 × V 3)} {y : Hy (V 4)} {w₀ y₀}
    (hw : Near (𝓝 w₀) w) (hy : Near (𝓝 y₀) y) (hne : w₀.2 ≠ 0) (h : Ev (b.reach w y)) :
    b.reach w₀ y₀ := by
  have ht := hw.fst.map_nhds (continuous_apply 0).continuousAt
  have he := (hw.fst.map_nhds continuous_sp.continuousAt).prodMk hw.snd
  have hu := hy.map_nhds (continuous_apply 0).continuousAt
  obtain ⟨a, ha⟩ := exists_lt (min (w₀.1 0) (y₀ 0))
  obtain ⟨d, hd⟩ := exists_gt (max (w₀.1 0) (y₀ 0))
  let K := (txCLE 3) '' (Icc a d ×ˢ {x | rad x ≤ Sector.R})
  have kc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have kr : K ⊆ shell 0 Sector.R := by
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    change rad (sp (tx t x)) ∈ Icc _ _
    rw [sp_tx]
    exact ⟨rad_nonneg _, hx⟩
  let U := {x | Regular b.g x}
  have ko : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ => Regular.eventually
  have ku : K ⊆ U := fun x hx => b.dag.setting.setup.reg _ ⟨trivial, kr hx⟩
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hd
  have ev : Ev (Through b.g K (w.1 0) (sp w.1, w.2) (y 0)) := by
    filter_upwards [h, ht.mem (Icc_mem_nhds ha.1 hd.1), hu.mem (Icc_mem_nhds ha.2 hd.2)]
      with i r t u
    refine ⟨r.through.lives, fun v hv => ⟨(_, _), ⟨uIcc_subset_Icc t u hv, ?_⟩, rfl⟩⟩
    simpa only [sp_tx] using! (r.through.mem v hv).2
  have m := (lite_self ko (fun _ hz => hz)).through_compact kc ku
    ht.tendsto he.tendsto hu.tendsto hne ev.frequently
  have near := (ht.prodMk (he.prodMk hu)).map_nhds m.lives.cd1.continuousAt
  exact ⟨m.mono kr, near.fst.unique
    ((hy.map_nhds continuous_sp.continuousAt).congr (h.mono fun r => r.pos.symm))⟩

omit [SiteCore] in
lemma tri {A : Type} [LinearOrder A] [TopologicalSpace A] [CompactIccSpace A]
    (x : Hy A) :
    Near atTop x ∨ Near atBot x ∨ ∃ a, Near (𝓝 a) x := by
  have top : (Near atTop x) ↔ ∀ a, Ev (a ≤ x) := near_atTop
  have bot : (Near atBot x) ↔ ∀ a, Ev (x ≤ a) := tendsto_atBot
  rw [top, bot]
  refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => ?_
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨l, hl⟩ := not_forall.mp k
  have e : Ev (x ∈ Icc l u) := by
    filter_upwards [ev_not.mpr hl, ev_not.mpr hu] with i a b
    exact ⟨le_of_not_ge a, le_of_not_ge b⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_near e
  exact ⟨a, ha⟩

lemma valid : b.H.Valid b.g := b.dag.setting.valid

def offset (x : V 4) := sp x - (b.S.red (x 0)).1

lemma red_gap (t) : b.H.gap (b.S.redPoint t) = 0 :=
  b.valid.gap_pt t _

variable [HeaderFace]

lemma red_periodic (k : ℤ) : Periodic b.S.red (b.d k) := by
  intro t
  unfold Shell.red
  have s : Periodic b.S.src (b.d k) := b.d_eq k ▸ b.head.periodic_src.zsmul k
  rw [s]
  exact b.phase_periodic k _ t

lemma offset_periodic (k : ℤ) : Periodic b.offset (b.step k) := by
  intro x
  rw [offset, time_step, b.red_periodic, sp_add, step, sp_tx, add_zero, offset]

lemma diff_red (t) : DifferentiableAt ℝ (fun r => (b.S.red r).1) t := by
  have h := (position (b.head.lives_red 0 t)).differentiableAt
  have e : (fun r => (b.S.red r).1) = fun r => (ray b.g 0 (b.S.red 0) r).1 :=
    funext fun r => (congrArg Prod.fst (b.head.pRay_red 0 r).symm).trans rfl
  rwa [e]

structure Red (y₀ : V 4) (y : Hy (V 4)) : Prop where
  red : sp y₀ = (b.S.red (y₀ 0)).1
  ratio : ∀ ε : ℝ, 0 < ε → Ev (|b.H.gap y| < ε * ‖b.offset y‖)

omit [HeaderFace] in
lemma Red.gap {b : Box} {y₀} {y : Hy (V 4)} (r : b.Red y₀ y) : b.H.gap y₀ = 0 := by
  rw [← tx_sp y₀, r.red]
  exact b.red_gap _

section
variable [BeamAPI]

omit [HeaderFace] in
private lemma time_bound {w} (hw : w ∈ b.G) {y} (h : b.reach w y) (hle : w.1 0 ≤ y 0) :
    y 0 - w.1 0 < sightCost b.e.farm (cap true) b.S / 2 := by
  have x := b.head.beams.visionX (b.beam_of hw).sight
  have i := x.cost (x.chamber.mp h).1 ((x.time (b.vision hw).start h).mpr hle)
  rw [Cyl.toI_ofI] at i
  exact (abs_lt.mp i).2

variable [HeaderWeak] [PortTailAPI]

lemma escape {w₀} (hw₀ : w₀ ∈ b.G) {w : Hy (V 4 × V 3)}
    (hw : Near (𝓝 w₀) w) {y₀} {y : Hy (V 4)} (hy : Near (𝓝 y₀) y)
    {k : Hy ℤ} (h : Ev (b.reach w (y + b.step k))) :
    (∃ i : ℤ, Ev (k = i) ∧ b.reach w₀ (y₀ + b.step i)) ∨ b.Red y₀ y := by
  have hg := hw.mem (b.grand.op.mem_nhds hw₀)
  have ht := (hy.map_nhds (continuous_apply 0).continuousAt).tendsto
  have hp := b.head.P_pos
  rcases tri k with hk | hk | ⟨i, hi⟩
  · have hc : Near (α := ℝ) atTop (↑k) := tendsto_intCast_atTop_atTop.comp hk.tendsto
    have ht' : Near atTop ((y + b.step k) 0 - w.1 0) :=
      ((ht.add_atTop (hc.tendsto.atTop_mul_const hp)).atTop_add
        (hw.fst.map_nhds (continuous_apply 0).continuousAt).tendsto.neg).congr'
          (.of_forall fun _ => by simp only [time_step, sub_eq_add_neg])
    obtain ⟨_, hr, mg, h0, hc⟩ := (h.and (hg.and ((near_atTop.mp ht' 0).and
      (near_atTop.mp ht' (sightCost b.e.farm (cap true) b.S / 2))))).exists
    exact (hc.not_gt (b.time_bound mg hr (sub_nonneg.mp h0))).elim
  · have hn : Near (α := ℝ) atTop (↑(-k : ℤ)) :=
      tendsto_intCast_atTop_atTop.comp (tendsto_neg_atBot_atTop.comp hk.tendsto)
    have hc : Near (α := ℝ) atBot (↑k) :=
      (tendsto_neg_atTop_atBot.comp hn.tendsto).congr' (.of_forall fun _ => by simp)
    have ht' : Near (α := ℝ) atBot ((y + b.step k) 0) :=
      (ht.add_atBot (hc.tendsto.atBot_mul_const hp)).congr'
        (.of_forall fun _ => (b.time_step _ _).symm)
    obtain ⟨hm, -, hs⟩ := (b.head.strongLimit b.head.coated.strong_const).beam_tail
      (b.beam_of hw₀) hw.fst hw.snd (hg.mono fun he => (b.beam_of he).sight) h ht'
    have hy0 : Near (𝓝 0) (b.offset y) :=
      hm.congr (.of_forall (b.offset_periodic _ _))
    refine .inr ⟨?_, fun ε he => (hs ε he).mono fun hi => ?_⟩
    · have hy' : Near (𝓝 (b.offset y₀)) (b.offset y) :=
        hy.map_nhds (continuous_sp.continuousAt.sub
          (((b.diff_red _).continuousAt).comp (continuous_apply 0).continuousAt))
      exact sub_eq_zero.mp (hy'.unique hy0)
    · rw [← b.offset_periodic k y, ← b.gap_periodic k y]
      exact hi.1
  · have e : Ev (k = i) := hi.mem ((isOpen_discrete {i}).mem_nhds rfl)
    exact .inl ⟨i, e, b.reach_limit hw (hy.add (.const (b.step i)))
      (b.beam_of hw₀).sight.ne ((h.and e).mono fun ⟨hr, he⟩ => he ▸ hr)⟩

end

lemma not_red {s e u₀} (hl : Lives b.g s e u₀) {u : Hy ℝ} (hu : Near (𝓝 u₀) u) :
    let y := event b.g s e
    ¬ b.Red (y u₀) (y u) := by
  intro y r
  let f t := (pRay b.g s e t).1 - (b.S.red t).1
  let h t := b.H.gap (y t)
  have ratio (ε : ℝ) (he : 0 < ε) : Ev (|h u| < ε * ‖f u‖) :=
    (r.ratio ε he).mono fun m => by simpa only [offset, y, event, sp_tx, tx_zero] using! m
  have eq : (pRay b.g s e u₀).1 = (b.S.red u₀).1 := by
    simpa only [y, event, sp_tx, tx_zero] using! r.red
  by_cases hz : b.H.defect u₀ (pRay b.g s e u₀) = 0
  · have z : pRay b.g s e u₀ = b.S.red u₀ := by
      have hz' : b.H.defect u₀ (b.S.red u₀) = 0 := b.valid.defect_phase _ _
      rw [(b.valid.defect_eq_zero _ _).mp hz, eq, ← (b.valid.defect_eq_zero _ _).mp hz']
    obtain ⟨_, hm, hu⟩ := ((ratio 1 zero_lt_one).and (hu.ev hl.eventually_end)).exists
    unfold f at hm
    rw [← hl.p_comp hu, z, b.head.pRay_red, sub_self, norm_zero, mul_zero] at hm
    exact (abs_nonneg _).not_gt hm
  · have df : DifferentiableAt ℝ f u₀ :=
      (position hl).differentiableAt.sub (b.diff_red _)
    have ne : deriv h u₀ ≠ 0 :=
      (b.valid.gap_deriv_pos hl r.gap (b.dag.setting.facing ..) hz).ne'
    have dh := (differentiableAt_of_deriv_ne_zero ne).hasDerivAt
    have m := df.isBigO_sub.trans (((dh.isTheta_sub ne).2.comp_tendsto
      (tendsto_id.prodMk (show Tendsto (fun _ => u₀) _ _ from tendsto_const_pure))) :
      (fun x => x-u₀) =O[𝓝 u₀] fun x => h x - h u₀)
    have q : f u₀ = 0 := sub_eq_zero.mpr eq
    have z : h u₀ = 0 := r.gap
    change (fun x => f x - f u₀) =O[𝓝 u₀] (fun x => h x - h u₀) at m
    simp only [q, z, sub_zero] at m
    obtain ⟨c, hc, o⟩ := m.exists_pos
    obtain ⟨_, he, hm⟩ := ((ratio c⁻¹ (inv_pos.mpr hc)).and (hu.ev o.bound)).exists
    exact hm.not_gt ((lt_inv_mul_iff₀ hc).mp he)

/-! ### Observation tails -/

omit [HeaderFace] in
lemma reduce (u : ℝ) : ∃ k, u + b.d k ∈ Icc 0 b.period := by
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico b.head.P_pos u 0).exists
  rw [zero_add] at hk
  exact ⟨k, by rw [d_eq]; exact Ico_subset_Icc_self hk⟩

omit [HeaderFace] in
lemma reduce_hy (u : Hy ℝ) : ∃ (k : Hy ℤ) (t : ℝ), Near (𝓝 t) (u + b.d k) := by
  have h : Ev (∃ k, u + b.d k ∈ Icc 0 b.period) := .of_forall (b.reduce _)
  obtain ⟨k, hk⟩ := ev_exists.mp h
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near hk
  exact ⟨k, t, ht⟩

omit [HeaderFace] in
lemma misses_add {w y} (h : b.Misses w y) (k) : b.Misses w (y + b.step k) := by
  intro i
  rw [add_assoc, ← step_add]
  exact h _

lemma misses_red [BeamAPI] {w} (h : w ∈ b.G) (t) : b.Misses w (b.S.redPoint t) := by
  intro k hr
  apply (b.vision h).misses hr (b.beam_of h).outgoing
  rw [time_step, b.red_periodic, sp_add, Shell.redPoint, sp_tx, tx_zero, step, sp_tx, add_zero]

variable [BeamAPI] [HeaderWeak] [PortTailAPI]

lemma misses_near {w₀} (hg : w₀ ∈ b.G) {y₀} (m : b.Misses w₀ y₀)
    {w : Hy (V 4 × V 3)} (hw : Near (𝓝 w₀) w)
    {y : Hy (V 4)} (hy : Near (𝓝 y₀) y) (ny : ¬ b.Red y₀ y) :
    Ev (b.Misses w y) :=
  ev_forall.mpr fun k => ev_not.mpr fun hr => by
    obtain ⟨i, -, h⟩ := (b.escape hg hw hy hr).resolve_right ny
    exact m i h

lemma misses_reduced {w₀} (hg : w₀ ∈ b.G) {t x} (m : b.Misses w₀ (tx t x))
    (nx : x ≠ (b.S.red t).1)
    {w : Hy (V 4 × V 3)} (hw : Near (𝓝 w₀) w)
    {u : Hy ℝ} {k : Hy ℤ} (ht : Near (𝓝 t) (u + b.d k))
    {p : Hy (V 3)} (hx : Near (𝓝 x) p) :
    Ev (b.Misses w (tx u p)) := by
  have hy : Near (𝓝 (tx t x)) (tx (u + b.d k) p) :=
    (ht.prodMk hx).map_nhds (txCLE 3).continuous.continuousAt
  apply (b.misses_near hg m hw hy (fun h => nx (by simpa using h.red))).mono
  intro i h
  have e := b.misses_add h (-k)
  rw [step, ← tx_add, add_zero, d, d, Int.cast_neg, neg_mul] at e
  simpa only [add_neg_cancel_right] using e

lemma misses_bridge_end [Hb.EndAPI] {w₀} (hg : w₀ ∈ b.G) {n} (hn : n ∈ b.nodes)
    (m : ∀ t, b.Misses w₀ (b.bridge n t)) (f : Fiber) {a}
    (h : Hb.EndsAt b.g a (b.s.program.bridge n) f.t f.z)
    {w : Hy (V 4 × V 3)} (hw : Near (𝓝 w₀) w) {u : Hy ℝ} (hu : Near a.limit u) :
    Ev (b.Misses w (f.point b.g u)) := by
  obtain ⟨k, t, ht⟩ := b.reduce_hy u
  let z := pRay b.g 0 (b.s.program.bridge n)
  have hx : Near (𝓝 (z t)) (z u) :=
    (ht.map_nhds ((b.dag.closedRay hn).complete t).p_deriv.continuousAt).congr
      (.of_forall (b.bridge_periodic hn k u))
  have near : Near (𝓝 (z t)) (f.path b.g u) :=
    hx.tendsto.congr_dist ((h.tends.comp hu.tendsto).congr' (.of_forall fun _ => dist_comm ..))
  refine b.misses_reduced hg (x := (z t).1) (m t) ?_ hw ht near.fst
  intro he
  have lt : b.H.gap (tx t (z t).1) < 0 := b.dag.inside n hn t
  rw [he] at lt
  exact lt.ne (b.red_gap t)

omit [HeaderWeak] [PortTailAPI] in
lemma misses_sink {w} (hg : w ∈ b.G) (t) : b.Misses w (b.H.pt t (b.S.sink t)) := by
  intro k hr
  have g := b.beam_of hg
  have v := b.vision hg
  have eq : b.H.gap (b.H.pt t (b.S.sink t) + b.step k) = 0 :=
    (b.gap_periodic k _).trans (b.valid.gap_pt ..)
  have i := RayOn.incidence_iff.mpr
    ⟨rad_dir g.sight.ne, mul_nonneg zero_le_one (sub_nonneg.mpr (v.hit_future hr eq).le),
      rayOn_dir.mpr (v.fake.mp hr)⟩
  apply (g.outgoing i eq).2
  have per : Periodic b.S.sink (b.d k) := b.d_eq k ▸ b.head.periodic_sink.zsmul k
  rw [time_step, per, sp_add, step, sp_tx, add_zero, Sheet.sp_pt, b.valid.angle_phase,
    angle_eq (b.head.ns.sinkPole.orbit.rad _), Sheet.pt, tx_zero]

lemma misses_sheet [Sheet.RayAPI] {w₀} (hg : w₀ ∈ b.G) (s) {x} (hx : rad x = 1)
    {w : Hy (V 4 × V 3)} (hw : Near (𝓝 w₀) w) {u : Hy ℝ} (hu : Near atTop u) :
    Ev (b.Misses w (tx u (pRay b.g s (b.H.phase s x) u).1)) := by
  by_cases e : x = b.S.src s
  · subst x
    apply (hw.mem (b.grand.op.mem_nhds hg)).mono
    intro i hi
    rw [show b.H.phase s (b.S.src s) = b.S.red s from rfl, b.head.pRay_red]
    exact b.misses_red hi u
  obtain ⟨k, t, ht⟩ := b.reduce_hy u
  have ns := b.head.ns
  have o := ns.sinkPole.orbit
  have h₀ : Near (𝓝 (b.S.sink t)) (b.S.sink u) :=
    (ht.map_nhds (o.cd b.valid.raw).continuous.continuousAt).congr
      (.of_forall (by intro i; rw [d_eq]; exact b.head.periodic_sink.zsmul k u))
  have h : Near (𝓝 (b.S.sink t)) (b.H.step b.g s x u) := by
    refine h₀.tendsto.congr_dist (Metric.tendsto_nhds.mpr fun ε he => ?_)
    obtain ⟨T, hT⟩ := ns.forward hx e _ (half_pos he)
    filter_upwards [near_atTop.mp hu (T+s)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact (hT _ (by rw [one_mul]; exact le_sub_iff_add_le.mpr hi)).trans_lt (half_lt_self he)
  have m : Near (𝓝 (b.H.phase t (b.S.sink t))) (pRay b.g s (b.H.phase s x) u) := by
    apply ((ht.prodMk h).map_nhds (b.valid.raw.reg_one.phase t (o.rad t)).continuousAt).congr
    exact .of_forall ((b.phase_periodic _ _ u).trans (b.valid.invariant ..).symm)
  refine b.misses_reduced hg (x := (b.H.phase t (b.S.sink t)).1) (b.misses_sink hg t)
    (fun e => ns.ne t ?_) hw ht m.fst
  unfold Shell.red at e
  simpa only [b.valid.angle_phase, angle_eq (o.rad _), angle_eq (ns.sourcePole.orbit.rad _)]
    using! congrArg angle e.symm

lemma avoids_fiber [PortAPI] [Hb.EndAPI] [Sheet.RayAPI] {t p} (s : b.Start t p)
    {f} (hf : f ∈ b.c.fibers) :
    ∀ᶠ w in 𝓝 (b.arc t, p), ∀ u ∈ f.times, b.Misses w (f.point b.g u) := by
  refine eventually_iff_near.mpr fun w hw => ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  have hg := s.gallery
  have g := b.good.fibers f hf
  rcases tri u with h | h | ⟨u₀, h⟩
  · rcases g.future with bd | ⟨n, hn, e⟩ | ⟨x, e, r⟩
    · obtain ⟨a, ha⟩ := bd
      obtain ⟨_, hi, hlt⟩ := (hu.and (h.ev (eventually_gt_atTop a))).exists
      exact (hlt.not_ge (ha hi)).elim
    · exact b.misses_bridge_end hg hn (s.bridges n hn) f e hw h
    · unfold Fiber.point Fiber.path
      rw [e]
      exact b.misses_sheet hg _ r hw h
  · rcases s.tail f hf with bd | ⟨n, hn, e⟩ | ⟨a, m, r, d⟩
    · obtain ⟨a, ha⟩ := bd
      obtain ⟨_, hi, hlt⟩ := (hu.and (h.ev (eventually_lt_atBot a))).exists
      exact (hlt.not_ge (ha hi)).elim
    · exact b.misses_bridge_end hg hn (s.bridges n hn) f e hw h
    · refine ev_forall.mpr fun k => ev_not.mpr fun hr => ?_
      have joints := (b.head.strongLimit b.head.coated.strong_const).ports.joints
        (a₀ := a) (b₀ := (b.arc t, p)) m (b.beam_of hg) (.const _) hw
        (ev_const.mpr m.sight)
        ((hw.mem (b.grand.op.mem_nhds hg)).mono fun hi => (b.beam_of hi).sight)
      obtain ⟨i, -, e⟩ := joints.i (y := f.point b.g u) (k := k)
        ((hu.and hr).mono fun ⟨hi, hj⟩ => ⟨r _ hi, hj⟩)
      obtain ⟨y, -, hy⟩ := e.resolve_left fun gr => d _ (b.head.grazing.symm gr)
      have ht : Near (𝓝 (y 0)) u :=
        (hy.map_nhds (continuous_apply 0).continuousAt).congr (.of_forall (tx_zero ..))
      exact ht.tendsto.not_tendsto (disjoint_nhds_atBot _) h.tendsto
  · have mem := g.closed.mem_of_tendsto h.tendsto hu
    have hl := g.lives _ mem
    exact b.misses_near hg (s.fibers f hf _ mem) hw
      (h.map_nhds hl.base_deriv.continuousAt) (b.not_red hl h)

/-! ### Clearing ordinary neighborhoods -/

def holds (A : Set (V 4 × V 3)) := {y | b.H.gap y ≤ 0 ∧ ∀ w ∈ A, b.Misses w y}

lemma holds_compact {w₀} (hg : w₀ ∈ b.G) {K : Set (V 4)} (hk : IsCompact K)
    (h : ∀ y ∈ K, b.H.gap y < 0 ∧ b.Misses w₀ y) :
    ∀ᶠ A in (𝓝 w₀).smallSets, K ⊆ interior (b.holds A) := by
  let R := {v : (V 4 × V 3) × V 4 | b.H.gap v.2 ≤ 0 ∧ b.Misses v.1 v.2}
  have e : {w₀} ×ˢ K ⊆ interior R := by
    rintro ⟨w, y⟩ ⟨m, k⟩
    obtain rfl := mem_singleton_iff.mp m
    obtain ⟨g, n⟩ := h y k
    apply mem_interior_iff_mem_nhds.mpr
    refine eventually_iff_near.mpr fun v hv => ev_and.mpr ⟨?_, ?_⟩
    · exact (hv.snd.ev (b.valid.radGraph_reg.eventually_neg trivial g)).mono fun lt => lt.le
    · exact b.misses_near hg n hv.fst hv.snd (fun r => g.ne r.gap)
  obtain ⟨U, V, ou, ov, hu, hv, sub⟩ := generalized_tube_lemma
    isCompact_singleton hk isOpen_interior e
  have u := hu (mem_singleton w₀)
  refine eventually_smallSets.mpr ⟨U, ou.mem_nhds u, fun A ha =>
    hv.trans (interior_maximal (fun y hy => ?_) ov)⟩
  have r (w) (hw : w ∈ U) : (w, y) ∈ R := interior_subset (sub ⟨hw, hy⟩)
  exact ⟨(r _ u).1, fun w m => (r w (ha m)).2⟩

omit [HeaderFace] [BeamAPI] [HeaderWeak] [PortTailAPI] in
lemma of_interior {A x} (k) (h : x + b.step k ∈ interior (b.holds A)) :
    x ∈ interior (b.holds A) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  have e : ∀ᶠ y in 𝓝 x, y + b.step k ∈ b.holds A :=
    (tendsto_id.add_const _).eventually (mem_interior_iff_mem_nhds.mp h)
  filter_upwards [e] with y hy
  refine ⟨by rw [← b.gap_periodic k y]; exact hy.1, fun w hw => ?_⟩
  have m := b.misses_add (hy.2 w hw) (-k)
  rwa [add_assoc, ← step_add, add_neg_cancel, step_zsmul, zero_smul, add_zero] at m

lemma holds_bridge [Hb.EndAPI] {t p} (s : b.Start t p) (n) (hn : n ∈ b.nodes) :
    ∀ᶠ A in (𝓝 (b.arc t, p)).smallSets, ∀ u, b.bridge n u ∈ interior (b.holds A) := by
  have hc : Continuous (b.bridge n) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((b.dag.closedRay hn).complete u).base_deriv.continuousAt
  have k := (isCompact_Icc (a := 0) (b := b.period)).image hc
  filter_upwards [b.holds_compact s.gallery k (by
    rintro _ ⟨u, -, rfl⟩; exact ⟨b.dag.inside n hn u, s.bridges n hn u⟩)] with A h u
  obtain ⟨i, hi⟩ := b.reduce u
  refine b.of_interior i (h ⟨_, hi, ?_⟩)
  change tx _ (pRay b.g 0 (b.s.program.bridge n) _).1 = tx _ _ + b.step i
  rw [b.bridge_periodic hn i, step, ← tx_add, add_zero]
  rfl

lemma quiet [Hb.EndAPI] [PortAPI] [Sheet.RayAPI] {t p} (s : b.Start t p) :
    ∀ᶠ A in (𝓝 (b.arc t, p)).smallSets, b.c.Rest b.e b.s (b.holds A) := by
  have e := (Finset.eventually_all _).mpr (fun f hf => b.avoids_fiber s hf)
  have g : ∀ᶠ w in 𝓝 (b.arc t, p), w ∈ b.G := b.grand.op.mem_nhds s.gallery
  obtain ⟨U, u, h⟩ := eventually_smallSets.mp
    ((Finset.eventually_all _).mpr (b.holds_bridge s))
  refine eventually_smallSets.mpr ⟨_, inter_mem (inter_mem g e) u, ?_⟩
  intro A a
  refine ⟨?_, fun t => ⟨(b.red_gap t).le, fun w hw => b.misses_red (a hw).1.1 t⟩,
    h A (fun _ hw => (a hw).2)⟩
  rintro f hf _ ⟨u, hu, rfl⟩
  exact ⟨(b.good.fibers f hf).gap u hu, fun w hw => (a hw).1.2 f hf u hu⟩

/-! ### The slab itself -/

omit [SiteCore] [HeaderFace] [BeamAPI] [HeaderWeak] [PortTailAPI] in
private lemma vertical {E Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : ℝ × E → Y} {t p} (hd : ContDiffAt ℝ 1 F (t, p))
    {v} (hv : HasDerivAt (fun u => F (u, p)) v t) (hn : v ≠ 0) :
    ∀ᶠ w in 𝓝 (t, p), F w = F (t, w.2) → w.1 = t := by
  have h := hd.hasStrictFDerivAt one_ne_zero
  let D := fderiv ℝ F (t, p)
  have e : D (1, 0) = v :=
    (h.hasFDerivAt.comp_hasDerivAt (f := fun u => (u, p)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const ..))).unique hv
  obtain ⟨S, hS, inj⟩ := local_inj (h.prodMk hasStrictFDerivAt_snd) (by
    rintro ⟨a, y⟩ g
    have ey : y = 0 := congrArg Prod.snd g
    subst y
    have m : D (a, 0) = 0 := congrArg Prod.fst g
    rw [show (a, (0:E)) = a • (1, 0) by ext <;> simp, map_smul, e, smul_eq_zero] at m
    rw [m.resolve_right hn]; rfl)
  filter_upwards [hS, (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (t, p))) hS]
    with w hw hw' eq
  exact congrArg Prod.fst (inj hw hw' (Prod.ext eq rfl))

omit [HeaderFace] [HeaderWeak] [PortTailAPI] in
lemma only_local {t p} (s : b.Start t p) :
    ∀ᶠ w in 𝓝 (t, p), b.reach (b.arc t, w.2) (b.arc w.1) → w.1 = t := by
  let y u := ray b.g b.c.A b.c.z u
  let x := (y t).1
  have lt := b.good.lives.sub (b.span_mem s.mem)
  have l : Lives b.g t (x, p) t := by
    have := (b.vision s.gallery).start.through.lives
    dsimp only at this
    rw [arc_time, arc, Course.point, sp_tx] at this
    exact this
  let F (w : ℝ × V 3) := (ray b.g t (x, w.2) w.1).1 - (y w.1).1
  have cd : ContDiffAt ℝ 1 F (t, p) :=
    (l.cd1.comp (f := fun w : ℝ × V 3 => (t, (x, w.2), w.1)) (t, p)
      (contDiffAt_const.prodMk ((contDiffAt_const.prodMk contDiffAt_snd).prodMk
        contDiffAt_fst))).fst.sub
      (lt.cd1.comp (f := fun w : ℝ × V 3 => (b.c.A, b.c.z, w.1)) (t, p)
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_fst))).fst
  have hd := position l
  rw [ray_self] at hd
  have ne : Bichar.vel (b.g (b.arc t)) p ≠ Bichar.vel (b.g (b.arc t)) (y t).2 := by
    intro e
    apply (interior_subset s.ok).2.ne'
    have gs : Sliced (b.g (b.arc t)) := lt.finish.1.sliced
    have nq : dir (y t).2 ≠ 0 := dir_eq_zero.not.mpr lt.finish.2
    exact (wav_tang_zero_iff gs l.start.2 nq).mpr
      ((vel_eq_iff gs l.start.2 nq).mp (by rw [vel_dir]; exact e))
  filter_upwards [vertical cd (hd.sub (position lt)) (sub_ne_zero.mpr ne)] with w h hr
  apply h
  have e := hr.pos
  simp only [arc, Course.point, sp_tx, tx_zero] at e
  change _ - (y w.1).1 = (ray b.g t (x, w.2) t).1 - x
  rw [ray_self]
  exact (sub_eq_zero.mpr e).trans (sub_self _).symm

lemma only {t p} (s : b.Start t p) :
    ∀ᶠ q in 𝓝 p, ∀ u ∈ b.span, ∀ k, b.reach (b.arc t, q) (b.arc u + b.step k) → u = t := by
  refine eventually_iff_near.mpr fun q hq => ev_forall.mpr fun u => ev_imp.mpr fun hu =>
    ev_forall.mpr fun k => ev_imp.mpr fun hr => ?_
  obtain ⟨v, m, hv⟩ := isCompact_uIcc.exists_near hu
  have ha : Near (𝓝 (b.arc v)) (b.arc u) :=
    hv.map_nhds (b.good.lives.sub m).base_deriv.continuousAt
  obtain ⟨i, he, hi⟩ := (b.escape s.gallery ((Near.const _).prodMk hq) ha hr).resolve_right
    fun r => (b.good.gap v m).ne r.gap
  obtain ⟨e, rfl⟩ := s.slab v m i hi
  filter_upwards [he, hr, (hv.prodMk hq).ev (b.only_local s)] with j ei m loc
  rw [ei, e, step_zsmul, zero_smul, add_zero] at m
  exact loc m

/-- Neighborhood protection for all desired interaction lengths. -/
structure Protected (t : ℝ) (q : V 3) : Prop where
  ok : q ∈ b.okay t
  rest : ∀ I ∈ 𝓝 t, ∃ A ∈ 𝓝 (b.arc t, q),
    b.c.Rest b.e b.s (b.holds A) ∧
    ∀ u ∈ b.span, u ∉ I → b.arc u ∈ interior (b.holds A)

lemma protects [PortAPI] [Hb.EndAPI] [Sheet.RayAPI] {t p} (s : b.Start t p) :
    ∀ᶠ q in 𝓝 p, b.Protected t q := by
  obtain ⟨U, hU, h⟩ := eventually_smallSets.mp (b.quiet s)
  have eq : Tendsto (fun q => (b.arc t, q)) (𝓝 p) (𝓝 (b.arc t, p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [mem_interior_iff_mem_nhds.mp s.ok, b.only s,
    eq (eventually_eventually_nhds.mpr hU)]
      with q ok only u
  refine ⟨ok, fun I hi => ?_⟩
  have k : IsCompact (b.arc '' (b.span \ interior I)) :=
    (isCompact_uIcc.diff isOpen_interior).image_of_continuousOn fun _ m =>
      (b.good.lives.sub m.1).base_deriv.continuousAt.continuousWithinAt
  obtain ⟨V, v, d⟩ := eventually_smallSets.mp (b.holds_compact ok.1 k (by
    rintro _ ⟨y, ⟨m, n⟩, rfl⟩
    refine ⟨b.good.gap y m, fun i r => n ?_⟩
    rw [only y m i r]
    exact mem_interior_iff_mem_nhds.mpr hi))
  exact ⟨U ∩ V, inter_mem u v, h _ inter_subset_left,
    fun y m n => d _ inter_subset_right ⟨y, ⟨m, fun x => n (interior_subset x)⟩, rfl⟩⟩

end Box
end

/-!
## Sliding vertices for private poses

Cd3.2. Slide a little later on each beam, retaining the interaction event
in the common past. Put together incidence avoidance, label separation,
and persistence against tails to fire with narrow tubes. Supplies
`PrivacyAPI`.
-/

section
namespace Box
open SmoothBranching.Extensions

open Waves Cal Bichar _root_.Set Geometry _root_.Filter Topology Cyl Stab.Port

lemma slide {g U z p y p' x}
    (h : RayOn g U z p y)
    (e : (ray g (z 0) (sp z, p) (y 0)).2 = p')
    (r : RayOn g U z p x) :
    RayOn g U y p' x := by
  have he : ray g (z 0) (sp z, p) (y 0) = (sp y, p') := Prod.ext h.pos e
  exact ⟨he ▸ h.through.changeStart r.through,
    by rw [← he, h.through.lives.comp r.through.lives, r.pos]⟩

lemma shift {g U z p t x} (h : Through g U (z 0) (sp z, p) t)
    (r : RayOn g U z p x) :
    let y := Sky.atTime g (z, p) t
    RayOn g U y.1 y.2 x :=
  slide (RayOn.of_through h) (by dsimp only [Sky.atTime, Sky.ofPhase]; rw [tx_zero]; rfl) r

variable [SiteCore] (b : Box)

abbrev X := met b.S.g

abbrev reachX (w : V 4 × V 3) := ReachX (cap true) b.S w.1 w.2

def fly (w : Sky) (u : ℝ) := w.atTime b.g u

lemma fly_time (w : Sky) (u) : (b.fly w u).1 0 = u := by
  dsimp only [fly, Sky.atTime, Sky.ofPhase]
  exact tx_zero ..

lemma fly_rev {w : Sky} {u} (h : Lives b.g (w.1 0) (sp w.1, w.2) u) :
    b.fly (b.fly w u) (w.1 0) = w := by
  simp only [fly, Sky.atTime, Sky.ofPhase, Sky.t, Sky.phase, tx_zero, sp_tx, h.back, tx_sp]

variable [BeamAPI]

lemma vx {w} (hw : w ∈ b.G) : VisionX b.e.farm (cap true) b.S w.1 w.2 :=
  b.head.beams.visionX (b.beam_of hw).sight

def recv (w : Sky) (x : V 4) : V 3 :=
  (ray b.X ((ofI w.1) 0) (sp (ofI w.1), w.2) (ofI x 0)).2

structure Back (w z : Sky) : Prop where
  gallery : z ∈ b.G
  later : w.1 0 < z.1 0
  back : b.fly z (w.1 0) = w
  aux : (w.1, b.recv z w.1) ∈ b.G

lemma back {w} (hw : w ∈ b.G) : ∃ z, b.Back w z := by
  have h := (b.vision hw).start.through.lives
  have e : b.fly w (w.1 0) = w := by
    simp only [fly, Sky.atTime, Sky.ofPhase, Sky.t, Sky.phase, ray_self, tx_sp]
  have n : Tendsto (b.fly w) (𝓝 (w.1 0)) (𝓝 w) :=
    (show ContinuousAt (b.fly w) (w.1 0) from
      h.base_deriv.continuousAt.prodMk h.deriv.continuousAt.snd).tendsto.trans_eq (congrArg nhds e)
  have rz : Tendsto (fun z => b.recv z w.1) (𝓝 w) (𝓝 w.2) := by
    let x := ofI w.1
    have y := (contDiff_ofI.continuous.comp continuous_fst).tendsto w
    have i := ((continuous_apply 0).continuousAt.tendsto.comp y).prodMk_nhds
      (((continuous_sp.continuousAt.tendsto.comp y).prodMk_nhds
        (continuous_snd.tendsto w)).prodMk_nhds (tendsto_const_nhds (x := x 0)))
    have e : (ray b.X (x 0) (sp x, w.2) (x 0)).2 = w.2 := by rw [ray_self]
    rw [← e]
    exact ((b.vx hw).start.through.lives.cd1.continuousAt.tendsto.comp i).snd_nhds
  have g := b.grand.op.mem_nhds hw
  have good : ∀ᶠ u in 𝓝 (w.1 0), w.1 0 < u → b.Back w (b.fly w u) := by
    filter_upwards [h.eventually_end, n g,
      ((tendsto_const_nhds (x := w.1)).prodMk_nhds (rz.comp n)) g] with u hu gu a gt
    exact ⟨gu, by rw [fly_time]; exact gt, b.fly_rev hu, a⟩
  obtain ⟨u, m, gt⟩ := ((good.filter_mono (nhdsWithin_le_nhds (s := Ioi (w.1 0)))).and
    self_mem_nhdsWithin).exists
  exact ⟨_, m gt⟩

namespace Back

variable {b} {w z : Sky} (d : b.Back w z)
include d

lemma past : Through b.g (shell 0 Sector.R) (z.1 0) (sp z.1, z.2) (w.1 0) :=
  (b.vision d.gallery).past d.later.le

omit [BeamAPI] in
lemma end_ray : ray b.g (z.1 0) (sp z.1, z.2) (w.1 0) = (sp w.1, w.2) := by
  simpa only [fly, Sky.atTime, Sky.phase, Sky.ofPhase, sp_tx] using!
    congrArg Sky.phase d.back

lemma reaches : b.reach z w.1 := ⟨d.past, by rw [d.end_ray]⟩

lemma transfer {x} (r : b.reach z x) : b.reach w x :=
  d.back ▸ (show b.reach (b.fly z (w.1 0)) x from shift d.past r)

lemma forward : b.reach w z.1 := d.transfer (b.vision d.gallery).start

/-- X-rays align too. Work at `w` in X using the arriving momentum,
which is also in the sight cone. Uniqueness applies since both rays
from `w` reach `z`. -/
lemma transferX (gw : w ∈ b.G) {x} (r : b.reachX z x) : b.reachX w x := by
  have h := b.vx d.gallery
  have e := (h.chamber.mp d.reaches).1
  have sh {y} (hy : b.reachX z y) : b.reachX (w.1, b.recv z w.1) y := slide e rfl hy
  have ne : ofI z.1 ≠ ofI w.1 := by
    intro g
    have eq := congrArg toI g
    rw [toI_ofI, toI_ofI] at eq
    exact d.later.ne (congrFun eq.symm 0)
  have a := (b.vx gw).unique ((b.vx gw).chamber.mp d.forward).1 ne
    (b.beam_of d.aux).sight (sh h.start)
  apply reachX_dir.mp
  rw [← a]
  exact reachX_dir.mpr (sh r)

lemma label_eq [Sheet.RayAPI] [HeaderFace] [Sheet.LabelAPI] (u) :
    b.labelAt z u = b.labelAt w u := by
  have e := b.labeling.label_ray (b.vision d.gallery).approaches d.past.lives
  rw [d.end_ray] at e
  unfold labelAt Sheet.labelAt
  rw [e]
  exact (b.valid.raw.step_comp ..).symm

end Back

def pose (t : ℝ) (z : Sky) : Pose := ⟨z.1, z.2, id, b.arc t⟩

lemma thin {w z : Sky} (d : b.Back w z) (t : ℝ) {A} (h : A ∈ 𝓝 w) :
    ∃ ε : ℝ, 0 < ε ∧ b.holds A ⊆ shade b.s (b.pose t z) ε := by
  let s := w.1 0
  have hc : ContinuousAt (fun a => b.fly a s) z := by
    have m : ContinuousAt (fun a : Sky => (a.1 0, (sp a.1, a.2), s)) z :=
      ((continuous_apply 0).comp continuous_fst).continuousAt.prodMk
        (((continuous_sp.comp continuous_fst).continuousAt.prodMk continuousAt_snd).prodMk
          continuousAt_const)
    have r := d.past.lives.cd1.continuousAt.comp (f := fun a : Sky => (a.1 0, (sp a.1, a.2), s)) m
    exact (continuousAt_const.tx r.fst).prodMk r.snd
  have e : ∀ᶠ a : Sky in 𝓝 z, ∀ y, b.reach a y → ∃ v ∈ A, b.reach v y := by
    have late := (((continuous_apply 0).comp continuous_fst).tendsto z).eventually
      (lt_mem_nhds d.later)
    have g : A ∈ 𝓝 (b.fly z (w.1 0)) := by rw [d.back]; exact h
    filter_upwards [late, hc.tendsto g, b.grand.op.mem_nhds d.gallery] with a ha hm ag y r
    exact ⟨b.fly a s, hm, shift ((b.vision ag).past ha.le) r⟩
  obtain ⟨ε, hε, n⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨ε, hε, fun y hy => ⟨hy.1, ?_⟩⟩
  rintro ⟨k, a, ha, r⟩
  obtain ⟨v, hv, u⟩ := n (a := a) ha _ r
  exact hy.2 v hv k u

lemma husk {t q} (ht : t ∈ b.c.J) (h : b.Protected t q) {z}
    (d : b.Back (b.arc t, q) z) :
    Husk b.e b.s b.G b.c t q (b.pose t z) where
  valid := {
    strict := b.grand.tube (subset_closure d.gallery)
    beam := b.beam_of d.gallery
    clear := b.grand.clear (subset_closure d.gallery)
    cd := contDiff_id
    pos := by simp [pose]
    event := d.reaches
    ne := fun e => d.later.ne (congrFun e 0)
    gap := (b.good.gap t (b.span_mem ht)).le
  }
  event := rfl
  gallery := d.gallery
  later := by simpa only [arc_time] using! d.later
  sky := by simpa only [arc_time] using! d.back
  width I hi := by
    obtain ⟨A, g, r, m⟩ := h.rest I hi
    obtain ⟨ε, e, u⟩ := b.thin d t g
    exact ⟨ε, e, ⟨fun f k => (r.fibers f k).trans u, fun v => u (r.red v),
      fun n k v => interior_mono u (r.bridge n k v)⟩,
      fun v k n => interior_mono u (m v k n)⟩

lemma hits {z p q} (h : (z, p) ∈ b.G) (i : (z, q) ∈ b.G)
    (sep : Separated (cap true) b.S z p z q) (ne : dir p ≠ dir q) {x k}
    (r : b.reach (z, p) x) (s : b.reach (z, q) (x + b.step k)) :
    k = 0 ∧ x = z := by
  have e := sep.chamber b.head (b.beam_of h).sight (b.beam_of i).sight r s
  subst k
  rw [step_zsmul, zero_smul, add_zero] at s
  refine ⟨rfl, not_ne_iff.mp fun n => ne ?_⟩
  exact (b.vision i).unique s n (b.beam_of h).sight r

lemma apart {z p q} (h : (z, p) ∈ b.G) (i : (z, q) ∈ b.G)
    (sep : Separated (cap true) b.S z p z q) (ne : dir p ≠ dir q)
    {a c} (m : b.Back (z, p) a) (n : b.Back (z, q) c) (k) :
    ¬ b.reach a (c.1 + b.step k) := by
  intro r
  obtain ⟨-, e⟩ := b.hits i h sep.symm ne.symm n.forward (m.transfer r)
  exact n.later.ne (congrFun e.symm 0)

variable [HeaderFace] [Sheet.RayAPI] [Sheet.LabelAPI]

lemma pair {t p q} (h : (b.arc t, p) ∈ b.G) (i : (b.arc t, q) ∈ b.G)
    (sep : Separated (cap true) b.S (b.arc t) p (b.arc t) q)
    (no : ∀ k, ¬ Grazes b.S (b.arc t, p) (b.arc t, q) k)
    (ne : dir p ≠ dir q)
    {a c} (m : b.Back (b.arc t, p) a) (n : b.Back (b.arc t, q) c) :
    Pose.Pair b.S (b.pose t a) (b.pose t c) ∧
    Pose.SingleHit (cap true) b.S (b.pose t a) (b.pose t c) := by
  refine ⟨⟨?_, b.apart h i sep ne m n, b.apart i h sep.symm ne.symm n m⟩,
    ⟨rfl, ?_⟩⟩
  · intro k g
    exact no k (((m.label_eq _).symm.trans g).trans (n.label_eq _))
  · intro k x r s
    have r' := m.transferX h r
    have s' := n.transferX i s
    have e := sep r' s'
    subst k
    rw [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_smul] at s'
    exact ⟨rfl, not_ne_iff.mp fun nx => ne
      ((b.vx i).unique s' nx (b.beam_of h).sight r')⟩

variable [HeaderWeak] [PortAPI] [PortTailAPI] [Hb.EndAPI]

theorem fire :
    ∃ t U, b.c.Cap b.s b.G t U ∧ ∃ l : V 3 → Pose,
      (∀ q ∈ U, Husk b.e b.s b.G b.c t q (l q)) ∧
      (∀ q ∈ U, ∀ q' ∈ U, dir q ≠ dir q' →
        Pose.Pair b.S (l q) (l q') ∧ Pose.SingleHit (cap true) b.S (l q) (l q')) := by
  obtain ⟨t, p, s⟩ := b.start
  obtain ⟨A, u, B, v, ab⟩ := mem_nhds_prod_iff.mp (b.peers s.gallery)
  obtain ⟨U, m, op, pu⟩ := mem_nhds_iff.mp (inter_mem (b.protects s) (inter_mem u v))
  have h {q} (k : q ∈ U) : b.Protected t q := (m k).1
  choose! z d using (fun q (k : q ∈ U) => b.back (h k).ok.1)
  refine ⟨t, U, ?_, fun q => b.pose t (z q), fun q k => b.husk s.mem (h k) (d q k), ?_⟩
  · refine ⟨s.mem, op, ⟨p, pu⟩, fun _ k => (h k).ok.1, fun _ k => (h k).ok.2, ?_⟩
    intro q r k x i j ne
    exact b.hits (h i).ok.1 (h j).ok.1
      (ab (a := (q, r)) ⟨(m i).2.1, (m j).2.2⟩ ne).1 ne
  · intro q i r j ne
    obtain ⟨e, g⟩ := ab (a := (q, r)) ⟨(m i).2.1, (m j).2.2⟩ ne
    exact b.pair (h i).ok.1 (h j).ok.1 e g ne (d q i) (d r j)

public theorem privacy [SiteData] [SiteAssets] : PrivacyAPI where
  fire h k g := fire ⟨_, _, _, _, h.header, h.dag, k, g⟩

end Box
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Kick.Box.privacy

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
