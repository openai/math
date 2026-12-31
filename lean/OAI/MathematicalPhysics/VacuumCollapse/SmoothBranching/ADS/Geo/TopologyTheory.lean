module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gloss.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Fundamental
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot

/-!
# Spatial jets and continuity

Part of ADf3, the identification of topologies.

* The projection is continuous. Both compactified forms are smooth
  expressions in the metric 1-jet through the wall, using the weighted
  connection `C` to read the second form.
* For the harder direction (`sufficient`), it remains to lift spatial
  convergence to convergence of representatives, to any finite order;
  we'll use canonical data and stability.
* `Strong` uses geometric topology and means convergence through the
  disk. `Laurent` allows poles; this algebra is closed under spatial
  derivatives. But if an individual family is smooth through the edge
  for every datum, there's no need for denominators (`Laurent.strong`;
  proof via smooth division using segments inside the disk).
* To invoke stability we'll want convergence even of lifted spatial
  fields through the disk. They're smooth for every datum. So it suffices
  to check their construction on the interior is Laurent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Geo

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Fundamental

section

lemma fin_le {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

section Projection

variable {g : Rep} {p : V 4} {x : V 3}

structure Presented (g : Rep) : Prop where
  admissible : g.data.Admissible
  nice {p : V 4} : p ∈ sheet → Nice g p

def item (h : Presented g) : Datum := ⟨g.data, h.admissible⟩

lemma presentation (h : g.Compatible) : Presented g :=
  ⟨⟨g, h, rfl⟩, nice h⟩

lemma marked (h : g.Germ) : MarkedGerm g := ⟨h.spacelike, h.solution⟩

lemma MarkedGerm.present [InitialAPI] (h : MarkedGerm g) : Presented g := by
  obtain ⟨U, hs, hw⟩ := h.solution
  constructor
  · have s : g.wall.Slice U (tx 0) :=
      { cdNear := cdNear_of_cd (cd_tx 0)
        spacelike := h.spacelike
        maps := mapsTo_iff_image_subset.mpr hs
        boundary := fun x => ⟨hs ⟨_, sphere_mem_disk x, rfl⟩, defZ_cylMap (0, x)⟩
        mark := fun x => g.mark_cylMap (0, x)
        injOn := fun _ _ _ _ e => congrArg (sp (n := 3)) e }
    exact s.admissible hw.toLocal
  · rintro p ⟨x, hx, rfl⟩
    obtain ⟨O, ho, hg⟩ := hw.regularNear
    obtain ⟨hgood, hopen, hc⟩ := Lor.regular_flat.mp hg
    have hm := ho (hs ⟨x, hx, rfl⟩)
    have ha := h.spacelike x hx
    rw [first_tx] at ha
    exact ⟨hc.contDiffAt (hopen.mem_nhds hm),
      sliced_iff_sliceMetric.mpr ⟨(hgood.good _ hm).toLorentz, ha⟩⟩

lemma MarkedOpen.toOpen {U : Set IData} (h : MarkedOpen U) : IData.Open U where
  admissible := h.admissible
  jet a ha hm := by
    obtain ⟨j, r, hr, hh⟩ := h.jet a (marked ha) hm
    exact ⟨j, r, hr, fun b hb => hh b (marked hb)⟩

theorem reduced_eq [SecondAPI] [SurfaceAPI] (hg : Presented g) (hx : x ∈ interior disk) :
    reduced g x = forms (item hg) x :=
  (hg.nice ⟨x, interior_subset hx, rfl⟩).reduced_data hx

/-! ### Geometric convergence criterion -/

open scoped UniformConvergence

theorem cd_reduced (hg : Presented g) (hx : x ∈ disk) : ContDiffAt ℝ ∞ (reduced g) x :=
  (hg.nice ⟨x, hx, rfl⟩).cd_reduced

lemma fst_pos (hg : Presented g) (hx : x ∈ disk) : (reduced g x).1.PosDef :=
  (hg.nice ⟨x, hx, rfl⟩).sliced.sliceMetric_posDef

lemma inducing : Topology.IsInducing spatialJets := ⟨rfl⟩

section
variable [SecondAPI] [SurfaceAPI] {ι : Type*} {l : Filter ι} {f : ι → Rep}

theorem smooth_forms (d : Datum) :
    ∃ U, IsOpen U ∧ disk ⊆ U ∧ ∃ r, ContDiffOn ℝ ∞ r U ∧ EqOn (forms d) r (interior disk) := by
  obtain ⟨g, hg, he⟩ := d.admissible
  rw [← show datum hg = d from Datum.ext he]
  refine ⟨interior {x | Nice g (tx 0 x)}, isOpen_interior, ?_, reduced g, ?_,
    fun _ hx => (reduced_eq (presentation hg) hx).symm⟩
  · exact fun x hx => mem_interior_iff_mem_nhds.mpr
      (cd_slice.continuous.continuousAt.eventually (nice_near hg ⟨x, hx, rfl⟩))
  · intro x hx
    have h := interior_subset hx
    exact (Nice.cd_reduced h).contDiffWithinAt

lemma spatial_eq (hg : Presented g) (n : ℕ) (x : interior disk) :
    UniformFun.toFun (spatialJets (item hg) n) x =
      iteratedFDeriv ℝ n (reduced g) x.val := by
  have e : forms (item hg) =ᶠ[𝓝 x.val] reduced g :=
    mem_of_superset (isOpen_interior.mem_nhds x.2) fun _ hx => (reduced_eq hg hx).symm
  exact (e.iteratedFDeriv ℝ n).eq_of_nhds

lemma tendsto_uniform (hf : ∀ i, Presented (f i)) (hg : Presented g) :
    Tendsto (fun i => item (hf i)) l (𝓝 (item hg)) ↔
      ∀ n : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ disk,
        dist (iteratedFDeriv ℝ n (reduced g) x) (iteratedFDeriv ℝ n (reduced (f i)) x) < ε := by
  rw [inducing.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr' fun n => ?_
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  simp only [Function.comp_apply, spatial_eq, Subtype.forall]
  constructor
  · intro h ε hp
    have hc {g : Rep} (hg : Presented g) :
        ContinuousOn (iteratedFDeriv ℝ n (reduced g)) (closure (interior disk)) := by
      rw [closure_interior_disk]
      exact fun _ hx => ((cd_reduced hg hx).continuousAt_iteratedFDeriv fin_le).continuousWithinAt
    filter_upwards [h _ (half_pos hp)] with i hi x hx
    exact lt_of_le_of_lt (le_on_closure (fun y hy => (hi y hy).le)
      (fun x hx => (hc hg x hx).tendsto.dist (hc (hf i) x hx))
      continuousOn_const (by simpa [closure_interior_disk]))
      (half_lt_self hp)
  · exact fun h ε hp => (h ε hp).mono fun _ hi _ hx => hi _ (interior_subset hx)

theorem criterion (hf : ∀ i, Presented (f i)) (hg : Presented g) :
    Tendsto (fun i => item (hf i)) l (𝓝 (item hg)) ↔
      ∀ n, ∀ x ∈ disk, TendsJet n (l ×ˢ 𝓝[disk] x)
        (fun z => reduced (f z.1)) Prod.snd (reduced g) x := by
  rw [tendsto_uniform]
  have ct (n : ℕ) (x) (hx : x ∈ disk) :
      Tendsto (fun z => iteratedFDeriv ℝ n (reduced g) z.2)
        (l ×ˢ 𝓝[disk] x) (𝓝 (iteratedFDeriv ℝ n (reduced g) x)) :=
    ((cd_reduced hg hx).continuousAt_iteratedFDeriv fin_le).tendsto.comp
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  constructor
  · intro h n x hx
    have hm : ∀ᶠ z in l ×ˢ 𝓝[disk] x, z.2 ∈ disk := tendsto_snd self_mem_nhdsWithin
    refine ⟨(cd_reduced hg hx).of_le fin_le,
      hm.mono fun z hz => (cd_reduced (hf z.1) hz).of_le fin_le,
      fun k _ => (ct k x hx).congr_dist (tendsto_order.2 ⟨?_, ?_⟩)⟩
    · exact fun _ ha => .of_forall fun _ => ha.trans_le dist_nonneg
    · intro ε hp
      filter_upwards [hm, tendsto_fst.eventually (h k ε hp)] with z hz hh
      exact hh _ hz
  · intro h n ε hp
    apply isCompact_disk.eventually_forall_within
    intro x hx
    exact ((ct n x hx).dist ((h n x hx).iter n le_rfl)).eventually
      (gt_mem_nhds (by simpa))

end

/-! ### Continuity of projection -/

lemma dist_iter {b : Rep} (hg : Presented g) (hb : Presented b)
    (hp : p ∈ sheet) {k n : ℕ} (hle : k ≤ n) :
    dist (iteratedFDeriv ℝ k g p) (iteratedFDeriv ℝ k b p) ≤ Rep.size (b-g) n := by
  have hc : ContinuousOn (jnorm n (b-g)) sheet :=
    fun _ hx => (((hb.nice hx).cd.sub (hg.nice hx).cd).of_le
      fin_le).continuousAt_jnorm.continuousWithinAt
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
    ((hb.nice hp).cd.of_le fin_le) ((hg.nice hp).cd.of_le fin_le)]
  apply (iteratedFDeriv_le_jnorm hle).trans
  apply le_ciSup₂ _ p hp
  refine (isCompact_sheet.bddAbove_image hc).mono (iUnion_subset fun x => ?_)
  exact fun _ ⟨hx, e⟩ => ⟨x, hx, e⟩

variable [SecondAPI] [SurfaceAPI]

theorem proj_continuous {ι : Type*} {l : Filter ι} {f : ι → Rep}
    (hf : ∀ i, Presented (f i)) (hg : Presented g)
    (h : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∃ n ≥ k, Rep.size (f i - g) n < ε) :
    Tendsto (fun i => item (hf i)) l (𝓝 (item hg)) := by
  rw [criterion]
  intro n x hx
  let l' := l ×ˢ 𝓝[disk] x
  have hy : Tendsto Prod.snd l' (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  let p : ι × V 3 → V 4 := tx 0 ∘ Prod.snd
  have ht : Tendsto p l' (𝓝 (tx 0 x)) := cd_slice.continuous.continuousAt.tendsto.comp hy
  have hm : ∀ᶠ z in l', p z ∈ sheet :=
    (show ∀ᶠ z in l', z.2 ∈ disk from tendsto_snd self_mem_nhdsWithin).mono fun z hz =>
      ⟨z.2, hz, rfl⟩
  have hc := hg.nice ⟨x, hx, rfl⟩
  have tj : TendsJet (n+1) l' (f ∘ Prod.fst) p g (tx 0 x) := by
    refine ⟨hc.cd.of_le fin_le,
      hm.mono fun z hz => ((hf z.1).nice hz).cd.of_le fin_le, fun k _ => ?_⟩
    apply ((hc.cd.continuousAt_iteratedFDeriv fin_le).tendsto.comp ht).congr_dist
    refine tendsto_order.2 ⟨fun _ ha => .of_forall fun _ => ha.trans_le dist_nonneg, ?_⟩
    intro ε hp
    filter_upwards [hm, tendsto_fst.eventually (h k ε hp)] with z hz hi
    obtain ⟨m, hm, hi⟩ := hi
    exact (dist_iter hg (hf _) hz hm).trans_lt hi
  have tj' : TendsJet n l' (fun z => jet (f z.1)) p (jet g) (tx 0 x) :=
    (TendsJet.id ht).prodMk ((tj.of_le (Nat.le_succ n)).prodMk (tj.fderiv_right le_rfl))
  exact ((cd_slice.contDiffAt.of_le fin_le).tendsJet hy).andThen
    (tj'.post ((cd_read hc.sliced).of_le fin_le))

variable [InitialAPI]

theorem open_of_spatial {U : Set IData} (hu : ∀ d ∈ U, d.Admissible)
    (ho : IsOpen (Datum.data ⁻¹' U)) : MarkedOpen U where
  admissible := hu
  jet a ha h := by
    by_contra! he
    obtain ⟨u, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose b hb hc hno using fun i => he i (u i) (hp i)
    have hm : Datum.data ⁻¹' U ∈ 𝓝 (item ha.present) := ho.mem_nhds h
    have he : ∀ᶠ i in atTop, item (hb i).present ∈ Datum.data ⁻¹' U := by
      refine (proj_continuous _ _ ?_) hm
      intro k ε hε
      filter_upwards [eventually_ge_atTop k, ht.eventually (gt_mem_nhds hε)] with i hi hi'
      exact ⟨i, hi, (hc i).trans hi'⟩
    obtain ⟨i, hi⟩ := he.exists
    exact hno i hi

/-- The remaining inclusion follows by finding close germs along a sequence. -/
theorem sufficient
    (represent : ∀ d : Datum, ∃ a : Rep, a.Germ ∧ a.data = d.data)
    (approx : ∀ {f : ℕ → Rep} {g : Rep} (hf : ∀ i, (f i).Germ) (hg : g.Germ),
      Tendsto (fun i => datum (hf i).compatible) atTop (𝓝 (datum hg.compatible)) →
        ∀ n : ℕ, ∀ ε > 0, ∃ (i : ℕ) (b : Rep),
          b.Germ ∧ b.data = (f i).data ∧ Rep.size (b - g) n < ε) :
    TopologyTheory := by
  have step (U : Set IData) (ho : IData.Open U) : IsOpen (Datum.data ⁻¹' U) := by
    refine isOpen_iff_mem_nhds.mpr fun d hd => ?_
    by_contra hn
    have := inducing.firstCountableTopology
    obtain ⟨e, he, hno⟩ := frequently_iff_seq_forall.mp
      (not_eventually.mp (mt eventually_mem_set.mp hn))
    obtain ⟨g, hg, eg⟩ := represent d
    choose f hf ef using fun i => represent (e i)
    have ht : Tendsto (fun i => datum (hf i).compatible) atTop (𝓝 (datum hg.compatible)) := by
      rw [show datum hg.compatible = d from Datum.ext eg]
      exact he.congr (fun i => Datum.ext (ef i).symm)
    obtain ⟨n, ε, hp, hi⟩ := ho.jet g hg (by rw [eg]; exact hd)
    obtain ⟨i, b, hb, eb, hsize⟩ := approx hf hg ht n ε hp
    exact hno i (show (e i).data ∈ U by rw [← ef, ← eb]; exact hi b hb hsize)
  exact {
    smooth := smooth_forms
    tendsto := fun hf hg h =>
      proj_continuous (fun i => presentation (hf i)) (presentation hg) fun k ε hp =>
        ((h k).eventually (gt_mem_nhds hp)).mono fun _ hi => ⟨k, le_rfl, hi⟩
    of_marked := fun h => h.present.admissible
    open_iff := fun _ => ⟨fun ho => ⟨ho.admissible, step _ ho⟩,
      fun h => (open_of_spatial h.1 h.2).toOpen⟩
    marked := fun _ => ⟨fun ho => open_of_spatial ho.admissible (step _ ho),
      MarkedOpen.toOpen⟩
  }

end Projection

/-! ## Spatial continuity and smooth division -/

abbrev Actual := {a : Rep // a.Germ}

def base (a : Actual) : Datum := datum a.2.compatible

def look (a : Actual) : Filter Actual := comap base (𝓝 (base a))

abbrev Op (E : Type) := Actual → V 3 → E

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Op E} {g : Op F} {x : V 3}

/-- Continuity in all spatial jets, through the disk, in geometric topology. -/
structure Strong (f : Op E) : Prop where
  test : ∀ a n, ∀ x ∈ disk, TendsJet n (look a ×ˢ 𝓝[disk] x)
    (f ∘ Prod.fst) Prod.snd (f a) x

theorem strong_reduced [SecondAPI] [SurfaceAPI] :
    Strong (fun a => reduced a.val) :=
  ⟨fun a => (criterion (f := Subtype.val) (fun a : Actual => presentation a.2.compatible)
    (presentation a.2.compatible)).mp (tendsto_comap : Tendsto base (look a) (𝓝 (base a)))⟩

def z (x : V 3) : ℝ := defZ (tx 0 x)

lemma cd_z : ContDiff ℝ ∞ z := contDiff_z.comp cd_slice

lemma z_pos' (hx : x ∈ interior disk) : 0 < z x := z_pos hx

lemma z_nonneg : 0 ≤ z x ↔ x ∈ disk :=
  defZ_nonneg.trans tx_mem_tube

lemma snd_disk (a x) : ∀ᶠ p in look a ×ˢ 𝓝[disk] x, p.2 ∈ disk :=
  tendsto_snd self_mem_nhdsWithin

lemma snd_limit (a x) : Tendsto Prod.snd (look a ×ˢ 𝓝[disk] x) (𝓝 x) :=
  tendsto_snd.mono_right nhdsWithin_le_nhds

namespace Strong

lemma cd (hf : Strong f) (a) (hx : x ∈ disk) : ContDiffAt ℝ ∞ (f a) x :=
  contDiffAt_infty.mpr fun n => (hf.test a n x hx).cd

lemma prod (hf : Strong f) (hg : Strong g) : Strong (fun a x => (f a x, g a x)) :=
  ⟨fun a n x hx => (hf.test a n x hx).prodMk (hg.test a n x hx)⟩

@[elab_without_expected_type]
lemma post (hf : Strong f) (φ : E → F)
    (h : ∀ a x, x ∈ disk → ContDiffAt ℝ ∞ φ (f a x)) :
    Strong (fun a x => φ (f a x)) :=
  ⟨fun a n x hx => (hf.test a n x hx).post ((h a x hx).of_le fin_le)⟩

lemma fixed {f : V 3 → E} (hf : ContDiff ℝ ∞ f) : Strong (fun _ => f) :=
  ⟨fun _ _ _ _ => (hf.contDiffAt.of_le fin_le).tendsJet (snd_limit ..)⟩

lemma partials (hf : Strong f) (i : Fin 3) : Strong (fun a => pd i (f a)) :=
  ⟨fun a n x hx => ((hf.test a (n+1) x hx).fderiv_right le_rfl).clm_apply
    (.fixed (c := Pi.single i 1))⟩

lemma smul {f : Op ℝ} (hf : Strong f) (hg : Strong g) :
    Strong (fun a x => f a x • g a x) :=
  ⟨fun a n x hx => (hf.test a n x hx).smul (hg.test a n x hx)⟩

lemma transfer {g : Op E} (hf : Strong f)
    (hg : ∀ a x, x ∈ disk → ContDiffAt ℝ ∞ (g a) x)
    (he : ∀ a x, x ∈ interior disk → f a x = g a x) : Strong g := by
  have eq (a x k) (hx : x ∈ disk) :
      iteratedFDeriv ℝ k (f a) x = iteratedFDeriv ℝ k (g a) x := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((hf.cd a hx).continuousAt_iteratedFDeriv fin_le).tendsto
      ((hg a x hx).continuousAt_iteratedFDeriv fin_le).tendsto ?_
    rw [← closure_interior_disk] at hx
    refine (mem_closure_iff_frequently.mp hx).mono fun y hy => ?_
    have e : f a =ᶠ[𝓝 y] g a :=
      mem_of_superset (isOpen_interior.mem_nhds hy) (he a)
    exact (e.iteratedFDeriv _ _).eq_of_nhds
  refine ⟨fun a n x hx => ⟨(hg a x hx).of_le fin_le,
    (snd_disk a x).mono fun _ hy => (hg _ _ hy).of_le fin_le, fun k hk => ?_⟩⟩
  rw [← eq a x k hx]
  exact ((hf.test a n x hx).iter k hk).congr' ((snd_disk a x).mono fun _ hy => eq _ _ _ hy)

end Strong

lemma z_simple (hx : z x = 0) : fderiv ℝ z x ≠ 0 := by
  have e : z = fun y => sph.factor y - 1 := by funext y; rw [z, defZ, sp_tx]
  have hr := rad_eq_one.mp (defZ_zero.mp hx)
  rw [sp_tx] at hr
  rw [e] at hx
  intro h
  rw [e, fderiv_sub_const] at h
  have hi := sph.fderiv_factor x x
  rw [h, hr, sub_eq_zero.mp hx] at hi
  norm_num at hi

open Division

private lemma Strong.div_z [CompleteSpace E] (hf : Strong f) (he : ∀ a x, z x = 0 → f a x = 0) :
    Strong (fun a => Division.quot z (f a)) where
  test a n x hx := by
    let l := look a ×ˢ 𝓝[disk] x
    have ht := snd_limit a x
    have tz (m : ℕ) : TendsJet m l (fun _ => z) Prod.snd z x :=
      (cd_z.contDiffAt.of_le fin_le).tendsJet ht
    by_cases hz : z x = 0
    case neg =>
      have hn := cd_z.continuous.continuousAt.eventually_ne hz
      have hh (a : Actual) : ∀ y, z y ≠ 0 →
          (z y)⁻¹ • f a y = Division.quot z (f a) y :=
        fun _ h => by rw [Division.quot, ite_eq_right h]
      refine (((tz n).inv hz).smul (hf.test a n x hx)).congr ?_ (hn.mono (hh a))
      exact (ht.eventually (eventually_eventually_nhds.mpr hn)).mono
        fun p hp => hp.mono (hh p.1)
    have hn := z_simple hz
    obtain ⟨q, cq, hq, hd⟩ := section_exists (by decide) cd_z.contDiffAt hn
    rw [hz] at cq hd
    have eg : ∀ᶠ y in 𝓝 x, ∀ a, f a y = (f a ∘ q) (y, z y) - (f a ∘ q) (y, 0) := by
      filter_upwards [hq, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hd]
        with y hy hy' a
      change z (q (y,0)) = 0 at hy'
      rw [Function.comp_apply, hy, Function.comp_apply, he _ _ hy', sub_zero]
    refine (tz (n+1)).quot (G := fun p => f p.1 ∘ q) (G₀ := f a ∘ q) ht hn ?_
      ((ht.eventually (eventually_eventually_nhds.mpr eg)).mono
        (fun p hp => hp.mono fun _ h => h p.1))
      (eg.mono fun _ h => h a)
    intro t _
    let I := Icc (0:ℝ) 1
    let step : (Actual × V 3) × ℝ → V 3 × ℝ := fun p => (p.1.2, p.2 * z p.1.2)
    have hs : Tendsto step (l ×ˢ 𝓝[I] t) (𝓝 (x,0)) := by
      rw [← show t * z x = 0 by rw [hz, mul_zero]]
      have hy := ht.comp (tendsto_fst (g := 𝓝[I] t))
      exact hy.prodMk_nhds ((tendsto_snd.mono_right nhdsWithin_le_nhds).mul
        (cd_z.continuous.continuousAt.tendsto.comp hy))
    rw [hz, mul_zero]
    refine ((cq.of_le fin_le).tendsJet hs).andThen ?_
    have eq : q (x,0) = x := by rw [← hz]; exact hq.self_of_nhds
    have tq := cq.continuousAt.tendsto.comp hs
    rw [eq] at tq ⊢
    refine (hf.test a (n+1) x hx).reindex ((tendsto_fst.comp tendsto_fst).prodMk
      (tendsto_nhdsWithin_iff.mpr ⟨tq, ?_⟩))
    have ti : ∀ᶠ p in l ×ˢ 𝓝[I] t, p.2 ∈ I := tendsto_snd self_mem_nhdsWithin
    filter_upwards [ti, hs.eventually hd, tendsto_fst.eventually (snd_disk a x)]
      with p ht hp hy
    exact z_nonneg.mp (hp.symm ▸ mul_nonneg ht.1 (z_nonneg.mpr hy))

/-- Continuous division across the rim. -/
lemma strong_cancel_z [CompleteSpace E]
    (hc : ∀ a x, x ∈ disk → ContDiffAt ℝ ∞ (f a) x)
    (hf : Strong (fun a x => z x • f a x)) : Strong f := by
  apply (hf.div_z (fun a x hx => by rw [hx, zero_smul])).transfer hc
  intro a x hx
  rw [Division.quot, ite_eq_right (z_pos' hx).ne', inv_smul_smul₀ (z_pos' hx).ne']

lemma strong_cancel_pow [CompleteSpace E] (n : ℕ)
    (hc : ∀ a x, x ∈ disk → ContDiffAt ℝ ∞ (f a) x)
    (hf : Strong (fun a x => z x ^ n • f a x)) : Strong f := by
  induction n with
  | zero =>
    simp only [pow_zero, one_smul] at hf
    exact hf
  | succ n ih =>
    apply ih
    simp only [pow_succ', mul_smul] at hf
    exact strong_cancel_z (fun a x hx =>
      (cd_z.contDiffAt.pow n).smul (hc a x hx)) hf

/-! ## Laurent algebra

Fields extendible with spatial continuity after allowing a fixed
power of z in the denominator.
-/

def Clears (f : Op E) (n : ℕ) : Prop :=
  ∃ r, Strong r ∧ ∀ a x, x ∈ interior disk → z x ^ n • f a x = r a x

def Laurent (f : Op E) : Prop := ∃ n, Clears f n

lemma Strong.laurent (hf : Strong f) : Laurent f :=
  ⟨0, f, hf, by simp⟩

lemma Laurent.strong [CompleteSpace E] (hf : Laurent f)
    (hc : ∀ a x, x ∈ disk → ContDiffAt ℝ ∞ (f a) x) : Strong f := by
  obtain ⟨n, r, hr, he⟩ := hf
  apply strong_cancel_pow n hc
  exact hr.transfer (fun a x hx => (cd_z.contDiffAt.pow n).smul (hc a x hx))
    (fun a x hx => (he a x hx).symm)

lemma Clears.raise {n m : ℕ} (hf : Clears f n) (hle : n ≤ m) : Clears f m := by
  obtain ⟨r, hr, he⟩ := hf
  refine ⟨_, (Strong.fixed (cd_z.pow (m-n))).smul hr, fun a x hx => ?_⟩
  rw [← he a x hx, smul_smul, ← pow_add, Nat.sub_add_cancel hle]

namespace Laurent

lemma congr {g : Op E} (hf : Laurent f)
    (he : ∀ a x, x ∈ interior disk → f a x = g a x) : Laurent g := by
  obtain ⟨n, r, hr, e⟩ := hf
  exact ⟨n, r, hr, fun a x hx => by rw [← he a x hx, e a x hx]⟩

lemma const (v : E) : Laurent (fun _ _ => v) :=
  (Strong.fixed contDiff_const).laurent

lemma prod (hf : Laurent f) (hg : Laurent g) :
    Laurent (fun a x => (f a x, g a x)) := by
  obtain ⟨n, hf⟩ := hf
  obtain ⟨m, hg⟩ := hg
  obtain ⟨r, hr, er⟩ := hf.raise (le_max_left n m)
  obtain ⟨s, hs, es⟩ := hg.raise (le_max_right n m)
  exact ⟨max n m, _, hr.prod hs, fun a x hx => Prod.ext (er a x hx) (es a x hx)⟩

@[elab_without_expected_type]
lemma one_hom (hf : Laurent f) (ψ : E → F) (hc : ContDiff ℝ ∞ ψ)
    (hh : ∀ (u : ℝ) e, ψ (u • e) = u • ψ e) :
    Laurent (fun a x => ψ (f a x)) := by
  obtain ⟨n, r, hr, he⟩ := hf
  refine ⟨n, _, hr.post ψ (fun _ _ _ => hc.contDiffAt), fun a x hx => ?_⟩
  rw [← hh, he a x hx]

@[elab_without_expected_type]
lemma clm (hf : Laurent f) (L : E →L[ℝ] F) :
    Laurent (fun a x => L (f a x)) :=
  hf.one_hom L L.contDiff L.map_smul

@[elab_without_expected_type]
lemma bilin (hf : Laurent f) (hg : Laurent g) (L : E →L[ℝ] F →L[ℝ] G) :
    Laurent (fun a x => L (f a x) (g a x)) := by
  obtain ⟨n, r, hr, er⟩ := hf
  obtain ⟨m, s, hs, es⟩ := hg
  have hc : ContDiff ℝ ∞ (fun p : E × F => L p.1 p.2) :=
    (L.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  refine ⟨n+m, _, (hr.prod hs).post _ (fun _ _ _ => hc.contDiffAt), fun a x hx => ?_⟩
  dsimp
  rw [← er a x hx, ← es a x hx, L.map_smul, smul_apply,
    map_smul, smul_smul, pow_add]

lemma add {g : Op E} (hf : Laurent f) (hg : Laurent g) : Laurent (fun a x => f a x + g a x) :=
  (hf.prod hg).one_hom (fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)
    (fun _ _ => (smul_add ..).symm)

lemma neg (hf : Laurent f) : Laurent (fun a x => -f a x) :=
  hf.one_hom Neg.neg contDiff_id.neg (fun _ _ => (smul_neg ..).symm)

lemma sub {g : Op E} (hf : Laurent f) (hg : Laurent g) : Laurent (fun a x => f a x - g a x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : Op ℝ} (hf : Laurent f) (hg : Laurent g) :
    Laurent (fun a x => f a x • g a x) :=
  hf.bilin hg (ContinuousLinearMap.lsmul ℝ ℝ)

lemma mul {f g : Op ℝ} (hf : Laurent f) (hg : Laurent g) :
    Laurent (fun a x => f a x * g a x) :=
  hf.smul hg

lemma inv_pow_z (n : ℕ) : Laurent (fun _ x => (z x ^ n)⁻¹) :=
  ⟨n, _, Strong.fixed (contDiff_const (c := (1:ℝ))), fun _ _ hx =>
    mul_inv_cancel₀ (pow_ne_zero _ (z_pos' hx).ne')⟩

lemma cd (hf : Laurent f) (a) (hx : x ∈ interior disk) : ContDiffAt ℝ ∞ (f a) x := by
  obtain ⟨n, r, hr, er⟩ := hf
  have hz : z x ^ n ≠ 0 := pow_ne_zero _ (z_pos' hx).ne'
  refine (((cd_z.contDiffAt.pow n).inv hz).smul
    (hr.cd a (interior_subset hx))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  change _ = (z y ^ n)⁻¹ • r a y
  rw [← er a y hy, inv_smul_smul₀ (pow_ne_zero _ (z_pos' hy).ne')]

lemma partials (hf : Laurent f) (i : Fin 3) : Laurent (fun a => pd i (f a)) := by
  obtain ⟨n, r, hr, er⟩ := hf
  have k : Laurent f := ⟨n, r, hr, er⟩
  have h₁ := (hr.partials i).laurent
  have h₂ := ((Strong.fixed (cd_z.pow n)).partials i).laurent
  refine ((inv_pow_z n).smul (h₁.sub (h₂.smul k))).congr fun a x hx => ?_
  have e : (z ^ n) • f a =ᶠ[𝓝 x] r a :=
    mem_of_superset (isOpen_interior.mem_nhds hx) (er a)
  rw [← e.pd_eq, pd_smul ((cd_z.differentiable (by simp) x).pow n)
    ((k.cd a hx).differentiableAt (by simp))]
  erw [add_sub_cancel_left]
  exact inv_smul_smul₀ (pow_ne_zero _ (z_pos' hx).ne') _

lemma fst {f : Op (E × F)} (hf : Laurent f) : Laurent (fun a x => (f a x).1) :=
  hf.clm (ContinuousLinearMap.fst ℝ E F)

lemma snd {f : Op (E × F)} (hf : Laurent f) : Laurent (fun a x => (f a x).2) :=
  hf.clm (ContinuousLinearMap.snd ℝ E F)

variable {ι : Type} [Fintype ι]

lemma proj {f : Op (ι → E)} (hf : Laurent f) (i) :
    Laurent (fun a x => f a x i) :=
  hf.clm (ContinuousLinearMap.proj i)

lemma sum {f : Actual → V 3 → ι → E} (hf : ∀ i, Laurent (fun a x => f a x i)) :
    Laurent (fun a x => ∑ i, f a x i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simpa using const (0 : E)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

lemma pi {f : Op (ι → E)} (hf : ∀ i, Laurent (fun a x => f a x i)) : Laurent f := by
  classical
  have h : Laurent (fun a x => ∑ i : ι, (Pi.single i (f a x i) : ι → E)) :=
    sum fun i => (hf i).clm (ContinuousLinearMap.single ℝ (fun _ => E) i)
  refine h.congr (fun a x _ => ?_)
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

variable {m n l : ℕ} {A : Op (Mat m n)}

lemma entry (hA : Laurent A) (i j) : Laurent (fun a x => A a x i j) := by
  change Laurent (E := Fin m → Fin n → ℝ) A at hA
  exact (hA.proj i).proj j

lemma matrix (h : ∀ i j, Laurent (fun a x => A a x i j)) : Laurent A := by
  change Laurent (E := Fin m → Fin n → ℝ) A
  exact pi fun i => pi fun j => h i j

lemma transpose (hA : Laurent A) : Laurent (fun a x => (A a x)ᵀ) :=
  matrix fun _ _ => hA.entry ..

lemma mat_mul {B : Op (Mat n l)} (hA : Laurent A) (hB : Laurent B) :
    Laurent (fun a x => A a x * B a x) := by
  apply matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact sum fun k => (hA.entry i k).mul (hB.entry k j)

lemma mulVec {v : Op (V n)} (hA : Laurent A) (hv : Laurent v) :
    Laurent (fun a x => A a x *ᵥ v a x) := by
  apply pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact sum fun k => (hA.entry i k).mul (hv.proj k)

end Laurent

end

open CEFE Cartan Sweep.Gauge

abbrev M₆ := Mat 6 6

variable {x : V 3}

/-! ## Laurent closure properties

For the gauge action we need not separately ask for
Laurentness of any inverses; we exploit gauge orthogonality.
-/

lemma qm_inv {H} (h : IsGauge H) :
    quotientMap H⁻¹ = (quotientMap H)⁻¹ := by
  refine Eq.symm (Matrix.inv_eq_right_inv ?_)
  rw [← h.quotientMap_mul h.inv, mat_mul_inv h.ortho.det_ne,
    quotientMap_one]

namespace Laurent

lemma pref {n : ℕ} {f : Op ℝ} {v : Op (V n)} (hf : Laurent f) (hv : Laurent v) :
    Laurent (fun a x => tx (f a x) (v a x)) := by
  apply pi
  intro i; cases i using Fin.cases with
  | zero => exact hf
  | succ i => simpa [tx] using hv.proj i

lemma bilinear {n : ℕ} {u v : Op (V n)} (hu : Laurent u) (hv : Laurent v) (A : Mat n n) :
    Laurent (fun a x => bil A (u a x) (v a x)) := by
  unfold bil dotProduct
  exact sum fun i => (hu.proj i).mul (((const A).mulVec hv).proj i)

lemma para {r : Op ℝ} {Q : Op M₄} {b : Op (V 4)}
    (hr : Laurent r) (hi : Laurent (fun a x => (r a x)⁻¹))
    (hq : Laurent Q) (hb : Laurent b) :
    Laurent (fun a x => parabolic (r a x) (Q a x) (b a x)) := by
  have h (v : V 6) : Laurent (fun a x =>
      parabolicAct (r a x) (Q a x) (b a x) v) := by
    unfold parabolicAct
    simp only [div_eq_mul_inv]
    refine (hr.mul (.const _)).pref ((hi.mul ?_).pref (hq.mulVec ?_))
    · exact ((const _).sub (hb.bilinear (.const _) _)).sub
        (((hb.bilinear hb _).mul (.const _)).mul (.const _))
    · exact (const _).add ((const _).smul hb)
  exact matrix fun i j => (h (Pi.single j 1)).proj i

variable {H : Op M₆}

lemma qm (h : Laurent H) : Laurent (fun a x => quotientMap (H a x)) :=
  matrix fun i j => h.entry i.succ.succ j.succ.succ

def Gauges (H : Op M₆) : Prop := ∀ a x, x ∈ interior disk → IsGauge (H a x)

lemma inv_mat (h : Laurent H) (hg : Gauges H) : Laurent (fun a x => (H a x)⁻¹) :=
  (((const tau).mat_mul h.transpose).mat_mul (.const tau)).congr fun a x hx =>
    (hg a x hx).ortho.adj_eq

lemma qmInv (h : Laurent H) (hg : Gauges H) :
    Laurent (fun a x => (quotientMap (H a x))⁻¹) :=
  (h.inv_mat hg).qm.congr fun a x hx => qm_inv (hg a x hx)

lemma shiftField (h : Laurent H) (hg : Gauges H) :
    Laurent (fun a x => shift (H a x)) := by
  unfold shift
  exact (h.qmInv hg).mulVec (pi fun i => (h.mulVec (.const Y₀)).proj i.succ.succ)

lemma inv_factor (h : Laurent H) : Laurent (fun a x => (factor (H a x))⁻¹) := by
  simp only [factor, inv_inv]
  exact (h.mulVec (.const X)).proj 1

lemma gI {f : Op Tcr} (hf : Laurent f) (h : Laurent H) :
    Laurent (fun a x => gaugeI (H a x) (f a x)) :=
  (h.mulVec (hf.clm Tcr.vecCL)).clm Tcr.ofVecCL

lemma gA {f : Op TAlg} (hf : Laurent f) (h : Laurent H) (hg : Gauges H) (i) :
    Laurent (fun a x => gaugeA (H a x) (pd i (H a) x) (f a x)) :=
  (((h.mat_mul (hf.clm TAlg.matCL)).sub (h.partials i)).mat_mul
    (h.inv_mat hg)).clm TAlg.ofMatCL

lemma gR {f : Op LorAlg} (hf : Laurent f) (h : Laurent H) (hg : Gauges H) :
    Laurent (fun a x => gaugeR (H a x) (f a x)) :=
  h.inv_factor.smul (((h.qm.mat_mul (hf.clm LorAlg.matCL)).mat_mul
    (h.qmInv hg)).clm LorAlg.ofMatCL)

lemma gauge {f : Op RawSp} (hf : Laurent f) (h : Laurent H) (hg : Gauges H) :
    Laurent (fun a => gaugeSp (f a) (H a)) := by
  change Laurent (E := Tcr × Sp3 TAlg × Sp3 LorAlg) f at hf
  unfold gaugeSp gaugeSpAt
  exact (hf.fst.gI h).prod ((pi fun i => (hf.snd.fst.proj i).gA h hg i).prod
    (pi fun i => (hf.snd.snd.proj i).gR h hg))

lemma row {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v w : Op E}
    (hu : Laurent u) (hv : Laurent v) (hw : Laurent w) :
    Laurent (fun a x => row3 (u a x) (v a x) (w a x)) := by
  apply pi
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

lemma br {u v : Op TAlg} (hu : Laurent u) (hv : Laurent v) :
    Laurent (fun a x => (u a x).br (v a x)) := by
  have h := hu.clm TAlg.matCL
  have g := hv.clm TAlg.matCL
  refine (((h.mat_mul g).sub (g.mat_mul h)).clm TAlg.ofMatCL).congr fun a x _ => ?_
  exact (congrArg TAlg.ofMat (TAlg.mat_br _ _).symm).trans (TAlg.ofMat_mat _)

lemma gamma {u : Op TAlg} (hu : Laurent u) :
    Laurent (fun a x => (u a x).γ) := by
  change Laurent (E := ℝ × V 4 × V 4 × LorAlg) u at hu
  exact hu.snd.snd.snd

lemma fromA {u : Op (Sp3 TAlg)} (hu : Laurent u) (κ : ℝ) :
    Laurent (fun a x => admFromA κ (u a x) (parts3 (u a) x)) := by
  have hp : Laurent (fun a x => pair3 TAlg.br (u a x)) :=
    row ((hu.proj 1).br (hu.proj 2)) ((hu.proj 2).br (hu.proj 0)) ((hu.proj 0).br (hu.proj 1))
  have hc : Laurent (fun a x => curl3 (parts3 (u a) x)) :=
    row (((hu.partials 1).proj 2).sub ((hu.partials 2).proj 1))
      (((hu.partials 2).proj 0).sub ((hu.partials 0).proj 2))
      (((hu.partials 0).proj 1).sub ((hu.partials 1).proj 0))
  unfold admFromA
  exact (const (unitTractor κ)).prod (hu.prod (pi fun i => ((hc.add hp).proj i).gamma))

lemma spin {v : Op (V 3)} {R : Op M₃} (hv : Laurent v) (hr : Laurent R) :
    Laurent (fun a x => spinSlots (v a x) (R a x)) :=
  hv.prod (row (hr.entry 2 1) (hr.entry 0 2) (hr.entry 1 0))

end Laurent

/-! ## Scaling the coframe -/

lemma upper_unique {n : ℕ} {A B : Mat n n}
    (ha : ∀ i j, j < i → A i j = 0) (hb : ∀ i j, j < i → B i j = 0)
    (pa : ∀ i, 0 < A i i) (pb : ∀ i, 0 < B i i)
    (gram : Aᵀ * A = Bᵀ * B) : A = B := by
  ext i j
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    have m (l) : A i i * A i l = B i i * B i l := by
      have rest : ∑ k ∈ Finset.univ.erase i, A k i * A k l =
          ∑ k ∈ Finset.univ.erase i, B k i * B k l := by
        apply Finset.sum_congr rfl
        intro k hk
        rcases (Finset.mem_erase.mp hk).1.lt_or_gt with h | h
        · rw [ih k h, ih k h]
        · rw [ha _ _ h, hb _ _ h, zero_mul, zero_mul]
      have e := congrArg (fun M => M i l) gram
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), rest] at e
      exact add_right_cancel e
    have eq := (mul_self_inj_of_nonneg (pa i).le (pb i).le).mp (m i)
    apply mul_left_cancel₀ (pa i).ne'
    rw [m j, eq]

lemma chol_scale {n : ℕ} {A : Mat n n} (ha : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cholesky (c ^ 2 • A) = c • cholesky A := by
  have hb := ha.smul (sq_pos_of_pos hc)
  refine upper_unique (cholesky_upper _) ?_ (cholesky_diag_pos hb)
    (fun i => mul_pos hc (cholesky_diag_pos ha i)) ?_
  · intro i j h
    rw [Matrix.smul_apply, cholesky_upper _ _ _ h, smul_zero]
  · rw [cholesky_spec hb, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      cholesky_spec ha, smul_smul, sq]

/-! ## Input ADM data

It will be convenient to take them everywhere from the smooth
reduced forms via `z`, not using point values of the physical
data at the boundary (only need the interior for Laurentness).
-/

def q : Op M₃ := fun a x => (reduced a.val x).1
def b : Op M₃ := fun a x => (reduced a.val x).2

lemma pos_q (a) (hx : x ∈ disk) : (q a x).PosDef :=
  fst_pos (presentation a.2.compatible) hx

def d (a : Actual) : Data := fun x => (z x ^ 2)⁻¹ • (q a x, b a x)

lemma pos_h (a) (hx : x ∈ interior disk) : ((d a).h x).PosDef :=
  (pos_q a (interior_subset hx)).smul (inv_pos.mpr (sq_pos_of_pos (z_pos' hx)))

def frame (a) (x) := cholesky ((d a).h x)

lemma frame_eq (a) (hx : x ∈ interior disk) :
    frame a x = (z x)⁻¹ • cholesky (q a x) := by
  change cholesky ((z x ^ 2)⁻¹ • _) = _
  rw [← inv_pow, chol_scale (pos_q a (interior_subset hx)) (inv_pos.mpr (z_pos' hx))]

lemma frame_inv (a) (hx : x ∈ interior disk) :
    (frame a x)⁻¹ = z x • (cholesky (q a x))⁻¹ := by
  rw [frame_eq a hx, mat_inv_real_smul, inv_inv]

lemma laurent_z_inv : Laurent (fun _ x => (z x)⁻¹) := by
  simpa only [pow_one] using Laurent.inv_pow_z 1

lemma strong_z : Strong (fun _ => z) := Strong.fixed cd_z

section
variable [SecondAPI] [SurfaceAPI]

lemma strong_q : Strong q :=
  strong_reduced.post Prod.fst (fun _ _ _ => contDiffAt_fst)

lemma strong_coframe : Strong (fun a x => cholesky (q a x)) :=
  strong_q.post cholesky (fun a _ hx => contDiffAt_cholesky (pos_q a hx))

lemma strong_coframe_inv : Strong (fun a x => (cholesky (q a x))⁻¹) :=
  strong_coframe.post Inv.inv (fun a _ hx =>
    contDiffAt_id.matrix_inv (det_cholesky_pos (pos_q a hx)).ne')

lemma laurent_d : Laurent d :=
  (Laurent.inv_pow_z 2).smul strong_reduced.laurent

lemma laurent_h : Laurent (fun a => (d a).h) := laurent_d.fst

lemma laurent_k : Laurent (fun a => (d a).k) := laurent_d.snd

lemma laurent_h_inv : Laurent (fun a x => ((d a).h x)⁻¹) := by
  have h := strong_q.post Inv.inv fun a _ hx =>
    contDiffAt_id.matrix_inv (((Matrix.isUnit_iff_isUnit_det _).mp
      (pos_q a hx).isUnit).ne_zero)
  refine ((Strong.fixed (cd_z.pow 2)).smul h).laurent.congr fun a x _ => ?_
  change _ = ((z x ^ 2)⁻¹ • q a x)⁻¹
  rw [mat_inv_real_smul, inv_inv]

lemma laurent_frame : Laurent frame :=
  (laurent_z_inv.smul strong_coframe.laurent).congr fun a _ hx => (frame_eq a hx).symm

lemma laurent_frame_inv : Laurent (fun a x => (frame a x)⁻¹) :=
  (strong_z.smul strong_coframe_inv).laurent.congr fun a _ hx => (frame_inv a hx).symm

lemma laurent_christ (i) :
    Laurent (fun a x => christSlot ((d a).h x) (parts3 (d a).h x) i) := by
  apply Laurent.matrix
  intro k j
  simp only [christSlot, Matrix.of_apply]
  exact (Laurent.const _).mul (Laurent.sum fun l =>
    (laurent_h_inv.entry k l).mul ((((laurent_h.partials i).entry j l).add
      ((laurent_h.partials j).entry i l)).sub ((laurent_h.partials l).entry i j)))

lemma laurent_partial_frame (i) :
    Laurent (fun a x => fderiv ℝ cholesky ((d a).h x) (parts3 (d a).h x i)) :=
  (laurent_frame.partials i).congr fun a _ hx =>
    pd_comp ((contDiffAt_cholesky (k := ∞) (pos_h a hx)).differentiableAt (by simp))
      ((laurent_h.cd a hx).differentiableAt (by simp))

lemma laurent_leg (i) : Laurent (fun a x => admLeg ((d a).h x) i) := by
  unfold admLeg
  exact (Laurent.const 0).pref (Laurent.pi fun j => laurent_frame.entry j i)

lemma laurent_gamma (i) :
    Laurent (fun a x => admGamma ((d a).h x) ((d a).k x) (parts3 (d a).h x) i) := by
  have hk : Laurent (fun a x => (d a).k x i) :=
    Laurent.pi fun j => laurent_k.entry i j
  exact (laurent_frame_inv.transpose.mulVec hk).spin
    (((laurent_frame.mat_mul (laurent_christ i)).sub (laurent_partial_frame i)).mat_mul
      laurent_frame_inv)

lemma laurent_admA : Laurent (fun a => admA 1 (d a)) := by
  apply Laurent.pi
  intro i
  exact (Laurent.const (0:ℝ)).prod ((laurent_leg i).prod
    (((Laurent.const (-(1/2):ℝ)).smul (laurent_leg i)).prod (laurent_gamma i)))

lemma laurent_adm : Laurent (fun a => adm 1 (d a)) :=
  laurent_admA.fromA 1

end

/-! ## Normalizing gauge

Using the coframe scaling we identify the Lorentz map as the
identity. And the shift already has a continuous representative
(no poles); this will be important for the adapter.
-/

lemma leg_scale {h : M₃} (hp : h.PosDef) {c : ℝ} (hc : 0 < c) (i) :
    admLeg (c ^ 2 • h) i = c • admLeg h i := by
  rw [admLeg, chol_scale hp hc, admLeg]
  funext j
  cases j using Fin.cases with
  | zero => exact (smul_zero c).symm
  | succ j => simp [tx, Matrix.col]

lemma lor_one {h : M₃} (hp : h.PosDef) {c : ℝ} (hc : 0 < c)
    (hn : (legLor c (tx 1 0) (admLeg h) h).det ≠ 0) :
    legLor c (tx 1 0) (admLeg h) h = 1 := by
  unfold legLor at *
  simp only [abs_of_pos hc, div_self hc.ne', leg_scale hp hc, inv_smul_smul₀ hc.ne'] at *
  rw [Matrix.det_mul] at hn
  exact mat_mul_inv (left_ne_zero_of_mul hn)

def u : Op (V 4) := fun a x =>
  tx (b a x 0 0 / q a x 0 0)
    ((cholesky (q a x))⁻¹ᵀ *ᵥ parts3 z x)

def G : Op M₆ := fun a => normGauge z (d a)

def N : Op RawSp := fun a => normADM 1 z (d a)

lemma strong_u [SecondAPI] [SurfaceAPI] : Strong u :=
  (strong_reduced.prod (strong_coframe_inv.prod
    (Strong.fixed (f := parts3 z) (contDiff_pi.mpr fun i => cd_z.pd i (by simp))))).post
    (fun p => tx (p.1.2 0 0 / p.1.1 0 0) (p.2.1ᵀ *ᵥ p.2.2))
    (fun a _ hx => ((contDiffAt_fst.snd.matrix_elem ..).div
      (contDiffAt_fst.fst.matrix_elem ..) (pos_q a hx).diag_pos.ne').tx
        (contDiffAt_snd.fst.matrix_transpose.matrix_mulVec contDiffAt_snd.snd))

section
variable [CEFE.InitialAPI]

lemma gauge_G : Laurent.Gauges G :=
  fun a _ hx => (future_normGauge (pos_h a hx) (z_pos' hx).ne').gauge

lemma G_eq (a) (hx : x ∈ interior disk) :
    G a x = parabolic (z x) 1 (u a x) := by
  have hn := (gauge_G a x hx).det_quotientMap
  rw [G, normGauge, normGaugeSlot, parabolic_quotientMap] at hn
  have hz := z_pos' hx
  have hr : (d a).k x 0 0 / (d a).h x 0 0 = b a x 0 0 / q a x 0 0 :=
    mul_div_mul_left _ _ (show (z x ^ 2)⁻¹ ≠ 0 by positivity)
  have hm : (cholesky ((d a).h x))⁻¹ = z x • (cholesky (q a x))⁻¹ :=
    frame_inv a hx
  rw [G, normGauge, normGaugeSlot, lor_one (pos_h a hx) hz hn, hr,
    hm, Matrix.transpose_smul, Matrix.smul_mulVec, inv_smul_smul₀ hz.ne']
  rfl

lemma N_Ω (a) (hx : x ∈ interior disk) : (N a x).I.Ω = z x := by
  change (gaugeI (G a x) (unitTractor 1)).Ω = _
  rw [gaugeI_Ω _ (gauge_G a x hx), G_eq a hx, parabolic_factor]
  exact mul_one _

lemma N_n (a) (hx : x ∈ interior disk) : (N a x).I.n = u a x := by
  change (gaugeI (G a x) (unitTractor 1)).n = _
  rw [gaugeI_n _ (gauge_G a x hx), G_eq a hx, parabolic_quotientMap,
    parabolic_shift _ _ _ (by simp), Matrix.one_mulVec]
  exact (zero_add _).trans (one_smul ℝ _)

variable [SecondAPI] [SurfaceAPI]

lemma laurent_G : Laurent G :=
  (strong_z.laurent.para laurent_z_inv (.const 1) strong_u.laurent).congr
    fun a _ hx => (G_eq a hx).symm

lemma laurent_N : Laurent N :=
  laurent_adm.gauge laurent_G gauge_G

lemma laurent_s : Laurent (fun a x => (N a x).I.s) := by
  have h : Laurent (E := (ℝ × V 4 × ℝ) × Sp3 TAlg × Sp3 LorAlg) N := laurent_N
  exact h.fst.snd.snd

end

/-! ## Final gauge

The smooth adapter depends on the first two slots of the tractor,
except that its shift is linear in the last slot. Thus it is enough
to have continuous representatives of those first two slots.
-/

def A : Op M₆ := fun a x => adapter (z x, u a x, 1)

def H : Op M₆ := fun a x => adapter (N a x).I

section
variable [AdapterAPI]

lemma adapter_eq (I : Tcr) :
    let B := adapter (I.Ω, I.n, 1)
    parabolic 1 (quotientMap B) (I.s • shift B) = adapter I := by
  have hd := (future_adapter (I.Ω, I.n, 1)).gauge.det_quotientMap
  simp only [adapter, parabolic_quotientMap] at hd ⊢
  rw [parabolic_shift _ _ _ hd, smul_smul]
  congr 2
  simp only [normalCut, Tcr.Ω, Tcr.n, Tcr.s, mul_one, ← mul_div_assoc]
  rw [mul_comm I.2.2]

lemma gauge_A : Laurent.Gauges A :=
  fun _ _ _ => (future_adapter _).gauge

lemma gauge_H : Laurent.Gauges H :=
  fun _ _ _ => (future_adapter _).gauge

variable [SecondAPI] [SurfaceAPI]

lemma strong_A : Strong A :=
  (strong_z.prod (strong_u.prod (Strong.fixed (contDiff_const (c := (1:ℝ)))))).post
    adapter (fun _ _ _ => cd_adapter.contDiffAt)

variable [CEFE.InitialAPI]

lemma laurent_H : Laurent H := by
  have h := strong_A.laurent
  refine ((Laurent.const 1).para (.const _) h.qm
    (laurent_s.smul (h.shiftField gauge_A))).congr fun a x hx => ?_
  rw [A, ← N_Ω a hx, ← N_n a hx]
  exact adapter_eq _

theorem laurent_spLift : Laurent (fun a => spLift z (d a)) :=
  laurent_N.gauge laurent_H gauge_H

end

/-! ## Stability and conclusion -/

open Sweep Sweep.Gloss Ultra

variable [SecondAPI] [SurfaceAPI]

lemma d_eq (a : Actual) (hx : x ∈ interior disk) :
    d a x = a.val.wall.floorData x := by
  change (defZ (tx 0 x) ^ 2)⁻¹ • reduced a.val x = _
  have hp := z_pos hx
  rw [(nice a.2.compatible ⟨x, interior_subset hx, rfl⟩).reduced_data hx,
    inv_smul_smul₀ (by positivity)]
  simp only [Rep.data, Wall.data, indicator_of_mem hx]
  rfl

variable [DisplayAPI] [PaneAPI]

lemma spec (a : Actual) (hx : x ∈ disk) :
    ContDiffAt ℝ ∞ (footRaw a.val.wall) x ∧
      (x ∈ interior disk → spLift z (d a) x = footRaw a.val.wall x) := by
  obtain ⟨U, sub, h⟩ := a.2.pane
  have hp := sub ⟨x, hx, rfl⟩
  have hd := display_smooth h
  refine ⟨hd.cd_foot hp, fun hx => ?_⟩
  rw [hd.foot x hx hp]
  exact spLift_congr .rfl (mem_of_superset (isOpen_interior.mem_nhds hx) (fun _ => d_eq a))

variable [CEFE.InitialAPI] [AdapterAPI]

lemma strong_foot : Strong (fun a => footRaw a.val.wall) :=
  (laurent_spLift.congr fun a _ hx => (spec a (interior_subset hx)).2 hx).strong
    (fun a _ hx => (spec a hx).1)

public theorem buildTopology [ADS.InitialAPI] [CompatibleAPI] [FootAPI] : TopologyTheory := by
  apply sufficient (fun d => d.admissible.exists_germ)
  intro f g hf hg ht n ε hp
  let b : Hy Rep := f UIdx.index
  have hi : Tendsto (@UIdx.index) uf atTop := tendsto_atTop.2 ev_index
  let u (i : UIdx) : Actual := ⟨@b i, hf _⟩
  have hu : Tendsto u uf (look ⟨g, hg⟩) :=
    tendsto_comap_iff.mpr (ht.comp hi)
  obtain ⟨c, hc, he⟩ := FootAPI.realize (b := b) hg (.of_forall (hf _))
    (fun k x hx =>
      (without_expected_type (strong_foot.test ⟨g, hg⟩ k x hx).reindex (hu.prodMap tendsto_id))) n
  obtain ⟨i, hi, ht⟩ := (hc.and (he.eventually (gt_mem_nhds hp))).exists
  exact ⟨@UIdx.index i, @c i, hi.1, hi.2, ht⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Geo.buildTopology

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Geo
