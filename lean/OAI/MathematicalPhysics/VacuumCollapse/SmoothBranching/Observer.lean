module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManImplicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Tactic.ScopedNS

/-!
# Observer launches and crossings: proofs

Launch phase coordinates, smooth return to slice, avoidance, crossing,
continuity and transfer. Corresponds to general observer arguments in the
manuscript's *Observers and the sky* (proof of Causal reduction, Parts 2–3)
and Ik2.1. We work with a general exceptional set in phase space; we always
use transverse stopping at the initial slice (not at a horizon) as in Ik2.1,
avoiding the need for a smooth section on arrival.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Observer

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Topology MeasureTheory Lor
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local irreducible] Lives flow CdWithinAt HasJacWithinAt jac

/-! ### Momentum parametrization, linear algebra -/

section Algebra
variable {c : Cone 4} {A : Mat 4 3} {v : V 4}

lemma rad_pos {g : Mat 3 3} (h : g.PosDef) (p : V 3) : 0 < 1 + bil g p p :=
  add_pos_of_pos_of_nonneg one_pos (h.posSemidef.bil_nonneg _)

lemma unitLift (hc : c.Good) (ha : (pull c.g A).PosDef) (p : V 3) :
    c.time (c.unitLift A p) ∧ bil c.g (c.unitLift A p) (c.unitLift A p) = -1 := by
  have hu : bil c.g (c.unitLift A p) (c.unitLift A p) = -1 := by
    rw [Cone.unitLift, bil_add_self hc.isSymm, bil_smul_smul, hc.normal_unit ha,
      bil_smul_right, hc.normal_perp' ha, ← bil_pull, Real.sq_sqrt (rad_pos ha p).le]
    ring
  rw [hc.time_iff (hc.normal_time ha), hu]
  refine ⟨⟨neg_neg_of_pos one_pos, ?_⟩, rfl⟩
  rw [Cone.unitLift, bil_add_right, hc.normal_perp ha, bil_smul_right, hc.normal_unit ha,
    zero_add, mul_neg_one]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr (rad_pos ha p))

lemma proj_lift (hc : c.Good) (ha : (pull c.g A).PosDef) (p : V 3) :
    proj c.g A *ᵥ c.unitLift A p = p := by
  rw [Cone.unitLift, Matrix.mulVec_add, proj_mulVec_mulVec ha.det_ne, Matrix.mulVec_smul,
    (hc.normal_isUnitNormal ha).proj_zero, smul_zero, add_zero]

lemma lift_proj (hc : c.Good) (ha : (pull c.g A).PosDef) (ht : c.time v)
    (hu : bil c.g v v = -1) : c.unitLift A (proj c.g A *ᵥ v) = v := by
  have hn := hc.normal_isUnitNormal ha
  have he : 1 + bil (pull c.g A) (proj c.g A *ᵥ v) (proj c.g A *ᵥ v) =
      bil c.g (c.normal A) v ^ 2 := by
    linear_combination hu - hn.bil_decomp v v
  rw [Cone.unitLift, he, Real.sqrt_sq_eq_abs, abs_of_neg (hc.bil_time (hc.normal_time ha) ht),
    neg_smul]
  exact hn.decomp v

lemma map_lift {d : Cone 4} {B : Mat 4 4} (hc : c.Good) (ha : (pull c.g A).PosDef)
    (he : d.pull B = c) (p : V 3) :
    B *ᵥ c.unitLift A p = d.unitLift (B * A) p := by
  subst c
  obtain ⟨hd, hb⟩ := Cone.pull_good_iff.mp hc
  rw [Cone.pull_g, ← pull_mul] at ha
  rw [Cone.unitLift, Cone.unitLift, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
    hd.normal_pull hb ha, Cone.pull_g, ← pull_mul]

end Algebra

section Smooth
variable {m : ℕ} {C : V m → Cone 4} {A : V m → Mat 4 3} {x : V m}

structure Frame (C : V m → Cone 4) (A : V m → Mat 4 3) (x : V m) : Prop where
  good : (C x).Good
  spacelike : (pull (C x).g (A x)).PosDef
  cont : ContinuousAt C x
  mat : ContDiffAt ℝ 1 (fun z => (C z).g) x
  frame : ContDiffAt ℝ 1 A x

lemma Frame.lift (h : Frame C A x) (p : V 3) :
    CdAt (flat m ×ᵐ flat 3) (flat 4) 1 (fun z => (C z.1).unitLift (A z.1) z.2) (x, p) := by
  have hn := Cone.contDiffAt_normal h.cont h.mat h.frame h.good h.spacelike
  have h₁ : ContDiffAt ℝ 1 Prod.fst (x, p) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ 1 Prod.snd (x, p) := contDiffAt_snd
  have hb := ((h.mat.pull h.frame).comp _ h₁).bil h₂ h₂
  rw [cdAt_iff_contDiffAt]
  have hn' := hn.comp _ h₁
  exact ((h.frame.comp _ h₁).matrix_mulVec h₂).add
      (((contDiffAt_const.add hb).sqrt (rad_pos h.spacelike p).ne').smul hn')

lemma Frame.read (h : Frame C A x) (v : V 4) :
    CdAt (flat m ×ᵐ flat 4) (flat 3) 1 (fun z => proj (C z.1).g (A z.1) *ᵥ z.2) (x, v) := by
  rw [cdAt_iff_contDiffAt]
  have h₁ : ContDiffAt ℝ 1 Prod.fst (x, v) := contDiffAt_fst
  have h' := (h.mat.proj h.frame h.spacelike.det_ne).comp _ h₁
  exact h'.matrix_mulVec contDiffAt_snd

end Smooth

/-! ### Launches -/

section Launch
variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}

lemma launch_unit (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hi : range σ ⊆ M)
    (l : Initial) : g.UnitTime (g.launch σ l) :=
  unitLift (hg.good _ (hi (mem_range_self _))) (hs.spacelike _) _

lemma exists_launch {p : Tangent N} (hs : g.InitialSlice σ) (hg : g.Regular 2 M)
    (hi : range σ ⊆ M) (hp : p.base ∈ range σ) (hu : g.UnitTime p) :
    ∃ l, g.launch σ l = p := by
  obtain ⟨x, v⟩ := p
  change x ∈ _ at hp
  obtain ⟨z, rfl⟩ := hp
  exact ⟨(z, _), congrArg (Tangent.mk (σ z))
    (lift_proj (hg.good _ (hi (mem_range_self _))) (hs.spacelike z) hu.1 hu.2)⟩

lemma injective_launch (hs : g.InitialSlice σ) (hg : g.Regular 2 M)
    (hi : range σ ⊆ M) (hinj : Function.Injective σ) :
    Function.Injective (g.launch σ) := by
  rintro ⟨z, p⟩ ⟨z', p'⟩ he
  obtain rfl : z = z' := hinj (congrArg Tangent.base he)
  have hl := proj_lift (hg.good _ (hi (mem_range_self z))) (hs.spacelike z)
  exact congrArg (Prod.mk z) (Function.LeftInverse.injective hl (congrArg Tangent.vec he))

lemma map_launch {N' : Mfd 4} {g' : Lor N'} {M' : Set N'} {σ' : V 3 → N'} {f : N → N'}
    {l : Initial} (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (_ : g'.Regular 2 M')
    (hf : g.LocalIso g' 2 M M' f) (hl : σ l.1 ∈ M) (he : f ∘ σ =ᶠ[𝓝 l.1] σ') :
    tangentMap N N' f (g.launch σ l) = g'.launch σ' l := by
  rw [launch, launch, ← jac_congr (M := flat 3) (N := N') (f' := σ') he, ← he.eq_of_nhds,
    jac_comp l.1 (hf.cdAt_one hl) ((hs.cd _).of_le (by decide))]
  exact congrArg (Tangent.mk _) (map_lift (hg.good _ hl) (hs.spacelike _) (hf.cone _ hl) _)

/-- Coordinate representation and its inverse. -/
lemma chart_launch (hs : g.InitialSlice σ) (hg : g.Regular 2 M)
    (hi : range σ ⊆ M) {x : N} {z : V 3} (hz : σ z ∈ (N.chart x).source) :
    ∃ C A, Frame C A z ∧ ∀ᶠ w in 𝓝 z, ∀ p,
      let v := Tangent.coord N (N.chart x) (g.launch σ (w, p))
      v = (C w).unitLift (A w) p ∧ proj (C w).g (A w) *ᵥ v = p := by
  let e := N.chart x
  let C := (g.inChart e).cone ∘ e ∘ σ
  let A := jac (flat 3) (flat 4) (e ∘ σ)
  have hf := g.isoEmb_chart₁ (N.isChart x)
  have hm (w) := hi (mem_range_self w)
  have hJ {w} (hw : σ w ∈ e.source) :
      A w = jac N (flat 4) e (σ w) * jac (flat 3) N σ w :=
    jac_comp w (hf.cdAt_one hw) ((hs.cd _).of_le (by decide))
  have hc {w} (hw : σ w ∈ e.source) : (C w).Good :=
    (Cone.pull_good_iff.mp ((hf.cone _ hw).symm ▸ hg.good _ (hm w))).1
  have ha {w} (hw : σ w ∈ e.source) : (pull (C w).g (A w)).PosDef := by
    have he : (C w).pull _ = _ := hf.cone _ hw
    rw [hJ hw, pull_mul, ← Cone.pull_g, he]
    exact hs.spacelike _
  have hσ := cdAt_flat_iff.mp ((hs.cd z).chart hz)
  have hm' := (hg.smooth _ (hm z) x hz).comp z hσ
  refine ⟨C, A, ⟨hc hz, ha hz, ?_, hm'.of_le (by decide), ?_⟩, ?_⟩
  · have h := (hg.cont _ (hm z) x hz).continuousAt (hg.isOpen.mem_nhds (hm z))
    exact h.tendsto.comp (hs.cd z).continuousAt
  · have hj := (matCL 4 3).symm.contDiff.contDiffAt.comp z (hσ.fderiv_right (m := 1) (by decide))
    unfold A jac
    exact hj
  filter_upwards [(hs.cd z).continuousAt (e.open_source.mem_nhds hz)] with w hw p
  have hv : Tangent.coord N e (g.launch σ (w, p)) = (C w).unitLift (A w) p := by
    rw [hJ hw]
    exact map_lift (hg.good _ (hm w)) (hs.spacelike _) (hf.cone _ hw) _
  exact ⟨hv, hv.symm ▸ proj_lift (hc hw) (ha hw) p⟩

lemma cd_launch (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hi : range σ ⊆ M) :
    Cd (flat 3 ×ᵐ flat 3) (N.TM hg.reg₂) 1 (g.launch σ) := by
  intro l
  have hσ := (hs.cd l.1).of_le (show 1 ≤ _ by decide)
  have hb := hσ.comp_fst (N := flat 3) l
  refine cdAt_tangent_iff.mpr ⟨hb, fun x hx => ?_⟩
  obtain ⟨C, A, h, he⟩ := chart_launch hs hg hi (z := l.1) hx
  exact (h.lift l.2).congr_of_eventuallyEq
    (((continuous_fst.tendsto l).eventually he).mono fun m hm => (hm m.2).1)

lemma reader (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hi : range σ ⊆ M)
    (l : Initial) :
    ∃ r, CdAt (flat 3 ×ᵐ N.TM hg.reg₂) (flat 3) 1 r (l.1, g.launch σ l) ∧
      ∀ᶠ z in 𝓝 l.1, ∀ p, r (z, g.launch σ (z, p)) = p := by
  obtain ⟨C, A, h, he⟩ := chart_launch hs hg hi (N.mem (σ l.1))
  have hr := (flat 3 ×ᵐ N.TM hg.reg₂).reg_one (l.1, g.launch σ l)
  exact ⟨_, (hr.fst.prodMk (hr.snd.tangentCoord (N.mem _))).andThen (h.read _),
    he.mono fun _ hz p => (hz p).2⟩

lemma isEmbedding_launch (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hi : range σ ⊆ M)
    (he : IsEmbedding σ) : IsEmbedding (g.launch σ) := by
  refine ⟨isInducing_iff_nhds.mpr fun l => ?_, injective_launch hs hg hi he.injective⟩
  apply le_antisymm (tendsto_iff_comap.mp ((cd_launch hs hg hi).continuous.tendsto l))
  let F := comap (g.launch σ) (𝓝 (g.launch σ l))
  have h : Tendsto (g.launch σ) F (𝓝 (g.launch σ l)) := tendsto_comap
  have h₁ : Tendsto Prod.fst F (𝓝 l.1) :=
    he.tendsto_nhds_iff.mpr ((Tangent.continuous_base.tendsto _).comp h)
  refine tendsto_id'.mp (h₁.prodMk_nhds (my := Prod.snd) (y := l.2) ?_)
  obtain ⟨r, hr, hr'⟩ := reader hs hg hi l
  rw [← hr'.self_of_nhds l.2]
  exact (hr.continuousAt.tendsto.comp (h₁.prodMk_nhds h)).congr'
    ((h₁.eventually hr').mono fun m hm => hm m.2)

end Launch

attribute [local irreducible] launch

/-! ### Almost-everywhere avoidance

For phase-space avoidance, return locally from phase space to the launch
section by solving for the intersection. This gives a smooth map to label
space, which we use on countably many sets covering the incidence relation.
For base-space avoidance, additionally parametrize the shell over the
exceptional set, also just locally.
-/

section Phase
variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}

lemma transverse_aux {G : Mat 4 4} {v : V 4} {A : Mat 4 3}
    (hv : bil G v v < 0) (ha : (pull G A).PosDef)
    (a : V 1) (b : V 3) (h : Matrix.replicateCol (Fin 1) v *ᵥ a = A *ᵥ b) :
    a = 0 ∧ b = 0 := by
  have h' : a 0 • v = A *ᵥ b := by
    rw [← h]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have he : a 0 ^ 2 * bil G v v = bil (pull G A) b b := by
    rw [← bil_smul_smul, h', bil_pull]
  have h0 : a 0 = 0 := by
    by_contra hn
    exact not_lt_of_ge (ha.posSemidef.bil_nonneg b) <|
      he ▸ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) hv
  rw [h0, zero_pow (by decide), zero_mul] at he
  refine ⟨?_, not_not.mp fun hn => (ha.bil_pos hn).ne he⟩
  exact funext fun i => (Subsingleton.elim 0 i) ▸ h0

variable [GeoAPI]

lemma recover (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hi : range σ ⊆ M)
    {p : Tangent N} {t : ℝ} {l : Initial}
    (ht : g.Lives M p t) (he : g.flow M p t = g.launch σ l) :
    ∃ f, CdAt (N.TM hg.reg₂) (flat 3 ×ᵐ flat 3) 1 f p ∧
      ∀ᶠ z in 𝓝 (p, t, l),
        g.flow M z.1 z.2.1 = g.launch σ z.2.2 → f z.1 = z.2.2 := by
  have hx : g.pos M p t = σ l.1 := by rw [pos, he, launch_base]
  have hv : g.normSq (g.flow M p t) < 0 := by
    rw [he, (launch_unit hs hg hi l).2]
    exact neg_neg_of_pos one_pos
  have hj := (ht.hasVelAt_pos hg).hasJacAt.jac
  have hd : ∀ a b, jac line N (g.pos M p) t *ᵥ a = jac (flat 3) N σ l.1 *ᵥ b →
      a = 0 ∧ b = 0 := by
    rw [hj]
    exact transverse_aux hv (show (pull (g.mat (g.pos M p t)) _).PosDef by
      rw [hx]; exact hs.spacelike _)
  obtain ⟨u, hu, hup, hu'⟩ := (ht.cdAt_pos_one hg).transverse
    ((hs.cd l.1).of_le (by decide)) le_rfl hx hd
  obtain ⟨r, hr, hr'⟩ := reader hs hg hi l
  let f (q : Tangent N) := ((u q).2, r ((u q).2, g.flow M q (u q).1))
  refine ⟨f, ?_, ?_⟩
  · have ht' : g.Lives M p (u p).1 := by rw [hup]; exact ht
    have hg' := (((N.TM hg.reg₂).reg_one p).prodMk hu.fst).andThen (ht'.cdAt_flow_one hg)
    have hr₀ : CdAt (flat 3 ×ᵐ N.TM hg.reg₂) (flat 3) 1 r
        ((u p).2, g.flow M p (u p).1) := by
      rw [hup]
      dsimp only
      rwa [he]
    exact hu.snd.prodMk ((hu.snd.prodMk hg').andThen hr₀)
  · have hc : ContinuousAt Prod.snd (p, t, l) := continuousAt_snd
    filter_upwards [((continuous_fst.tendsto _).prodMk_nhds
      (hc.fst.prodMk_nhds hc.snd.fst)).eventually hu', hc.snd.fst.eventually hr']
      with z hu' hr' hz
    have hz' : g.pos M z.1 z.2.1 = σ z.2.2.1 := by rw [pos, hz, launch_base]
    have hu' : u z.1 = (z.2.1, z.2.2.1) := hu'.mp hz'
    unfold f
    rw [hu']
    dsimp only
    rw [hz]
    exact Prod.ext rfl (hr' _)

lemma avoids_phase {S : Set (Tangent N)} (hs : g.InitialSlice σ)
    (hg : g.Regular 2 M) (hi : range σ ⊆ M) (hn : (N.TM hg.reg₂).Null 6 S) :
    ∀ᵐ l ∂volume, ∀ t, g.Lives M (g.launch σ l) t → g.flow M (g.launch σ l) t ∉ S := by
  let E := {z : (N.TM hg.reg₂) × ℝ × Initial | z.1 ∈ S ∧ g.Lives M z.1 z.2.1 ∧
    g.flow M z.1 z.2.1 = g.launch σ z.2.2}
  let B := (fun z => z.2.2) '' E
  have hB : (flat 3 ×ᵐ flat 3).Null 6 B := by
    apply Mfd.Null.image_local
    rintro ⟨p, t, l⟩ ⟨-, ht, he⟩
    obtain ⟨f, hf, he'⟩ := recover hs hg hi ht he
    let U := {q | CdAt (N.TM hg.reg₂) (flat 3 ×ᵐ flat 3) 1 f q}
    have hU : U ∈ 𝓝 p := hf.eventually (Mfd.reg_one _) (Mfd.reg_one _) (by decide)
    have hn' : (flat 3 ×ᵐ flat 3).Null 6 (f '' (S ∩ U)) :=
      (hn.mono inter_subset_left).image (k := 1)
        (fun _ h => CdAt.cdWithinAt h.2) one_ne_zero
    refine ⟨_, inter_mem self_mem_nhdsWithin <| mem_nhdsWithin_of_mem_nhds
      (inter_mem (continuousAt_fst hU) he'), hn'.mono ?_⟩
    rintro _ ⟨z, ⟨hz, hz', hez⟩, rfl⟩
    exact ⟨z.1, ⟨hz.1, hz'⟩, hez hz.2.2⟩
  have hb : ∀ᵐ l ∂volume, l ∉ B := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using null_flat_prod_flat_volume.mp hB
  filter_upwards [hb] with l hl t ht h
  exact hl ⟨(_, -t, l), ⟨h, ht.back hg, ht.flow_back hg⟩, rfl⟩

lemma null_image_launch_iff {S : Set Initial} (hs : g.InitialSlice σ)
    (hg : g.Regular 2 M) (hi : range σ ⊆ M) :
    (N.TM hg.reg₂).Null 6 (g.launch σ '' S) ↔ volume S = 0 := by
  constructor
  · intro hn
    have h : ∀ᵐ l ∂volume, l ∉ S := by
      filter_upwards [avoids_phase hs hg hi hn] with l hl hl'
      refine hl 0 (hg.lives_zero ?_) ⟨l, hl', ?_⟩
      · rw [launch_base]; exact hi (mem_range_self _)
      · rw [flow_zero]
    simpa only [ae_iff, not_not, ofPred_mem_eq] using h
  · exact fun hn => (null_flat_prod_flat_volume.mpr hn).image
      (cd_launch hs hg hi).cdOn one_ne_zero

end Phase

section Base
variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}

lemma local_shell (hg : g.Regular 2 M) {x : N} (hx : x ∈ M) :
    ∃ F, ∀ᶠ y in 𝓝 x, ∀ v, g.UnitTime ⟨y, v⟩ → ∃ p,
      CdAt (N ×ᵐ flat 3) (N.TM hg.reg₂) 1 F (y, p) ∧ F (y, p) = ⟨y, v⟩ := by
  let e := N.chart x
  have hf := g.isoEmb_chart₁ (N.isChart x)
  let C := (g.inChart e).cone
  have hc {y} (hy : y ∈ M) (he : y ∈ e.source) : (C (e y)).Good :=
    (Cone.pull_good_iff.mp ((hf.cone _ he).symm ▸ hg.good _ hy)).1
  have hcont {y} (hy : y ∈ M) (he : y ∈ e.source) :
      ContinuousAt C (e y) := by
    rw [ContinuousAt, ← e.map_nhds_eq he, tendsto_map'_iff]
    exact (hg.cont _ hy x he).continuousAt (hg.isOpen.mem_nhds hy)
  obtain ⟨A, ha⟩ := (hc hx (N.mem x)).exists_posDef_pull
  let J := jac N (flat 4) e
  let F (z : N × V 3) : Tangent N := ⟨z.1, (J z.1)⁻¹ *ᵥ (C (e z.1)).unitLift A z.2⟩
  refine ⟨F, ?_⟩
  have ha' := Cone.eventually_spacelike (hcont hx (N.mem x)) tendsto_const_nhds
    (hc hx (N.mem x)) ha
  filter_upwards [hg.isOpen.mem_nhds hx, e.open_source.mem_nhds (N.mem x),
    (e.continuousAt (N.mem x)).eventually ha'] with y hy he ha v hv
  have hr : Frame C (fun _ => A) (e y) :=
    ⟨hc hy he, ha, hcont hy he, (hg.smooth _ hy x he).of_le (by decide), contDiffAt_const⟩
  let p := proj (C (e y)).g A *ᵥ J y *ᵥ v
  refine ⟨p, ?_, ?_⟩
  · have h₀ := (N ×ᵐ flat 3).reg_one (y, p)
    rw [cdAt_tangent_iff_of_reg (a := x) _ he]
    · refine ⟨h₀.fst, ?_⟩
      have hl := ((h₀.fst.chart he).prodMk h₀.snd).andThen (hr.lift p)
      refine hl.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst (e.open_source.mem_nhds he)] with z hz
      exact mulVec_inv_mulVec₀ (hf.det _ hz) _
    · exact hg.reg₂ _
  · have hl : (C (e y)).unitLift A p = J y *ᵥ v :=
      lift_proj hr.good ha ((hf.time_iff he).mpr hv.1) ((hf.bil he _ _).trans hv.2)
    apply congrArg (Tangent.mk y)
    change (J y)⁻¹ *ᵥ (C (e y)).unitLift A p = v
    rw [hl]
    exact inv_mulVec_mulVec₀ (hf.det _ he) _

lemma avoids [GeoAPI] {S : Set N} (hs : g.InitialSlice σ)
    (hg : g.Regular 2 M) (hi : range σ ⊆ M) (hn : N.Null 3 S) :
    ∀ᵐ l ∂volume, ∀ t, g.Lives M (g.launch σ l) t → g.pos M (g.launch σ l) t ∉ S := by
  let T := {p : Tangent N | p.base ∈ M ∧ p.base ∈ S ∧ g.UnitTime p}
  have hT : (N.TM hg.reg₂).Null 6 T := by
    refine Mfd.Null.of_local fun p hp => ?_
    obtain ⟨F, hF⟩ := local_shell hg hp.1
    let U := (S ×ˢ univ) ∩ {z | CdAt (N ×ᵐ flat 3) (N.TM hg.reg₂) 1 F z}
    have hu : (N ×ᵐ flat 3).Null 6 U := hn.prod_right.mono inter_subset_left
    have hn' : (N.TM hg.reg₂).Null 6 (F '' U) :=
      hu.image (k := 1) (fun _ h => CdAt.cdWithinAt h.2) one_ne_zero
    refine ⟨_, inter_mem self_mem_nhdsWithin <| mem_nhdsWithin_of_mem_nhds
      (Tangent.continuous_base.tendsto p hF), hn'.mono ?_⟩
    rintro q ⟨⟨-, hq, hu⟩, he⟩
    obtain ⟨w, hw, he⟩ := he q.vec hu
    exact ⟨(_, w), ⟨⟨hq, trivial⟩, hw⟩, he⟩
  filter_upwards [avoids_phase hs hg hi hT] with l hl t ht h
  exact hl t ht ⟨ht.pos_mem, h, ht.unitTime hg (launch_unit hs hg hi l)⟩

end Base

/-! ### Upper ends -/

/-- A finite upper-end limit in the parameter. -/
lemma tendsto_upperEnd_iff {I : Set ℝ} (hne : I.Nonempty) {t : ℝ} :
    Tendsto id (upperEnd I) (𝓝 t) ↔ IsLUB I t := by
  have := upperEnd_neBot hne
  constructor
  · exact fun h => ⟨fun _ hs => ge_of_tendsto h (upperEnd_ge hs),
      fun _ hb => le_of_tendsto h ((upperEnd_mem I).mono fun _ hs => hb hs)⟩
  · intro ht
    refine tendsto_order.mpr ⟨?_, fun _ h => (upperEnd_mem I).mono fun _ hs =>
      lt_of_le_of_lt (ht.1 hs) h⟩
    intro a ha
    obtain ⟨b, hb, hab, -⟩ := ht.exists_between ha
    exact (upperEnd_ge hb).mono fun _ hs => hab.trans_le hs

lemma lt_of_mem {I : Set ℝ} (ho : IsOpen I) {t s : ℝ} (ht : IsLUB I t) (hs : s ∈ I) :
    s < t := by
  obtain ⟨b, hb, hsb⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs))
      (self_mem_nhdsWithin (a := s) (s := Ioi s)))
  exact lt_of_lt_of_le hsb (ht.1 hb)

variable {N : Mfd 4} {g g' : Lor N} {P P' M H H' : Set N} {σ : V 3 → N}
  {l : Initial} {t s : ℝ} {x : N}

lemma regular (ctx : g.ObserverCtx P M σ) : g.Regular 2 M :=
  ctx.regular.mono ctx.isOpen ctx.subset

variable [GeoAPI]

lemma zero_mem (ctx : g.ObserverCtx P M σ) (l : Initial) :
    0 ∈ g.life M (g.launch σ l) :=
  (regular ctx).lives_zero (ctx.initial (by rw [launch_base]; exact mem_range_self _))

lemma nonempty (ctx : g.ObserverCtx P M σ) (l : Initial) :
    (g.life M (g.launch σ l)).Nonempty :=
  ⟨_, zero_mem ctx l⟩

lemma lt_of_out (ctx : g.ObserverCtx P M σ)
    (ht₀ : 0 ≤ t) (ht : g.pos P (g.launch σ l) t ∉ M)
    (hs : g.Lives M (g.launch σ l) s) : s < t := by
  by_contra! h
  exact ht <| ((ctx.regular.lives_subset_iff ctx.subset).mp hs).2
    (mem_uIcc.mpr (.inl ⟨ht₀, h⟩))

/-! ### A crossing is at the supremum of the life in M -/

lemma lives_iff (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ) (hs : 0 ≤ s) :
    g.Lives M (g.launch σ l) s ↔ s < t := by
  refine ⟨lt_of_out ctx hc.pos.le hc.outside, fun h => ?_⟩
  have hl := hc.lives.of_mem (mem_uIcc.mpr (.inl ⟨hs, h.le⟩))
  refine hl.restrict ctx.regular ?_
  rw [uIcc_of_le hs]
  exact fun _ hr => hc.before _ ⟨hr.1, hr.2.trans_lt h⟩

lemma isLUB (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ) :
    IsLUB (g.life M (g.launch σ l)) t :=
  ⟨fun _ hs => (lt_of_out ctx hc.pos.le hc.outside hs).le,
    fun _ hb => (isLUB_Ico hc.pos).2 (fun _ hs => hb ((lives_iff hc ctx hs.1).mpr hs.2))⟩

lemma endTime_eq (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ) :
    g.endTime M σ l = t :=
  (isLUB hc ctx).csSup_eq (nonempty ctx l)

lemma tendsto_flow (ctx : g.ObserverCtx P M σ) (ht : IsLUB (g.life M (g.launch σ l)) t)
    (hl : g.Lives P (g.launch σ l) t) :
    Tendsto (g.flow M (g.launch σ l)) (upperEnd (g.life M (g.launch σ l)))
      (𝓝 (g.flow P (g.launch σ l) t)) := by
  have ht' := (tendsto_upperEnd_iff (nonempty ctx l)).mpr ht
  refine ((hl.continuousAt_flow ctx.regular).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds ht')).congr' ?_
  exact (upperEnd_mem _).mono fun s hs => Lives.flow_mono hs ctx.regular ctx.subset

lemma cross_frontier (ctx : g.ObserverCtx P M σ) (ht : IsLUB (g.life M (g.launch σ l)) t)
    (hl : g.Lives P (g.launch σ l) t) :
    g.Cross P M (P ∩ frontier M) σ l t := by
  have ho := (regular ctx).isOpen_life (g.launch σ l)
  have h0 := lt_of_mem ho ht (zero_mem ctx l)
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : g.pos P (g.launch σ l) s ∈ M := by
    obtain ⟨r, hr, hsr, -⟩ := ht.exists_between hs.2
    exact ((ctx.regular.lives_subset_iff ctx.subset).mp hr).2
      (mem_uIcc.mpr (.inl ⟨hs.1, hsr.le⟩))
  have hout : g.pos P (g.launch σ l) t ∉ M := by
    intro hin
    apply lt_irrefl t
    refine lt_of_mem ho ht (hl.restrict ctx.regular ?_)
    rw [uIcc_of_le h0.le]
    rintro s ⟨hs, hst⟩
    rcases hst.lt_or_eq with h|rfl
    · exact hb s ⟨hs, h⟩
    · exact hin
  refine ⟨h0, hl, hb, hout, hl.pos_mem, ?_, fun h => hout (interior_subset h)⟩
  have := upperEnd_neBot (nonempty ctx l)
  refine isClosed_closure.mem_of_tendsto
    ((Tangent.continuous_base.tendsto _).comp (tendsto_flow ctx ht hl)) ?_
  exact (upperEnd_mem _).mono fun _ hs => subset_closure (Lives.pos_mem hs)

lemma mono (hc : g.Cross P M H σ l t) (_ : IsOpen P) (hg : g.Regular 2 P')
    (hp : P ⊆ P') (hh : H ⊆ H') :
    g.Cross P' M H' σ l t := by
  refine ⟨hc.pos, hc.lives.mono hp, ?_, ?_, ?_⟩
  · intro s hs
    rw [(hc.lives.of_mem (mem_uIcc.mpr (.inl ⟨hs.1, hs.2.le⟩))).pos_mono hg hp]
    exact hc.before s hs
  · rw [hc.lives.pos_mono hg hp]
    exact hc.outside
  · rw [hc.lives.pos_mono hg hp]
    exact hh hc.atH

omit [GeoAPI] in
lemma unit (ctx : g.ObserverCtx P M σ) (l : Initial) : g.UnitTime (g.launch σ l) :=
  launch_unit ctx.slice ctx.regular ctx.range_subset l

omit [GeoAPI] in
lemma launch_cont (ctx : g.ObserverCtx P M σ) : Continuous (g.launch σ) :=
  (cd_launch ctx.slice ctx.regular ctx.range_subset).continuous

lemma cross_of_limit (ctx : g.ObserverCtx P M σ) (hx : x ∈ P)
    (h : Tendsto (g.pos M (g.launch σ l)) (upperEnd (g.life M (g.launch σ l))) (𝓝 x)) :
    ∃ t, g.Cross P M (P ∩ frontier M) σ l t := by
  have hv : (g.launch σ l).vec ≠ 0 :=
    (ctx.regular.good _ ((zero_mem ctx l : g.Lives _ _ _).mono ctx.subset).base_mem).ne_zero
      (unit ctx l).1
  have h' : Tendsto (g.pos P (g.launch σ l)) (upperEnd (g.life M (g.launch σ l))) (𝓝 x) :=
    h.congr' ((upperEnd_mem _).mono fun _ hs => (Lives.pos_mono hs ctx.regular ctx.subset).symm)
  obtain ⟨t, ht, hl, -⟩ := ctx.regular.endpoint hv (g.life_ordConnected ..) (nonempty ctx l)
    (life_mono ctx.subset) (.inl rfl) hx h'
  exact ⟨t, cross_frontier ctx ((tendsto_upperEnd_iff (nonempty ctx l)).mp ht) hl⟩

/-! ### Transfer to another extension on the same ambient manifold

Indeed only the flow within M is needed for detecting crossings (limits in P).
-/

lemma transfer (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ)
    (hg' : g'.Regular 2 P') (hP' : M ⊆ P') (he : EqOn g'.cone g.cone M)
    (hx : g.pos P (g.launch σ l) t ∈ P') :
    g'.Cross P' M H σ l t ∧
    (∀ s ∈ Icc 0 t, g'.flow P' (g'.launch σ l) s = g.flow P (g.launch σ l) s) ∧
    g'.endTime M σ l = t ∧ g'.atEnd P' M σ l = g.atEnd P M σ l := by
  have ctx' : g'.ObserverCtx P' M σ :=
    ⟨ctx.slice.congr (he.mono ctx.initial), hg', ctx.isOpen, ctx.initial, hP'⟩
  have he' : EqOn g'.mat g.mat M := fun _ hz => congrArg Cone.g (he hz)
  have hl : g'.launch σ l = g.launch σ l :=
    launch_congr (he (ctx.initial (mem_range_self _)))
  have hi : g'.life M (g'.launch σ l) = g.life M (g.launch σ l) := by
    rw [hl]
    exact Set.ext fun _ => lives_congr ctx.isOpen he'
  have hf : g'.flow M (g'.launch σ l) = g.flow M (g.launch σ l) := by
    rw [hl, flow_congr ctx.isOpen he']
  have ht : IsLUB (g'.life M (g'.launch σ l)) t := hi ▸ isLUB hc ctx
  have hlim : Tendsto (g'.flow M (g'.launch σ l)) (upperEnd (g'.life M (g'.launch σ l)))
      (𝓝 (g.flow P (g.launch σ l) t)) := by
    rw [hf, hi]
    exact tendsto_flow ctx (isLUB hc ctx) hc.lives
  obtain ⟨u, hc'⟩ := cross_of_limit ctx' hx ((Tangent.continuous_base.tendsto _).comp hlim)
  obtain rfl : u = t := (isLUB hc' ctx').unique ht
  have := upperEnd_neBot (nonempty ctx' l)
  have hend := tendsto_nhds_unique (tendsto_flow ctx' ht hc'.lives) hlim
  refine ⟨{ hc' with atH := ?_ }, ?_, endTime_eq hc' ctx', ?_⟩
  · rw [pos, hend]; exact hc.atH
  · rintro s ⟨hs, hst⟩
    obtain h|rfl := hst.lt_or_eq
    · rw [((lives_iff hc' ctx' hs).mpr h).flow_mono hg' hP',
          ((lives_iff hc ctx hs).mpr h).flow_mono ctx.regular ctx.subset, hf]
    · exact hend
  · rwa [atEnd, atEnd, endTime_eq hc' ctx', endTime_eq hc ctx]

/-! ### Stability -/

variable [PathTheory]

lemma stable (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ)
    (hp : g.PastSet P M) {V : Set ℝ} (hV : V ∈ 𝓝 t) :
    ∀ᶠ l' in 𝓝 l, g.endTime M σ l' ∈ V ∧
      l' ∈ g.crossings P M (P ∩ frontier M) σ := by
  -- Bracket the crossing time. The lower test is existence of the flow in M.
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV ((ctx.regular.isOpen_life _).mem_nhds hc.lives))
  have ha' := max_lt ha hc.pos
  obtain ⟨r, hr, hr'⟩ := exists_between hb
  have hl := (lives_iff hc ctx (le_max_right a 0)).mpr ha'
  -- The upper test is existence of the flow in P with position strictly
  -- chronologically after the original crossing point (therefore outside M).
  have hu : g.Lives P (g.launch σ l) r := (hab ⟨ha.trans hr, hr'⟩).2
  have he := (ctx.regular.chron_pos (unit ctx l).1 hc.lives hu hr).eventually_right
    ctx.regular.toGoodOn ctx.regular.isOpen
  have hlim := (launch_cont ctx).tendsto l
  filter_upwards [hlim.eventually (hl.eventually_phase (regular ctx)),
    hlim.eventually (hu.eventually_phase ctx.regular),
    ((hu.continuousAt_pos ctx.regular).tendsto.comp
      (hlim.prodMk_nhds tendsto_const_nhds)).eventually he] with l' hl' hu' he'
  have hout : g.pos P (g.launch σ l') r ∉ M :=
    fun hin => hc.outside (hp (he'.causal ctx.regular.toGoodOn) hin)
  have hub : r ∈ upperBounds (g.life M (g.launch σ l')) :=
    fun _ hs => (lt_of_out ctx (hc.pos.trans hr).le hout hs).le
  have ht : IsLUB (g.life M (g.launch σ l')) (g.endTime M σ l') :=
    isLUB_csSup (nonempty ctx l') ⟨r, hub⟩
  obtain ⟨hat, ht₀⟩ := max_lt_iff.mp (lt_of_mem ((regular ctx).isOpen_life _) ht hl')
  refine ⟨(hab ⟨hat, (ht.2 hub).trans_lt hr'⟩).1, _, cross_frontier ctx ht ?_⟩
  exact hu'.of_mem (mem_uIcc.mpr (.inl ⟨ht₀.le, ht.2 hub⟩))

lemma continuousAt_endTime (ctx : g.ObserverCtx P M σ) (hp : g.PastSet P M)
    (hl : l ∈ g.crossings P M H σ) :
    ContinuousAt (g.endTime M σ) l := by
  obtain ⟨t, hc⟩ := hl
  intro V hV
  rw [endTime_eq hc ctx] at hV
  exact (stable hc ctx hp hV).mono fun _ h => h.1

lemma continuousOn_endTime (ctx : g.ObserverCtx P M σ) (hp : g.PastSet P M) :
    ContinuousOn (g.endTime M σ) (g.crossings P M H σ) :=
  fun _ hl => (continuousAt_endTime ctx hp hl).continuousWithinAt

lemma continuousOn_atEnd (ctx : g.ObserverCtx P M σ) (hp : g.PastSet P M) :
    ContinuousOn (g.atEnd P M σ) (g.crossings P M H σ) := by
  intro l hl
  have ht := continuousAt_endTime ctx hp hl
  obtain ⟨t, hc⟩ := hl
  obtain rfl := endTime_eq hc ctx
  apply ContinuousAt.continuousWithinAt
  exact (hc.lives.continuousAt_flow ctx.regular).tendsto.comp
    ((launch_cont ctx).continuousAt.prodMk_nhds ht)

lemma open_crossings (ctx : g.ObserverCtx P M σ) (hp : g.PastSet P M) :
    IsOpen (g.crossings P M (P ∩ frontier M) σ) := by
  rw [isOpen_iff_mem_nhds]
  rintro l ⟨t, hc⟩
  exact (stable hc ctx hp univ_mem).mono fun _ h => h.2

/-! ### Deducing typical exit -/

lemma observerExit {S : Set (Tangent N)} (ctx : g.ObserverCtx P M σ) (hp : g.PastSet P M)
    (hS : (N.TM ctx.regular.reg₂).Null 6 S)
    (h : ∀ p : Tangent N, p.base ∈ range σ → g.UnitTime p →
      (∃ x ∈ P, Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 x)) ∨
      (BddAbove (g.life M p) ∧ ∃ t, g.Lives M p t ∧ g.flow M p t ∈ S)) :
    g.ObserverExit P M (P ∩ frontier M) σ := by
  have hall (l : Initial) := h (g.launch σ l) (by rw [launch_base]; exact mem_range_self _)
    (unit ctx l)
  refine ⟨fun l => ?_, open_crossings ctx hp, ?_⟩
  · rcases hall l with ⟨x, hx, hlim⟩|hb
    · obtain ⟨t, hc⟩ := cross_of_limit ctx hx hlim
      exact ⟨t, (isLUB hc ctx).1⟩
    · exact hb.1
  · rw [← mem_ae_iff]
    filter_upwards [avoids_phase ctx.slice (regular ctx) ctx.initial hS] with l hl
    rcases hall l with ⟨x, hx, hlim⟩|⟨_, t, ht, ht'⟩
    · exact cross_of_limit ctx hx hlim
    · exact (hl t ht ht').elim

lemma restrict (e : g.ObserverExit P M H σ) (ctx : g.ObserverCtx P M σ)
    (hp : g.PastSet P M) (ho : IsOpen P') (hm : M ⊆ P') (hpp : P' ⊆ P)
    (hh : H' ⊆ H) (hhp : H' ⊆ P') (hr : ∀ x ∈ H', H' ∈ 𝓝[H] x)
    (hn : N.Null 3 (H \ H')) :
    g.ObserverExit P' M H' σ := by
  let f (l : Initial) := (g.atEnd P M σ l).base
  have crit : g.crossings P' M H' σ = g.crossings P M H σ ∩ f ⁻¹' H' := by
    ext l
    constructor
    · rintro ⟨t, hc⟩
      have hc' := mono hc ho ctx.regular hpp hh
      refine ⟨hc'.mem, ?_⟩
      change g.pos P _ (g.endTime M σ l) ∈ H'
      rw [endTime_eq hc' ctx, hc.lives.pos_mono ctx.regular hpp]
      exact hc.atH
    · rintro ⟨⟨t, hc⟩, hz⟩
      obtain rfl := endTime_eq hc ctx
      have hc' : g.Cross P M H' σ l _ := { hc with atH := hz }
      exact (transfer hc' ctx (ctx.regular.mono ho hpp) hm
        (eqOn_refl _ _) (hhp hz)).1.mem
  have hm' : MapsTo f (g.crossings P M H σ) H := by
    rintro l ⟨t, hc⟩
    obtain rfl := endTime_eq hc ctx
    exact hc.atH
  refine ⟨e.finite, ?_⟩
  rw [crit]
  constructor
  · have hf : ContinuousOn f (g.crossings P M H σ) :=
      Tangent.continuous_base.comp_continuousOn (continuousOn_atEnd ctx hp)
    rw [isOpen_iff_mem_nhds]
    rintro l ⟨hl, hz⟩
    rw [← e.typical.isOpen.nhdsWithin_eq hl]
    exact inter_mem self_mem_nhdsWithin
      ((hf l hl).tendsto_nhdsWithin hm' (hr _ hz))
  · rw [← mem_ae_iff]
    filter_upwards [e.typical.ae,
      avoids ctx.slice ctx.regular ctx.range_subset hn] with l hl hav
    refine ⟨hl, ?_⟩
    obtain ⟨t, hc⟩ := hl
    obtain rfl := endTime_eq hc ctx
    exact not_not.mp fun h => hav _ hc.lives ⟨hc.atH, h⟩

/-! ### Observers reach open sets -/

variable [LimitAPI]

lemma through (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hc : g.Cauchy M (range σ))
    (hx : x ∈ M) :
    ∃ l t, g.Lives M (g.launch σ l) t ∧ g.pos M (g.launch σ l) t = x ∧
      (x ∈ g.future M (range σ) → 0 ≤ t) ∧ (x ∈ g.past M (range σ) → t ≤ 0) := by
  obtain ⟨v, hv⟩ := (hg.good _ hx).exists_time_unit
  let p : Tangent N := ⟨x, v⟩
  have hp : g.UnitTime p := hv
  have hpc : g.IsCausal p := (hg.good _ hx).causal_of_time hp.1
  have hv' : p.vec ≠ 0 := (hg.good _ hx).ne_zero hp.1
  obtain ⟨t, ht, hz⟩ := hc.exists_pos_mem hg hx hpc hv'
  obtain ⟨l, hl⟩ := exists_launch hs hg hc.subset hz (ht.unitTime hg hp)
  refine ⟨l, -t, ?_⟩
  rw [hl, pos, ht.flow_back hg]
  refine ⟨ht.back hg, rfl, ?_, ?_⟩
  · intro h
    rw [Left.nonneg_neg_iff]
    exact hc.acausal.time_le hg hpc hv' ht ht.zero (subset_past hc.subset hz)
      (by rw [pos_zero]; exact h)
  · intro h
    rw [Left.neg_nonpos_iff]
    exact hc.acausal.time_le hg hpc hv' ht.zero ht (by rw [pos_zero]; exact h)
      (subset_future hc.subset hz)

lemma see {D : Set Initial} {O : Set N}
    (hs : g.InitialSlice σ) (hg : g.Regular 2 M) (hc : g.Cauchy M (range σ))
    (hd : Dense D) (hx : x ∈ M) (ho : O ∈ 𝓝 x) :
    ∃ l ∈ D, ∃ t, g.Lives M (g.launch σ l) t ∧ g.pos M (g.launch σ l) t ∈ O ∧
      (x ∈ g.future M (range σ) → 0 ≤ t) ∧ (x ∈ g.past M (range σ) → t ≤ 0) := by
  obtain ⟨l, t, ht, rfl, hsign⟩ := through hs hg hc hx
  have hlim := (cd_launch hs hg hc.subset).continuous.tendsto l
  have hpos := (ht.continuousAt_pos hg).tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  obtain ⟨l', hl', ht', hx'⟩ := hd.inter_nhds_nonempty
    (inter_mem (hlim (ht.eventually_phase hg)) (hpos ho))
  exact ⟨l', hl', t, ht', hx', hsign⟩

lemma access (e : g.ObserverExit P M H σ) (ctx : g.ObserverCtx P M σ)
    (hc : g.Cauchy M (range σ)) (hx : x ∈ M) :
    ∃ y ∈ H, g.Chron P x y := by
  have hg := regular ctx
  obtain ⟨z, hz⟩ := (hg.frequent_chron (ctx.isOpen.mem_nhds hx)).1.exists
  obtain ⟨l, hl, t, ht, ht', -⟩ := see ctx.slice hg hc e.typical.dense hz.right_mem
    (hz.eventually_right hg.toGoodOn ctx.isOpen)
  change g.Chron M x _ at ht'
  rw [← ht.pos_mono ctx.regular ctx.subset] at ht'
  obtain ⟨s, hs⟩ := hl
  have hts := lt_of_out ctx hs.pos.le hs.outside ht
  exact ⟨_, hs.atH, (ht'.mono ctx.subset).trans
    (ctx.regular.chron_pos (unit ctx l).1 (ht.mono ctx.subset) hs.lives hts)⟩

public theorem makeObserverAPI : ObserverAPI :=
  ⟨launch_unit, exists_launch, injective_launch, cd_launch, isEmbedding_launch,
    null_image_launch_iff, map_launch, see, avoids_phase, avoids,
    lives_iff, endTime_eq, transfer, mono, continuousOn_endTime, continuousOn_atEnd,
    observerExit, access, restrict⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Observer.makeObserverAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Observer
