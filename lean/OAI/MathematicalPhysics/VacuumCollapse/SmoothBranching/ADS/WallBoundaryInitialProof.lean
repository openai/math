module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.DiskRelabel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryVerticalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCurveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InitialProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread.BoundaryFlowThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Initial data space

ADf3. Implementation of `InitialAPI`:

* Admissibility of a marked slice (threading chart and change of defining function).
* Greatest development for admissible data (formal → actual via Sweep; recentering).
* Jet ball openness. Representatives over the same datum are isometric over the slice
  by adhesion. This one coordinate change transfers also nearby solutions; jet continuity
  on the slice gives the claimed openness without uniform size of neighborhoods.
* Charges on initial data by adhesion.
* Lipschitz jet estimate for the boundary stress (ADb4.1).
* As a supplement, implementation of `DiskRelabel.API`. We share the jet
  argument via `lift_ball`, allowing the label change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

section
namespace InitialProof
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

variable {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}

/-! ## Building a representative in given coordinates -/

variable {D : Set (V 4)} {f : V 4 → M} {r : V 4 → ℝ}

lemma ratio {X : Wall (flat 4)} (ho : RelOpen D tube) (h : X.Basic ∞ D) :
    ∃ r, CdNear (flat 4) line ∞ r D ∧
      (∀ p ∈ D, 0 < r p) ∧ ∀ p ∈ D, X.Ω p = r p * defZ p := by
  have b := dirichlet_bg.toBasic.mono ho
  have hf : X.face D = (Rep.wall bg).face D := h.face_eq.trans b.face_eq.symm
  have hz {p} (hp : p ∈ D) : ∀ᶠ q in 𝓝 p, defZ q = 0 → X.Ω q = 0 := by
    filter_upwards [b.eventually hp] with q hq he
    exact (hf.symm ▸ (show q ∈ (Rep.wall bg).face D from ⟨hq.mpr he.ge, he⟩)).2
  let r := Division.quot defZ X.Ω
  have hc : CdNear (flat 4) line ∞ r D := by
    refine cdNear_iff.mpr fun p hp => ?_
    filter_upwards [h.cdNear.eventually hp, (hz hp).eventually_nhds] with q hq he
    have ha := (cdAt_iff_contDiffAt (flat _) line).mp (cd_defZ ∞ q)
    have hb := (cdAt_iff_contDiffAt (flat _) line).mp hq
    apply (cdAt_iff_contDiffAt (flat _) line).mpr
    by_cases hz : defZ q = 0
    · refine Division.contDiffAt_quot le_rfl ha hb (fun hh => jac_defZ_ne hz ?_) he
      rw [jac_eq_fderiv, hh, map_zero]
    · exact Division.contDiffAt_quot_of_ne ha hb hz
  have he {p} (hp : p ∈ D) : ∀ᶠ q in 𝓝 p, X.Ω q = r q * defZ q :=
    (hz hp).mono fun _ e => (Division.quot_mul e).symm
  have pos {p} (hp : p ∈ interior D) : 0 < r p :=
    pos_of_mul_pos_left ((he (interior_subset hp)).self_of_nhds ▸ h.pos hp) (b.pos hp).le
  refine ⟨r, hc, fun p hp => ?_, fun _ hp => (he hp).self_of_nhds⟩
  rcases b.dichotomy hp with hi|hb
  · exact pos hi
  have hn : r p ≠ 0 := by
    intro heq
    apply h.transverse p (hf.symm ▸ hb)
    rw [jac_of_mul (cd_defZ 1 p) ((hc.cdAt hp).of_le (by decide)) hb.2 (he hp), heq, zero_smul]
  by_contra hn'
  obtain ⟨_, hq, hq'⟩ := ((mem_closure_iff_frequently.mp (h.closure hp)).and_eventually
    ((hc.cdAt hp).continuousAt.eventually (gt_mem_nhds ((not_lt.mp hn').lt_of_ne hn)))).exists
  exact (pos hq).not_ge hq'.le

open Wall.Thread in
lemma representative [CurvatureAPI] [SurfaceAPI] (s : W.Slice U σ) (h : W.Local ∞ U) :
    ∃ a : Rep, a.Germ ∧ a.data = W.data σ := by
  obtain ⟨_, e, he, hs, hm⟩ := at_slice h s
  obtain ⟨_, hr, hp, hz⟩ :=
    ratio (region_open e) (he.pulled_local h le_rfl).toBasic
  refine ⟨_, reframe (region_open e) hs (he.cd_near (l := ∞) le_rfl)
    he.det_symm hr hp hz ?_ (s.span h) (fun _ _ => he.at_zero)
    (fun _ hb => he.vertical_time (hs hb).1)⟩
  intro p hb heq
  apply hm (x := p)
  exact ⟨hb, (hz p hb).trans (by rw [heq, mul_zero])⟩

variable {a b : Rep}

lemma mg [Sweep.CompatibleAPI] [Wall.FullAPI] {d : IData} (hd : d.Admissible) :
    ∃ (M : Mfd 4) (W : Wall M), ∃ U σ, Reg M ∞ ∧ W.MG U σ ∧ W.data σ = d := by
  obtain ⟨_, ha, rfl⟩ := hd.exists_germ
  obtain ⟨_, hs, h⟩ := ha.solution
  have s := ha.slice hs
  obtain ⟨_, _, _, _, hr, hf, hw, he, hm⟩ := (s.span h.toLocal).exists_full
  exact ⟨_, _, _, _, hr, hf.mg (hw.span.slice hw.maps (hm.symm ▸ s.rim)), he⟩

/-! ## Charges match via adhesion -/

lemma adhere [Wall.AdhereAPI] (ha : a.Germ) (s : W.Slice U σ) (h : W.Local ∞ U)
    (he : a.data = W.data σ) :
    ∃ D f, sheet ⊆ D ∧ a.wall.Good ∞ D ∧ a.wall.Imm W ∞ D U f ∧
      EqOn (f ∘ tx 0) σ disk := by
  obtain ⟨_, hs, hw⟩ := ha.solution
  have t := ha.slice hs
  obtain ⟨_, c, eq⟩ := (t.span hw.toLocal).adhere (s.span h) he (t.rim_eq s)
  obtain ⟨_, g, sub, i⟩ := c.restrict h.isOpen (by
    rintro _ ⟨z, hz, rfl⟩
    have := eq hz
    rw [Function.comp_apply] at this; rw [this]; exact s.maps hz)
  exact ⟨_, _, sub, a.good g, i.toImm, eq⟩

lemma charges_congr {τ τ' : cyl → Mat 3 3} (he : ∀ n, τ (0, n) = τ' (0, n)) :
    charges τ 0 = charges τ' 0 := by
  have : charge τ 0 = charge τ' 0 := by funext Y; simp only [charge, he]
  rw [charges, charges, this]

lemma charges_rep [Wall.FGAPI] (ha : a.wall.Good ∞ D) (hs : sheet ⊆ D) :
    charges a.stress 0 = charges (a.wall.stress D) 0 :=
  charges_congr fun n => ha.stressIn_eq (a.isParam ha.toDirichlet) (q := (0, n))
    (hs ⟨_, sphere_mem_disk n, rfl⟩)

lemma charges_slice [Wall.FGAPI] [Wall.AdhereAPI] [CurvatureAPI] [SurfaceAPI]
    (s : W.Slice U σ) (h : W.Good ∞ U) :
    (W.data σ).charges = charges (W.stress U) 0 := by
  have ex := representative s h.toLocal
  obtain ⟨D, _, hs, g, i, -⟩ := adhere ex.choose_spec.1 s h.toLocal ex.choose_spec.2
  rw [IData.charges, dite_eq_left ex, charges_rep g hs]
  refine charges_congr fun n => i.stress_eq g h (by decide) ?_
  rw [Rep.dom_eq]
  exact hs ⟨_, sphere_mem_disk n, rfl⟩

/-! ## Jet topology -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {ι : Type} {l : Filter ι} {x : ι → E} {x₀ : E} {u v : ι → E → F} {u₀ : E → F}

lemma tends_norm (h : TendsJet k l u x u₀ x₀) :
    Tendsto (fun i => jnorm k (u i) (x i)) l (𝓝 (jnorm k u₀ x₀)) := by
  induction k with
  | zero => simpa only [jnorm_zero] using h.tendsto.norm
  | succ k ih =>
    simp only [jnorm_succ]
    exact (ih (h.of_le k.le_succ)).max (h.iter _ le_rfl).norm

lemma tends_close (h : TendsJet k l v x u₀ x₀) {ε : ι → ℝ}
    (he : Tendsto ε l (𝓝 0)) (hu : ∀ᶠ i in l, ContDiffAt ℝ k (u i) (x i) ∧
      jnorm k (u i - v i) (x i) ≤ ε i) :
    TendsJet k l u x u₀ x₀ := by
  have ht : TendsJet k l (fun i => u i - v i) x 0 x₀ := by
    refine ⟨contDiffAt_const, (hu.and h.eventually_cd).mono fun _ hh => hh.1.1.sub hh.2, ?_⟩
    intro j hj
    rw [iteratedFDeriv_zero, Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hu.mono fun _ hi =>
      (iteratedFDeriv_le_jnorm hj).trans hi.2) he
  simpa using ht.add h

end

lemma finite_le (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma rep_cd {p} (ha : a.wall.Basic ∞ D) (hp : p ∈ D) (j : ℕ) : ContDiffAt ℝ j a p := by
  obtain ⟨_, hs, hg⟩ := ha.regularNear
  exact ((Lor.regular_flat.mp hg).2.2.contDiffAt (hg.isOpen.mem_nhds (hs hp))).of_le (finite_le j)

lemma germ_cd (ha : a.Germ) {p} (hp : p ∈ sheet) (j : ℕ) : ContDiffAt ℝ j a p := by
  obtain ⟨_, hs, hg⟩ := ha.solution
  exact rep_cd hg.toBasic (hs hp) j

lemma size_lt (ha : a.Germ) (hb : b.Germ) {j : ℕ} {s : ℝ} :
    Rep.size (b-a) j < s ↔ ∀ p ∈ sheet, jnorm j (b-a) p < s := by
  have hc : ContinuousOn (jnorm j (b-a)) sheet := fun _ hp =>
    ((germ_cd hb hp j).sub (germ_cd ha hp j)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨p, hp, hm⟩ := isCompact_sheet.exists_isMaxOn sheet_nonempty hc
  constructor
  · intro h q hq
    refine (hm hq).trans_lt ((le_ciSup₂ ?_ p hp).trans_lt h)
    refine ⟨jnorm j (b-a) p, iUnion_subset ?_⟩
    rintro _ _ ⟨hq, rfl⟩
    exact hm hq
  · exact fun h => lt_of_le_of_lt
      (ciSup_le fun _ => Real.iSup_le (fun hx => hm hx) (jnorm_nonneg ..)) (h p hp)

lemma norm_closure {j : ℕ} {p : V 4} (hp : p ∈ closure (interior D))
    (ha : ContDiffAt ℝ j a p) (hb : ContDiffAt ℝ j b p) (he : EqOn a b D) :
    jnorm j a p = jnorm j b p := by
  refine tendsto_nhds_unique_of_frequently_eq ha.continuousAt_jnorm hb.continuousAt_jnorm ?_
  refine (mem_closure_iff_frequently.mp hp).mono fun _ hq => jnorm_congr ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hq] using fun _ hx => he hx

lemma cd_pull {m n} {k : ℕ∞ω} : ContDiff ℝ k (fun p : Mat m m × Mat m n => pull p.1 p.2) :=
  (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd

/-- A germ c whose data (at a fixed labeling τ of the sheet) admit a representative b
inside a given jet ball. Membership persists over perturbations of c. -/
lemma lift_ball [Wall.AdhereAPI] [CurvatureAPI] [SurfaceAPI]
    {τ : V 3 → V 4} (hm : MapsTo τ disk sheet)
    (label : ∀ {x : Rep} {U}, x.Germ → sheet ⊆ U → x.wall.Local ∞ U → x.wall.Slice U τ)
    {j : ℕ} {s : ℝ} {c : Rep} (ha : a.Germ) (hc : c.Germ)
    (hb : b.Germ) (he : b.data = c.wall.data τ) (hsize : Rep.size (b - a) j < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Rep, x.Germ → Rep.size (x - c) j < ε →
      ∃ y : Rep, y.Germ ∧ y.data = x.wall.data τ ∧ Rep.size (y - a) j < s := by
  -- Pulling c back along f gives b (on D).
  obtain ⟨_, hs, hw⟩ := hc.solution
  obtain ⟨D, f, hD, g, i, eq⟩ := adhere hb (label hc hs hw.toLocal) hw.toLocal he
  obtain ⟨r, hr, conf⟩ := i.conformal g.toBasic hw.toBasic
  let T (x : Rep) := transform x.wall f r
  have matchD : EqOn (T c) b D := by
    intro p hp
    have hg := congrArg Cone.g (conf p hp).2.2
    exact (congrArg (((r p)^2)⁻¹ • ·) hg).trans
      (inv_smul_smul₀ (pow_pos (conf p hp).1 _).ne' _)
  -- Any perturbation of c, tested along any family of points of the sheet.
  refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ?_).exists
  apply ev_all_ultra
  intro l hl x
  rw [Ultrafilter.eventually_imp]
  intro hx
  rw [Ultrafilter.eventually_imp]
  intro hxc
  have point : ∀ᶠ ε in l, ∀ p ∈ sheet,
      Ticking (x ε).wall f p ∧ jnorm j (T (x ε) - a) p < s := by
    apply ev_all
    intro p
    rw [Ultrafilter.eventually_imp]
    intro hp
    obtain ⟨p₀, hp₀, lim⟩ := compact_lim isCompact_sheet hp
    have maps : MapsTo f sheet sheet := by
      rintro _ ⟨z, hz, rfl⟩
      have := eq hz
      rw [Function.comp_apply] at this; rw [this]; exact hm hz
    have cf := (cdAt_iff_contDiffAt (flat _) (flat _)).mp (i.cdNear.cdAt (hD hp₀))
    have tf := (cf.of_le (finite_le j)).tendsJet lim
    have tj : TendsJet j l (fun _ => jac (flat 4) (flat 4) f) p
        (jac (flat 4) (flat 4) f) p₀ := by
      apply ContDiffAt.tendsJet _ lim
      exact (matCL 4 4).symm.contDiff.comp_contDiffAt _
        ((cf.fderiv_right (m := ∞) le_rfl).of_le (finite_le j))
    -- Convergence of jets is preserved in the pullback.
    have tjx : TendsJet j l (fun ε y => x ε (f y)) p (fun y => c (f y)) p₀ := by
      refine tf.andThen (tends_close ((germ_cd hc (maps hp₀) j).tendsJet tf.tendsto)
        (tendsto_id'.mpr (hl.trans nhdsWithin_le_nhds)) ?_)
      filter_upwards [hp, hx, hxc] with ε hp' hx' hxc'
      exact ⟨germ_cd hx' (maps hp') j, ((size_lt hc hx').mp hxc' _ (maps hp')).le⟩
    have v := tj.tendsto.matrix_mulVec (tendsto_const_nhds (x := tx 1 0))
    have tick := (i.time_iff g.toBasic hw.toBasic (hD hp₀)).mpr (hb.time p₀ hp₀)
    refine ((tjx.tendsto.bil v v).eventually (gt_mem_nhds tick.1) |>.and
      ((tendsto_pi_nhds.mp v 0).eventually (lt_mem_nhds tick.2))).and ?_
    have tjt : TendsJet j l (fun ε => T (x ε)) p (T c) p₀ := by
      have cr := (cdAt_iff_contDiffAt (flat _) line).mp (hr.cdAt (hD hp₀))
      have tr := (cr.of_le (finite_le j)).tendsJet lim
      refine ((tr.pow 2).inv (pow_pos (conf p₀ (hD hp₀)).1 2).ne').smul ?_
      have := (tjx.prodMk tj).post cd_pull.contDiffAt
      exact this
    have ca := germ_cd ha hp₀ j
    -- T c might not agree with b on the other side, but jet norms match.
    have hbound : jnorm j (T c - a) p₀ < s :=
      (norm_closure (g.closure (hD hp₀)) (tjt.cd.sub ca) ((germ_cd hb hp₀ j).sub ca)
        (fun _ hx => congrArg (· - a _) (matchD hx))).trans_lt ((size_lt ha hb).mp hsize p₀ hp₀)
    exact (tends_norm (tjt.sub (ca.tendsJet lim))).eventually (gt_mem_nhds hbound)
  -- Thus still an actual solution germ inside the ball.
  filter_upwards [hx, point] with ε hx' h
  obtain ⟨_, s', w⟩ := hx'.solution
  have pair : (T (x ε)).Germ ∧ (T (x ε)).data = (x ε).wall.data τ :=
    reframe ((b.open_iff).mp g.isOpen) hD i.cdNear i.det hr
      (fun _ hp => (conf _ hp).1) (fun _ hp => (conf _ hp).2.1)
      (fun _ hp hz => i.mark ⟨hp, hz⟩) ((label hx' s' w.toLocal).span w.toLocal) eq
      (fun _ hp => (h _ hp).1)
  exact ⟨_, pair.1, pair.2, (size_lt ha pair.1).mpr fun _ hp => (h _ hp).2⟩

lemma open_ball [Wall.AdhereAPI] [CurvatureAPI] [SurfaceAPI]
    (ha : a.Germ) (j : ℕ) (s : ℝ) :
    IData.Open {d | ∃ b : Rep, b.Germ ∧ b.data = d ∧ Rep.size (b - a) j < s} where
  admissible := by rintro _ ⟨_, hb, rfl, -⟩; exact hb.admissible
  jet := by
    rintro c hc ⟨b, hb, he, hsize⟩
    exact ⟨j, lift_ball (mapsTo_image (tx 0) disk) (fun hx hs _ => hx.slice hs) ha hc hb he hsize⟩

/-! ## Lipschitz control of stress

We explain the estimate by working with convergent jets, tracking pairs.
All limiting jets are nonsingular, so smooth operations have bounded price;
this argument uses no convergence on neighborhoods. -/

open Asymptotics

variable {ι : Type} {l : Filter ι} {σ₀ : ι → ℝ} {k : ℕ}

lemma big_mul {u v : ι → ℝ} {c : ℝ} (hu : Tendsto u l (𝓝 c)) (hv : v =O[l] σ₀) :
    (fun i => u i * v i) =O[l] σ₀ := by
  simpa only [one_mul] using (hu.isBigO_one ℝ).mul hv

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : ι → E} {x₀ : E} {u v : ι → E → F} {u₀ : E → F}

structure PairJet (k : ℕ) (l : Filter ι) (σ₀ : ι → ℝ)
    (x : ι → E) (x₀ : E) (u v : ι → E → F) (u₀ : E → F) : Prop where
  left : TendsJet k l u x u₀ x₀
  right : TendsJet k l v x u₀ x₀
  diff : (fun i => jnorm k (u i - v i) (x i)) =O[l] σ₀

namespace PairJet

lemma diff_of_le {s : ι → ℝ} (hs : s =O[l] σ₀)
    (he : ∀ᶠ i in l, jnorm k (u i - v i) (x i) ≤ s i) :
    (fun i => jnorm k (u i - v i) (x i)) =O[l] σ₀ := by
  refine (IsBigO.of_bound 1 ?_).trans hs
  filter_upwards [he] with i hi
  rw [one_mul, Real.norm_of_nonneg (jnorm_nonneg ..)]
  exact hi.trans (le_abs_self _)

lemma refl (h : TendsJet k l u x u₀ x₀) : PairJet k l σ₀ x x₀ u u u₀ := by
  refine ⟨h, h, ?_⟩
  simp only [sub_self, jnorm_zero_fun]
  exact isBigO_zero _ _

variable (h : PairJet k l σ₀ x x₀ u v u₀)
include h

lemma cd_sub : ∀ᶠ i in l, ContDiffAt ℝ k (u i - v i) (x i) :=
  (h.left.eventually_cd.and h.right.eventually_cd).mono fun _ hi => hi.1.sub hi.2

lemma mono {j : ℕ} (hj : j ≤ k) : PairJet j l σ₀ x x₀ u v u₀ :=
  ⟨h.left.of_le hj, h.right.of_le hj, diff_of_le h.diff (.of_forall fun _ => jnorm_mono hj)⟩

lemma prod {u' v' : ι → E → G} {u₀' : E → G} (g : PairJet k l σ₀ x x₀ u' v' u₀') :
    PairJet k l σ₀ x x₀ (fun i z => (u i z, u' i z))
      (fun i z => (v i z, v' i z)) (fun z => (u₀ z, u₀' z)) := by
  refine ⟨h.left.prodMk g.left, h.right.prodMk g.right, diff_of_le (h.diff.add g.diff) ?_⟩
  filter_upwards [h.cd_sub, g.cd_sub] with i hi hi'
  exact (jnorm_prodMk hi hi').le.trans (max_le (le_add_of_nonneg_right (jnorm_nonneg ..))
    (le_add_of_nonneg_left (jnorm_nonneg ..)))

lemma post [FiniteDimensional ℝ F] [CompleteSpace G]
    (φ : F → G) (hc : ContDiffAt ℝ ∞ φ (u₀ x₀)) :
    PairJet k l σ₀ x x₀ (fun i z => φ (u i z)) (fun i z => φ (v i z))
      (fun z => φ (u₀ z)) := by
  refine ⟨h.left.post (hc.of_le (finite_le _)), h.right.post (hc.of_le (finite_le _)), ?_⟩
  obtain ⟨K, hk, hv, hs⟩ := exists_compact_subset isOpen_interior <| mem_interior_iff_mem_nhds.mpr
    ((hc.of_le (show (k : ℕ∞ω) + 1 ≤ ∞ by simp)).eventually (by simp))
  obtain ⟨S, hd, he, -⟩ := PDE.exists_secant k hk (fun _ hy => interior_subset (hs hy))
  have th := (h.left.prodMk h.right).post hd.contDiffAt
  refine diff_of_le (big_mul (tendsto_const_nhds (x := 2^k) |>.mul (tends_norm th)) h.diff) ?_
  filter_upwards [h.left.tendsto.eventually (isOpen_interior.mem_nhds hv),
    h.right.tendsto.eventually (isOpen_interior.mem_nhds hv), h.left.eventually_cd,
    h.right.eventually_cd, th.eventually_cd] with i hu hv cu cv c
  refine (jnorm_congr ?_).le.trans (jnorm_clm_apply c (cu.sub cv))
  filter_upwards [cu.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hu),
    cv.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hv)] with z h₁ h₂ using he _ h₁ _ h₂

lemma deriv {m : ℕ} (hm : m+1 ≤ k) :
    PairJet m l σ₀ x x₀ (fun i => fderiv ℝ (u i)) (fun i => fderiv ℝ (v i))
      (fderiv ℝ u₀) := by
  refine ⟨h.left.fderiv_right hm, h.right.fderiv_right hm, diff_of_le h.diff ?_⟩
  filter_upwards [h.left.eventually_cd, h.right.eventually_cd] with i hu hv
  refine (jnorm_congr ?_).le.trans (jnorm_fderiv_le.trans (jnorm_mono hm))
  have hk : (k : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z cu cv using
    (fderiv_sub (cu.differentiableAt hk) (cv.differentiableAt hk)).symm

lemma move (y : ι → E) :
    PairJet k l σ₀ y x₀ (fun i z => u i (z + (x i - y i)))
      (fun i z => v i (z + (x i - y i))) u₀ := by
  refine ⟨h.left.move y, h.right.move y, diff_of_le h.diff (.of_forall fun i => ?_)⟩
  exact (jnorm_comp_add_right k (u i - v i) (x i - y i) (y i)).le.trans (by rw [add_sub_cancel])

omit h in
lemma pre {w : ι → G → E} {w₀ : G → E} {y : ι → G} {y₀ : G}
    (h : PairJet k l σ₀ (fun i => w i (y i)) (w₀ y₀) u v u₀)
    (t : TendsJet k l w y w₀ y₀) :
    PairJet k l σ₀ y y₀ (fun i => u i ∘ w i) (fun i => v i ∘ w i) (u₀ ∘ w₀) := by
  refine ⟨t.andThen h.left, t.andThen h.right, diff_of_le (big_mul
    ((tendsto_const_nhds (x := 1)).max (tends_norm t) |>.pow k)
    (big_mul (tendsto_const_nhds (x := (k.factorial : ℝ))) h.diff)) ?_⟩
  filter_upwards [h.cd_sub, t.eventually_cd] with i hi ht
  exact (jnorm_comp hi ht).trans (mul_comm ..).le

end PairJet
end

/-! ### Expressions for the third-jet stress -/

abbrev Mat4 := Mat 4 4

/-- Evaluate the stress formula on the bulk coordinates before the pullback. -/
def coeff (a : Rep) (p : V 4) : Mat4 :=
  let n := Coord.gradUp a defZ p
  Real.sqrt (-(a p 0 0)) • ((-2 / 3 : ℝ) • Matrix.of fun i j =>
    eval4 (fderiv ℝ (Coord.weyl a) p n) n (Pi.single i 1) n (Pi.single j 1))

lemma stress_formula (a : Rep) (q : cyl) :
    a.stress q = cyl.pullback (flat 4) cylMap (coeff a) q := by
  have he : a.wall.h.first cyl cylMap q 0 0 = a (cylMap q) 0 0 := by
    refine (bil_single _ _ _).symm.trans ?_
    rw [Lor.first, Mfd.pullback, bil_pull, jac_cylMap_time, tx_single_zero, bil_single]
    rfl
  have hz : a.wall.Ω (cylMap q) = 0 := defZ_cylMap q
  have hchart := Mfd.inChart_flat a.wall.h.mat (cylMap q)
  change (flat 4).inChart _ (OpenPartialHomeomorph.refl (V 4)) = _ at hchart
  unfold Rep.stress Wall.stressIn Wall.scale Mfd.pullback Wall.stress0 coeff
  simp only [he, Wall.rWeyl, ite_eq_left hz, Wall.normal, Mfd.gradUp, hchart]
  rw [← smul_pull]
  rfl

lemma stress_bg [GeoCurveTheory] : Rep.stress bg = 0 := by
  have hw : Coord.weyl bg = 0 := funext GeoCurveTheory.bg_weyl
  have he (p) : coeff bg p = 0 := by
    ext
    simp [coeff, hw, eval4]
  funext q
  rw [stress_formula, Mfd.pullback, he]
  simp [pull]

-- Pointwise expressions making derivative counts explicit.

abbrev Diff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := V 4 →L[ℝ] E

def conn (p : Mat4 × Diff Mat4) : T3 4 :=
  fun i j k => 2⁻¹ * ∑ l, p.1⁻¹ i l * (p.2 (Pi.single j 1) k l +
    p.2 (Pi.single k 1) j l - p.2 (Pi.single l 1) j k)

def riem (p : T3 4 × Diff (T3 4)) : T4 4 :=
  fun i j k l => p.2 (Pi.single k 1) i l j - p.2 (Pi.single l 1) i k j +
    ∑ a, (p.1 i k a * p.1 a l j - p.1 i l a * p.1 a k j)

def ric (p : Mat4 × T4 4) : Mat4 :=
  Matrix.of fun j l => ∑ i, p.2 i j i l
def scal (p : Mat4 × T4 4) : ℝ :=
  ∑ i, ∑ j, p.1⁻¹ i j * ric p i j
def sch (p : Mat4 × T4 4) : Mat4 :=
  (1 / 2 : ℝ) • (ric p - (scal p / 6) • p.1)
def we (p : Mat4 × T4 4) : T4 4 :=
  (fun i j k l => ∑ a, p.1 i a * p.2 a j k l) - kulkarni p.1 (sch p)

lemma cd_conn {x : Mat4 × Diff Mat4} (hx : x.1.det ≠ 0) : ContDiffAt ℝ ∞ conn x := by
  have hi := contDiffAt_matrix.mp ((contDiffAt_fst (n := ∞)).matrix_inv hx)
  have hd (w : V 4) := contDiffAt_matrix.mp
    (show ContDiffAt ℝ ∞ (fun p => p.2 w) x from contDiffAt_snd.clm_apply contDiffAt_const)
  simp only [conn, contDiffAt_pi]
  intro i j k
  exact contDiffAt_const.mul (.sum fun l _ =>
    (hi i l).mul (((hd _ _ _).add (hd _ _ _)).sub (hd _ _ _)))

lemma cd_riem {x} : ContDiffAt ℝ ∞ riem x := by
  have hd (w : V 4) : ContDiffAt ℝ ∞ (fun p => p.2 w) x :=
    contDiffAt_snd.clm_apply contDiffAt_const
  have h : ContDiffAt ℝ ∞ (fun p => p.1) x := contDiffAt_fst
  simp only [riem, contDiffAt_pi] at *
  intro i j k l
  exact ((hd _ _ _ _).sub (hd _ _ _ _)).add (.sum fun a _ =>
    ((h i k a).mul (h a l j)).sub ((h i l a).mul (h a k j)))

lemma cd_we {x : Mat4 × T4 4} (hx : x.1.det ≠ 0) : ContDiffAt ℝ ∞ we x := by
  have hr : ContDiffAt ℝ ∞ (fun p => p.2) x := contDiffAt_snd
  simp only [contDiffAt_pi] at hr
  have hc : ContDiffAt ℝ ∞ ric x :=
    contDiffAt_matrix.mpr fun j l => ContDiffAt.sum (s := Finset.univ) fun i _ => hr i j i l
  have ht : ContDiffAt ℝ ∞ scal x := .sum fun i _ => .sum fun j _ =>
    (contDiffAt_matrix.mp (contDiffAt_fst.matrix_inv hx) i j).mul (contDiffAt_matrix.mp hc i j)
  have hs : ContDiffAt ℝ ∞ sch x :=
    (contDiffAt_const (c := (1/2:ℝ))).smul (hc.sub ((ht.div_const 6).smul contDiffAt_fst))
  have h := contDiffAt_matrix.mp (show ContDiffAt ℝ ∞ (fun p => p.1) x from contDiffAt_fst)
  have g := contDiffAt_matrix.mp hs
  unfold we
  apply ContDiffAt.sub
  · simp only [contDiffAt_pi]
    exact fun i j k l => .sum fun a _ => (h i a).mul (hr a j k l)
  · simp only [kulkarni, contDiffAt_pi]
    intro i j k l
    exact ((((h i k).mul (g j l)).add ((g i k).mul (h j l))).sub ((h i l).mul (g j k))).sub
      ((g i l).mul (h j k))

lemma weyl_pair {x : ι → V 4} {x₀} {u v : ι → Rep} {u₀ : Rep}
    (h : PairJet (k+2) l σ₀ x x₀ u v u₀) (hd : (u₀ x₀).det ≠ 0) :
    PairJet k l σ₀ x x₀ (fun i => Coord.weyl (u i))
      (fun i => Coord.weyl (v i)) (Coord.weyl u₀) := by
  have c : PairJet (k+1) l σ₀ x x₀ (fun i => Coord.christ (u i))
      (fun i => Coord.christ (v i)) (Coord.christ u₀) := by
    have := (((h.mono (Nat.le_succ _)).prod (h.deriv le_rfl)).post conn (cd_conn hd))
    exact this
  have r := ((c.mono (Nat.le_succ _)).prod (c.deriv le_rfl)).post riem cd_riem
  have := ((h.mono (by omega)).prod r).post we (cd_we hd)
  exact this

abbrev RArgs := Mat4 × Diff ℝ × Diff (T4 4)

def unit (p : RArgs) : V 4 := p.1⁻¹ *ᵥ (fun j => p.2.1 (Pi.single j 1))

def finish (p : RArgs) : Mat4 :=
  Real.sqrt (-(p.1 0 0)) • ((-2 / 3 : ℝ) • Matrix.of fun i j =>
    eval4 (p.2.2 (unit p)) (unit p) (Pi.single i 1) (unit p) (Pi.single j 1))

lemma cd_finish {p : RArgs} (hd : p.1.det ≠ 0) (ht : p.1 0 0 < 0) :
    ContDiffAt ℝ ∞ finish p := by
  have h : ContDiffAt ℝ ∞ unit p := (contDiffAt_fst.matrix_inv hd).matrix_mulVec
    (contDiffAt_pi.mpr fun j => contDiffAt_snd.fst.clm_apply contDiffAt_const)
  unfold finish
  apply ContDiffAt.fun_smul
  · exact (contDiffAt_matrix.mp contDiffAt_fst 0 0).neg.sqrt (neg_pos.mpr ht).ne'
  · apply ContDiffAt.fun_smul contDiffAt_const
    exact contDiffAt_matrix.mpr fun i j =>
      (contDiffAt_snd.snd.clm_apply h).eval4 h contDiffAt_const h contDiffAt_const

lemma coeff_pair {x : ι → V 4} {x₀} {u v : ι → Rep}
    (h : PairJet (k+3) l σ₀ x x₀ u v bg)
    (tz : TendsJet (k+1) l (fun _ => defZ) x defZ x₀) :
    PairJet k l σ₀ x x₀ (fun i => coeff (u i)) (fun i => coeff (v i)) (coeff bg) := by
  have hd := (sliced_bg x₀).det_ne
  have hw := (weyl_pair (k := k+1) h hd).deriv le_rfl
  have hp := (h.mono (by omega)).prod ((PairJet.refl (tz.fderiv_right le_rfl)).prod hw)
  have := hp.post finish (cd_finish hd (by change bg x₀ 0 0 < 0; simp [bg]))
  exact this

/-! ### Center the cylinder coordinates in time -/

variable {b₀ : Bool} {q : cyl}

def target (b₀ : Bool) (θ : sph 2) : V 3 := vprod 1 2 (0, sph.stereo b₀ θ)
def shift (t : ℝ) : V 3 := vprod 1 2 (fun _ => t, 0)
def φ (b₀ : Bool) (y : V 3) : V 4 :=
  tx (((vprod 1 2).symm y).1 0) (sph.param b₀ ((vprod 1 2).symm y).2)

lemma cd_phi : ContDiff ℝ ∞ (φ b₀) :=
  ((contDiff_apply ℝ ℝ 0).comp (vprod 1 2).symm.contDiff.fst).tx
    ((sph.contDiff_param b₀ ∞).comp (vprod 1 2).symm.contDiff.snd)

lemma phi_shift (y : V 3) (t : ℝ) :
    φ b₀ (y + shift t) = φ b₀ y + tx t 0 := by
  simp [φ, shift, ← tx_add]

lemma jac_phi_shift (y : V 3) (t : ℝ) :
    jac (flat 3) (flat 4) (φ b₀) (y + shift t) = jac (flat 3) (flat 4) (φ b₀) y := by
  rw [jac_flat, jac_flat, ← fderiv_comp_add_right, funext (fun z => phi_shift z t),
    fderiv_add_const]

lemma chart_target (he : sph.side q.2 = b₀) :
    target b₀ q.2 + shift q.1 = cyl.chart q q := by
  simp only [target, shift, ← map_add, Prod.mk_add_mk, zero_add, add_zero, ← he]; rfl

lemma phi_center (he : sph.side q.2 = b₀) :
    φ b₀ (target b₀ q.2) + tx q.1 0 = cylMap q := by
  rw [← phi_shift, chart_target he, ← he]
  exact congrArg cylMap ((cyl.chart q).left_inv (cyl.mem q))

def centered (a : Rep) (b₀ : Bool) (t : ℝ) (y : V 3) : Mat 3 3 :=
  pull (coeff a (φ b₀ y + tx t 0)) (jac (flat 3) (flat 4) (φ b₀) y)

lemma size_centered (he : sph.side q.2 = b₀) :
    stressSize k (a.stress - b.stress) q =
      jnorm k (centered a b₀ q.1 - centered b b₀ q.1) (target b₀ q.2) := by
  subst b₀
  rw [stressSize, ← chart_target (q := q) rfl, ← jnorm_comp_add_right]
  apply jnorm_congr
  filter_upwards [((continuousAt_id.add_const (shift q.1)).eventually
    ((cyl.chart q).open_target.mem_nhds (by
      simp only [id_eq]; rw [chart_target rfl]; exact (cyl.chart q).map_source (cyl.mem q))))]
    with y hy
  change y + shift q.1 ∈ (cyl.chart q).target at hy
  have e (a : Rep) : cyl.inChart a.stress (cyl.chart q) (y + shift q.1) =
      centered a (sph.side q.2) q.1 y := by
    rw [funext (stress_formula a), Mfd.inChart,
      ← Mfd.pullback_comp (cd_cylMap _) ((cyl.isChart q).symm_cdAt hy)]
    have : cylMap ∘ (cyl.chart q).symm = φ (sph.side q.2) := rfl
    rw [this, Mfd.pullback]
    rw [phi_shift, jac_phi_shift]
    rfl
  rw [Pi.sub_apply, ← e, ← e, Mfd.inChart, Mfd.pullback, Pi.sub_apply, sub_pull]
  rfl

lemma autonomous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hf : ContDiff ℝ k f) (hinv : ∀ p t, f (p + tx t 0) = f p)
    {x : ι → V 4} {x₀ : V 4} (t : ι → ℝ) (hx : Tendsto x l (𝓝 x₀)) :
    TendsJet k l (fun _ => f) (fun i => x i + tx (t i) 0) f x₀ := by
  refine ((hf.contDiffAt.tendsJet hx).move _).congr (.of_forall fun i => ?_) .rfl
  filter_upwards with z
  rw [← hinv (z + _) (t i)]
  congr 1
  abel

lemma centered_pair {u v : ι → Rep} {y : ι → V 3} {y₀ : V 3}
    (hy : Tendsto y l (𝓝 y₀)) (t : ι → ℝ)
    (h : PairJet (k+3) l σ₀ (fun i => φ b₀ (y i) + tx (t i) 0) (φ b₀ y₀) u v bg) :
    (fun i => jnorm k (centered (u i) b₀ (t i) - centered (v i) b₀ (t i)) (y i))
      =O[l] σ₀ := by
  have ht := ((cd_phi (b₀ := b₀)).contDiffAt.of_le (finite_le k)).tendsJet hy
  have cj : ContDiffAt ℝ k (jac (flat 3) (flat 4) (φ b₀)) y₀ :=
    (matCL 4 3).symm.contDiff.comp_contDiffAt _
      (((cd_phi.contDiffAt.fderiv_right (m := ∞) le_rfl).of_le (finite_le k)))
  have cp := coeff_pair h (autonomous ((cd_iff_contDiff (flat _) line).mp (cd_defZ _))
    (fun _ _ => by rw [defZ, sp_add, sp_tx, add_zero, defZ]) t ht.tendsto)
  have cm := cp.move (fun i => φ b₀ (y i))
  simp only [add_sub_cancel_left] at cm
  have := ((cm.pre ht).prod (.refl (cj.tendsJet hy))).post
    (fun p => pull p.1 p.2) cd_pull.contDiffAt
  exact this.diff

lemma compact_side (L : Ultrafilter ι) (n : ι → sph 2) :
    ∃ s, (∀ᶠ i in L, sph.side (n i) = s) ∧ ∃ y₀, Tendsto (target s ∘ n) L (𝓝 y₀) := by
  have : ∃ s, ∀ᶠ i in L, sph.side (n i) = s := by
    have : ∀ᶠ i in L, sph.side (n i) = true ∨ sph.side (n i) = false :=
      .of_forall fun _ => by cases sph.side _ <;> simp
    rcases Ultrafilter.eventually_or.mp this with h|h <;> exact ⟨_, h⟩
  obtain ⟨s, hs⟩ := this
  obtain ⟨m, -, tm⟩ := compact_lim isCompact_univ
    (show ∀ᶠ i in L, n i ∈ univ from .of_forall fun _ => trivial)
  have c : Continuous (fun x : sph 2 => sph.denom s x.1) :=
    continuous_const.add (continuous_const.mul ((continuous_apply _).comp continuous_subtype_val))
  have hm : 1 ≤ sph.denom s m.1 :=
    ge_of_tendsto (c.continuousAt.tendsto.comp tm) (hs.mono fun i he => he ▸ sph.denom_side (n i))
  have hst := (sph.stereo s).continuousAt
    (show m ∈ (sph.stereo s).source from (zero_lt_one.trans_le hm).ne')
  exact ⟨s, hs, _, (vprod 1 2).continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hst.tendsto.comp tm))⟩

def Small (k : ℕ) (δ : ℝ) (x : V 4) (a : Rep) : Prop :=
  ContDiffAt ℝ k a x ∧ jnorm k (a - bg) x ≤ δ

lemma lip (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (q : cyl) (a b : Rep),
      Small (k+3) δ (cylMap q) a → Small (k+3) δ (cylMap q) b →
      stressSize k (a.stress - b.stress) q ≤ C * jnorm (k+3) (a-b) (cylMap q) := by
  suffices h : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, ∀ (q : cyl) (a b : Rep),
      Small (k+3) p.1 (cylMap q) a → Small (k+3) p.1 (cylMap q) b →
      stressSize k (a.stress - b.stress) q ≤ p.2 * jnorm (k+3) (a-b) (cylMap q) by
    obtain ⟨δ, hd, hh⟩ := (eventually_mem_nhdsWithin.and h.curry).exists
    exact ⟨δ, hd, ((eventually_gt_atTop 0).and hh).exists⟩
  refine ev_all_ultra fun L hL q => ev_all fun u => ev_all fun v =>
    Ultrafilter.eventually_imp.mpr fun hu => Ultrafilter.eventually_imp.mpr fun hv => ?_
  obtain ⟨s, hs, y₀, hy⟩ := compact_side L (fun i => (q i).2)
  let t := fun i => ((q i).1 : ℝ)
  have tb := autonomous (k := k+3) (contDiff_bg _) (by
    intro p r; simp [bg, sp_add]) t ((cd_phi (b₀ := s)).continuous.continuousAt.tendsto.comp hy)
  let x := fun i => φ s (target s (q i).2) + tx (t i) 0
  let σ := fun i => jnorm (k+3) (u i - v i) (x i)
  have hε := (tendsto_fst.mono_left hL).mono_right nhdsWithin_le_nhds
  have he : ∀ᶠ i in L, x i = cylMap (q i) := hs.mono fun _ e => phi_center e
  have h : PairJet (k+3) L σ x (φ s y₀) u v bg := by
    refine ⟨tends_close (x := x) tb hε ?_, tends_close (x := x) tb hε ?_, isBigO_refl _ _⟩
    · filter_upwards [he, hu] with i e hi; rw [e]; exact hi
    · filter_upwards [he, hv] with i e hi; rw [e]; exact hi
  obtain ⟨C, -, hc⟩ := (centered_pair hy t h).exists_pos
  filter_upwards [hs, he, hc.bound, (tendsto_snd.mono_left hL).eventually (eventually_ge_atTop C)]
    with i e eq hi hC
  rw [size_centered e, ← eq]
  rw [Real.norm_of_nonneg (show 0 ≤ σ i from jnorm_nonneg ..)] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_right hC (jnorm_nonneg ..)))

public theorem initial_api [CurvatureAPI] [SurfaceAPI] [Sweep.CompatibleAPI] [Wall.FullAPI]
    [Wall.AdhereAPI] [Wall.FGAPI] [GeoCurveTheory] : InitialAPI where
  admissible s h := by
    obtain ⟨_, ha, he⟩ := representative s h
    exact he ▸ ha.admissible
  mg := mg
  open_ball := open_ball
  charges := charges_slice
  charges_germ ha := by
    obtain ⟨_, hs, hw⟩ := ha.solution
    exact (charges_slice (ha.slice hs) hw).trans (charges_rep hw hs).symm
  stress_lip k := by
    obtain ⟨_, hd, _, hc, h⟩ := lip k
    refine ⟨_, hd, _, hc, ?_⟩
    have le : k+3 ≤ k+10 := by omega
    intro a b D E ha hb q hq hq' hδ hδ'
    exact (h q a b ⟨rep_cd ha.toBasic hq _, (jnorm_mono le).trans hδ⟩
      ⟨rep_cd hb.toBasic hq' _, (jnorm_mono le).trans hδ'⟩).trans
      (mul_le_mul_of_nonneg_left (jnorm_mono le) hc.le)
  stress_bg := stress_bg
  bg_germ := ⟨adapted_bg, tube, sheet_subset_tube, good_bg⟩

end InitialProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.InitialProof.initial_api

section
namespace DiskRelabel

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

/-! ## Relabeling -/

variable {φ ψ : V 3 → V 3} {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} {d : IData}

lemma refl : DiskRelabel id :=
  ⟨cdNear_of_cd reg_flat, fun _ _ => by rw [jac_id, Matrix.det_one]; exact one_ne_zero,
    bijOn_id _, fun _ => rfl⟩

lemma cd_one (h : DiskRelabel φ) {x} (hx : x ∈ disk) : CdAt (flat 3) (flat 3) 1 φ x :=
  (h.cd.cdAt hx).of_le (by decide)

lemma comp (h : DiskRelabel φ) (g : DiskRelabel ψ) : DiskRelabel (φ ∘ ψ) :=
  ⟨h.cd.comp g.cd g.bij.mapsTo, fun _ hx => by
    rw [jac_comp _ (h.cd_one (g.bij.mapsTo hx)) (g.cd_one hx), Matrix.det_mul]
    exact mul_ne_zero (h.det _ (g.bij.mapsTo hx)) (g.det _ hx),
    h.bij.comp g.bij, fun θ => by rw [Function.comp_apply, g.edge, h.edge]⟩

lemma maps (h : DiskRelabel φ) : MapsTo φ (interior disk) (interior disk) := by
  intro x hx
  have hn := h.cd_one (interior_subset hx)
  rw [mem_interior_iff_mem_nhds, ← hn.map_nhds_eq le_rfl (h.det _ (interior_subset hx))]
  exact mem_map.mpr (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) h.bij.mapsTo)

lemma map_nhds (h : DiskRelabel φ) (x) (hx : x ∈ disk) :
    map φ (𝓝[disk] x) = 𝓝[φ '' disk] (φ x) := by
  let := isCompact_iff_compactSpace.mp isCompact_disk
  rw [nhdsWithin_eq_map_subtype_coe hx, map_map, ← range_domRestrict]
  exact (h.cd.continuousOn.domRestrict.isClosedEmbedding h.bij.injOn.injective).isEmbedding.map_nhds_eq _

lemma inverse (h : DiskRelabel φ) : ∃ ψ, DiskRelabel ψ ∧ InvOn ψ φ disk disk := by
  obtain ⟨e, rfl, hs, cd, cd'⟩ := h.cd.exists_oph (by decide) h.det h.bij.injOn h.map_nhds
  have ht : disk ⊆ e.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.bij.surjOn hy
    exact e.map_source (hs hx)
  have hi : InvOn e.symm e disk disk :=
    ⟨fun _ hx => e.left_inv (hs hx), fun _ hy => e.right_inv (ht hy)⟩
  have ce : IsChart (flat 3) 1 e :=
    ⟨cd.of_le (by decide), cd'.of_le (by decide)⟩
  refine ⟨e.symm, ⟨⟨_, e.open_target, ht, cd'⟩, fun _ hy => ce.det_jac_symm_ne (ht hy),
    hi.symm.bijOn ?_ h.bij.mapsTo, ?_⟩, hi⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h.bij.surjOn hy
    rwa [hi.1 hx]
  · intro θ
    simpa only [h.edge] using hi.1 (sphere_mem_disk θ)

lemma inside (h : DiskRelabel φ) : BijOn φ (interior disk) (interior disk) := by
  obtain ⟨_, g, hi⟩ := h.inverse
  exact ⟨h.maps, h.bij.injOn.mono interior_subset,
    fun y hy => ⟨_, g.maps hy, hi.2 (interior_subset hy)⟩⟩

lemma slice (h : DiskRelabel φ) (w : W.Local ∞ U) (s : W.Slice U σ) :
    W.Slice U (σ ∘ φ) := by
  have t := (s.span w).precomp isCompact_disk h.bij.mapsTo h.bij.injOn h.cd h.det
  exact ⟨t.cd, t.spacelike, s.maps.comp h.bij.mapsTo,
    fun θ => by rw [Function.comp_apply, h.edge]; exact s.boundary θ,
    fun θ => by rw [Function.comp_apply, h.edge]; exact s.mark θ, t.injOn⟩

lemma dev (h : DiskRelabel φ) (w : W.Dev U σ) : W.Dev U (σ ∘ φ) :=
  ⟨w.toGood, h.slice w.toLocal w.slice, by rw [image_comp, h.bij.image_eq]; exact w.cauchy⟩

variable [SurfaceAPI]

lemma slice_data (h : DiskRelabel φ) (w : W.Local ∞ U) (s : W.Slice U σ) :
    W.data (σ ∘ φ) = act φ (W.data σ) := by
  have t := s.span w
  refine IData.ext (indicator_congr fun x hx => ?_) (indicator_congr fun x hx => ?_)
  · rw [Mfd.pullback, Wall.data_h (h.maps hx)]
    exact Lor.first_precomp W.g (L := flat 3) (M := flat 3)
      (t.cdAt_one (interior_subset (h.maps hx))) (h.cd_one (interior_subset hx))
  · rw [Mfd.pullback, Wall.data_k (h.maps hx)]
    have hz := interior_subset (h.maps hx)
    exact Lor.dataK_precomp (L := flat 3) (M := flat 3) (w.phys.of_le (by decide))
      ((t.cd.cdAt hz).of_le (by decide)) ((h.cd.cdAt (interior_subset hx)).of_le (by decide))
      (t.maps_interior w.toDirichlet s.maps (h.maps hx)) (t.phys hz) (h.det _ (interior_subset hx))

lemma data (h : DiskRelabel φ) (w : W.Dev U σ) : W.data (σ ∘ φ) = act φ (W.data σ) :=
  h.slice_data w.toLocal w.slice

variable [InitialAPI]

lemma admissible (h : DiskRelabel φ) (hd : d.Admissible) : (act φ d).Admissible := by
  obtain ⟨_, _, _, _, -, w, rfl⟩ := hd.mg
  rw [← h.data w.toDev]
  exact (h.dev w.toDev).slice.admissible w.toLocal

lemma charges (h : DiskRelabel φ) (hd : d.Admissible) : (act φ d).charges = d.charges := by
  obtain ⟨_, _, _, _, -, w, rfl⟩ := hd.mg
  rw [← h.data w.toDev, w.slice.charges w.toGood]
  exact (h.dev w.toDev).slice.charges w.toGood

lemma act_self (h : DiskRelabel φ) (hd : d.Admissible) (he : EqOn φ id disk) :
    act φ d = d := by
  obtain ⟨_, _, _, _, -, w, rfl⟩ := hd.mg
  rw [← h.data w.toDev]
  exact Wall.data_congr fun _ hx => congrArg _ (he hx)

lemma act_comp (h : DiskRelabel φ) (g : DiskRelabel ψ) (hd : d.Admissible) :
    act (φ ∘ ψ) d = act ψ (act φ d) := by
  obtain ⟨_, _, _, _, -, w, rfl⟩ := hd.mg
  rw [← (h.comp g).data w.toDev, ← h.data w.toDev, ← g.data (h.dev w.toDev)]
  rfl

lemma act_cancel (h : DiskRelabel φ) (g : DiskRelabel ψ) (hi : InvOn ψ φ disk disk)
    (hd : d.Admissible) : act ψ (act φ d) = d := by
  rw [← h.act_comp g hd]
  exact (h.comp g).act_self hd hi.2

lemma mg (h : DiskRelabel φ) (w : W.MG U σ) : W.MG U (σ ∘ φ) where
  toDev := h.dev w.toDev
  terminal z he := by
    obtain ⟨_, g, hi⟩ := h.inverse
    obtain ⟨_, emb, he⟩ := w.terminal (g.dev z)
      (by rw [g.data z, he, h.data w.toDev, h.act_cancel g hi (w.slice.admissible w.toLocal)])
    refine ⟨_, emb, fun x hx => ?_⟩
    have := he (h.bij.mapsTo hx)
    rw [Function.comp_apply, Function.comp_apply, hi.1 hx] at this
    exact this

variable [CurvatureAPI] [Wall.AdhereAPI] {O : Set IData}

open InitialProof in
lemma image (h : DiskRelabel φ) (ho : IData.Open O) : IData.Open (act φ '' O) where
  admissible := by rintro _ ⟨_, hd, rfl⟩; exact h.admissible (ho.admissible _ hd)
  jet := by
    -- For c testing membership in the image, use the inverse labeling ψ.
    rintro c hc ⟨d, hd, he⟩
    obtain ⟨ψ, g, hi⟩ := h.inverse
    have eq {x : Rep} (hx : x.Germ) :
        x.wall.data (tx 0 ∘ ψ) = act ψ x.data := by
      obtain ⟨_, hs, w⟩ := hx.solution
      exact g.slice_data w.toLocal (hx.slice hs)
    -- Lift that disk to a representative a, over d ∈ O.
    obtain ⟨_, hs, w⟩ := hc.solution
    obtain ⟨a, ha, hea⟩ := representative (g.slice w.toLocal (hc.slice hs)) w.toLocal
    have hd' : a.data ∈ O := by
      rwa [hea, eq hc, ← he, h.act_cancel g hi (ho.admissible _ hd)]
    obtain ⟨j, s, hs, ball⟩ := ho.jet a ha hd'
    -- Now nearby x's lift too, into that same ball.
    have h0 : Rep.size (a - a) j < s :=
      (size_lt ha ha).mpr fun _ _ => by rwa [sub_self, jnorm_zero_fun]
    obtain ⟨ε, hp, lift⟩ := lift_ball ((mapsTo_image ..).comp g.bij.mapsTo)
      (fun hx hs w => g.slice w (hx.slice hs)) ha hc ha hea h0
    refine ⟨j, ε, hp, fun x hx hxc => ?_⟩
    obtain ⟨y, hy, he, hs⟩ := lift x hx hxc
    exact ⟨_, ball y hy hs, by rw [he, eq hx, g.act_cancel h hi.symm hx.admissible]⟩

lemma open_saturate (ho : IData.Open O) : IData.Open (saturate O) where
  admissible := by rintro _ ⟨_, h, hd⟩; exact (h.image ho).admissible _ hd
  jet := by
    rintro a ha ⟨_, h, hd⟩
    obtain ⟨_, _, hp, ball⟩ := (h.image ho).jet a ha hd
    exact ⟨_, _, hp, fun b hb hs => ⟨_, h, ball b hb hs⟩⟩

public theorem result : API :=
  ⟨refl, comp, inverse, inside, admissible, charges, act_self, act_comp,
    dev, slice_data, mg, image, open_saturate⟩

end DiskRelabel
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.DiskRelabel.result

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
