module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Action freight

Bridge from physical-half Sobolev bounds to spectral bounds
(compare ADS ysetup on passing to the action equation).
Provides `FreightAPI`, including the estimate for the data of a
smooth admissible phase, global as well as localized by a compact tile.
Also builds tools used in tapering the trajectory for the degree argument.

We use global smooth extensions from the physical side for estimates,
but send the wall-double into spectral analysis. It need not be smooth.
Piecewise Sobolev bounds for this double give temporal and conormal
control (`ballast`, `motif`). Temporal multipliers of interest (`shutter`)
commute with doubling; we can first apply them on the physical side.

Also contains:
* `graph_gate`: product rule for the graph entry under temporal gating
  (extra term from differentiating the gate in the connection gradient);
* a unit-box covering estimate used to sum local bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix Ultra Years Reflection Micro RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory Set Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {f : ESU → E} {μ ν : Measure ESU} {I J : Set ℝ}

/-! ## Physical-half norms -/

lemma dnorm_zero : dNorm k μ (0 : ESU → E) = 0 := by
  have := dNorm_const_smul (k := k) (μ := μ) (f := (0 : ESU → E)) 0
  simp at this
  exact this

lemma dnorm_cutout {s : Set ESU} (hs : MeasurableSet s) (h : μ.restrict s ≤ ν)
    (hf : DGood k ν f) (he : ∀ᵐ x ∂μ.restrict sᶜ, f =ᶠ[𝓝 x] 0) :
    dNorm k μ f ≤ dNorm k ν f := by
  rw [← Measure.restrict_add_restrict_compl (μ := μ) hs]
  apply ((hf.mono_measure h).dNorm_add_measure (DGood.zero.congr he)).trans
  rw [dNorm_congr he, dnorm_zero, add_zero]
  exact hf.dNorm_mono_measure h

lemma inside (hf : Cm ESU ∞ f) (hI : IsCompact I) : DGood k (iSlabVol I) f :=
  DGood.of_iSlab hI fun _ _ => hf.cmAt.of_le (by exact WithTop.coe_le_coe.mpr le_top)

lemma cutout (hf : Cm ESU ∞ f) (hI : IsCompact I) (hJ : MeasurableSet J)
    (hz : ∀ x : ESU, x.1 ∈ J → x.1 ∉ I → f =ᶠ[𝓝 x] 0) :
    dNorm k (iSlabVol J) f ≤ dNorm k (iSlabVol I) f := by
  have hm := SlabLaw.ms_half hI.measurableSet
  refine dnorm_cutout hm (Measure.restrict_mono_measure Measure.restrict_le_self _)
    (inside hf hI) ?_
  rw [iSlabVol, Measure.restrict_restrict hm.compl]
  exact (ae_restrict_mem (hm.compl.inter (SlabLaw.ms_half hJ))).mono fun x hx =>
    hz x hx.2.1 (fun h => hx.1 ⟨h, hx.2.2⟩)

lemma finite_ord : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

section Cell

variable [Period]

lemma cell_eq (s : ℝ) : cellVol s = slabVol (Ioc s (s + Period.len)) :=
  congrArg (volESU.restrict) (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)

lemma cell_restrict (s : ℝ) :
    (cellVol s).restrict ESU.half = iSlabVol (Ioc s (s + Period.len)) := by
  rw [cellVol, Measure.restrict_restrict SlabLaw.closed_half.measurableSet, inter_comm]
  exact congrArg (volESU.restrict) (Set.ext fun _ =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, trivial⟩, h.2⟩⟩)

lemma cell_le (s : ℝ) :
    (cellVol s).restrict ESU.half ≤ iSlabVol (Icc s (s + Period.len)) := by
  rw [cell_restrict]
  unfold iSlabVol
  refine Measure.restrict_mono ?_ le_rfl
  exact fun _ h => ⟨Ioc_subset_Icc_self h.1, h.2⟩

lemma dgood_half (hf : Cm ESU ∞ f) : DGood k (cylVol.restrict ESU.half) f := by
  rw [← cellVol_zero]
  exact (inside hf isCompact_Icc).mono_measure (cell_le 0)

lemma dnorm_cell [BaseAPI] (hf : Cm ESU ∞ f) (hp : Per f) (s : ℝ) :
    dNorm k (cylVol.restrict ESU.half) f ≤
    dNorm k (iSlabVol (Icc s (s + Period.len))) f := by
  refine le_of_eq_of_le ?_ ((inside hf isCompact_Icc).dNorm_mono_measure (cell_le s))
  have mp := (mp_cylWrap s).restrict_preimage SlabLaw.closed_half.measurableSet
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← ltwo_comp ((dgood_half hf).fits l (mem_frameWords.mp hl)) mp,
    show Ederivs l f ∘ cylWrap = Ederivs l f from
      funext (hp.ederivs l (hf.of_le finite_ord)).wrap]
  rfl

end Cell

/-! ## Wall reflection -/

section

variable {T : S3 → E → E} {d : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma per_doubled [Period] (hp : Per f) : Per (doubled T f) := by
  intro x
  show (if 0 ≤ ESU.z x then _ else _) = (if 0 ≤ ESU.z x then _ else _)
  split
  · exact hp x
  · exact congrArg (T x.2) (hp (wall.map x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma eq_doubled [ReflectionAPI] {g : ESU → E}
    (h : EqOn f g (iSlab I)) : EqOn (doubled T f) (doubled T g) (Slab I) := by
  intro x hx
  unfold doubled
  split
  · exact h ⟨hx, ‹_›⟩
  rename_i hz
  refine congrArg (T x.2) (h (x := wall.map x) ⟨hx, ?_⟩)
  change 0 ≤ ESU.z _
  rw [ReflectionAPI.map_z, show connSign .wall = -1 by rfl, neg_one_mul]
  exact neg_nonneg.mpr (le_of_not_ge hz)

lemma pw_doubled [FiniteDimensional ℝ E] [ReflectionAPI]
    (ht : Turns T d) (hf : Cm ESU ∞ f) : PW I (doubled T f) := by
  refine ⟨f, wall.pull T f, ?_, ?_, fun _ _ => .of_forall hf,
    fun _ _ => .of_forall fun _ => ReflectionAPI.pull_smooth le_rfl ht _ hf.cmAt⟩
  · exact fun _ hx => ite_eq_left (le_of_lt hx.2)
  · exact fun _ hx => ite_eq_right (not_le.mpr hx.2)

lemma doubled_add (ht : Turns T d) (f g : ESU → E) :
    doubled T (f + g) = doubled T f + doubled T g := by
  ext x
  simp only [Pi.add_apply, doubled]
  split
  · rfl
  · exact (ht.lin _).map_add _ _

lemma doubled_scalar (ht : Turns T d) (r : ℝ → ℝ) (f : ESU → E) :
    doubled T (fun x => r x.1 • f x) = fun x => r x.1 • doubled T f x := by
  ext x
  unfold doubled
  split
  · rfl
  · exact (ht.lin _).map_smul _ _

lemma dnorm_doubled [FiniteDimensional ℝ E] (ht : Turns T d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period] {f : ESU → E},
      Cm ESU ∞ f → DGood k cylVol (doubled T f) ∧
      dNorm k cylVol (doubled T f) ≤ C * dNorm k (cylVol.restrict ESU.half) f := by
  obtain ⟨C, hC, h⟩ := dNorm_doubled k (fun v => (ht.smooth v).of_le finite_ord) ht.lin
  refine ⟨C, hC, @fun _ f hf => ?_⟩
  have hgood := dgood_half (k := k) hf
  rw [← cellVol_zero, cell_restrict] at hgood ⊢
  rw [cell_eq]
  exact h measurableSet_Ioc hgood (fun _ => rfl)

end

/-! ## From physical bounds to spectral bounds -/

section
variable {T : S3 → E → E} {d : ℕ}
  [FiniteDimensional ℝ E] [ReflectionAPI] [LocalPWAPI]
  {ι : Type} [Fintype ι] (e : E ≃ₗ[ℝ] (ι → ℝ))

lemma encoded (ht : Turns T d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period] {f : ESU → E}, Cm ESU ∞ f → Per f →
      let g := Pack.enc e ∘ doubled T f
      PW univ g ∧ Per g ∧
      dNorm k cylVol g ≤ C * dNorm k (cylVol.restrict ESU.half) f := by
  obtain ⟨C, hC, h⟩ := dnorm_doubled ht k
  let L := (Pack.enc e).toContinuousLinearMap
  refine ⟨‖L‖ * C + 1, by positivity, ?_⟩
  intros _ f hf hp
  obtain ⟨hg, hb⟩ := h hf
  refine ⟨PW.comp (pw_doubled ht hf) (Pack.contDiff_enc e),
    fun p => congrArg (Pack.enc e) (per_doubled hp p),
    (hg.dNorm_clm L).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dNorm_nonneg

lemma shutter [BaseAPI] [GalaxyAPI] [Period]
    {r} {X} (h : Shutter r X) (ht : Turns T d) (hf : Cm ESU ∞ f) :
    X ι (Pack.cf e (doubled T f)) =
      Pack.cf e (doubled T (fun x => r x.1 • f x)) := by
  rw [h.eq_scalar, Pack.cf_def,
    scalarOp_coeff h.memLp (Pack.memLp_enc e (pw_doubled ht hf).memLp_cyl), Pack.cf_def,
    doubled_scalar ht]
  exact congrArg coeff (funext fun x =>
    (IsScalarTower.algebraMap_smul ℂ (r x.1) _).trans (map_smul _ _ _).symm)

lemma ballast [ConAPI] (ht : Turns T d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period] {f : ESU → E}, Cm ESU ∞ f → Per f →
      Ball (temp k) (Pack.cf e (doubled T f)) (C * dNorm k (cylVol.restrict ESU.half) f) := by
  obtain ⟨C, hC, h⟩ := encoded e ht k
  obtain ⟨B, hB, h'⟩ := ball_temp_pw ι k
  have hB' := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B * C, mul_pos hB' hC, ?_⟩
  intros _ f hf hp
  obtain ⟨hw, hp, hb⟩ := h hf hp
  rw [Pack.cf_def, mul_assoc]
  exact (h' hw hp).mono (mul_le_mul_of_nonneg_left hb hB'.le)

lemma motif [ConAPI] [HPeriod] (ht : Turns T d) {b : Budget} {a : Hy ℝ}
    {f : Hy (ESU → E)} (hf : Ev (Cm ESU ∞ f)) (hp : Ev (Per f))
    (hb : dNorm k (cylVol.restrict ESU.half) f ≲[b] a) :
    MotifOver k b a (Pack.cf e (doubled T f)) := by
  obtain ⟨C, hC, h⟩ := encoded e ht k
  apply MotifOver.congr (x := coeff (Pack.enc e ∘ doubled T f)) _
    (.of_forall (Pack.cf_def e _).symm)
  refine MotifOver.of_pw ?_ ?_ ?_
  · filter_upwards [hf, hp] with _ hf hp using (h hf hp).1
  · filter_upwards [hf, hp] with _ hf hp using (h hf hp).2.1
  · refine Budget.Bound.trans (b.of_bound (.of_at C ?_)) hb
    filter_upwards [hf, hp] with _ hf hp
    rw [abs_of_nonneg dNorm_nonneg, abs_of_nonneg dNorm_nonneg]
    exact (h hf hp).2.2

end

/-! ## Graph calculus -/

section
open scoped PolyFamily

variable {u v : ESU → Phase}

def unfoldJet (x : Phase × Frm Phase) : State :=
  (x.1, fun i j => (x.2 i).a j - (sum4 fun k => ESU.gamma i j k • x.1.a k)
     + (ESU.A₀ i).br (x.1.a j))

lemma jet_lin : IsLinearMap ℝ unfoldJet := by poly_fam

def asCLM {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {φ : E → F} (h : IsLinearMap ℝ φ) : E →L[ℝ] F :=
  (h.mk' φ).toContinuousLinearMap

lemma one_ord : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

def jets (f : ESU → E) (p : ESU) : E × Frm E :=
  (f p, Ed f p)

lemma jets_add {g : ESU → E} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (p) :
    jets (f + g) p = jets f p + jets g p :=
  Prod.ext rfl (funext fun i =>
    frD_add _ (hf.cmAt.of_le one_ord) (hg.cmAt.of_le one_ord) i)

lemma jets_smul (r : ℝ) (p) : jets (r • f) p = r • jets f p :=
  Prod.ext rfl (funext fun i => congrFun (frD_smul_field _ i r) p)

lemma point (hu : Cm ESU ∞ u) (p) :
    graph u p = unfoldJet (jets u p) := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  have h : Ederiv i (fun x => (u x).a) p = (Ed u p i).a :=
    frD_clm _ (hu.cmAt.of_le one_ord) (ContinuousLinearMap.fst ℝ _ _) i
  change connGrad (fun x => (u x).a) p i j = _
  rw [connGrad, ED₁, h]
  rfl

lemma graph_add (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    graph (u + v) = graph u + graph v := by
  ext1 p
  rw [Pi.add_apply (graph u), point (u := u + v) (hu.add hv), point hu, point hv,
    jets_add hu hv, jet_lin.map_add]

lemma graph_sub (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    graph (u - v) = graph u - graph v := by
  apply eq_sub_of_add_eq
  rw [← graph_add (u := u - v) (hu.sub hv) hv, sub_add_cancel]

lemma graph_smul (hu : Cm ESU ∞ u) (r : ℝ) :
    graph (r • u) = r • graph u := by
  have h : Cm ESU ∞ (r • u) := (cm_const (y := r)).smul hu
  ext1 p
  rw [Pi.smul_apply (f := graph u), point h, point hu, jets_smul, jet_lin.map_smul]

lemma per_graph [Period] [BaseAPI] (hu : Cm ESU ∞ u) (hp : Per u) :
    Per (graph u) := by
  intro p
  rw [point hu, point hu]
  exact congrArg _ (Prod.ext (hp p) (funext fun i => hp.ederiv (hu.of_le one_ord) i p))

lemma eNorm_jet (hf : Cm ESU ∞ f) (p) :
    eNorm k (jets f) p ≤ eNorm (k + 1) f p := by
  have hg : CmAt ESU k (Ed f) p := (Ed_cm hf).cmAt.of_le finite_ord
  unfold eNorm jets
  rw [ESU.isDFrame.frNorm_prodMk (hf.cmAt.of_le finite_ord) hg]
  exact max_le (frNorm_mono (Nat.le_succ _))
    (ESU.isDFrame.frNorm_pi_le hg frNorm_nonneg (fun _ => frNorm_frD))

lemma eNorm_graph (hu : Cm ESU ∞ u) (p) :
    eNorm k (graph u) p ≤ ‖asCLM jet_lin‖ * eNorm (k + 1) u p := by
  rw [funext (point hu)]
  have hf : Cm ESU ∞ (jets u) := hu.prodMk (Ed_cm hu)
  exact (ESU.isDFrame.frNorm_clm (hf.cmAt.of_le finite_ord) (asCLM jet_lin)).trans
      (mul_le_mul_of_nonneg_left (eNorm_jet hu p) (norm_nonneg _))

/-- Smooth time lift. -/
lemma lift {r : ℝ → E} (hr : ContDiff ℝ ∞ r) : Cm ESU ∞ (fun p => r p.1) :=
  ESU.cm_fst.postcomp hr

lemma lift_one {r : ℝ → E} (hr : ContDiff ℝ ∞ r) (p) (i) :
    Ederiv i (fun x => r x.1) p = if i = 0 then deriv r p.1 else 0 := by
  refine (frD_postcomp _ ESU.cm_fst.cmAt (hr.differentiable (by simp) _) i).trans ?_
  rw [show frD _ _ _ _ _ = _ from Ederiv_fst p i]
  split
  · rfl
  · exact map_zero _

lemma lift_many {r : ℝ → E} (hr : ContDiff ℝ ∞ r) (p : ESU) (l) :
    Ederivs l (fun x => r x.1) p =
      if spaceWord l = [] then iteratedDeriv (l.count 0) r p.1 else 0 := by
  rcases p with ⟨t, x⟩
  refine (ESU.isCylFrame.frDs_iteratedDeriv l ((lift hr).cmAt.of_le finite_ord)).trans ?_
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; exact congrFun (frDs_const S3.frame h (iteratedDeriv (l.count 0) r t)) _

lemma eNorm_lift {r : ℝ → E} (hr : ContDiff ℝ ∞ r) (p : ESU) {C : ℝ}
    (h : ∀ j ≤ k, ‖iteratedDeriv j r p.1‖ ≤ C) :
    eNorm k (fun x => r x.1) p ≤ C := by
  refine frNorm_le_iff.mpr fun l hl => ?_
  change ‖Ederivs _ _ _‖ ≤ _
  rw [lift_many hr]
  split
  · exact h _ ((List.count_le_length ..).trans hl)
  · rw [norm_zero]; exact (norm_nonneg _).trans (h k le_rfl)

def row (x : E) : E × Frm E := (0, fun i => if i = 0 then x else 0)

def bumpFn (x : State) : State :=
  unfoldJet (row x.vals)

lemma bump_lin : IsLinearMap ℝ bumpFn := by
  unfold bumpFn
  poly_fam

/-- Zeroth-order addition to the graph when the gate is differentiated. -/
def bump : State →L[ℝ] State := asCLM bump_lin

lemma jets_gate (hf : Cm ESU ∞ f) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (p) :
    jets (fun x => r x.1 • f x) p =
      r p.1 • jets f p + deriv r p.1 • row (f p) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change r p.1 • f p = r p.1 • f p + deriv r p.1 • (0 : E)
    rw [smul_zero, add_zero]
  · refine (frD_smul _ ((lift hr).cmAt.of_le one_ord) (hf.cmAt.of_le one_ord) i).trans ?_
    change Ederiv i (fun x => r x.1) p • f p + _ =
      r p.1 • Ederiv i f p + deriv r p.1 • (if i = 0 then f p else 0)
    rw [lift_one hr, add_comm]
    split
    · rfl
    · rw [zero_smul, smul_zero]

lemma graph_gate (hu : Cm ESU ∞ u) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (p) :
    graph (fun x => r x.1 • u x) p =
      r p.1 • graph u p + deriv r p.1 • bump (graph u p) := by
  rw [point ((lift hr).smul hu), point hu, jets_gate hu hr, jet_lin.map_add,
    jet_lin.map_smul, jet_lin.map_smul]
  rfl

end

/-! ## Uniform tile derivative estimates -/

lemma budget_sum {ι : Type} {u : Hy (ι → ℝ)} {v : Hy ℝ} {b : Budget} {s : Finset ι}
    (h : ∀ i ∈ s, u i ≲[b] v) :
    (∑ i ∈ s, u i) ≲[b] v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

lemma budget_jet {f : Hy (ESU → E)} {p : Hy ESU} {b : Budget} {v : Hy ℝ}
    (h : ∀ l : List (Fin 4), l.length ≤ k → ‖Ederivs l f p‖ ≲[b] v) :
    eNorm k f p ≲[b] v := by
  refine Budget.Bound.trans (.of_le (.of_forall frNorm_nonneg) ?_)
    (budget_sum (s := frameWords k) (u := fun l => ‖Ederivs l f p‖)
      fun _ hl => h _ (mem_frameWords.mp hl))
  exact .of_forall (frNorm_le_iff.mpr fun l hl =>
    Finset.single_le_sum (f := fun w => ‖Ederivs w f p‖)
      (fun _ _ => norm_nonneg _) (mem_frameWords.mpr hl))

/-- From the cylinder calculus' uniform coefficient estimate. -/
lemma tile_jet [GalaxyAPI] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period] (i : Pane) (p : ESU), eNorm k (fun x => tileFn i x.1) p ≤ C := by
  by_contra! h
  choose w i p bad using fun [UIdx] => h (UIdx.index + 1) (by positivity)
  let : HPeriod := ⟨w⟩
  have hC := coeff_tileFn .base i
  have hD : eNorm k (fun x => (tileFn i x.1 : ℂ)) p ≲[.base] 1 :=
    budget_jet fun l _ => hC.bound l p
  obtain ⟨C, _, h⟩ := Budget.bound_base.mp hD
  simp only [abs_one, mul_one] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (‖Complex.reCLM‖ * C)
  obtain ⟨_, hc, hi, hf⟩ := (h.and ((ev_index n).and (hC.cm k))).exists
  exact (not_le_of_gt bad) <| calc
    _ ≤ ‖Complex.reCLM‖ * eNorm k (fun x => (tileFn i x.1 : ℂ)) p :=
      ESU.isDFrame.frNorm_clm hf.cmAt _
    _ ≤ _ * C := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (norm_nonneg _)
    _ ≤ _ := hn.le.trans ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))

lemma continuous_arc [Period] (s) : Continuous fun t => arc t s :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun u v => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact (arc_sub_arc_le ..).trans (arc_le u v))).continuous

lemma arc_eq [Period] (s : ℝ) :
    EqOn (fun t => arc t s) (fun t => |t - s|) (Icc (s - Period.len / 2) (s + Period.len / 2)) := by
  rw [← closure_Ioo (ne_of_lt (by linarith only [Period.len_pos]))]
  refine EqOn.closure (fun t ht => ?_) (continuous_arc _) ((continuous_id.sub continuous_const).abs)
  exact congrArg abs (fold_self (abs_lt.mpr (by constructor <;> linarith only [ht.1, ht.2])))

lemma tile_cut [Period] [BaseAPI] [GalaxyAPI] (hf : Cm ESU ∞ f) (hp : Per f)
    (i : Pane) (hz : ∀ x : ESU, tileFn i x.1 = 0 → f x = 0) :
    dNorm k (cylVol.restrict ESU.half) f ≤ dNorm k (iSlabVol (unroll i)) f := by
  apply (dnorm_cell hf hp (mark i - Period.len / 2)).trans
  rw [show mark i - Period.len / 2 + Period.len = mark i + Period.len / 2 by ring]
  refine cutout hf isCompact_Icc measurableSet_Icc ?_
  intro x hx hn
  have h : 3 / 4 < arc x.1 (mark i) := by
    rw [show arc _ _ = |x.1 - mark i| from arc_eq (mark i) hx]
    by_contra! he
    apply hn
    constructor
    · linarith only [(abs_le.mp he).1]
    · linarith only [(abs_le.mp he).2]
  filter_upwards [((continuous_arc _).comp continuous_fst).continuousAt.eventually
    (lt_mem_nhds h)] with y hy using hz y (tileFn_zero hy.le)

/-! ## Export the estimates -/

lemma graph_cost (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {u : ESU → Phase}, Cm ESU ∞ u →
    ∀ {I : Set ℝ}, IsCompact I →
    dNorm k (iSlabVol I) (graph u) ≤ C * dNorm (k + 1) (iSlabVol I) u := by
  refine ⟨(frameWords k).card * ‖asCLM jet_lin‖ + 1, by positivity, ?_⟩
  intro u hu I hI
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dNorm_nonneg)
  exact ((inside hu hI).of_eNorm_le
    (.of_forall ((graph_cm hu).of_le finite_ord)) (norm_nonneg _) (.of_forall (eNorm_graph hu))).2

lemma per_scalar [Period] {r} (hr : Function.Periodic r Period.len) (hp : Per f) :
    Per (fun x => (r x.1 : ℝ) • f x) :=
  fun x => congrArg₂ (· • ·) (hr x.1) (hp x)

lemma ht [ReflectionAPI] : Turns (viaState .wall) 6 :=
  (ReflectionAPI.viaState_unit _).toTurns

/-- Spectral data of a doubled field. -/
def send [Period] (v : ESU → State) : StateField :=
  Pack.cf Pack.state (doubleState v)

section

variable [ReflectionAPI]

lemma send_add [Period] (v w : ESU → State) :
    send (v + w) = send v + send w := by
  unfold send doubleState
  rw [doubled_add ht, map_add]

lemma send_smul [Period] (c : ℝ) (v : ESU → State) :
    send (c • v) = c • send v := by
  unfold send
  rw [← map_smul]
  exact congrArg (Pack.cf Pack.state) (doubled_scalar ht (fun _ => c) v)

lemma send_sub [Period] (v w : ESU → State) :
    send (v - w) = send v - send w := by
  apply eq_sub_of_add_eq
  rw [← send_add, sub_add_cancel]

variable [BaseAPI] [LocalPWAPI] [GalaxyAPI] [ConAPI]

theorem makeFreightAPI : FreightAPI where
  rep hu :=
    Pack.crep_cf _ (per_doubled (per_graph hu.smooth hu.per))
      (pw_doubled ht (graph_cm hu.smooth)).memLp_cyl
  add hu hv := by
    change send (graph _) = _
    rw [graph_add hu.smooth hv.smooth]
    exact send_add _ _
  smul := by
    intro _ r _ hu
    change send (graph _) = _
    rw [graph_smul hu.smooth]
    exact send_smul _ _
  global_bound k := by
    obtain ⟨C, hC, h⟩ := ballast Pack.state ht k
    obtain ⟨B, hB, b⟩ := graph_cost k
    refine ⟨C * B, mul_pos hC hB, ?_⟩
    intros _ u hu s
    have hf := graph_cm hu.smooth
    have hp := per_graph hu.smooth hu.per
    rw [mul_assoc]
    exact (h hf hp).mono (mul_le_mul_of_nonneg_left
      ((dnorm_cell hf hp s).trans (b hu.smooth isCompact_Icc)) hC.le)
  tile_bound k := by
    obtain ⟨C, hC, h⟩ := ballast Pack.state ht k
    obtain ⟨B, hB, b⟩ := graph_cost k
    obtain ⟨A, hA, a⟩ := tile_jet k
    let D := ((frameWords k).card : ℝ) * (2 ^ k * A)
    have d : 0 ≤ D := by unfold D; positivity
    refine ⟨C * (D + 1) * B, by positivity, ?_⟩
    intros _ u hu i
    have hf := graph_cm hu.smooth
    have hS := tile_shutter i
    have hr := lift hS.smooth
    have hg := hr.smul hf
    have hp := per_scalar hS.periodic (per_graph hu.smooth hu.per)
    have hz (x : ESU) (hx : tileFn i x.1 = 0) :
        tileFn i x.1 • graph u x = 0 := by rw [hx, zero_smul]
    have e : RM.tile i (entryData u) = _ := shutter Pack.state hS ht hf
    rw [e, mul_assoc, mul_assoc]
    refine (h hg hp).mono (mul_le_mul_of_nonneg_left ?_ hC.le)
    apply (tile_cut hg hp i hz).trans
    refine ((inside hf isCompact_Icc).smul (.of_forall (hr.of_le finite_ord))
      hA.le (.of_forall (a i))).2.trans ?_
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (b hu.smooth isCompact_Icc)
      dNorm_nonneg (add_nonneg d zero_le_one)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Freight.makeFreightAPI

end

/-! ## Interval covers -/

lemma dnorm_union {K : Set ℝ} (h : K ⊆ I ∪ J)
    (hi : DGood k (iSlabVol I) f) (hj : DGood k (iSlabVol J) f) :
    dNorm k (iSlabVol K) f ≤ dNorm k (iSlabVol I) f + dNorm k (iSlabVol J) f := by
  apply le_trans ((hi.add_measure hj).dNorm_mono_measure ?_) (hi.dNorm_add_measure hj)
  unfold iSlabVol
  apply le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _)
  exact fun _ hx => (h hx.1).elim (fun h => Or.inl ⟨h, hx.2⟩) (fun h => Or.inr ⟨h, hx.2⟩)

/-- Bound the physical-half Sobolev norm by summing uniform box bounds. -/
lemma cover {a b C : ℝ} (hab : a + 1 ≤ b) (hf : Cm ESU ∞ f)
    (hb : ∀ t ∈ Icc (a + 1 / 2) (b - 1 / 2),
      dNorm k (iSlabVol (Icc (t - 1 / 2) (t + 1 / 2))) f ≤ C) :
    dNorm k (iSlabVol (Icc a b)) f ≤ (b - a + 1) * C := by
  have box (x : ℝ) (ha : a ≤ x) (h : x + 1 ≤ b) :
      dNorm k (iSlabVol (Icc x (x + 1))) f ≤ C := by
    simpa only [add_sub_cancel_right, add_assoc, add_halves] using
      hb (x + 1 / 2) ⟨add_le_add_left ha _, le_sub_iff_add_le.mpr (by rwa [add_assoc, add_halves])⟩
  have hc := dNorm_nonneg.trans (box a le_rfl hab)
  suffices ∀ n : ℕ, ∀ t : ℝ, a ≤ t → t ≤ b → t - a < n →
      dNorm k (iSlabVol (Icc a t)) f ≤ (t - a + 1) * C by
    obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
    exact this n _ (by linarith only [hab]) le_rfl hn
  intro n
  induction n with
  | zero =>
    intro t ht _ hn
    exact False.elim (not_lt_of_ge (sub_nonneg.mpr ht) (by simpa using hn))
  | succ n ih =>
    intro t ha ht hn
    rcases le_total t (a + 1) with h | h
    · refine le_trans ?_ (le_mul_of_one_le_left hc (le_add_of_nonneg_left (sub_nonneg.mpr ha)))
      apply le_trans _ (box a le_rfl hab)
      apply (inside hf isCompact_Icc).dNorm_mono_measure
      unfold iSlabVol
      refine Measure.restrict_mono ?_ le_rfl
      exact fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩
    have lo := le_sub_iff_add_le.mpr h
    have hi := sub_le_self t zero_le_one
    have w : dNorm k (iSlabVol (Icc (t - 1) t)) f ≤ C := by
      simpa only [sub_add_cancel] using box _ lo (by rwa [sub_add_cancel])
    rw [Nat.cast_succ] at hn
    have hd : t - 1 - a < n := by linarith only [hn]
    refine (dnorm_union ((Icc_union_Icc_eq_Icc lo hi).ge)
      (inside hf isCompact_Icc) (inside hf isCompact_Icc)).trans ?_
    refine (add_le_add (ih _ lo (hi.trans ht) hd) w).trans ?_
    rw [sub_right_comm t 1 a, sub_add_cancel, add_mul, one_mul]

lemma budget_cover {a b C : Hy ℝ} {f : Hy (ESU → E)} {u : Budget}
    (hab : Ev (a + 1 ≤ b)) (hf : Ev (Cm ESU ∞ f))
    (hn : b - a + 1 ≲[u] 1)
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Icc (a + 1 / 2) (b - 1 / 2)) →
      dNorm k (iSlabVol (Icc (t - 1 / 2) (t + 1 / 2))) f ≲[u] C) :
    dNorm k (iSlabVol (Icc a b)) f ≲[u] C := by
  obtain ⟨r, hr, _, h⟩ := u.uniform (fun t => t ∈ Icc (a + 1 / 2) (b - 1 / 2))
    (fun t => dNorm k (iSlabVol (Icc (t - 1 / 2) (t + 1 / 2))) f) (fun _ => C) hb
  have h₁ : r ≲[u] 1 := u.bound_one.mpr hr
  have h₂ : |C| ≲[u] C := Budget.Bound.rfl.abs
  refine Budget.Bound.trans (.of_le (.of_forall dNorm_nonneg) ?_) (hn.mul_left (h₁.mul_left h₂))
  filter_upwards [hab, hf, h] with _ hab hf h using cover hab hf
    (fun t ht => (le_abs_self _).trans (h t ht))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight
