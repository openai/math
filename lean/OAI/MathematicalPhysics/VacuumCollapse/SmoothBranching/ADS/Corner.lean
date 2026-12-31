module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CornerBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Fundamental
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Corner compatibility proof

This is self-contained relative
to some basic APIs of this project (Gauss–Codazzi, Bianchi etc.);
we also use Borel's lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Corner

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# Formal propagation and calculus at the slice

Lemmas to package adapted compact metrics near the slice and track the
marking on the wall (`Ready`, `Deck`); Gauss-Codazzi and Bianchi identities
in convenient form. A small calculus for varying time-slots in jets
(`Lead`). We use this to verify that the constraint equations propagate
formally at all orders on the physical interior (`propagate`).
-/

section Ground

section
variable {a : Rep} {x : V 3} {p : V 4}

/-- Open conditions on compactified metric. -/
def Ready (a : Rep) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ a q ∧ Sliced (a q) ∧ a q 0 0 < 0

namespace Ready

lemma eventually (h : Ready a p) : ∀ᶠ q in 𝓝 p, Ready a q :=
  eventually_eventually_nhds.mpr h

lemma cd (h : Ready a p) : ContDiffAt ℝ ∞ a p :=
  (Eventually.self_of_nhds h).1

lemma sliced (h : Ready a p) : Sliced (a p) :=
  (Eventually.self_of_nhds h).2.1

lemma time (h : Ready a p) : a p 0 0 < 0 :=
  (Eventually.self_of_nhds h).2.2

lemma symm (h : Ready a p) : (a p).IsSymm :=
  h.sliced.isSymm

lemma det (h : Ready a p) : (a p).det ≠ 0 :=
  h.sliced.det_ne

lemma block (h : Ready a p) : (sliceMetric (a p)).PosDef :=
  h.sliced.sliceMetric_posDef

lemma create_near (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ a q ∧ (a q).IsSymm)
    (ht : a p 0 0 < 0) (hb : (sliceMetric (a p)).PosDef) : Ready a p := by
  obtain ⟨hc, hs'⟩ := hs.self_of_nhds
  have hr := sliced_of_sliceMetric hs' hb ((bil_single ..).trans_lt ht)
  filter_upwards [hs, hc.continuousAt.eventually hr.eventually_symm,
    (hc.matrix_elem 0 0).continuousAt.eventually (gt_mem_nhds ht)]
    with q s r t using ⟨s.1, r s.2, t⟩

lemma create (hc : ContDiff ℝ ∞ a) (hs : ∀ p, (a p).IsSymm)
    (ht : a p 0 0 < 0) (hb : (sliceMetric (a p)).PosDef) : Ready a p :=
  create_near (.of_forall fun _ => ⟨hc.contDiffAt, hs _⟩) ht hb

end Ready

/-- Regular near the sheet. -/
def Deck (a : Rep) : Prop :=
  ∀ x ∈ disk, Ready a (tx 0 x)

lemma Deck.adapted (h : Deck a) : a.Adapted where
  spacelike x hx := by
    rw [first_tx]
    exact (h x hx).block
  time := by
    rintro _ ⟨x, hx, rfl⟩
    refine (Cone.ofSlice_time _ _).mpr ⟨?_, zero_lt_one⟩
    rw [tx_single_zero, bil_single]
    exact (h x hx).time

lemma deck_compatible (h : a.Compatible) : Deck a := by
  obtain ⟨_, hh, hd⟩ := h.regular
  obtain ⟨_, hh', hr⟩ := hd.regularNear
  obtain ⟨hg, ho, hc⟩ := Lor.regular_flat.mp hr
  intro x hx
  have hs : tx 0 x ∈ sheet := mem_image_of_mem _ hx
  apply Ready.create_near
  · filter_upwards [ho.eventually_mem (hh' (hh hs))] with q hq
    exact ⟨hc.contDiffAt (ho.mem_nhds hq), (hg.good q hq).isSymm⟩
  · have ht := ((Cone.ofSlice_time _ _).mp (h.time _ hs)).1
    rwa [tx_single_zero, bil_single] at ht
  · have hp := h.spacelike x hx
    rw [first_tx] at hp
    exact hp

/-! ## Marking -/

lemma jac_cyl (q : cyl) :
    jac cyl (flat 4) cylMap q = jac cyl (flat 4) cylMap (0, q.2) :=
  Matrix.ext_of_mulVec_single fun _ => by rw [jac_cylMap, jac_cylMap]

lemma metric_cyl (q : cyl) :
    cylMetric q = cylMetric (0, q.2) := by
  ext i j
  rw [← bil_single (cylMetric q), ← bil_single (cylMetric (0, _)), bil_cylMetric, bil_cylMetric]

lemma first_line (a : Rep) (q : cyl) :
    a.wall.h.first cyl cylMap q =
      pull (a (cylMap q)) (jac cyl (flat 4) cylMap (0, q.2)) := by
  rw [← jac_cyl q]
  rfl

lemma Deck.regular (h : Deck a)
    (hm : ∀ q : cyl, WallLine q.2 (a (cylMap q))) :
    ∃ U, sheet ⊆ U ∧ a.wall.Dirichlet ∞ U := by
  have ho : IsOpen {p | Ready a p} := isOpen_iff_forall_mem_open.mpr fun _ h' => by
    exact mem_nhds_iff.mp (Ready.eventually h')
  have hr := a.regular_of_sliced ho
    (fun _ hp => (Ready.cd hp).contDiffWithinAt) (fun _ => Ready.sliced)
  have hb := a.basic (by decide) le_rfl ((RelOpen.refl _).inter_open ho)
    ⟨_, inter_subset_right, hr⟩
  refine ⟨_, ?_, a.dirichlet hb ?_⟩
  · exact subset_inter sheet_subset_tube (image_subset_iff.mpr fun x hx => h x hx)
  intro q hq
  refine ⟨_, neg_pos.mpr (Ready.time hq.2), ?_⟩
  rw [metric_cyl q, first_line]
  exact hm q

lemma marked_compatible (h : a.Compatible) (x : sph 2) :
    ∀ᶠ t : ℝ in 𝓝 0, WallLine x (a (tx t x.1)) := by
  obtain ⟨U, hs, hd⟩ := h.regular
  have hp := a.isParam hd
  have hx : (0, x) ∈ cylMap ⁻¹' U := hs (mem_image_of_mem _ (sphere_mem_disk x))
  have he : Tendsto (fun t : ℝ => (t, x)) (𝓝 0) (𝓝 ((0, x) : cyl)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [he.eventually (hp.isOpen.eventually_mem hx)] with t ht
  obtain ⟨r, -, he⟩ := hp.conformal (t, x) ht
  rw [metric_cyl (t, x), first_line] at he
  unfold WallLine
  have hr : a (tx t x.1) 0 0 = -r := by
    have eq := congrArg (fun m => bil m (Pi.single 0 1) (Pi.single 0 1)) he
    dsimp only at eq
    rwa [bil_pull, jac_cylMap_time, tx_single_zero, bil_single,
      smul_bil, bil_single, cylMetric_zero_zero, mul_neg_one] at eq
  rw [hr, neg_neg]
  exact he

def lines (x : sph 2) : Submodule ℝ (Mat 4 4) where
  carrier := {m | WallLine x m}
  zero_mem' := by
    change WallLine x _
    simp [WallLine, pull]
  add_mem' {m n} hm hn := by
    change WallLine x m at hm
    change WallLine x n at hn
    change WallLine x _
    unfold WallLine at *
    rw [add_pull, hm, hn, ← add_smul, Matrix.add_apply, neg_add]
  smul_mem' r _ hm := by
    change WallLine x _ at hm ⊢
    unfold WallLine at *
    rw [smul_pull, hm, smul_smul, Matrix.smul_apply, smul_eq_mul, mul_neg]

def symmetric (j : ℕ) : Submodule ℝ (Mat j j) where
  carrier := {m | m.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' _ _ hm := Matrix.IsSymm.smul hm _

/-! ## Time jets -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : V 4 → F}

lemma inf_add (n : ℕ) : (∞ : ℕ∞ω) + (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

lemma le_inf_order (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

def slot (n : ℕ) (f : V 4 → F) (x : V 3) : F :=
  pds (List.replicate n 0) f (tx 0 x)

lemma slot_succ (n : ℕ) :
    slot (n+1) f x = slot n (pd 0 f) x := by
  rw [slot, List.replicate_succ', pds_append]
  rfl

lemma cd_slice : ContDiff ℝ ∞ (tx (n := 3) 0) :=
  contDiff_const.tx contDiff_id

lemma cd_slot (hc : ContDiffAt ℝ ∞ f (tx 0 x)) (n : ℕ) :
    ContDiffAt ℝ ∞ (slot n f) x :=
  (hc.pds _ (inf_add _)).comp _ cd_slice.contDiffAt

section
variable [FiniteDimensional ℝ F]

lemma projector (U : Submodule ℝ F) :
    ∃ L : F →L[ℝ] F, (∀ v, L v ∈ U) ∧ ∀ v, L v = v ↔ v ∈ U := by
  obtain ⟨V, h⟩ := U.exists_isCompl
  refine ⟨(U.projection V h).toContinuousLinearMap,
    Submodule.projection_apply_mem h, fun v => ?_⟩
  change (U.projection V h) v = v ↔ _
  exact ⟨fun e => e ▸ Submodule.projection_apply_mem h v,
    fun hv => Submodule.projection_apply_left h ⟨v, hv⟩⟩

lemma slot_mem (U : Submodule ℝ F)
    (hc : ∀ᶠ p in 𝓝 (tx 0 x), ContDiffAt ℝ ∞ f p)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (tx t x) ∈ U) (n : ℕ) : slot n f x ∈ U := by
  induction n generalizing f with
  | zero => exact h.self_of_nhds
  | succ n ih =>
    rw [slot_succ]
    apply ih (hc.mono fun _ g => g.pd _ (by decide))
    obtain ⟨L, -, hL⟩ := projector U
    have ht : Continuous (fun t => tx t x) := continuous_id.tx continuous_const
    filter_upwards [(ht.tendsto _).eventually hc, eventually_eventually_nhds.mpr h]
      with t hd ht
    have ha := hasDerivAt_tx_left (hd.differentiableAt (by decide))
    exact (hL _).mp ((L.hasFDerivAt.comp_hasDerivAt _ ha).unique
      (ha.congr_of_eventuallyEq (ht.mono fun _ h => (hL _).mpr h)))

end

lemma slots_marked_compatible (h : a.Compatible) (x : sph 2) (n : ℕ) :
    WallLine x (slot n a x.1) :=
  slot_mem (lines x)
    ((deck_compatible h _ (sphere_mem_disk x)).eventually.mono fun _ => Ready.cd)
    (marked_compatible h x) n

lemma slot_symmetric {j : ℕ} {f : V 4 → Mat j j}
    (h : ∀ᶠ p in 𝓝 (tx 0 x), ContDiffAt ℝ ∞ f p ∧ (f p).IsSymm)
    (n : ℕ) : (slot n f x).IsSymm := by
  have ht : Continuous (fun t => tx t x) := continuous_id.tx continuous_const
  exact slot_mem (symmetric j) (h.mono fun _ => And.left)
    ((ht.tendsto _).eventually (h.mono fun _ => And.right)) n

/-! ## Globalizing -/

variable {i j : ℕ}

lemma globalize {K : Set (V i)} (hk : IsClosed K)
    {f : V i → F} (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) :
    ∃ a, ContDiff ℝ ∞ a ∧ ∀ p ∈ K, a =ᶠ[𝓝 p] f :=
  PDE.exists_global_contDiff le_rfl hk isOpen_interior
    (fun _ hp => mem_interior_iff_mem_nhds.mpr (h _ hp))
    (fun p hp => ContDiffAt.contDiffWithinAt (show ContDiffAt ℝ ∞ f p from interior_subset hp))

lemma globalize_symm {K : Set (V i)} (hk : IsClosed K)
    {f : V i → Mat j j}
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧ (f q).IsSymm) :
    ∃ a : V i → Mat j j, ContDiff ℝ ∞ a ∧ (∀ p, (a p).IsSymm) ∧
      ∀ p ∈ K, a =ᶠ[𝓝 p] f := by
  obtain ⟨g, hg, he⟩ := globalize hk fun _ hp => (h _ hp).mono fun _ => And.left
  obtain ⟨L, hm, hl⟩ := projector (symmetric j)
  refine ⟨_, L.contDiff.comp hg, fun _ => hm _, fun p hp => ?_⟩
  filter_upwards [he _ hp, h _ hp] with q hq s
  rw [Function.comp_apply, hq]
  exact (hl _).mpr s.2

lemma Deck.global (h : Deck a) :
    ∃ b : Rep, ContDiff ℝ ∞ b ∧ (∀ p, (b p).IsSymm) ∧
      ∀ p ∈ sheet, b =ᶠ[𝓝 p] a := by
  apply globalize_symm isCompact_sheet.isClosed
  rintro _ ⟨x, hx, rfl⟩
  exact (h x hx).eventually.mono fun _ g => ⟨g.cd, g.symm⟩

/-! ## The constraints and stress tensor on the interior -/

variable {g : Rep} {m v : Mat 4 4}

def residual (g : Rep) : Rep :=
  Coord.ricci g + (3 : ℝ) • g

def stress (g : Rep) : Rep :=
  Coord.einstein g - (3 : ℝ) • g

lemma symm_residual [CurvatureAPI] (hg : Coord.IsMetricAt ∞ g p) :
    (residual g p).IsSymm :=
  (hg.of_le (by decide)).isSymm_ricci.add (hg.isSymm.smul (3 : ℝ))

lemma smooth_residual (hg : Coord.IsMetricAt ∞ g p) :
    ContDiffAt ℝ ∞ (residual g) p :=
  (hg.ricci_contDiffAt (by decide)).add (hg.contDiffAt.const_smul (3 : ℝ))

lemma nabla_stress [CurvatureAPI] (hg : Coord.IsMetricAt ∞ g p) :
    Coord.nabla g (stress g) p = Coord.nabla g (Coord.einstein g) p := by
  suffices Coord.nabla g (stress g) p =
      Coord.nabla g (Coord.einstein g) p - (3 : ℝ) • Coord.nabla g g p by
    rw [this, (hg.of_le (by decide)).nabla_metric, smul_zero, sub_zero]
  have h₁ := hg.einstein_contDiffAt (s := ∞) (by decide)
  have h₂ : ContDiffAt ℝ ∞ ((3 : ℝ) • g) p := hg.contDiffAt.const_smul (3 : ℝ)
  funext i j k
  simp only [stress, Coord.nabla, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pd_sub (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide)),
    pd_const_smul, Matrix.sub_apply, Matrix.smul_apply]
  apply show ∀ a b c r s t : ℝ, r = s - c * t →
    a - c * b - r = a - s - c * (b - t) from by intros; subst_vars; ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma div_stress [CurvatureAPI] (hg : Coord.IsMetricAt ∞ g p) :
    Coord.div g (stress g) p = 0 := by
  rw [← (hg.of_le (by decide)).div_einstein]
  unfold Coord.div
  rw [nabla_stress hg]

def tr (m v : Mat 4 4) : ℝ :=
  ∑ i, ∑ j, m⁻¹ i j * v i j

def reverse (m v : Mat 4 4) : Mat 4 4 :=
  v - (2⁻¹ * tr m v) • m

lemma reverse_zero (m : Mat 4 4) : reverse m 0 = 0 := by
  simp [reverse, tr]

lemma tr_self (hm : m.IsSymm) (hd : m.det ≠ 0) : tr m m = 4 := by
  have hi (i) : ∑ j, m⁻¹ i j * m i j = 1 := by
    simp_rw [hm.apply _ i]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_apply_eq]
  simp [tr, hi]

lemma tr_residual (hg : Coord.IsMetricAt ∞ g p) :
    tr (g p) (residual g p) = Coord.scalar g p + 3 * 4 := by
  rw [← tr_self hg.isSymm hg.det_ne]
  simp only [tr, residual, Coord.scalar, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma stress_eq (hg : Coord.IsMetricAt ∞ g p) :
    stress g p = reverse (g p) (residual g p) := by
  rw [reverse, tr_residual hg]
  ext i j
  simp only [stress, Coord.einstein, residual, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Normal stress. -/
def flux (m w : Mat 4 4) : V 4 := m⁻¹ 0 ᵥ* w

lemma flux_zero (m : Mat 4 4) : flux m 0 = 0 := Matrix.vecMul_zero _

lemma flux_reverse (hm : Sliced m) (v : Mat 4 4) (j : Fin 4) :
    flux m (reverse m v) j =
      (m⁻¹ * v) 0 j - 2⁻¹ * tr m v * (if 0 = j then 1 else 0) := by
  change (m⁻¹ * reverse m v) 0 j = _
  rw [reverse, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hm.det_ne), Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]

lemma flux_inj (hm : Sliced m) (hv : v.IsSymm) (hb : sliceMetric v = 0)
    (hf : flux m (reverse m v) = 0) : v = 0 := by
  have he (j) := congrFun hf j
  simp only [flux_reverse hm, Pi.zero_apply, sub_eq_zero, Matrix.mul_apply] at he
  have hs (i j : Fin 3) : v i.succ j.succ = 0 :=
    congrArg (fun A => A i j) hb
  have ht (j : Fin 3) : v 0 j.succ = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hm.inv_neg.ne
    have e := he j.succ
    rw [Fin.sum_univ_succ] at e
    simpa [hs, Ne.symm (Fin.succ_ne_zero j)] using e
  have hr (i : Fin 3) (j : Fin 4) : v i.succ j = 0 := by
    cases j using Fin.cases
    · rw [hv.apply, ht]
    exact hs _ _
  ext i j
  cases i using Fin.cases with
  | succ => exact hr _ _
  | zero =>
    cases j using Fin.cases with
    | succ => exact ht _
    | zero =>
      apply (mul_eq_zero.mp _).resolve_left hm.inv_neg.ne
      have ht' : tr m v = m⁻¹ 0 0 * v 0 0 := by
        rw [tr, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [ht, hr, mul_zero, Finset.sum_const_zero, add_zero]
      have e := he 0
      rw [Fin.sum_univ_succ] at e
      simp only [hr, mul_zero, Finset.sum_const_zero, add_zero, ht', ↓reduceIte, mul_one] at e
      linear_combination 2 * e

lemma zero_flux_iff (hm : Sliced m) (w : Mat 4 4) :
    flux m w = 0 ↔
      bil w (sliceNormal m) (sliceNormal m) = 0 ∧
      ∀ i : Fin 3, bil w (sliceNormal m) (Pi.single i.succ 1) = 0 := by
  have he : sliceNormal m ᵥ* w = -sliceLapse m • flux m w := by
    have hc : m⁻¹.col 0 = m⁻¹ 0 := funext fun _ => hm.isSymm.inv.apply _ _
    rw [sliceNormal_eq, Matrix.smul_vecMul, hc]
    rfl
  have iff (z) :
      bil w (sliceNormal m) z = 0 ↔ flux m w ⬝ᵥ z = 0 := by
    rw [bil, Matrix.dotProduct_mulVec, he, smul_dotProduct, smul_eq_mul,
      mul_eq_zero, or_iff_right (neg_ne_zero.mpr hm.lapse_pos.ne')]
  simp only [iff, dotProduct_single_one]
  constructor
  · intro hz
    simp [hz]
  · rintro ⟨hn, hs⟩
    funext i
    cases i using Fin.cases with
    | succ => exact hs _
    | zero =>
      rw [dotProduct, Fin.sum_univ_succ] at hn
      simp only [hs, zero_mul, Finset.sum_const_zero, add_zero, hm.sliceNormal_zero] at hn
      exact (mul_eq_zero.mp hn).resolve_right (inv_ne_zero hm.lapse_pos.ne')

lemma constraint_flux [SecondAPI] (d : IData)
    (hg : Coord.IsMetricAt ∞ g (tx 0 x)) (hs : Sliced (g (tx 0 x)))
    (hh : ∀ᶠ y in 𝓝 x, d.h y = sliceMetric (g (tx 0 y)))
    (hk : ∀ᶠ y in 𝓝 x, d.k y = Coord.second g (tx 0) y (sliceNormal (g (tx 0 y)))) :
    Coord.ham d.h d.k x = -6 ∧ Coord.mom d.h d.k x = 0 ↔
      flux (g (tx 0 x)) (reverse (g (tx 0 x)) (residual g (tx 0 x))) = 0 := by
  obtain ⟨e, f⟩ := Coord.slice_gc (hg.of_le (by decide)) hs hh hk
  rw [← stress_eq hg, zero_flux_iff hs, stress, Pi.sub_apply, Pi.smul_apply]
  apply and_congr
  · rw [e, sub_bil, smul_bil, hs.sliceNormal_unit]
    constructor
    · intro h; linear_combination h / 2
    · intro h; linear_combination 2 * h
  · rw [funext_iff]
    apply forall_congr' fun i => ?_
    rw [f, sub_bil, smul_bil, hs.bil_sliceNormal, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
      mul_zero, mul_zero, sub_zero]
    rfl

end

/-! ## Leading variation in a time slot

To vary one transverse jet while tracking the effect on mixed derivatives
we use this simple calculus of amplitudes. Variation of the map is a
multiple of the normalized time monomial through order n; this is
`Lead`. It models both the recursive construction of higher slots
and propagation of constraints via the contracted Bianchi identity.
-/
section

def mon (n : ℕ) (p : V 4) : ℝ :=
  (n.factorial : ℝ)⁻¹ * p 0 ^ n

lemma cd_mon (n : ℕ) {k : ℕ∞ω} : ContDiff ℝ k (mon n) :=
  contDiff_const.mul ((contDiff_apply _ _ _).pow _)

lemma pd_mon (i : Fin 4) (p : V 4) (n : ℕ) :
    pd i (mon (n+1)) p = if i = 0 then mon n p else 0 := by
  unfold mon
  have h := hasDerivAt_pow (n+1) (p 0)
  rw [pd_const_mul, pd_fun_comp (f := fun q => q 0)
    h.differentiableAt (differentiableAt_apply _ _), pd_proj, fderiv_eq_smul_deriv, h.deriv]
  simp only [eq_comm (a := 0) (b := i)]
  split
  · rw [one_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀, Nat.add_sub_cancel]
    exact_mod_cast (Nat.succ_ne_zero n)
  · rw [zero_smul, mul_zero]

lemma tendsto_ray {j : ℕ} (p d : V j) :
    Tendsto (fun t : ℝ => p + t • d) (𝓝[>] 0) (𝓝 p) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using
    (tendsto_const_nhds (x := p)).add
      (h.smul (tendsto_const_nhds (x := d)))

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Lead (n : ℕ) (x : V 3) (f g : V 4 → F) (v : F) : Prop where
  left : ContDiffAt ℝ n f (tx 0 x)
  right : ContDiffAt ℝ n g (tx 0 x)
  leading (d : V 4) :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • (f (tx 0 x + t • d) - g (tx 0 x + t • d)))
      (𝓝[>] 0) (𝓝 (mon n d • v))

variable {n : ℕ} {x : V 3} {f g f' g' : V 4 → F} {v w : F} {s t : V 4 → ℝ}

namespace Lead

lemma refl (hf : ContDiffAt ℝ n f (tx 0 x)) : Lead n x f f 0 :=
  ⟨hf, hf, fun d => by simp only [sub_self, smul_zero]; exact tendsto_const_nhds⟩

lemma const (c : F) : Lead n x (fun _ => c) (fun _ => c) 0 :=
  refl contDiffAt_const

lemma add (hf : Lead n x f g v) (hg : Lead n x f' g' w) :
    Lead n x (fun p => f p + f' p) (fun p => g p + g' p) (v + w) := by
  refine ⟨hf.left.add hg.left, hf.right.add hg.right, fun d => ?_⟩
  rw [smul_add]
  refine ((hf.leading d).add (hg.leading d)).congr fun t => ?_
  rw [← smul_add, sub_add_sub_comm]

lemma sub (hf : Lead n x f g v) (hg : Lead n x f' g' w) :
    Lead n x (fun p => f p - f' p) (fun p => g p - g' p) (v - w) := by
  refine ⟨hf.left.sub hg.left, hf.right.sub hg.right, fun d => ?_⟩
  rw [smul_sub]
  refine ((hf.leading d).sub (hg.leading d)).congr fun t => ?_
  rw [← smul_sub, sub_sub_sub_comm]

lemma clm (hf : Lead n x f g v) (L : F →L[ℝ] G) :
    Lead n x (fun p => L (f p)) (fun p => L (g p)) (L v) := by
  refine ⟨L.contDiff.contDiffAt.comp _ hf.left,
    L.contDiff.contDiffAt.comp _ hf.right, fun d => ?_⟩
  rw [← map_smul]
  refine ((L.continuous.tendsto _).comp (hf.leading d)).congr fun t => ?_
  rw [Function.comp_apply, map_smul, map_sub]

lemma smul_amp {r : ℝ} (hs : Lead n x s t r) (hf : Lead n x f g v) :
    Lead n x (fun p => s p • f p) (fun p => t p • g p)
      (s (tx 0 x) • v + r • g (tx 0 x)) := by
  refine ⟨hs.left.smul hf.left, hs.right.smul hf.right, fun d => ?_⟩
  have h₁ := (hs.left.continuousAt.tendsto.comp (tendsto_ray _ d)).smul (hf.leading d)
  have h₂ := (hs.leading d).smul (hf.right.continuousAt.tendsto.comp (tendsto_ray _ d))
  rw [smul_add, smul_comm _ (s (tx 0 x)), smul_smul (mon n d) r]
  refine (h₁.add h₂).congr fun u => ?_
  rw [Function.comp_apply, Function.comp_apply, smul_comm (s _) ((u ^ n)⁻¹),
    smul_eq_mul, mul_smul, ← smul_add, smul_sub, sub_smul, sub_add_sub_cancel]

lemma smul (hs : Lead n x s t 0) (hf : Lead n x f g v) :
    Lead n x (fun p => s p • f p) (fun p => t p • g p) (s (tx 0 x) • v) := by
  simpa only [zero_smul, add_zero] using hs.smul_amp hf

lemma smul_left_amp {r : ℝ} (hs : Lead n x s t r) (hf : Lead n x f g 0) :
    Lead n x (fun p => s p • f p) (fun p => t p • g p) (r • g (tx 0 x)) := by
  simpa only [smul_zero, zero_add] using hs.smul_amp hf

lemma mul {f g : V 4 → ℝ} {v : ℝ} (hs : Lead n x s t 0) (hf : Lead n x f g v) :
    Lead n x (fun p => s p * f p) (fun p => t p * g p) (s (tx 0 x) * v) :=
  hs.smul hf

lemma sum {J : Type} {f g : J → V 4 → F} {v : J → F}
    (I : Finset J) (hf : ∀ j, Lead n x (f j) (g j) (v j)) :
    Lead n x (fun p => ∑ j ∈ I, f j p) (fun p => ∑ j ∈ I, g j p) (∑ j ∈ I, v j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j).add ih

section
variable {J : Type} [Fintype J] {f g : V 4 → J → F} {v : J → F}

lemma apply (hf : Lead n x f g v) (j : J) :
    Lead n x (fun p => f p j) (fun p => g p j) (v j) :=
  hf.clm (ContinuousLinearMap.proj j)

lemma pi (hf : ∀ j, Lead n x (fun p => f p j) (fun p => g p j) (v j)) :
    Lead n x f g v :=
  ⟨contDiffAt_pi.mpr fun j => (hf j).left, contDiffAt_pi.mpr fun j => (hf j).right,
    fun d => tendsto_pi_nhds.mpr fun j => (hf j).leading d⟩

end

section
variable {I J : ℕ} {f g : V 4 → Mat I J} {v : Mat I J}

lemma entry (hf : Lead n x f g v) (i : Fin I) (j : Fin J) :
    Lead n x (fun p => f p i j) (fun p => g p i j) (v i j) :=
  hf.clm (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma matrix (hf : ∀ i j, Lead n x (fun p => f p i j) (fun p => g p i j) (v i j)) :
    Lead n x f g v :=
  ⟨contDiffAt_matrix.mpr fun i j => (hf i j).left, contDiffAt_matrix.mpr fun i j => (hf i j).right,
    fun d => tendsto_matrix.mpr fun i j => (hf i j).leading d⟩

end

lemma amp (hf : Lead n x f g v) (he : v = w) : Lead n x f g w := he ▸ hf

lemma congr (hf : Lead n x f g v) (hl : f' =ᶠ[𝓝 (tx 0 x)] f)
    (hr : g' =ᶠ[𝓝 (tx 0 x)] g) : Lead n x f' g' v := by
  refine ⟨hf.left.congr_of_eventuallyEq hl, hf.right.congr_of_eventuallyEq hr,
    fun d => (hf.leading d).congr' ?_⟩
  filter_upwards [(tendsto_ray _ d).eventually hl, (tendsto_ray _ d).eventually hr]
    with t l r
  rw [l, r]

lemma trans (hf : Lead n x f g v) (hg : Lead n x g g' w) : Lead n x f g' (v + w) := by
  refine ⟨hf.left, hg.right, fun d => ?_⟩
  simpa only [← smul_add, sub_add_sub_cancel] using (hf.leading d).add (hg.leading d)

lemma symm (hf : Lead n x f g v) : Lead n x g f (-v) := by
  refine ⟨hf.right, hf.left, fun d => ?_⟩
  simpa only [← smul_neg, neg_sub] using (hf.leading d).neg

lemma monomial : Lead n x (mon n) 0 1 := by
  refine ⟨(cd_mon _).contDiffAt, contDiffAt_const, fun d => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_eq_mul, mul_one, Pi.zero_apply, sub_zero, mon, mon, Pi.add_apply, tx_zero,
    zero_add, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow, mul_left_comm _ (t^n),
    inv_mul_cancel_left₀ (pow_ne_zero _ (show 0 < t from ht).ne')]

lemma bump (hf : ContDiffAt ℝ n f (tx 0 x)) (hg : ContDiffAt ℝ n g (tx 0 x)) :
    Lead n x (fun p => f p + mon n p • g p) f (g (tx 0 x)) := by
  simpa only [Pi.zero_apply, zero_smul, add_zero, zero_add, one_smul] using
    (refl hf).add (monomial.smul_left_amp (refl hg))

lemma order_zero (hf : Lead 0 x f g v) : f (tx 0 x) - g (tx 0 x) = v := by
  have h := hf.leading 0
  simp only [mon, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
    smul_zero, add_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

lemma lower (hf : Lead (n+1) x f g v) : Lead n x f g 0 := by
  have le : (n : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨hf.left.of_le le, hf.right.of_le le, fun d => ?_⟩
  have h := ht.smul (hf.leading d)
  rw [zero_smul] at h
  rw [smul_zero]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, pow_succ, mul_inv_rev, mul_inv_cancel_left₀ (show 0 < t from ht).ne']

lemma zero_iff :
    Lead n x f g 0 ↔ EqJet n f g (tx 0 x) := by
  constructor
  · intro h
    exact EqJet.of_tendsto_scale h.left h.right fun d => by
      simpa only [smul_zero] using h.leading d
  · intro h
    exact ⟨h.left, h.right, fun d => by
      simpa only [smul_zero] using h.tendsto_scale d⟩

lemma cut (hf : Lead n x f g v) :
    EqJet n f (fun p => g p + mon n p • v) (tx 0 x) := by
  have h := hf.trans (bump hf.right (contDiffAt_const (c := v))).symm
  exact zero_iff.mp (h.amp (add_neg_cancel v))

lemma nat_cast_ne_top (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by
  rw [← WithTop.coe_natCast, Ne, WithTop.coe_eq_coe]
  simp

protected lemma pd (hf : Lead (n+1) x f g v) (i : Fin 4) :
    Lead n x (pd i f) (pd i g) (if i = 0 then v else 0) := by
  let w := if i = 0 then v else 0
  have hb := bump (n := n) (hf.right.pd i (by simp)) (contDiffAt_const (c := w))
  have ht := hf.cut.pd i
  have he : (fun p => pd i g p + mon n p • w)
      =ᶠ[𝓝 (tx 0 x)] pd i (fun p => g p + mon (n+1) p • v) := by
    filter_upwards [hf.right.eventually (nat_cast_ne_top _)] with q hq
    have hm := ((cd_mon (n+1) (k := ∞)).differentiable (by decide)) q
    rw [pd_fun_add (hq.differentiableAt (by simp)) (hm.fun_smul (differentiableAt_const _)),
      pd_smul_const hm, pd_mon]
    by_cases h : i = 0 <;> simp [w, h]
  exact ((zero_iff.mpr (ht.congr_right he)).trans hb).amp (zero_add w)

lemma slot_diff (hf : Lead n x f g v) : slot n f x - slot n g x = v := by
  induction n generalizing f g v with
  | zero => exact hf.order_zero
  | succ n ih =>
    rw [slot_succ, slot_succ, ih (hf.pd 0), ite_eq_left rfl]

end Lead

lemma slot_congr {k : ℕ} (he : EqJet n f g (tx 0 x)) (hk : k ≤ n) :
    slot k f x = slot k g x :=
  he.pds_eq (by simpa using hk)

lemma slot_zero (k : ℕ) (x : V 3) : slot k (0 : V 4 → F) x = 0 := by
  rw [slot, pds_zero]

lemma slot_pd_succ {k : ℕ} (hf : ContDiffAt ℝ n f (tx 0 x)) (hk : k < n) (i : Fin 3) :
    slot k (pd i.succ f) x = pd i (slot k f) x := by
  let l := List.replicate k (0 : Fin 4)
  have h₁ : ContDiffAt ℝ (l.length + 1 : ℕ∞ω) f (tx 0 x) :=
    hf.of_le (by exact_mod_cast show l.length + 1 ≤ n by simpa [l] using hk)
  have h₂ : ContDiffAt ℝ 1 (pds l f) (tx 0 x) := h₁.pds _ (by rw [add_comm])
  exact (pds_pd_comm h₁ _).trans
    (pd_tx_right (h₂.differentiableAt (by decide)) i).symm

lemma slot_pd_congr {k : ℕ} (hf : ContDiffAt ℝ n f (tx 0 x))
    (hg : ContDiffAt ℝ n g (tx 0 x)) (hk : k < n) (i : Fin 3)
    (he : slot k f =ᶠ[𝓝 x] slot k g) :
    slot k (pd i.succ f) =ᶠ[𝓝 x] slot k (pd i.succ g) := by
  have h := cd_slice.continuous.tendsto x
  filter_upwards [he.eventuallyEq_nhds, h.eventually (hf.eventually (Lead.nat_cast_ne_top _)),
    h.eventually (hg.eventually (Lead.nat_cast_ne_top _))] with y e l r
  rw [slot_pd_succ l hk, slot_pd_succ r hk]
  exact e.pd_eq

lemma sheet_jet (hf : ContDiffAt ℝ n f (tx 0 x)) (hg : ContDiffAt ℝ n g (tx 0 x))
    (hs : ∀ k < n, slot k f =ᶠ[𝓝 x] slot k g)
    (ht : slot n f x = slot n g x) :
    EqJet n f g (tx 0 x) := by
  induction n generalizing f g with
  | zero => exact EqJet.of_zero hf hg ht
  | succ n ih =>
    apply EqJet.of_succ hf hg (hs 0 (Nat.zero_lt_succ _)).eq_of_nhds
    let L (i : Fin 4) := ContinuousLinearMap.apply ℝ F (Pi.single i 1 : V 4)
    refine EqJet.of_separating (hf.fderiv_right (by simp)) (hg.fderiv_right (by simp)) L ?_ ?_
    · intro A B h
      have e : A.toLinearMap = B.toLinearMap := (Pi.basisFun ℝ (Fin 4)).ext fun i => by
        rw [Pi.basisFun_apply]
        exact h i
      apply ContinuousLinearMap.ext; intro x
      have eq := DFunLike.congr_fun e x
      exact eq
    · intro i
      change EqJet _ (pd i f) (pd i g) _
      cases i using Fin.cases with
      | zero =>
        rw [slot_succ, slot_succ] at ht
        apply ih (hf.pd _ (by simp)) (hg.pd _ (by simp)) _ ht
        intro k hk
        filter_upwards [hs (k+1) (by omega)] with y hy
        rwa [slot_succ, slot_succ] at hy
      | succ i =>
        have e k (hk : k < n+1) := slot_pd_congr hf hg hk i (hs k hk)
        exact ih (hf.pd _ (by simp)) (hg.pd _ (by simp))
          (fun k hk => e k (by omega)) (e n (Nat.lt_succ_self _)).eq_of_nhds

lemma sheet_lead (hf : ContDiffAt ℝ n f (tx 0 x)) (hg : ContDiffAt ℝ n g (tx 0 x))
    (hs : ∀ k < n, slot k f =ᶠ[𝓝 x] slot k g) :
    Lead n x f g (slot n f x - slot n g x) := by
  let v := slot n f x - slot n g x
  let g' := fun p => g p + mon n p • v
  have b : Lead n x g' g v := Lead.bump hg (contDiffAt_const (c := v))
  suffices EqJet n f g' (tx 0 x) from
    ((Lead.zero_iff.mpr this).trans b).amp (zero_add v)
  refine sheet_jet hf b.left ?_ (sub_left_inj.mp b.slot_diff.symm)
  intro k hk
  cases n with
  | zero => omega
  | succ n =>
    filter_upwards [hs k hk, (cd_slice.continuous.tendsto _).eventually
      (hg.eventually (Lead.nat_cast_ne_top _))] with y he h
    have b' := Lead.bump h (contDiffAt_const (c := v))
    exact he.trans (slot_congr (Lead.zero_iff.mp b'.lower) (by omega)).symm

lemma Lead.self_amp (hf : Lead n x f f v) : v = 0 :=
  hf.slot_diff.symm.trans (sub_self _)

end

/-! ## Formal propagation -/

def spatial : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := sliceMetric
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

variable {g a b : Rep} {v : Mat 4 4} {x : V 3} {n : ℕ}

lemma lead_reverse (hg : Coord.IsMetricAt ∞ g (tx 0 x))
    (h : Lead n x a b v) :
    Lead n x (fun p => reverse (g p) (a p)) (fun p => reverse (g p) (b p))
      (reverse (g (tx 0 x)) v) := by
  have hc := hg.contDiffAt.of_le (le_inf_order n)
  have hi := Lead.refl (hc.matrix_inv hg.det_ne)
  have ht : Lead n x (fun p => tr (g p) (a p)) (fun p => tr (g p) (b p))
      (tr (g (tx 0 x)) v) :=
    Lead.sum _ fun i => Lead.sum _ fun j => (hi.entry i j).mul (h.entry i j)
  exact h.sub (((Lead.const _).mul ht).smul_left_amp (Lead.refl hc))

lemma lead_nabla (hg : Coord.IsMetricAt ∞ g (tx 0 x)) (h : Lead (n+1) x a b v)
    (i j k : Fin 4) :
    Lead n x (fun p => Coord.nabla g a p i j k) (fun p => Coord.nabla g b p i j k)
      ((if i = 0 then v else 0) j k) := by
  have hc := Lead.refl ((hg.christ_contDiffAt (s := ∞) (by decide)).of_le (le_inf_order n))
  have hc' l i j := ((hc.apply l).apply i).apply j
  have hl := Lead.sum Finset.univ fun l =>
    ((hc' l i j).mul (h.lower.entry l k)).add ((hc' l i k).mul (h.lower.entry j l))
  simp only [Matrix.zero_apply, mul_zero, add_zero, Finset.sum_const_zero] at hl
  exact (((h.pd i).entry j k).sub hl).amp (sub_zero _)

lemma lead_div (hg : Coord.IsMetricAt ∞ g (tx 0 x)) (h : Lead (n+1) x a b v) :
    Lead n x (Coord.div g a) (Coord.div g b) (flux (g (tx 0 x)) v) := by
  have hi := Lead.refl ((hg.contDiffAt.of_le (le_inf_order n)).matrix_inv hg.det_ne)
  refine Lead.pi fun k =>
    (Lead.sum _ fun i => Lead.sum _ fun j => (hi.entry i j).mul (lead_nabla hg h i j k)).amp ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rfl

lemma div_zero (g : Rep) : Coord.div g 0 = 0 := by
  funext p j
  simp [Coord.div, Coord.nabla, pd]

variable [CurvatureAPI]

lemma lead_flux (hg : ∀ᶠ p in 𝓝 (tx 0 x), Coord.IsMetricAt ∞ g p)
    (h : Lead (n+1) x (residual g) 0 v) :
    flux (g (tx 0 x)) (reverse (g (tx 0 x)) v) = 0 := by
  have ht : Lead (n+1) x (stress g) 0 (reverse (g (tx 0 x)) v) :=
    (lead_reverse hg.self_of_nhds h).congr (hg.mono fun _ => stress_eq)
      (.of_forall fun p => (reverse_zero (g p)).symm)
  have hd := lead_div hg.self_of_nhds ht
  rw [div_zero] at hd
  exact (hd.congr (hg.mono fun _ hm => (div_stress hm).symm) .rfl).self_amp

/-- Spatial equations to all orders along the open ball, plus constraint
equations there just to order zero, give the full formal solution. -/
lemma propagate
    (hg : ∀ y ∈ interior disk, ∀ᶠ p in 𝓝 (tx 0 y), Coord.IsMetricAt ∞ g p)
    (hs : ∀ y ∈ interior disk, Sliced (g (tx 0 y)))
    (hc : ∀ y ∈ interior disk, flux (g (tx 0 y))
      (reverse (g (tx 0 y)) (residual g (tx 0 y))) = 0)
    (hb : ∀ y ∈ interior disk, ∀ n, EqJet n (fun p => spatial (residual g p)) 0 (tx 0 y))
    (hx : x ∈ interior disk) (n : ℕ) :
    EqJet n (residual g) 0 (tx 0 x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hr := hg x hx
    have ht k (hk : k < n) : slot k (residual g) =ᶠ[𝓝 x] slot k 0 :=
      (isOpen_interior.eventually_mem hx).mono fun _ hy =>
        slot_congr (ih k hk hy) le_rfl
    have hv := sheet_lead (g := 0) ((smooth_residual hr.self_of_nhds).of_le (le_inf_order n))
      contDiffAt_const ht
    rw [slot_zero, sub_zero] at hv
    refine Lead.zero_iff.mp (hv.amp (flux_inj (hs _ hx) ?_ ?_ ?_))
    · exact slot_symmetric (hr.mono fun _ h => ⟨smooth_residual h, symm_residual h⟩) _
    · have he := (hv.clm spatial).slot_diff
      have hz : (fun p : V 4 => spatial ((0 : Rep) p)) = 0 := funext fun _ => map_zero _
      rw [hz, ← slot_congr (hb x hx n) le_rfl, sub_self] at he
      exact he.symm
    · cases n with
      | zero => exact hc x hx
      | succ n => exact lead_flux hr hv

end Ground

/-!
# Corner: symbols for the formal recursion

Variation in the time slots of the regular defect controls the recursion.
On the spatial block this is (a smooth nonvanishing coefficient times)
z² times identity; for the second form and first slot it is similarly z.
-/

section Symbol

variable {p : V 4} {x : V 3} {m v : Mat 4 4} {a b : Rep} {n : ℕ}

def z (x : V 3) := defZ (tx 0 x)

lemma cdZ : ContDiff ℝ ∞ defZ :=
  ((sph.contDiff_factor _).comp contDiff_sp).sub contDiff_const

lemma cd_z : ContDiff ℝ ∞ z := cdZ.comp cd_slice

def α (m : Mat 4 4) : ℝ := -(2:ℝ)⁻¹ * m⁻¹ 0 0

def β (m : Mat 4 4) : ℝ := sliceLapse m * α m

lemma α_pos (hm : Sliced m) : 0 < α m :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (by norm_num)) hm.inv_neg

lemma β_pos (hm : Sliced m) : 0 < β m := mul_pos hm.lapse_pos (α_pos hm)

lemma α_cd (hm : Sliced m) : ContDiffAt ℝ ∞ α m :=
  contDiffAt_const.mul ((contDiffAt_id.matrix_inv hm.det_ne).matrix_elem 0 0)

lemma β_cd (hm : Sliced m) : ContDiffAt ℝ ∞ β m :=
  (contDiffAt_id.sliceLapse hm).mul (α_cd hm)

/-! ## Symbols -/

def tick {F : Type} [Zero F] [SMul ℝ F] (x : V 3) (v : F) (i : Fin 4) :=
  z x • if i = 0 then v else 0

def gamma (x : V 3) (m v : Mat 4 4) : T3 4 := fun i j k =>
  2⁻¹ * ∑ l, m⁻¹ i l * (tick x v j k l + tick x v k j l - tick x v l j k)

def delta (x : V 3) (m v : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun j l => ∑ i,
    (tick x (gamma x m v) i i l j - tick x (gamma x m v) l i i j)

lemma gamma_zero (x : V 3) (m : Mat 4 4) :
    gamma x m 0 = 0 := by
  funext i j k
  simp [gamma, tick]

lemma delta_zero (x : V 3) (m : Mat 4 4) :
    delta x m 0 = 0 := by
  ext
  simp [delta, gamma_zero, tick]

lemma gamma_spatial (x : V 3) (m v : Mat 4 4) (i j : Fin 3) :
    gamma x m v 0 i.succ j.succ = z x * α m * v i.succ j.succ := by
  rw [gamma, Fin.sum_univ_succ, α]
  simp only [tick, Fin.succ_ne_zero, ↓reduceIte, Matrix.zero_apply,
    add_zero, sub_zero, mul_zero, Finset.sum_const_zero, Matrix.smul_apply, smul_eq_mul]
  ring

lemma delta_spatial (x : V 3) (m : Mat 4 4) (hv : v.IsSymm) :
    spatial (delta x m v) = (z x ^ 2 * α m) • spatial v := by
  ext i j
  change delta x m v i.succ j.succ = z x ^ 2 * α m * v i.succ j.succ
  rw [delta, Matrix.of_apply, Fin.sum_univ_succ]
  simp only [tick, Fin.succ_ne_zero, ↓reduceIte, mul_zero, Pi.zero_apply, sub_zero,
    Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, gamma_spatial]
  rw [hv.apply]
  ring

/-! ## Leading variation -/

lemma lead_grad (h : Lead (n+1) x a b v) (i : Fin 4) :
    Lead n x (fun p => grad a p i) (fun p => grad b p i) (tick x v i) :=
  have hz := cdZ.contDiffAt (x := tx 0 x)
  have f := (Lead.refl (hz.of_le (le_inf_order n))).smul (h.pd i)
  have g := (Lead.refl (contDiffAt_const (c := (2:ℝ)) |>.mul
    ((hz.pd (m := ∞) i (by decide)).of_le (le_inf_order n)))).smul h.lower
  (f.sub g).amp (by rw [smul_zero, sub_zero]; rfl)

lemma lead_conn (h : Lead (n+1) x a b v) (ha : (a (tx 0 x)).det ≠ 0) :
    Lead n x (conn a) (conn b) (gamma x (a (tx 0 x)) v) := by
  have hi := Lead.zero_iff.mpr
    ((Lead.zero_iff.mp h.lower).post (contDiffAt_id.matrix_inv ha))
  have g i := lead_grad h i
  exact Lead.pi fun i => Lead.pi fun j => Lead.pi fun k =>
    (Lead.const _).mul (Lead.sum _ fun l => (hi.entry i l).mul
      ((((g j).entry k l).add ((g k).entry j l)).sub ((g l).entry j k)))

lemma lead_gradConn (h : Lead (n+2) x a b v) (ha : (a (tx 0 x)).det ≠ 0) (i : Fin 4) :
    Lead n x (fun p => gradConn a p i) (fun p => gradConn b p i)
      (tick x (gamma x (a (tx 0 x)) v) i) :=
  have hc := lead_conn h ha
  have hz := cdZ.contDiffAt (x := tx 0 x)
  have f := (Lead.refl (hz.of_le (le_inf_order n))).smul (hc.pd i)
  have g := (Lead.refl ((hz.pd (m := ∞) i (by decide)).of_le (le_inf_order n))).smul hc.lower
  (f.sub g).amp (by rw [smul_zero, sub_zero]; rfl)

lemma lead_defect (h : Lead (n+2) x a b v) (ha : (a (tx 0 x)).det ≠ 0) :
    Lead n x (defect a) (defect b) (delta x (a (tx 0 x)) v) := by
  have c i j k := ((((lead_conn h ha).lower.apply i).apply j).apply k)
  have d l i j k := ((((lead_gradConn h ha l).apply i).apply j).apply k)
  refine Lead.matrix fun j l => ?_
  have hc i := Lead.sum Finset.univ fun k =>
    ((c i i k).mul (c k l j)).sub ((c i l k).mul (c k i j))
  simp only [Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero] at hc
  have ht := Lead.sum Finset.univ fun i =>
    ((d i i l j).sub (d l i i j)).add (hc i)
  simp only [add_zero] at ht
  exact (ht.add ((Lead.const _).mul (h.lower.lower.entry j l))).amp
    (by rw [Matrix.zero_apply, mul_zero, add_zero]; rfl)

lemma second_diff (h : Lead 1 x a b v) (hb : (b (tx 0 x)).det ≠ 0) :
    second a x - second b x = (z x * β (b (tx 0 x))) • spatial v := by
  have e := (Lead.zero_iff.mp h.lower).value
  rw [← e] at hb
  rw [second, second, e, ← smul_sub]
  ext i j
  have hc := ((((lead_conn (n := 0) h hb).apply 0).apply i.succ).apply j.succ).order_zero
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.of_apply, hc, gamma_spatial, e, β]
  change _ * _ = _ * v i.succ j.succ
  ring

def error (a : Rep) : V 4 → Mat 3 3 := fun p => spatial (defect a p)

lemma lead_error (h : Lead (n+2) x a b v) (hb : (b (tx 0 x)).det ≠ 0)
    (hv : v.IsSymm) :
    Lead n x (error a) (error b) ((z x ^ 2 * α (b (tx 0 x))) • spatial v) := by
  have e := (Lead.zero_iff.mp h.lower).value
  rw [← e] at hb ⊢
  exact ((lead_defect h hb).clm spatial).amp (delta_spatial _ _ hv)

/-! ## Determination by jets -/

lemma jet_slice (n : ℕ) (x : V 3) : EqJet n (tx 0) (tx 0) x :=
  .refl (cd_slice.contDiffAt.of_le (le_inf_order n))

lemma jet_form (h : EqJet n a b (tx 0 x)) :
    EqJet n (form a) (form b) x :=
  (h.comp (jet_slice ..)).clm spatial

def lowerConn : T3 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => Matrix.of fun i j => c 0 i.succ j.succ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

lemma jet_second (ha : Ready a (tx 0 x)) (h : EqJet (n+1) a b (tx 0 x)) :
    EqJet n (second a) (second b) x := by
  have hl := (h.of_le (Nat.le_succ n)).post (contDiffAt_id.sliceLapse ha.sliced)
  have hc := lead_conn (Lead.zero_iff.mpr h) ha.det
  rw [gamma_zero] at hc
  exact (hl.smul ((Lead.zero_iff.mp hc).clm lowerConn)).comp (jet_slice ..)

lemma jet_defect (ha : Ready a (tx 0 x)) (h : EqJet (n+2) a b (tx 0 x)) :
    EqJet n (defect a) (defect b) (tx 0 x) := by
  have hd := lead_defect (Lead.zero_iff.mpr h) ha.det
  rw [delta_zero] at hd
  exact Lead.zero_iff.mp hd

lemma jet_error (ha : Ready a (tx 0 x)) (h : EqJet (n+2) a b (tx 0 x)) :
    EqJet n (error a) (error b) (tx 0 x) :=
  (jet_defect ha h).clm spatial

lemma cd_form (ha : ContDiffAt ℝ ∞ a (tx 0 x)) : ContDiffAt ℝ ∞ (form a) x :=
  spatial.contDiff.contDiffAt.comp _ (ha.comp _ cd_slice.contDiffAt)

namespace Ready

lemma jet (ha : Ready a p) (n : ℕ) : EqJet n a a p :=
  .refl (ha.cd.of_le (le_inf_order n))

lemma cd_second (ha : Ready a (tx 0 x)) : ContDiffAt ℝ ∞ (second a) x :=
  contDiffAt_infty.mpr fun _ => (jet_second ha (ha.jet _)).left

lemma cd_defect (ha : Ready a (tx 0 x)) :
    ContDiffAt ℝ ∞ (defect a) (tx 0 x) :=
  contDiffAt_infty.mpr fun _ => (jet_defect ha (ha.jet _)).left

lemma cd_error (ha : Ready a (tx 0 x)) :
    ContDiffAt ℝ ∞ (error a) (tx 0 x) :=
  spatial.contDiff.contDiffAt.comp _ ha.cd_defect

lemma symm_grad (ha : Ready a p) (i : Fin 4) :
    (grad a p i).IsSymm :=
  ((pd_symm (ha.eventually.mono fun _ => symm) i).smul _).sub (ha.symm.smul _)

lemma conn_comm (ha : Ready a p) (i j k : Fin 4) :
    conn a p i j k = conn a p i k j := by
  rw [conn, conn]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_comm, (ha.symm_grad l).apply k j]

lemma symm_second (ha : Ready a (tx 0 x)) :
    (second a x).IsSymm :=
  Matrix.IsSymm.smul (Matrix.ext fun _ _ => ha.conn_comm ..) _

end Ready

end Symbol

/-!
# Corner: division by z for corrections flat on the rim
-/

section Divide

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {i : ℕ} {s : Set (V i)}

lemma cut_negative (hs : IsClosed s) {f : V i → ℝ} (hc : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ s, f x < 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ x, g x < 0) ∧ ∀ x ∈ s, g =ᶠ[𝓝 x] f := by
  have hp x (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, 0 < - f y :=
    hc.neg.continuous.continuousAt.eventually (lt_mem_nhds (neg_pos.mpr (hn x hx)))
  obtain ⟨g, h, he⟩ := globalize hs (f := fun x => Real.log (- f x))
    (fun x hx => (hp x hx).mono fun y hy => hc.neg.contDiffAt.log hy.ne')
  refine ⟨fun x => - Real.exp (g x), h.exp.neg, fun _ => neg_neg_of_pos (Real.exp_pos _),
    fun x hx => ?_⟩
  filter_upwards [he x hx, hp x hx] with y hy h
  rw [hy, Real.exp_log h, neg_neg]

end

variable {x v : V 3}

lemma z_pos : 0 < z x ↔ x ∈ interior disk := by
  rw [z, defZ_pos, sp_tx]

lemma z_zero : z x = 0 ↔ x ⬝ᵥ x = 1 := by
  rw [z, defZ_zero, sp_tx, rad_eq_one]

lemma z_eq : z = fun x => sph.factor x - 1 := by
  funext x; rw [z, defZ, sp_tx]

lemma dz_ne (hx : z x = 0) : fderiv ℝ z x ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h x
  rw [z_eq, fderiv_sub_const, sph.fderiv_factor, z_zero.mp hx] at he
  rw [z_eq] at hx
  rw [sub_eq_zero.mp hx, one_pow, mul_one, zero_apply] at he
  exact (neg_ne_zero.mpr one_ne_zero) he

lemma ray_formula (hx : z x = 0) (v : V 3) (t : ℝ) :
    z (x + t • v) =
      sph.factor (x + t • v) * t * (-(x ⬝ᵥ v) - t * (v ⬝ᵥ v) / 2) := by
  simp only [z_eq, sph.factor]
  rw [div_sub_one (sph.one_add_dot_pos _).ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_comm v x, z_zero.mp hx, smul_eq_mul]
  ring

lemma ray_witness (hx : z x = 0) (hv : v ≠ 0) :
    ∃ (k : ℕ) (g : ℝ → ℝ), Continuous g ∧ g 0 ≠ 0 ∧
      ∀ t, z (x + t • v) = t ^ k * g t := by
  have hf : Continuous (fun t : ℝ => sph.factor (x + t • v)) :=
    (sph.contDiff_factor ∞).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have he : sph.factor x = 1 := sub_eq_zero.mp (by simpa only [z_eq] using hx)
  by_cases h : x ⬝ᵥ v = 0
  · refine ⟨2, fun t => sph.factor (x + t • v) * (-(v ⬝ᵥ v) / 2),
      hf.mul continuous_const, ?_, fun t => ?_⟩
    · simp [he, dotProduct_self_eq_zero, hv]
    · rw [ray_formula hx, h]
      ring
  · refine ⟨1, fun t => sph.factor (x + t • v) * (-(x ⬝ᵥ v) - t * (v ⬝ᵥ v) / 2),
      hf.mul (continuous_const.sub ((continuous_id.mul continuous_const).div_const _)),
      ?_, fun t => ?_⟩
    · simpa [he] using h
    · rw [ray_formula hx, mul_comm _ t, mul_assoc, pow_one]

def Vanishes (f : V 3 → F) : Prop :=
  ∀ (x : sph 2) (n : ℕ), EqJet n f 0 x.1

section
variable {f : V 3 → F}

lemma Vanishes.value (hf : Vanishes f) (hx : z x = 0) : f x = 0 :=
  (hf ⟨x, z_zero.mp hx⟩ 0).value

lemma quot_back (hf : Vanishes f) (x : V 3) : z x • Division.quot z f x = f x :=
  Division.smul_quot hf.value

lemma quot_zero (hf : Vanishes f) (hx : z x = 0) : Division.quot z f x = 0 := by
  rw [Division.quot, ite_eq_left hx]
  have he : fderiv ℝ f x = 0 :=
    ((hf ⟨x, z_zero.mp hx⟩ 1).fderiv_eq le_rfl).trans (by simp)
  rw [he, zero_apply]

variable [CompleteSpace F]

lemma cd_quot (hf : Vanishes f) (hc : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Division.quot z f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : z x = 0
  · exact Division.contDiffAt_quot le_rfl (cd_z.contDiffAt.of_le (by decide))
      (hc.contDiffAt.of_le (by decide)) (dz_ne hx) (.of_forall fun _ => hf.value)
  · exact Division.contDiffAt_quot_of_ne cd_z.contDiffAt hc.contDiffAt hx

lemma Vanishes.quot (hf : Vanishes f) (hc : ContDiff ℝ ∞ f) :
    Vanishes (Division.quot z f) := by
  intro x n
  refine EqJet.of_tendsto_scale ((cd_quot hf hc).contDiffAt.of_le (le_inf_order n))
    contDiffAt_const (fun v => ?_)
  simp only [Pi.zero_apply, sub_zero]
  have hx := z_zero.mpr x.2
  obtain rfl | hv := eq_or_ne v 0
  · simp only [smul_zero, add_zero, quot_zero hf hx]
    exact tendsto_const_nhds
  obtain ⟨k, g, gc, gn, he⟩ := ray_witness hx hv
  have hg := (gc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (hg.inv₀ gn).smul ((hf x (k+n)).tendsto_scale v)
  rw [smul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hg.eventually_ne gn] with t ht hn
  simp only [Pi.zero_apply, sub_zero, ← quot_back hf (x.1 + t • v), he, smul_smul]
  rw [pow_add, mul_inv_rev, mul_assoc ((t ^ n)⁻¹),
    inv_mul_cancel_left₀ (pow_ne_zero k (show 0 < t from ht).ne'),
    mul_left_comm, inv_mul_cancel₀ hn, mul_one]

lemma divide_pow (hf : Vanishes f) (hc : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ g, ContDiff ℝ ∞ g ∧ Vanishes g ∧ ∀ x, z x ^ k • g x = f x := by
  induction k generalizing f with
  | zero => exact ⟨_, hc, hf, fun x => by rw [pow_zero, one_smul]⟩
  | succ k ih =>
    obtain ⟨g, gd, gv, ge⟩ := ih (hf.quot hc) (cd_quot hf hc)
    exact ⟨_, gd, gv, fun x => by rw [pow_succ', mul_smul, ge, quot_back hf]⟩

end

lemma Vanishes.clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : V 3 → F} (hf : Vanishes f) (L : F →L[ℝ] G) :
    Vanishes (fun x => L (f x)) :=
  fun x n => ((hf x n).clm L).congr_right (.of_forall fun _ => (map_zero L).symm)

lemma Vanishes.neg {f : V 3 → F} (hf : Vanishes f) :
    Vanishes (fun x => - f x) :=
  fun x n => (hf x n).neg.congr_right (.of_forall fun _ => neg_zero.symm)

/-- To correct an error `f` smooth near the disk, symmetric inside,
flat on the rim, when symbol is a positive coefficient times z^k, use a
global smooth symmetric correction flat on the rim as well. -/
lemma divide {f : Spatial} (k : ℕ) (s : V 3 → ℝ)
    (hc : ∀ x ∈ disk, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ s y ∧ 0 < s y)
    (hs : ∀ x ∈ interior disk, (f x).IsSymm)
    (hv : Vanishes f) :
    ∃ g : Spatial, ContDiff ℝ ∞ g ∧ Vanishes g ∧ (∀ x, (g x).IsSymm) ∧
      ∀ x ∈ interior disk, (z x ^ k * s x) • g x = f x := by
  obtain ⟨a, ca, ea⟩ := globalize isCompact_disk.isClosed
    (f := fun y => (s y)⁻¹ • f y) (fun x hx => (hc x hx).mono fun _ h =>
      (h.2.1.inv h.2.2.ne').smul h.1)
  have va : Vanishes a := by
    intro x n
    obtain ⟨-, d, p⟩ := (hc _ (sphere_mem_disk x)).self_of_nhds
    exact ((EqJet.refl ((d.inv p.ne').of_le (le_inf_order n))).smul (hv x n)).congr
      (ea _ (sphere_mem_disk x)) (.of_forall fun _ => (smul_zero _).symm)
  obtain ⟨b, cb, vb, eb⟩ := divide_pow va ca k
  obtain ⟨L, hL, h⟩ := projector (symmetric 3)
  refine ⟨fun x => L (b x), L.contDiff.comp cb, vb.clm L, fun _ => hL _, fun x hx => ?_⟩
  have hd := interior_subset hx
  rw [← map_smul, mul_comm, mul_smul, eb, (ea x hd).eq_of_nhds,
    smul_inv_smul₀ (hc x hd).self_of_nhds.2.2.ne']
  exact (h _).mpr (hs x hx)

end Divide

/-!
# Corner: recursive construction

Given a witness to all corner conditions, correct one whole time slot at a
time everywhere on the disk without changing the infinite jet on the rim.
First hit the prescribed forms, then the spatial equations.

The only divisors, besides smooth nonzero factors, are low powers of z;
the numerators vanish to all orders on the rim thanks to the corner
conditions.
-/

section Recurse

variable {x : V 3} {a b : Rep} {d : IData} {h k : Spatial} {n : ℕ}

lemma symm_spatial {m : Mat 4 4} (h : m.IsSymm) :
    (spatial m).IsSymm :=
  Matrix.ext fun _ _ => h.apply _ _

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jet_diff {f g : V 3 → F} (he : EqJet n f g x) :
    EqJet n (fun y => f y - g y) 0 x :=
  (he.sub (.refl he.right)).congr_right (.of_forall fun _ => (sub_self _).symm)

lemma jet_slot {f g : V 4 → F} (he : ∀ i, EqJet i f g (tx 0 x)) (n i : ℕ) :
    EqJet i (slot n f) (slot n g) x := by
  induction n generalizing f g with
  | zero => exact (he i).comp (jet_slice i x)
  | succ n ih =>
    have e (f : V 4 → F) : slot (n+1) f = slot n (pd 0 f) :=
      funext fun _ => slot_succ n
    rw [e, e]
    exact ih (fun i => (he (i+1)).pd _)

end

namespace Witness

variable (wa : Witness h k a) (hd : Data d h k)
include wa hd

lemma jetH (x : sph 2) (n : ℕ) :
    EqJet n (form a) h x.1 :=
  ⟨(cd_form wa.smooth.contDiffAt).of_le (le_inf_order n),
    hd.smoothH.contDiffAt.of_le (le_inf_order n), fun i _ => wa.matchH x i⟩

lemma ready (x : sph 2) : Ready a (tx 0 x.1) := by
  apply Ready.create wa.smooth wa.symm (wa.time x)
  change (form a _).PosDef
  rw [(wa.jetH hd x 0).value]
  exact hd.pos _ (sphere_mem_disk x)

lemma jetK (x : sph 2) (n : ℕ) :
    EqJet n (second a) k x.1 :=
  ⟨(wa.ready hd x).cd_second.of_le (le_inf_order n),
    hd.smoothK.contDiffAt.of_le (le_inf_order n), fun i _ => wa.matchK x i⟩

lemma jetDefect (x : sph 2) (n : ℕ) :
    EqJet n (defect a) 0 (tx 0 x.1) :=
  ⟨(wa.ready hd x).cd_defect.of_le (le_inf_order n),
    contDiffAt_const, fun i _ => (wa.vacuum x i).trans (by simp)⟩

lemma jetError (n : ℕ) : Vanishes (slot n (error a)) := by
  intro x i
  have e j : EqJet j (error a) 0 (tx 0 x.1) :=
    ((wa.jetDefect hd x j).clm spatial).congr_right
      (.of_forall fun _ => (map_zero spatial).symm)
  exact (jet_slot e n i).congr_right (.of_forall fun _ => (slot_zero ..).symm)

lemma change_rep (hc : ContDiff ℝ ∞ b) (hs : ∀ p, (b p).IsSymm)
    (he : ∀ (x : sph 2) (n : ℕ), EqJet n a b (tx 0 x.1)) :
    Witness h k b where
  smooth := hc
  symm := hs
  time x := by rw [← (he x 0).value]; exact wa.time x
  matchH x n := ((jet_form (he x n)).eq n le_rfl).symm.trans (wa.matchH x n)
  matchK x n := ((jet_second (wa.ready hd x) (he x (n+1))).eq n le_rfl).symm.trans (wa.matchK x n)
  vacuum x n := ((jet_defect (wa.ready hd x) (he x (n+2))).eq n le_rfl).symm.trans (wa.vacuum x n)
  marking x n := by
    change WallLine x (slot n b x.1)
    rw [← slot_congr (he x n) le_rfl]
    exact wa.marking x n

end Witness

/-! ## Updating -/

lemma Deck.transfer (ha : Deck a) (hc : ContDiff ℝ ∞ b) (hs : ∀ p, (b p).IsSymm)
    (he : ∀ x, a (tx 0 x) = b (tx 0 x)) :
    Deck b :=
  fun x hx => Ready.create hc hs (by rw [← he]; exact (ha x hx).time)
    (by rw [← he]; exact (ha x hx).block)

def blocks (r : ℝ) (m : Mat 3 3) : Mat 4 4 :=
  Matrix.of fun i j => Fin.cases
    (Fin.cases r (fun _ => 0) j)
    (fun i => Fin.cases 0 (m i) j) i

def blockMap : ℝ × Mat 3 3 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => blocks v.1 v.2
    map_add' := by
      intro v w; ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blocks]
    map_smul' := by
      intro v w; ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blocks]
  }

lemma blocks_time (r : ℝ) (m : Mat 3 3) :
    blocks r m 0 0 = r := rfl

lemma blocks_spatial (r : ℝ) (m : Mat 3 3) :
    spatial (blocks r m) = m := by
  ext i j
  change blocks r m i.succ j.succ = _
  simp [blocks]

lemma blocks_symm (r : ℝ) {m : Mat 3 3} (hm : m.IsSymm) :
    (blocks r m).IsSymm := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [blocks]
  exact hm.apply ..

lemma Witness.update (wa : Witness h k a) (hd : Data d h k) (n : ℕ)
    {r : V 3 → ℝ} {s : Spatial}
    (cr : ContDiff ℝ ∞ r) (vr : Vanishes r)
    (cs : ContDiff ℝ ∞ s) (vs : Vanishes s) (hs : ∀ x, (s x).IsSymm) :
    ∃ b, Witness h k b ∧
      ∀ x, Lead n x b a (blocks (r x) (s x)) := by
  let f (p : V 4) := blocks (r (sp p)) (s (sp p))
  have cf : ContDiff ℝ ∞ f :=
    (blockMap.contDiff.comp (cr.prodMk cs)).comp contDiff_sp
  refine ⟨fun p => a p + mon n p • f p, wa.change_rep hd
    (wa.smooth.add ((cd_mon n).smul cf))
    (fun p => (wa.symm p).add ((blocks_symm _ (hs _)).smul _)) ?_, fun x => ?_⟩
  · intro x i
    have ef1 := (((vr x i).prodMk (vs x i)).clm blockMap)
    have ef : EqJet i f 0 (tx 0 x.1) :=
      (ef1.congr_right (g' := 0) (.of_forall fun _ => (map_zero blockMap).symm)).comp_of_eq
        (.refl contDiff_sp.contDiffAt) (sp_tx ..)
    exact ((((wa.ready hd x).jet i).add ((EqJet.refl (cd_mon n).contDiffAt).smul ef)).congr_right
      (.of_forall fun _ => by simp)).symm
  · exact (Lead.bump (wa.smooth.contDiffAt.of_le (le_inf_order n))
      (cf.contDiffAt.of_le (le_inf_order n))).amp (by simp only [f, sp_tx])

lemma Witness.update_succ (wa : Witness h k a) (hd : Data d h k) (ha : Deck a) (n : ℕ)
    {s : Spatial} (cs : ContDiff ℝ ∞ s) (vs : Vanishes s) (hs : ∀ x, (s x).IsSymm) :
    ∃ b, Witness h k b ∧ Deck b ∧
      (∀ x, EqJet n a b (tx 0 x)) ∧
      ∀ x, Lead (n+1) x b a (blocks 0 (s x)) := by
  obtain ⟨b, wb, he⟩ := wa.update hd (n+1) (r := 0)
    contDiff_const (fun _ _ => EqJet.const 0) cs vs hs
  have ej x := (Lead.zero_iff.mp (he x).lower).symm
  exact ⟨b, wb, ha.transfer wb.smooth wb.symm (fun x => (ej x).value), ej, he⟩

/-! ## Recursion -/

/-- Equation solved at step n of the recursion. -/
def Target (h k : Spatial) (a : Rep) : ℕ → Prop
  | 0 => ∀ x ∈ interior disk, form a x = h x
  | 1 => ∀ x ∈ interior disk, second a x = k x
  | n+2 => ∀ x ∈ interior disk, slot n (error a) x = 0

lemma Target.transfer (ha : Target h k a n) (hd : Deck a)
    (he : ∀ x, EqJet n a b (tx 0 x)) : Target h k b n := by
  match n with
  | 0 => exact fun x hx => (jet_form (he x)).value.symm.trans (ha x hx)
  | 1 =>
    exact fun x hx =>
      (jet_second (hd x (interior_subset hx)) (he x)).value.symm.trans (ha x hx)
  | n+2 =>
    exact fun x hx =>
      (slot_congr (jet_error (hd x (interior_subset hx)) (he x)) le_rfl).symm.trans (ha x hx)

lemma start (hd : Data d h k) (wa : Witness h k a) :
    ∃ b, Witness h k b ∧ Deck b ∧ Target h k b 0 := by
  -- Keep negative 00-component, match prescribed spatial block.
  let w (x : V 3) := a (tx 0 x) 0 0
  have cw : ContDiff ℝ ∞ w := (wa.smooth.comp cd_slice).matrix_elem _ _
  obtain ⟨g, cg, ng, eg⟩ := cut_negative
    (isClosed_eq cd_z.continuous (continuous_const (y := 0))) cw
    (fun x hx => wa.time ⟨x, z_zero.mp hx⟩)
  have vr : Vanishes (fun x => g x - w x) :=
    fun x n => jet_diff (.of_eventuallyEq (cg.contDiffAt.of_le (le_inf_order n))
      (eg _ (z_zero.mpr x.2)))
  have ca : ContDiff ℝ ∞ (form a) := spatial.contDiff.comp (wa.smooth.comp cd_slice)
  obtain ⟨b, wb, he⟩ := wa.update hd 0 (cg.sub cw) vr (hd.smoothH.sub ca)
    (fun x n => jet_diff (wa.jetH hd x n).symm)
    (fun x => (hd.symmH x).sub (symm_spatial (wa.symm _)))
  have eh x : form b x = h x :=
    sub_left_inj.mp (show form b x - form a x = _ from
      ((map_sub spatial _ _).symm.trans (congrArg spatial (he x).order_zero)).trans
        (blocks_spatial ..))
  refine ⟨_, wb, fun x hx => Ready.create wb.smooth wb.symm ?_ ?_, fun x _ => eh x⟩
  · have ht := Matrix.ext_iff.mpr (he x).order_zero 0 0
    rw [Matrix.sub_apply, blocks_time] at ht
    exact (sub_left_inj.mp ht).trans_lt (ng x)
  · change (form b x).PosDef
    rw [eh]
    exact hd.pos x hx

def ErrorSymm : Prop :=
  ∀ a : Rep, Deck a → ∀ x ∈ interior disk, ∀ n, (slot n (error a) x).IsSymm

lemma Ready.slice (ha : Ready a (tx 0 x)) :
    ∀ᶠ y in 𝓝 x, Ready a (tx 0 y) :=
  (cd_slice.continuous.tendsto x).eventually ha.eventually

lemma step (hd : Data d h k) (wa : Witness h k a) (ha : Deck a)
    (hsymm : ErrorSymm) (n : ℕ) :
    ∃ b, Witness h k b ∧ Deck b ∧ Target h k b (n+1) ∧
      ∀ x, EqJet n a b (tx 0 x) := by
  cases n with
  | zero =>
    let m x := β (a (tx 0 x))
    let f x := k x - second a x
    have hc x (hx : x ∈ disk) : ∀ᶠ y in 𝓝 x,
        ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ m y ∧ 0 < m y :=
      (ha x hx).slice.mono fun y hr =>
        ⟨hd.smoothK.contDiffAt.sub hr.cd_second,
          ((β_cd hr.sliced).comp _ hr.cd).comp _ cd_slice.contDiffAt, β_pos hr.sliced⟩
    obtain ⟨s, cs, vs, hs, e⟩ := divide 1 m hc
      (fun x hx => (hd.symmK x).sub (ha x (interior_subset hx)).symm_second)
      (fun x i => jet_diff (wa.jetK hd x i).symm)
    obtain ⟨b, wb, hb, ej, he⟩ := wa.update_succ hd ha 0 cs vs hs
    refine ⟨_, wb, hb, fun x hx => ?_, ej⟩
    have he' := second_diff (he x) (ha x (interior_subset hx)).det
    rw [blocks_spatial, ← pow_one (z x)] at he'
    exact sub_left_inj.mp (he'.trans (e x hx))
  | succ n =>
    let m x := α (a (tx 0 x))
    let f x := - slot n (error a) x
    have hc x (hx : x ∈ disk) : ∀ᶠ y in 𝓝 x,
        ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ m y ∧ 0 < m y :=
      (ha x hx).slice.mono fun y hr =>
        ⟨(cd_slot hr.cd_error _).neg,
          ((α_cd hr.sliced).comp _ hr.cd).comp _ cd_slice.contDiffAt, α_pos hr.sliced⟩
    obtain ⟨s, cs, vs, hs, e⟩ := divide 2 m hc
      (fun x hx => (hsymm _ ha x hx n).neg) (wa.jetError hd n).neg
    obtain ⟨b, wb, hb, ej, he⟩ := wa.update_succ hd ha (n+1) cs vs hs
    refine ⟨_, wb, hb, fun x hx => ?_, ej⟩
    have he' := (lead_error (he x) (ha x (interior_subset hx)).det
      (blocks_symm _ (hs x))).slot_diff
    rw [blocks_spatial] at he'
    exact sub_left_inj.mp ((he'.trans (e x hx)).trans (zero_sub _).symm)

structure Run (h k : Spatial) (f : ℕ → Rep) : Prop where
  witness (n : ℕ) : Witness h k (f n)
  deck (n : ℕ) : Deck (f n)
  target (n : ℕ) : Target h k (f n) n
  link (n : ℕ) (x : V 3) : EqJet n (f n) (f (n+1)) (tx 0 x)

lemma run (hd : Data d h k) (wa : Witness h k a) (hsymm : ErrorSymm) :
    ∃ f, Run h k f := by
  let T n := {b | Witness h k b ∧ Deck b ∧ Target h k b n}
  have next (n : ℕ) (u : T n) :
      ∃ v : T (n+1), ∀ x, EqJet n u.1 v.1 (tx 0 x) := by
    obtain ⟨v, w, g, t, e⟩ := step hd u.2.1 u.2.2.1 hsymm n
    exact ⟨⟨v, w, g, t⟩, e⟩
  choose step' e using next
  obtain ⟨b, hb⟩ := start hd wa
  let f : (n : ℕ) → T n := Nat.rec ⟨b, hb⟩ step'
  exact ⟨fun n => (f n).1, fun n => (f n).2.1, fun n => (f n).2.2.1,
    fun n => (f n).2.2.2, fun n => e n (f n)⟩

lemma Run.stable {f : ℕ → Rep} (hf : Run h k f) {i : ℕ} (hi : i ≤ n) (x : V 3) :
    slot i (f n) x = slot i (f i) x := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih => exact (slot_congr (hf.link n x) hi).symm.trans ih

lemma Run.realized {f : ℕ → Rep} (hf : Run h k f)
    (hc : ContDiff ℝ ∞ a) (hs : ∀ p, (a p).IsSymm)
    (he : ∀ n x, slot n a x = slot n (f n) x) :
    Deck a ∧ ∀ n, Target h k a n := by
  have hj n x : EqJet n (f n) a (tx 0 x) :=
    sheet_jet ((hf.witness n).smooth.contDiffAt.of_le (le_inf_order n))
      (hc.contDiffAt.of_le (le_inf_order n))
      (fun _ hi => .of_forall fun y => (hf.stable hi.le y).trans (he _ _).symm)
      (he _ _).symm
  exact ⟨(hf.deck 0).transfer hc hs (fun x => (hj 0 x).value),
    fun n => (hf.target n).transfer (hf.deck n) (hj n)⟩

lemma targets_spatial (ha : Deck a) (ht : ∀ n, Target h k a n)
    (hx : x ∈ interior disk) (n : ℕ) :
    EqJet n (error a) 0 (tx 0 x) := by
  have he i y (hy : y ∈ interior disk) : slot i (error a) y = slot i 0 y :=
    (ht (i+2) y hy).trans (slot_zero ..).symm
  exact sheet_jet ((ha x (interior_subset hx)).cd_error.of_le (le_inf_order n))
    contDiffAt_const (fun i _ => (isOpen_interior.eventually_mem hx).mono (he i))
    (he n x hx)

end Recurse

/-!
# Corner compatibility theorem
-/

section Complete

open Fundamental (γ)

variable {a : Rep} {h k : Spatial} {d : IData} {x : V 3} {p : V 4}

/-! ## Borel realization on the slice -/

lemma slot_axis (hc : ContDiff ℝ ∞ a) (n : ℕ) :
    slot n a x = iteratedDeriv n (fun t => a (tx t x)) 0 := by
  induction n generalizing a with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have e : deriv (fun t => a (tx t x)) = fun t => pd 0 a (tx t x) :=
      funext fun _ => (hasDerivAt_tx_left (hc.differentiable (by decide) _)).deriv
    rw [slot_succ, iteratedDeriv_succ', e]
    exact ih (hc.pd _ (by decide))

lemma realize {f : ℕ → Rep} (hf : Run h k f) :
    ∃ a, Deck a ∧ (∀ n, Target h k a n) ∧
      ∀ q : cyl, WallLine q.2 (a (cylMap q)) := by
  let w n := slot n (f n)
  have hw n : ContDiff ℝ ∞ (w n) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_slot (hf.witness n).smooth.contDiffAt n
  obtain ⟨g, cg, eg, lg⟩ := Play.borel_axis hw
  have hg (U : Submodule ℝ (Mat 4 4)) x (h : ∀ i, w i x ∈ U) (t : ℝ) : g (x,t) ∈ U := by
    obtain ⟨L, -, hL⟩ := projector U
    exact (hL _).mp (lg x x L (fun i => (hL _).mpr (h i)) t)
  let a : Rep := fun p => g (sp p, p 0)
  have ca : ContDiff ℝ ∞ a := cg.comp (contDiff_sp.prodMk (contDiff_apply _ _ _))
  have sa p : (a p).IsSymm := by
    refine hg (symmetric 4) _ (fun i => slot_symmetric ?_ i) _
    exact .of_forall fun _ => ⟨(hf.witness i).smooth.contDiffAt, (hf.witness i).symm _⟩
  have ea n x : slot n a x = slot n (f n) x := by
    rw [slot_axis ca]
    simp only [a, sp_tx, tx_zero, eg]
    rfl
  obtain ⟨ha, ht⟩ := hf.realized ca sa ea
  refine ⟨a, ha, ht, fun q => ?_⟩
  simp only [a, cylMap, sp_tx, tx_zero]
  exact hg (lines q.2) _ (fun i => (hf.witness i).marking _ i) _

/-! ## Physical formulas -/

def Inside (a : Rep) (p : V 4) : Prop :=
  Ready a p ∧ 0 < defZ p

namespace Inside

lemma eventually (ha : Inside a p) : ∀ᶠ q in 𝓝 p, Inside a q :=
  ha.1.eventually.and (Fundamental.near_z ha.2)

lemma nice (ha : Inside a p) : Fundamental.Nice a p :=
  ⟨ha.1.cd, ha.1.sliced⟩

lemma sliced (ha : Inside a p) : Sliced (γ a p) :=
  ha.nice.sliced_γ ha.2

lemma metric (ha : Inside a p) : Coord.IsMetricAt ∞ (γ a) p :=
  ⟨ha.nice.cd_γ ha.2, ha.eventually.mono (fun _ h => h.sliced.isSymm), ha.sliced.det_ne⟩

lemma conn_eq (ha : Inside a p) :
    conn a p = defZ p • Coord.christ (γ a) p := by
  funext i j k
  exact ha.nice.C_eq ha.2 i j k

lemma gradConn_eq (ha : Inside a p) (i : Fin 4) :
    gradConn a p i = defZ p ^ 2 • pd i (Coord.christ (γ a)) p := by
  have e : conn a =ᶠ[𝓝 p] defZ • Coord.christ (γ a) :=
    ha.eventually.mono fun _ => conn_eq
  have hc := ha.metric.christ_contDiffAt (s := ∞) (by decide)
  rw [gradConn, e.pd_eq, pd_smul (cdZ.differentiable (by decide) _)
    (hc.differentiableAt (by decide)), ha.conn_eq,
    smul_add, smul_comm (pd i defZ p), add_sub_cancel_left, smul_smul, sq]

lemma defect_eq (ha : Inside a p) :
    defect a p = defZ p ^ 2 • residual (γ a) p := by
  ext j l
  rw [defect, Matrix.of_apply, Matrix.smul_apply, residual, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_add]
  congr 1
  · rw [Coord.ricci, Matrix.of_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Coord.riemannUp, smul_add, smul_sub, ha.gradConn_eq, ha.gradConn_eq]
    refine congrArg₂ (· + ·) rfl ?_
    rw [ha.conn_eq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [smul_comm, Fundamental.nz_γ_eq (g := a) ha.2]
    rfl

lemma cd_defect (ha : Inside a p) : ContDiffAt ℝ ∞ (defect a) p :=
  ((cdZ.contDiffAt.pow 2).smul (smooth_residual ha.metric)).congr_of_eventuallyEq
    (ha.eventually.mono fun _ => defect_eq)

lemma jet_defect_zero (ha : Inside a p) {n}
    (he : EqJet n (residual (γ a)) 0 p) :
    EqJet n (defect a) 0 p :=
  ((EqJet.refl ((cdZ.contDiffAt.of_le (le_inf_order n)).pow 2)).smul he).congr
    (ha.eventually.mono fun _ => defect_eq) (.of_forall fun _ => (smul_zero _).symm)

lemma spatial_eq (ha : Inside a p) :
    spatial (residual (γ a) p) = (defZ p ^ 2)⁻¹ • error a p := by
  rw [error, ha.defect_eq, map_smul, inv_smul_smul₀ (pow_ne_zero _ ha.2.ne')]

lemma jet_spatial_zero (ha : Inside a p) {n}
    (he : EqJet n (error a) 0 p) :
    EqJet n (fun q => spatial (residual (γ a) q)) 0 p :=
  have hz := ((cdZ.contDiffAt.of_le (le_inf_order n)).pow 2).inv (pow_ne_zero _ ha.2.ne')
  ((EqJet.refl hz).smul he).congr (ha.eventually.mono fun _ => spatial_eq)
    (.of_forall fun _ => (smul_zero _).symm)

end Inside

lemma Deck.inside (ha : Deck a) (hx : x ∈ interior disk) : Inside a (tx 0 x) :=
  ⟨ha _ (interior_subset hx), z_pos.mpr hx⟩

lemma errorSymm [CurvatureAPI] : ErrorSymm := by
  intro a ha x hx n
  apply slot_symmetric
  filter_upwards [(ha.inside hx).eventually] with p hp
  refine ⟨spatial.contDiff.contDiffAt.comp _ hp.cd_defect, symm_spatial ?_⟩
  rw [hp.defect_eq]
  exact (symm_residual hp.metric).smul _

section
variable [SecondAPI] [SurfaceAPI]

lemma Deck.data_eq (ha : Deck a)
    (hh : ∀ x ∈ interior disk, form a x = h x)
    (hk : ∀ x ∈ interior disk, second a x = k x) :
    a.data.h = unscale h ∧ a.data.k = unscale k := by
  rw [funext_iff, funext_iff, ← forall_and]
  intro x
  rw [unscale, unscale]
  by_cases hx : x ∈ interior disk
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← hh x hx, ← hk x hx]
    have hp := ha.inside hx
    have e : (a.data.h x, a.data.k x) = (defZ (tx 0 x) ^ 2)⁻¹ • Fundamental.reduced a x := by
      rw [hp.nice.reduced_data hx, inv_smul_smul₀ (pow_ne_zero _ hp.2.ne')]
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · simp [Rep.data, Wall.data, hx]

lemma Deck.gc (ha : Deck a) (hx : x ∈ interior disk) :
    Coord.ham a.data.h a.data.k x = -6 ∧ Coord.mom a.data.h a.data.k x = 0 ↔
      flux (γ a (tx 0 x)) (reverse (γ a (tx 0 x)) (residual (γ a) (tx 0 x))) = 0 := by
  have e y (hy : y ∈ interior disk) :
      (a.data.h y, a.data.k y) =
        (sliceMetric (γ a (tx 0 y)),
          Coord.second (γ a) (tx 0) y (sliceNormal (γ a (tx 0 y)))) := by
    have hp := ha.inside hy
    apply smul_right_injective _ (pow_ne_zero 2 hp.2.ne')
    exact (hp.nice.reduced_data hy).symm.trans (hp.nice.reduced_sliceData hp.2)
  have hr := ha.inside hx
  have ho := isOpen_interior.eventually_mem hx
  exact constraint_flux a.data hr.metric hr.sliced
    (ho.mono fun _ hy => congrArg Prod.fst (e _ hy))
    (ho.mono fun _ hy => congrArg Prod.snd (e _ hy))

end

/-! ## Necessity -/

lemma jet_interior (hc : a.Compatible) (hx : x ∈ interior disk) (n : ℕ) :
    EqJet n (residual (γ a)) 0 (tx 0 x) := by
  have hg := ((deck_compatible hc).inside hx).metric
  refine ⟨(smooth_residual hg).of_le (le_inf_order n), contDiffAt_const, fun i _ => ?_⟩
  have e := hc.formal x hx i
  rw [Mfd.ricci_flat] at e
  exact e.trans (by simp)

lemma jet_boundary (hc : a.Compatible) (hx : x ∈ disk) (n : ℕ) :
    iteratedFDeriv ℝ n (defect a) (tx 0 x) = 0 := by
  have ha := deck_compatible hc
  have h := ((ha x hx).cd_defect.continuousAt_iteratedFDeriv
    (le_inf_order n)).comp cd_slice.continuous.continuousAt
  rw [← closure_interior_disk] at hx
  by_contra hne
  obtain ⟨y, hy, hg⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (h.eventually_ne hne)).exists
  exact hg ((((ha.inside hy).jet_defect_zero (jet_interior hc hy n)).eq n le_rfl).trans (by simp))

lemma constraints [SecondAPI] [SurfaceAPI] (hc : a.Compatible) (hx : x ∈ interior disk) :
    Coord.ham a.data.h a.data.k x = -6 ∧ Coord.mom a.data.h a.data.k x = 0 := by
  rw [(deck_compatible hc).gc hx, (jet_interior hc hx 0).value, Pi.zero_apply,
    reverse_zero, flux_zero]

lemma necessity [SecondAPI] [SurfaceAPI] (hd : d.Admissible) : d.CornerCompatible := by
  obtain ⟨a, hc, rfl⟩ := hd
  have ha := deck_compatible hc
  obtain ⟨b, cb, sb, eb⟩ := ha.global
  obtain ⟨h, ch, sh, eh⟩ := globalize_symm isCompact_disk.isClosed (f := form a)
    (fun x hx => (ha x hx).slice.mono fun _ hr => ⟨cd_form hr.cd, symm_spatial hr.symm⟩)
  obtain ⟨k, ck, sk, ek⟩ := globalize_symm isCompact_disk.isClosed (f := second a)
    (fun x hx => (ha x hx).slice.mono fun _ hr => ⟨hr.cd_second, hr.symm_second⟩)
  obtain ⟨eH, eK⟩ := ha.data_eq
    (fun x hx => (eh x (interior_subset hx)).eq_of_nhds.symm)
    (fun x hx => (ek x (interior_subset hx)).eq_of_nhds.symm)
  have pos x (hx : x ∈ disk) : (h x).PosDef := by
    rw [(eh x hx).eq_of_nhds]; exact (ha x hx).block
  refine ⟨h, k, ⟨eH, eK, ch, ck, sh, sk, pos,
    fun _ hx => (constraints hc hx).1, fun _ hx => (constraints hc hx).2⟩,
    b, ?_⟩
  have hr x := ha _ (sphere_mem_disk x)
  have ej (x : sph 2) (n : ℕ) : EqJet n a b (tx 0 x.1) :=
    ((hr x).jet n).congr_right (eb _ (mem_image_of_mem _ (sphere_mem_disk x)))
  refine ⟨cb, sb, fun x => ?_, fun x n => ?_, fun x n => ?_, fun x n => ?_, fun x n => ?_⟩
  · rw [← (ej x 0).value]
    exact (hr x).time
  · exact ((jet_form (ej x n)).symm.congr_right (eh _ (sphere_mem_disk x))).eq n le_rfl
  · exact ((jet_second (hr x) (ej x (n+1))).symm.congr_right
      (ek _ (sphere_mem_disk x))).eq n le_rfl
  · rw [← (jet_defect (hr x) (ej x (n+2))).eq n le_rfl]
    exact jet_boundary hc (sphere_mem_disk x) n
  · change WallLine _ (slot n b _)
    rw [← slot_congr (ej x n) le_rfl]
    exact slots_marked_compatible hc x n

/-! ## Sufficiency and assembly -/

variable [CurvatureAPI] [SecondAPI] [SurfaceAPI]

lemma sufficiency (hd : d.CornerCompatible) : d.Admissible := by
  obtain ⟨h, k, hd, b, wb⟩ := hd
  obtain ⟨f, hf⟩ := run hd wb errorSymm
  obtain ⟨a, ha, ht, hm⟩ := realize hf
  obtain ⟨hh, hk⟩ := ha.data_eq (ht 0) (ht 1)
  have e : a.data = d := IData.ext (hh.trans hd.eqH.symm) (hk.trans hd.eqK.symm)
  subst d
  refine ⟨a, ⟨ha.adapted, ha.regular hm, fun x hx n => ?_⟩, rfl⟩
  have eq := propagate (g := γ a)
    (fun _ hy => (ha.inside hy).eventually.mono (fun _ => Inside.metric))
    (fun _ hy => (ha.inside hy).sliced)
    (fun y hy => (ha.gc hy).mp ⟨hd.ham y hy, hd.mom y hy⟩)
    (fun _ hy i => (ha.inside hy).jet_spatial_zero (targets_spatial ha ht hy i))
    hx n
  rw [Mfd.ricci_flat]
  exact (eq.eq n le_rfl).trans (by simp)

public theorem theory : CornerTheory where
  admissible_iff_cornerCompatible _ := ⟨necessity, sufficiency⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Corner.theory

end Complete

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Corner
