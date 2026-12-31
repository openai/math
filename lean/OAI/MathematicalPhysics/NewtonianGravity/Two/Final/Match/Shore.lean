module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shape
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Two.Packing
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Two.Orbit
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import Mathlib.Topology.TietzeExtension

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Symp Metric Triple
open scoped ContDiff Topology FastNormed

variable {d : ℕ}

/-! ## Branches -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω}

-- Compose, inferring the intermediate point from the first argument.
@[elab_without_expected_type]
lemma cchain {x} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) :
    ContDiffAt ℝ n (fun y => g (f y)) x :=
  hg.comp x hf

lemma vertical {x} {f : E × F → G}
    (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => f (x.1, y)) x.2 :=
  cchain (contDiffAt_const.prodMk contDiffAt_id) hf

private lemma std_ok (d) : IsSymp (std d) :=
  (isSymp_canon _).pull (pcIso d).bijective

section Branches
variable {c : EpochCut} {b : Bool} {H : Harbor}
  {A : Branch d} {x : Loc d} {U : Port d}

private lemma preserves_of_passage (ep : EpochCut.API d)
    (ht : ContinuousAt A.tip x) (hf : ContinuousAt A.fee x)
    (hr : ∀ᶠ y in 𝓝 x, Reaches c b H y (A.tip y) (A.fee y)) :
    Preserves (std d) (portForm d) (fderiv ℝ (fun z => A.tip (x.1, z)) x.2) := by
  have hx := hr.self_of_nhds
  have hv := tendsto_const_nhds (x := x.1) |>.prodMk_nhds (continuous_id'.tendsto x.2)
  exact SliceAt.preserves (ep.slice hx.src).slice (ht.tendsto.comp hv)
    (H.slice hx.dst (side b)) (hf.tendsto.comp hv) ((hv.eventually hr).mono fun _ r => r.hop)

lemma Branch.Valid.local_preserves (h : A.Valid c b H x) (ep : EpochCut.API d) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 A.tip y ∧
      Preserves (std d) (portForm d) (fderiv ℝ (fun z => A.tip (y.1, z)) y.2) := by
  have le : (1 : ℕ∞ω) ≤ ∞ := by simp
  filter_upwards [h.reaches.eventually_nhds, (h.smooth.of_le le).eventually (by simp),
    (h.cost.of_le le).eventually (by simp)] with y hy ht hf
  exact ⟨ht, preserves_of_passage ep ht.continuousAt hf.continuousAt hy⟩

private lemma time_cont (s : Side) : Continuous s.time := by
  cases s
  · exact continuous_id'
  · exact continuous_id'.neg

private lemma mass_smooth (x : Loc d) : CAt ∞ (fun y => y.1.mass) x :=
  (AnalyticAt.cAt (Param.analyticAt_mass _)).comp x cAt_fst

private lemma branch_of_hops (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (rx : Reaches c b H x (A.tip x) (A.fee x)) (ht : ContDiffAt ℝ ∞ A.tip x)
    (hf : ContDiffAt ℝ ∞ A.fee x)
    (rh : ∀ᶠ y in 𝓝 x,
      Hop y.1.mass (-1 / 2) (c.station y) (shore b H y.1 (A.tip y)) (A.fee y)) :
    A.Valid c b H x := by
  have src := (ep.open_at _).mem_nhds rx.src
  have hm := (mass_smooth x).continuousAt.tendsto
  have dst := (hm.prodMk_nhds ((tendsto_const_nhds (x := -(1 : ℝ) / 2)).prodMk_nhds
    (continuousAt_fst.fst.tendsto.prodMk_nhds ht.continuousAt)))
  have pos := ((time_cont (side b)).tendsto _).comp hf.continuousAt.fst.tendsto
  have hits : ∀ᶠ y in 𝓝 x, Reaches c b H y (A.tip y) (A.fee y) := by
    filter_upwards [src, dst ((H.isOpen_safe _).mem_nhds rx.dst), rh,
      pos (lt_mem_nhds rx.strict)] with y h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  have hp := preserves_of_passage ep ht.continuousAt hf.continuousAt hits
  exact ⟨hits, ht, hf, (vertical ht).differentiableAt (by simp),
    hp.isInvertible_of_finrank_eq (std_ok d) (pcEquiv hd).toLinearEquiv.finrank_eq⟩

private lemma shore_aim {δ} (h : Reaches c b H x U δ) :
    AimAt ∞ (fun y => y.1.mass) (fun _ => -1 / 2) (fun y => y.1.1)
      (fun y => H.shore d (side b) y.1.mass (-1 / 2)) x U :=
  (H.family h.dst (side b)).aim (mass_smooth x) .const cAt_fst.fst

/-- Continue a passage between root cut and port. A continuous
seed permits making common choices on a large set. -/
theorem guided (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) (c b H)
    (seed : Loc d → Port d × Pair) :
    ∃ A : Branch d, ∀ {x : Loc d}, ContinuousAt seed x →
      Reaches c b H x (seed x).1 (seed x).2 →
      (A.tip x, A.fee x) = seed x ∧ A.Valid c b H x := by
  let B (y : Loc d) := H.shore d (side b) y.1.mass (-1 / 2)
  let T (y : Loc d) := Hop.solve y.1.mass (-1 / 2) y.1.1 (c.station y) (B y) (seed y)
  refine ⟨⟨fun y => (T y).1, fun y => (T y).2⟩, fun {x} hs rx => ?_⟩
  have hb := shore_aim rx
  obtain ⟨e, hs, r⟩ := hb.solve hs (AnalyticAt.cAt (ep.ncStation rx.src).analyticAt) (by
    filter_upwards [(ep.open_at _).mem_nhds rx.src] with y hy
    have k := (ep.slice hy).slice
    exact ⟨k.good, k.regJ_eq⟩) rx.hop
  refine ⟨e, branch_of_hops hd ep ?_ hs.contDiffAt.fst hs.contDiffAt.snd r⟩
  change Reaches _ _ _ _ (T x).1 (T x).2
  change T x = _ at e
  rw [e]
  exact rx

theorem Reaches.branch {δ} (h : Reaches c b H x U δ)
    (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) :
    ∃ A : Branch d, A.Valid c b H x ∧ A.tip x = U ∧ A.fee x = δ := by
  obtain ⟨A, hA⟩ := guided hd ep c b H (fun _ => (U, δ))
  obtain ⟨e, h⟩ := hA continuousAt_const h
  exact ⟨A, h, Prod.mk.inj e⟩

/-- Nearby passages to a nearby port point, with nearby fees,
must use this branch. -/
theorem Branch.Valid.unique (h : A.Valid c b H x)
    {ι : Type*} {l : Filter ι} {y : ι → Loc d} {u : ι → Port d} {v : ι → Pair}
    (hy : Tendsto y l (𝓝 x))
    (hu : Tendsto u l (𝓝 (A.tip x))) (hv : Tendsto v l (𝓝 (A.fee x)))
    (hp : ∀ᶠ i in l, Hop (y i).1.mass (-1 / 2) (c.station (y i))
      (shore b H (y i).1 (u i)) (v i)) :
    (fun i => A.tip (y i)) =ᶠ[l] u ∧ (fun i => A.fee (y i)) =ᶠ[l] v := by
  have hf := (h.cost.continuousAt.tendsto.comp hy).sub hv
  rw [sub_self] at hf
  exact (shore_aim h.reaches.self_of_nhds).unique hy
    (h.smooth.continuousAt.tendsto.comp hy) hu hf
    ((hy.eventually h.reaches).mono fun _ h => h.hop) hp

end Branches

/-! ## Continuing into a far chart -/

variable {P : Plant d} {a : Access d}

lemma leave_ok (ha : a.Valid P) :
    a.leave.Reg (epochPrim d) (epochPrim d) (root P a.recv (a.center P)) := by
  have r := ha.legit.valid.2 _ (interior_subset ha.core)
  rcases a with ⟨_ | _, atom, _, _⟩
  · exact r
  · change atom.map.Reg _ _ (atom.map⁻¹.eval _) at r
    have e := r.inv
    rw [Arr.eval_eval_inv] at e
    exact e

private lemma label_ok (hd : d = 2 ∨ d = 3)
    {C : HyperChart d} {x} (hx : x ∈ C.source) :
    Regular (fun z => C.label (x.1, z)) x.2 :=
  Regular.of_left_inv (finrank_hyperLabel hd).symm
    ((vertical (n := 1) (C.nc_label hx).analyticAt.contDiffAt).differentiableAt one_ne_zero)
    (g := fun u => C.coord (x.1, u))
    ((vertical (n := 1)
      (C.nc_coord (C.to_target hx)).analyticAt.contDiffAt).differentiableAt one_ne_zero)
    (((tendsto_const_nhds (x := x.1)).prodMk_nhds tendsto_id).eventually
      ((C.open_source.eventually_mem hx).mono fun _ h => C.left h))

private lemma limit_ok (ha : a.Valid P)
    (hs : ContDiffAt ℝ n (root P a.recv) (a.center P)) :
    ContDiffAt ℝ n (a.limit P) (a.center P) :=
  cchain (cchain hs (leave_ok ha).analytic_eval.contDiffAt)
    (a.chart.nc_label ha.mem).analyticAt.contDiffAt

lemma RootOK.limit_smooth (h : RootOK P) (ha : a.Valid P) :
    ContDiffAt ℝ 1 (a.limit P) (a.center P) :=
  limit_ok ha (h.smooth _ ha.narrow)

@[elab_without_expected_type]
lemma Regular.post {f : E → F} {g : F → G} {x} (hf : Regular f x) (hg : Regular g (f x)) :
    Regular (fun y => g (f y)) x :=
  hg.comp hf

lemma RootOK.limit_jac (h : RootOK P) (hd : d = 2 ∨ d = 3) (ha : a.Valid P) :
    Regular (fun z => a.limit P (P.p, z)) (0, a.X) := by
  have r := leave_ok ha
  have l : Regular (a.leave.red P.p) (plaque P a.recv a.X) :=
    ⟨r.analytic_red.differentiableAt, r.invertible_red⟩
  exact ((h.jac a.recv ha.narrow).post l).post (label_ok hd ha.mem)

lemma RootOK.axis (h : RootOK P) (hd : d = 2 ∨ d = 3) (ha : a.Valid P)
    (hi : a.Regular P) : ∃ i, a.Axis P i := by
  obtain ⟨i, hi⟩ := (h.limit_jac hd ha).find_axis hi
  exact ⟨i, hi.2.bijective⟩

/-! ## Root regularity -/

lemma box_start {X} (hx : ‖X‖ ≤ P.R) : (0, X) ∈ P.box := by
  rw [Stage.box, mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by simpa using (norm_nonneg X).trans hx) hx

lemma succ_order (k : ℕ) : (1 : ℕ∞ω) ≤ k + 1 := by
  exact le_add_self

section Derive

variable {k N C : ℕ} (hv : P.Valid k N C)

include hv

lemma base_mem : P.p ∈ P.patch := interior_subset hv.center

lemma limit_smooth (b) {x : Loc d} (hx : x.1 ∈ P.patch) :
    ContDiffAt ℝ (k + 1) (P.limit b) x := by
  have hd : ContDiffAt ℝ (k + 1) (fun z => P.limit b z - z.2) x := by
    rw [← Nat.cast_add_one]
    exact eventually_principal.mp (hv.bound b).jet.contDiffAt x ⟨hx, trivial⟩
  exact (hd.add contDiffAt_snd).congr_of_eventuallyEq
    (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma seat_mem {f} (hf : P.Close f) {x : Loc d} (hp : x.1 ∈ P.patch) (r : ‖x.2‖ ≤ P.R) :
    f x ∈ P.disk := by
  have e := (hf _ hp x.2).norm_le.trans ((le_min_iff.mp hv.error).2)
  refine mem_closedBall_zero_iff.mpr
    ((norm_le_norm_sub_add _ x.2).trans ((add_le_add e r).trans ?_))
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
    ((norm_nonneg _).trans r)).trans hv.spacing.room

lemma seat_ok (b) {x} (hx : x ∈ P.patch ×ˢ P.box) :
    P.limit b x ∈ P.disk ∧
    (P.seat b 0).push.Reg (P.gauge 0) (epochPrim d) (x.1, P.limit b x) ∧
    P.cut.At (root P b x) := by
  have h := seat_mem hv (hv.close b) (x := x) hx.1 (mem_closedBall_zero_iff.mp hx.2)
  exact ⟨h, hv.charts.good (some b) 0 _ ⟨hx.1, h⟩⟩

private lemma root_smooth (b) {x} (hx : x ∈ P.patch ×ˢ P.box) :
    ContDiffAt ℝ (k + 1) (root P b) x :=
  cchain (contDiffAt_fst.prodMk (limit_smooth hv b hx.1))
    (seat_ok hv b hx).2.1.analytic_eval.contDiffAt

/-- In root seat coordinates the limiting column is globally
injective with invertible derivative. -/
lemma limit_embedding (b) {p} (hp : p ∈ P.patch) :
    Function.Injective (fun z => P.limit b (p, z)) ∧
      ∀ z, Regular (fun y => P.limit b (p, y)) z := by
  let f z := P.limit b (p, z)
  have df z : DifferentiableAt ℝ f z :=
    ((vertical (limit_smooth hv b (x := (p, z)) hp)).of_le (succ_order k)).differentiableAt
      one_ne_zero
  have bd z : ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    have dg : ‖fderiv ℝ (fun z => f z - id z) z‖ ≤ 1 / 2 :=
      ((hv.close b p hp z).norm_fderiv_le le_rfl).trans (le_min_iff.mp hv.error).1
    rwa [fderiv_fun_sub (df z) differentiableAt_id, fderiv_id] at dg
  have zero (v : PC d) (h : ‖0 - v‖ ≤ (1 / 2 : ℝ) * ‖v‖) : v = 0 := by
    by_contra ne
    rw [zero_sub, norm_neg] at h
    exact not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) (by norm_num)) h
  constructor
  · intro x y (h : f x = f y)
    have mv := convex_univ.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => df z) (fun z _ => bd z) (mem_univ y) (mem_univ x)
    rw [h, sub_self] at mv
    exact sub_eq_zero.mp (zero _ mv)
  · intro z
    refine ⟨df z, isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl⟩
    intro v (h : fderiv ℝ f z v = 0)
    have use := ContinuousLinearMap.le_of_opNorm_le _ (bd z) v
    rw [sub_apply, h] at use
    exact zero _ use

/-- In the physical cut chart. Together with joint smoothness, this
says these maps are embeddings in the differentiable sense. -/
lemma root_embedding (b) {p} (hp : p ∈ P.patch) :
    Topology.IsEmbedding (fun z : P.box => (root P b (p, z)).2) ∧
    ∀ z ∈ P.box, Regular (fun y => (root P b (p, y)).2) z := by
  obtain ⟨hi, hr⟩ := limit_embedding hv b hp
  let e := (P.seat b 0).push.red p
  have ok : ∀ z ∈ P.box, Regular (fun y => (root P b (p, y)).2) z := by
    intro z hz
    have reg := (seat_ok hv b (x := (p, z)) ⟨hp, hz⟩).2.1
    exact (hr z).post (g := e) ⟨reg.analytic_red.differentiableAt, reg.invertible_red⟩
  have hc : ContinuousOn (fun y => (root P b (p, y)).2) P.box :=
    fun z hz => (ok z hz).1.continuousAt.continuousWithinAt
  have : CompactSpace P.box := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  exact ⟨(hc.domRestrict.isClosedEmbedding
    (fun _ _ h => Subtype.ext (hi (e.injective h)))).isEmbedding, ok⟩

/-- In physical cut coordinates, pullback of the standard form
on two constant vectors. -/
@[expose] def rootForm (P : Plant d) (b : Bool) (u v : PC d) (x : Loc d) : ℝ :=
  let A := fderiv ℝ (fun z => (root P b (x.1, z)).2) x.2
  std d (A u) (A v)

/-- Transport of the plaque form jet from the root seat chart to
the physical cut chart. -/
lemma root_jet (b) {x : Loc d} (hx : x ∈ P.patch ×ˢ P.box) (hy : x.2.1 = 0)
    (u v) {j} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (rootForm P b u v) x =
      iteratedFDeriv ℝ j (fun y => P.χ y.1 * std d u v) x := by
  have h := (limit_smooth hv b (x := x) hx.1).of_le (succ_order k)
  have reg := (seat_ok hv b hx).2.1
  have eq : rootForm P b u v =ᶠ[𝓝 x] P.plaqueForm b u v := by
    filter_upwards [h.eventually (by decide), (continuousAt_fst.prodMk
      h.continuousAt).eventually reg.eventually] with y hlim r
    let f z := P.limit b (y.1, z)
    let e := (P.seat b 0).push.red y.1
    let L := fderiv ℝ (e ∘ f) y.2
    have s : Preserves (P.S 0 y.1 • std d) ((1 : ℝ) • std d)
        (fderiv ℝ e (f y.2)) := r.symp
    rw [one_smul] at s
    change std d (L u) (L v) = _
    have chain : L = (fderiv ℝ e (f y.2)).comp (fderiv ℝ f y.2) :=
      fderiv_comp _ r.analytic_red.differentiableAt
        ((vertical hlim).differentiableAt one_ne_zero)
    rw [chain, Plant.plaqueForm,
      ← Regular.slice_deriv (hlim.differentiableAt one_ne_zero),
      ← Regular.slice_deriv (hlim.differentiableAt one_ne_zero)]
    exact s _ _
  rw [(eq.iteratedFDeriv ℝ j).self_of_nhds, hv.jet b x hx hy u v j hj]

private lemma root_preserves (b) {p} (hp : p ∈ P.patch) {X} (hx : ‖X‖ ≤ P.R) :
    Preserves (P.χ p • std d) (std d)
      (fderiv ℝ (fun z => (root P b (p, z)).2) (0, X)) := by
  intro u v
  have e := DFunLike.congr_fun
    (root_jet hv b (x := (p, 0, X)) ⟨hp, box_start hx⟩ rfl u v (Nat.zero_le _)) 0
  rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply] at e
  exact e

private lemma root_jac (b) {p} (hp : p ∈ P.patch) {X} (hx : ‖X‖ ≤ P.R) :
    Regular (fun z => (root P b (p, z)).2) (0, X) :=
  (root_embedding hv b hp).2 _ (box_start hx)

private lemma root_good : RootOK P where
  params := hv.params _ (base_mem hv)
  smooth b X hx :=
    (root_smooth hv b (x := (P.p, 0, X)) ⟨base_mem hv, box_start hx.le⟩).of_le (succ_order k)
  jac b _ hx := root_jac hv b (base_mem hv) hx.le
  cut b X hx := (seat_ok hv b (x := (P.p, 0, X)) ⟨base_mem hv, box_start hx.le⟩).2.2

private lemma branch_facts (ep : EpochCut.API d)
    {A : Branch d} {b H X} (h : A.OnPlaque P b H X) :
    A.Facts P k b H X := by
  have hp := base_mem hv
  have hx := box_start h.1.le
  have hr := root_smooth hv b (x := (P.p, 0, X)) ⟨hp, hx⟩
  have a : A.Valid P.cut b H (root P b (P.p, 0, X)) := h.2
  refine ⟨cchain hr (a.smooth.of_le (WithTop.coe_le_coe.mpr le_top)),
    (root_jac hv b hp h.1.le).post a.jac, ?_, hr.continuousAt.eventually a.reaches⟩
  have hs : Tendsto (fun y => root P b (y.1, 0, y.2)) (𝓝 (P.p, X)) (𝓝 (root P b (P.p, 0, X))) :=
    hr.continuousAt.tendsto.comp (continuousAt_fst.tendsto.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd))
  filter_upwards [hs.eventually (a.local_preserves ep),
    continuousAt_fst (mem_interior_iff_mem_nhds.mp hv.center),
    continuousAt_snd.norm (gt_mem_nhds h.1)] with y hy hp hx
  change y.1 ∈ P.patch at hp
  change ‖y.2‖ < P.R at hx
  exact Symp.Preserves.fderiv_comp (f := fun z => (root P b (y.1, z)).2) hy.2
    (root_preserves hv b hp hx.le)
    ((vertical hy.1).differentiableAt one_ne_zero) (root_jac hv b hp hx.le).1

theorem roots (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) : Roots P k where
  seat b _ := seat_ok hv b
  smooth b _ := root_smooth hv b
  jac b _ hp _ := root_jac hv b hp
  preserves b _ hp _ := root_preserves hv b hp
  base := root_good hv
  branch h := branch_facts hv ep h
  accessSmooth {a} ha :=
    limit_ok ha (root_smooth hv _ (x := (P.p, 0, a.X))
      ⟨base_mem hv, box_start ha.narrow.le⟩)
  accessJac ha := (root_good hv).limit_jac hd ha
  accessAxis ha := (root_good hv).axis hd ha

end Derive

/-! ## Identifying shots with passages -/

variable {b : Bool} {H : Harbor}

/-- Port data without phase. -/
@[expose] def data (z : Port d) : OrbitLabel d := (z.2.1, z.1)

@[expose] def Shot.shape (S : Shot d) (w : ℝ) (u : Tang d) :=
  (S.tip (w, u)).1

/-- The shot has a valid passage at a point, using this branch. -/
structure Shot.Uses (S : Shot d) (P : Plant d) (b : Bool) (H : Harbor)
    (A : Branch d) (p : ℝ × Tang d) : Prop where
  valid : S.Valid P b H p
  onPlaque : A.OnPlaque P b H (S.x p)
  tip : A.read P b (S.x p) = S.tip p
  fee : A.fee (P.p, plaque P b (S.x p)) = S.fee p

namespace Shot

variable {S : Shot d} {p : ℝ × Tang d} {A : Branch d}

lemma Valid.branch (h : S.Valid P b H p) (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) :
    ∃ A, S.Uses P b H A p := by
  obtain ⟨hx, hr⟩ := h.through.self_of_nhds.1
  obtain ⟨A, hA, e, f⟩ := hr.branch hd ep
  exact ⟨A, h, ⟨hx, hA⟩, e, f⟩

lemma Valid.tendsto (h : S.Valid P b H p) (hr : RootOK P) :
    Tendsto (fun q => (P.p, plaque P b (S.x q))) (𝓝 p) (𝓝 (P.p, plaque P b (S.x p))) := by
  have hx := h.through.self_of_nhds.1.1
  have hy := h.narrow.continuousAt.tendsto
  exact (hr.smooth b hx).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hy))

/-- Near this point the shot must still use this branch. -/
lemma Uses.germ (h : S.Uses P b H A p) (hr : RootOK P) :
    ∀ᶠ q in 𝓝 p, A.read P b (S.x q) = S.tip q := by
  have ht : Tendsto S.tip (𝓝 p) (𝓝 (A.read P b (S.x p))) :=
    h.tip.symm ▸ h.valid.reading.continuousAt.tendsto
  have hf : Tendsto S.fee (𝓝 p) (𝓝 (A.fee (P.p, plaque P b (S.x p)))) :=
    h.fee.symm ▸ h.valid.cost.tendsto
  exact (h.onPlaque.2.unique (h.valid.tendsto hr) ht hf
    (h.valid.through.mono fun _ h => h.1.2.hop)).1

end Shot

theorem Shots.focus {S w c L} (h : Shots P b H w c L S) :
    Focus (fun n => (S n).shape w) c L :=
  ⟨map_zero _, h.converges⟩

/-! ## Tests on a parabolic port -/

variable {S : Shot d} {A : Branch d} {k : ℕ}

lemma Branch.Facts.smooth_one {x} (h : A.Facts P k b H x) :
    ContDiffAt ℝ 1 (A.limit P b) (P.p, 0, x) :=
  h.smooth.of_le (succ_order k)

lemma Shot.Uses.realizes {w u} (h : S.Uses P b H A (w, u)) (hd : d = 2 ∨ d = 3)
    (hr : Roots P k) :
    Realizes (S.shape w) w u (fun x => data (A.read P b x)) (S.x (w, u)) := by
  refine ⟨?_, dim_disk hd, S.x, h.valid.narrow.differentiableAt one_ne_zero, rfl, ?_, ?_⟩
  · have d := (vertical (vertical (hr.branch h.onPlaque).smooth_one)).differentiableAt one_ne_zero
    exact d.snd.fst.prodMk d.fst
  · filter_upwards [h.germ hr.base, h.valid.through] with p e hp
    exact (congrArg (fun z => z.2.1) e).trans hp.2
  · exact (((tendsto_const_nhds (x := w)).prodMk_nhds tendsto_id).eventually
      (h.germ hr.base)).mono fun _ e => congrArg Prod.fst e

/-- A column plaque hits a half-dimensional test at zero binding. -/
theorem hits (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (hr : Roots P k) {r}
    (ht : ∀ c : Center d, ‖c‖ < r → Center.pair2 d c = 0 → Target P H 0 c) :
    Hits P H r := by
  intro b c hc hp f hf df e m he hm hi U hU
  obtain ⟨S, hS⟩ := ht c hc hp he hm b
  have h := hS.focus.post df
  rw [hf] at h
  have hj : Regular (fun u => fderiv ℝ f c (line d e m u)) 0 := by
    obtain ⟨L, hL⟩ := hi
    exact (Regular.cle L 0).congr (.of_forall fun u => DFunLike.congr_fun hL.symm u)
  obtain ⟨u, hu, he⟩ := h.fires hj
  have seq := tendsto_id.prodMk hu
  have near := hS.focus.plain.tendsto.comp seq
  obtain ⟨n, hn, hj, he, dd, hU⟩ := ((seq.eventually hS.valid).and
    ((seq.eventually (h.regular hj)).and
      (he.and ((near.eventually (df.eventually (by simp))).and (near.eventually hU))))).exists
  obtain ⟨A, hA⟩ := hn.branch hd ep
  have hr := hA.realizes hd hr
  have eq := Prod.mk.inj hr.value
  exact ⟨A, _, hA.onPlaque, eq.2.symm ▸ hU, eq.1, (congrArg f eq.2).trans he,
    hr.transfer (dd.differentiableAt one_ne_zero) hj⟩

private lemma para_end (hr : Roots P k) {x} (ha : A.OnPlaque P b H x)
    (hi : Function.Injective (fderiv ℝ (fun z => data (A.read P b z)) x)) :
    ParaEnd P b H A x := by
  have h := hr.branch ha
  obtain ⟨i, hi⟩ := (h.jac.post (Regular.cle (portToLabel d) _)).find_axis hi
  exact ⟨ha, h.smooth_one, h.jac, i, hi.post (Regular.cle (portToLabel d).symm _)⟩

lemma seam_eq (hd : d = 2 ∨ d = 3) (v w : Port d) :
    seam v w = gap false false 0 (data v) (data w) := by
  rw [gap, swivel_zero hd]
  rfl

/-- Match two plaques at a parabolic port. -/
theorem para_at (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (hr : Roots P k) (hH : H.IsPara)
    {z : Pair} (hz : z.2 ≠ 0) (ht : Target P H 0 (aim d z))
    {η : ℝ}
    (had : ∀ᶠ c in 𝓝 (aim d z),
      0 < ‖(Geographic.stereo c).2‖ ∧ ‖(Geographic.stereo c).2‖ < H.split.k P.p.mass ∧
        |Real.arcsin (Center.area d c / P.p.1)| < η) :
    ∃ A B x y, ParaPair P H.split η H A B x y := by
  obtain ⟨S, hS⟩ := ht Shape.flat_ne Shape.flat_ne false
  obtain ⟨T, hT⟩ := ht (Shape.tilt_ne hz) (Shape.tilt_ne hz) true
  obtain ⟨u, v, hu, hv, e⟩ := Shape.solve_fixed hd hS.focus hT.focus false false hz
  have l := tendsto_id.prodMk hu
  have r := tendsto_id.prodMk hv
  obtain ⟨n, hs, ht, had, e⟩ := ((l.eventually hS.valid).and ((r.eventually hT.valid).and
    (((hS.focus.plain.tendsto.comp l).eventually had).and e))).exists
  obtain ⟨A, ha⟩ := hs.branch hd ep
  obtain ⟨B, hb⟩ := ht.branch hd ep
  have ra := ha.realizes hd hr
  obtain ⟨he, hj, ia, ib⟩ := e.transfer ra (hb.realizes hd hr)
  refine ⟨A, B, _, _, hH, rfl, para_end hr ha.onPlaque ia, para_end hr hb.onPlaque ib,
    (seam_eq hd _ _).trans he, hj.congr (.of_forall fun _ => seam_eq hd _ _), ?_⟩
  rw [ha.tip]
  exact had

/-! ## From wave port to far apocenter -/

/-- Access using a wave branch. -/
structure Bridge (P : Plant d) (b : Bool) (H : Harbor) (A : Branch d) (rule : ℝ → ℝ)
    (a : Access d) : Prop where
  valid : a.Valid P
  split : a.chart.cut.split = H.split
  recv : a.recv = b
  far : a.chart.Far rule
  same : ∀ᶠ x in 𝓝 (root P a.recv (a.center P)),
    (a.chart.label (a.leave.eval x)).1 = orbitOfPort H.split x.1.mass (A.tip x)

private lemma atom (pa : PassageAPI d) {C D : EpochCut}
    {x : Loc d} {y : Loc d → Loc d} {δ : Loc d → Pair}
    (hy : ContinuousAt y x) (hδ : ContinuousAt δ x)
    (hp : ∀ᶠ z in 𝓝 x, OnOrbit C D z (y z) (δ z).1 (δ z).2)
    (ht : 0 < (side b).time (δ x).1) :
    ∃ a : Atom d, a.Legit ∧
      a.src = (bif b then D else C) ∧ a.dst = (bif b then C else D) ∧
      (bif b then y x else x) ∈ interior a.core ∧
      ∀ᶠ z in 𝓝 x, (bif b then a.map⁻¹ else a.map).eval z = y z := by
  cases b
  · obtain ⟨a, l, s, d, c, e⟩ := pa.atom hp.self_of_nhds ht
    have h := (tendsto_id.prodMk_nhds (hy.tendsto.prodMk_nhds hδ.tendsto)).eventually e
    exact ⟨a, l, s, d, c, (h.and hp).mono fun _ h => (h.1 h.2).1⟩
  · obtain ⟨a, l, s, d, c, e⟩ := pa.atom (pa.reverse hp.self_of_nhds) ht
    have h := (hy.tendsto.prodMk_nhds (tendsto_id.prodMk_nhds hδ.tendsto.neg)).eventually e
    refine ⟨a, l, s, d, c, (h.and hp).mono ?_⟩
    intro z h
    have he := (h.1 (pa.reverse h.2)).1
    exact (congrArg a.map⁻¹.eval he.symm).trans (a.map.eval_inv_eval _)

/-- Continue any relevant wave passage into a far apocenter chart,
retaining the wave label germ exactly. -/
theorem bridge (hd : d = 2 ∨ d = 3) (hy : HyperAPI) (pa : PassageAPI d)
    (hr : RootOK P) (hH : H.IsWave)
    {X} (ha : A.OnPlaque P b H X)
    (hn : Center.pp d (A.read P b X).1 ≠ 0) (rule) :
    ∃ a : Access d, a.X = X ∧ Bridge P b H A rule a := by
  let x := (P.p, plaque P b X)
  obtain ⟨hx, h⟩ := ha
  have r := h.reaches.self_of_nhds
  obtain ⟨C, sp, sd, far, f, δ, e⟩ := hy.access hH hr.params r.dst hn (side b) rule
  let g (z : Loc d) := (z.1, A.tip z)
  let y z := (z.1, f (g z))
  have hg : ContinuousAt g x := continuousAt_fst.prodMk h.smooth.continuousAt
  have ee := hg.eventually e
  have e0 := ee.self_of_nhds
  have cy : ContinuousAt y x :=
    continuousAt_fst.prodMk (e0.nc.analyticAt.continuousAt.tendsto.comp hg)
  have cf : ContinuousAt (fun z => A.fee z + δ (g z)) x :=
    h.cost.continuousAt.add (e0.nc_fee.analyticAt.continuousAt.tendsto.comp hg)
  -- Genuine orbit germs and strict direction of time persist in
  -- the composite.
  have pass : ∀ᶠ z in 𝓝 x, OnOrbit P.cut C.cut z (y z)
      (A.fee z + δ (g z)).1 (A.fee z + δ (g z)).2 := by
    filter_upwards [h.reaches, ee] with z rz ez
    refine (pa.iff_hop rz.src (C.at_cut ez.mem) rfl).mpr ?_
    have j := ez.hop
    rw [sd] at j
    exact rz.hop.trans j ez.valid.2 hd
  have ht : 0 < (side b).time (A.fee x + δ (g x)).1 := by
    have h := add_pos r.strict (sd ▸ e0.time)
    rw [Prod.fst_add]
    rcases b with _ | _
    · exact h
    · change 0 < -(_ + _)
      rw [neg_add]
      exact h
  -- Thus we can take an atom giving this passage as a germ,
  -- in particular with the required label equality locally.
  obtain ⟨q, l, s, t, c, eq⟩ := atom pa cy cf pass ht
  let a : Access d := ⟨b, q, C, X⟩
  have he : a.atChart P (a.center P) = y x := eq.self_of_nhds
  have v : a.Valid P := by
    refine ⟨hx, sd, l, s, t, ?_, ?_⟩
    · rw [he]; exact c
    · rw [he]; exact e0.mem
  refine ⟨a, rfl, v, sp, rfl, far, ?_⟩
  filter_upwards [eq, ee] with z eq ez
  change a.leave.eval z = _ at eq
  rw [eq]
  exact ez.orbit

/-- Along the disk the chart orbit reading germ is calculated
directly at the wave port. -/
lemma Bridge.label_germ {rule} (h : Bridge P b H A rule a)
    {p} (hr : RootOK P) (hs : S.Uses P b H A p) (he : a.X = S.x p) :
    ∀ᶠ q in 𝓝 p, a.orbit P (S.x q) = orbitOfPort H.split P.p.mass (S.tip q) := by
  obtain rfl := h.recv
  have hbase : root P a.recv (a.center P) = (P.p, plaque P a.recv (S.x p)) := by rw [← he]; rfl
  have same := h.same
  rw [hbase] at same
  filter_upwards [(hs.valid.tendsto hr).eventually same, hs.germ hr] with q eq tip
  rw [← tip]
  exact eq

/-! ## Shared branch -/

private lemma seed_extension {T X Z : Type} [TopologicalSpace T]
    [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [TopologicalSpace Z] [TietzeExtension.{0, 0} Z]
    {D : Set T} (hc : IsCompact D)
    {f : T → X} {g : T → Z}
    (hf : ContinuousOn f D) (hi : InjOn f D) (hg : ContinuousOn g D) :
    ∃ s, Continuous s ∧ ∀ u ∈ D, s (f u) = g u := by
  have := isCompact_iff_compactSpace.mp hc
  obtain ⟨s, e⟩ := ContinuousMap.exists_extension'
    (hf.domRestrict.isClosedEmbedding hi.injective) ⟨_, hg.domRestrict⟩
  exact ⟨s, s.continuous, fun u hu => congrFun e ⟨u, hu⟩⟩

/-- Over a compact set of shots where the starting point determines
the parameter, we may use one common branch. Indeed, the parameter
is a continuous function of that starting point, so the endpoints
and fees can be chosen continuously on this compact image. Extend
by Tietze (as plain functions) to seed the actual continuation. -/
theorem Shot.shared (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) (hr : RootOK P)
    {D : Set (Tang d)} (hc : IsCompact D) {w}
    (h : ∀ u ∈ D, S.Valid P b H (w, u))
    (hi : InjOn (fun u => plaque P b (S.x (w, u))) D) :
    ∃ A, ∀ u ∈ D, S.Uses P b H A (w, u) := by
  have : TietzeExtension.{0, 0} (Center d) := by
    rcases hd with rfl | rfl
    · exact inferInstanceAs (TietzeExtension Pair)
    · exact inferInstanceAs (TietzeExtension (Pair × Pair))
  let f u := (P.p, plaque P b (S.x (w, u)))
  have tend (u : Tang d) : Tendsto (fun v => (w, v)) (𝓝[D] u) (𝓝 (w, u)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hf : ContinuousOn f D :=
    fun u hu => ((h u hu).tendsto hr).comp (tend u)
  have hi' : InjOn f D :=
    fun _ hx _ hy e => hi hx hy (congrArg Prod.snd e)
  have hg : ContinuousOn (fun u => (S.tip (w, u), S.fee (w, u))) D :=
    fun u hu => ((h u hu).reading.continuousAt.prodMk_nhds (h u hu).cost).comp (tend u)
  obtain ⟨s, cs, es⟩ := seed_extension hc hf hi' hg
  obtain ⟨A, hA⟩ := guided hd ep P.cut b H s
  refine ⟨A, fun u hu => ?_⟩
  obtain ⟨hx, rx⟩ := (h u hu).through.self_of_nhds.1
  have a := hA (cs.continuousAt (x := f u))
  rw [es u hu] at a
  obtain ⟨e, v⟩ := a rx
  exact ⟨h u hu, ⟨hx, v⟩, congrArg Prod.fst e, congrArg Prod.snd e⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Filter Set Metric Triple
open scoped ContDiff Topology FastNormed

variable {d : ℕ}

/-! ## Uniqueness of the wave center -/

variable {H : Harbor} {b : Bool}

private lemma reduced_ok {p : Param} {U : Port d}
    (h : safe H p U) : Geographic.ReducedOK p.1 U.1 := by
  rintro rfl
  exact H.safe_area h

open Geographic in
/-- Escape persists back through a hop (yaw increment puts
the rays in the earlier frame). -/
public lemma escape_of_hop {s : Split} {m : M} {h} {x y : RPt d} {δ dir w r}
    (hd : d = 2 ∨ d = 3) (hp : Hop m h x y δ)
    (hy : Escape s m h y dir w r) :
    Escape s m h x dir w (rotate (azimuth d δ.2) r) := by
  unfold Hop at hp
  exact (hy.map _ (isRot_azimuth hd δ.2).norm_map).pass hp.symm

variable {C : EpochCut} {x : Loc d} {U : Port d} {δ : Pair}

open Geographic in
public lemma Reaches.escape_wave
    (h : Reaches C b H x U δ) (hd : d = 2 ∨ d = 3) (wave : H.IsWave) :
    Escape H.split x.1.mass (-1 / 2) (C.station x) (side b)
      (orbitOfPort H.split x.1.mass U).1
      (reduced δ.2 x.1.1 U.1) := by
  rw [reduced_azimuth hd]
  exact escape_of_hop hd h.hop (wave.escape h.dst _)

/-- The rays at infinity determine the wave center. -/
public lemma Reaches.unique_wave
    (h : Reaches C b H x U δ) (hd : d = 2 ∨ d = 3)
    (wave : H.IsWave)
    {U' δ'} (h' : Reaches C b H x U' δ') : U.1 = U'.1 := by
  have e := ((h.escape_wave hd wave).unique (h'.escape_wave hd wave)).2
  rw [Geographic.reduced_eq_reduced_iff hd (reduced_ok h.dst) (reduced_ok h'.dst)] at e
  exact e.2.2

/-! ## Scaling for speed and normalized shape -/

variable {m : M}

lemma action_smooth (s : Split) (hm : m.Pos) (w) :
    ContDiffAt ℝ 1 (endAction s m) w := by
  exact vertical (ncAt_endAction s hm w).analyticAt.contDiffAt

public lemma pp_aim (hd : d = 2 ∨ d = 3) {z : Pair} (hz : z.2 ≠ 0) :
    Center.pp d (aim d z) ≠ 0 := by
  intro h
  rcases hd with rfl | rfl
  · exact hz (congrArg (· 0) h)
  · exact hz (congrArg (· 0) h)

lemma scale_cancel {r : ℝ} (hr : r ≠ 0) (z : Center d) :
    Center.scaleP d r⁻¹ (Center.scaleP d r z) = z := by
  change (Center.scaleP d r⁻¹ * Center.scaleP d r) z = _
  rw [← Center.scaleP_mul, inv_mul_cancel₀ hr, Center.scaleP_one]
  rfl

lemma scale_line (hd : d = 2 ∨ d = 3) {r : ℝ} (hr : r ≠ 0)
    {e n : Pair} (he : e ≠ 0) (hn : n ≠ 0) :
    ∃ e' n', e' ≠ 0 ∧ n' ≠ 0 ∧
      ∀ u, line d e' n' u = Center.scaleP d r (line d e n u) := by
  let a := Center.scaleP 2 r
  have ne (z : Pair) (hz : z ≠ 0) : a z ≠ 0 :=
    fun h => hz ((scale_cancel (d := 2) hr z).symm.trans
      ((congrArg (Center.scaleP 2 r⁻¹) h).trans (map_zero _)))
  refine ⟨a e, a n, ne e he, ne n hn, ?_⟩
  rcases hd with rfl | rfl
  · exact fun u => (a.map_smul u e).symm
  · exact fun u => Prod.ext (a.map_smul u.1 e).symm (a.map_smul u.2 n).symm

/-- Normalized shape disk at fixed action. -/
def profile (S : Shot d) (L : ℝ) (u : Tang d) : Center d :=
  Center.scaleP d L⁻¹ (S.shape L u)

variable {P Q : Plant d} {S : Shot d}

/-- A target lets us prescribe a line in each normalized pair. -/
lemma adjusted (hd : d = 2 ∨ d = 3) {L : ℝ} (hL : L ≠ 0)
    {z : Center d} (ht : Target P H L (Center.scaleP d L z))
    {e n} (he : e ≠ 0) (hn : n ≠ 0) (b) :
    ∃ S : ℕ → Shot d,
      Focus (fun i => profile (S i) L) z (line d e n) ∧
      ∀ᶠ p in atTop ×ˢ 𝓝 0, (S p.1).Valid P b H (L, p.2) := by
  obtain ⟨e', n', he', hn', hl⟩ := scale_line hd hL he hn
  obtain ⟨S, hS⟩ := ht he' hn' b
  have h := hS.focus.post (Center.scaleP d L⁻¹).contDiff.contDiffAt
  simp only [ContinuousLinearMap.fderiv, hl, scale_cancel hL] at h
  exact ⟨S, h, hS.valid⟩

variable {w η : ℝ} {s : Split} {rule : ℝ → ℝ}

abbrev act (H : Harbor) (P : Plant d) := endAction H.split P.p.mass

/-- Along the shot, chart readings realize the profile (with
speed adjustable locally as a free coordinate). -/
lemma realized (hd : d = 2 ∨ d = 3) (hr : RootOK P)
    {A : Branch d} {a} (h : Bridge P b H A rule a) (hw : 0 < w)
    {u} (hs : S.Uses P b H A (act H P w, u)) (he : a.X = S.x (act H P w, u)) :
    Realizes (profile S (act H P w)) w u (a.orbit P) a.X := by
  have hm := hr.params.2
  let t (v : ℝ × Tang d) := (act H P v.1, v.2)
  have dt : ContDiffAt ℝ 1 t (w, u) :=
    (cchain contDiffAt_fst (action_smooth H.split hm w)).prodMk contDiffAt_snd
  have eq := (h.label_germ hr hs he).and hs.valid.through
  refine ⟨?_, dim_disk hd, fun p => S.x (t p),
    (cchain dt hs.valid.narrow).differentiableAt one_ne_zero, he.symm, ?_, ?_⟩
  · exact (vertical (vertical (hr.limit_smooth h.valid))).fst.differentiableAt one_ne_zero
  · filter_upwards [dt.continuousAt.eventually eq, continuousAt_fst (lt_mem_nhds hw)]
      with p e hp
    rw [e.1, orbitOfPort, e.2.2]
    exact escapeSpeed_endAction _ hm (le_of_lt hp)
  · filter_upwards [((tendsto_const_nhds (x := act H P w)).prodMk_nhds tendsto_id).eventually eq]
      with v e
    change (a.orbit P (S.x (act H P w, id v))).2 = _
    rw [e.1, orbitOfPort, e.2.2]
    rfl

/-! ## One end -/

/-- Set of chart accesses sharing a passage. They realize the
given profile. For a regular test solution, they give the required
hyperbolic ends. -/
structure Pack (P : Plant d) (s : Split) (b : Bool) (rule : ℝ → ℝ)
    (w : ℝ) (z : Pair) (η : ℝ) (D : Set (Tang d))
    (f : Tang d → Center d) (W : Set (Access d)) : Prop where
  realizes : ∀ u ∈ D, ∃ a ∈ W, Realizes f w u (a.orbit P) a.X
  ready : ∀ a ∈ W, Center.area d (a.orbit P a.X).2 = 0 → a.Regular P →
    HyperEnd P s b rule z η a
  same : ∀ A, (∀ i j, A i j ∈ W) → SamePassage P s b A

variable {z : Pair} {D : Set (Tang d)}

/-- The starting plaque point determines shot parameter *on
the fixed slice*: the orbit determines the raw wave center.
Thus profile injectivity suffices. -/
lemma start_inj (hd : d = 2 ∨ d = 3)
    (wave : H.IsWave)
    {L} (hv : ∀ u ∈ D, S.Valid P b H (L, u))
    (hi : InjOn (profile S L) D) :
    InjOn (fun u => plaque P b (S.x (L, u))) D := by
  intro u hu v hv' e
  have left := (hv u hu).through.self_of_nhds.1.2
  have right := (hv v hv').through.self_of_nhds.1.2
  dsimp only at e
  rw [e] at left
  exact hi hu hv' (congrArg (Center.scaleP d L⁻¹)
    (left.unique_wave hd wave right))

section Construction

variable (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) (hy : HyperAPI)
  (pa : PassageAPI d)
include hd ep hy pa

lemma pack_of_profile (hr : RootOK P)
    (wave : H.IsWave) (hw : 0 < w) (rule)
    (hc : IsCompact D) (hk : IsPreconnected D) :
    let L := act H P w
    let f := profile S L
    InjOn f D →
    (∀ u ∈ D, S.Valid P b H (L, u) ∧
      Center.pp d (f u) ≠ 0 ∧ dist (f u) (aim d z) < η) →
    ∃ W, Pack P H.split b rule w z η D f W := by
  intro L f hi hv
  -- Common branch to the wave port.
  have h₀ := fun u hu => (hv u hu).1
  obtain ⟨A, hA⟩ := Shot.shared hd ep hr hc h₀ (start_inj hd wave h₀ hi)
  let t u := S.x (L, u)
  let K := t '' D
  have ht : ContinuousOn t D := fun u hu =>
    ((vertical (h₀ u hu).narrow).continuousAt).continuousWithinAt
  refine ⟨{a | Bridge P b H A rule a ∧ a.X ∈ K ∧
      dist (a.orbit P a.X).2 (aim d z) < η}, ?_, ?_, ?_⟩
  · intro u hu
    have h := hA u hu
    -- Avoid zero binary angular momentum at the wave.
    have hn : Center.pp d (A.read P b (t u)).1 ≠ 0 := by
      unfold t
      rw [h.tip]
      intro e
      apply (hv u hu).2.1
      unfold f profile Shot.shape
      rw [Center.pp_scaleP, e, smul_zero]
    obtain ⟨a, he, ha⟩ := bridge hd hy pa hr wave h.onPlaque hn rule
    have r := realized hd hr ha hw h he
    refine ⟨a, ⟨ha, ⟨u, hu, he.symm⟩, ?_⟩, r⟩
    rw [r.value]
    exact (hv u hu).2.2
  · rintro a ⟨h, -, close⟩ area reg
    exact ⟨h.valid, h.split, h.recv, h.far, area, close, reg,
      hr.limit_smooth h.valid, hr.limit_jac hd h.valid, hr.axis hd h.valid reg⟩
  · intro a ha
    refine ⟨H, wave, rfl, A, K, hk.image t ht, ?_,
      fun i j => ⟨(ha i j).2.1, (ha i j).1.same⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hA u hu).onPlaque

/-- One end: realizing the profile over a fixed neighborhood
in the slice variable. -/
theorem profiles {K ε} (h : Source P K ε)
    (hs : s ≠ .C) (hw : w ∈ K) (hz : ‖z‖ < ε) (hz₂ : z.2 ≠ 0) (hη : 0 < η)
    (b rule) {e n} (he : e ≠ 0) (hn : n ≠ 0) :
    ∃ f, Focus f (aim d z) (line d e n) ∧
      ∃ D ∈ 𝓝 0, ∀ᶠ i in atTop, ∃ W, Pack P s b rule w z η D (f i) W := by
  obtain ⟨H, wave, rfl, ht⟩ := h.target hs hw hz hz₂
  have hL := endAction_pos H.split h.rootOK.params.2 w
  obtain ⟨S, hf, hv⟩ := adjusted hd hL.ne' ht he hn b
  have pp : ∀ᶠ x in 𝓝 (aim d z), Center.pp d x ≠ 0 :=
    (Center.pp d).continuous.continuousAt.eventually_ne (pp_aim hd hz₂)
  obtain ⟨I, hI, U, hU, ha⟩ := mem_prod_iff.mp
    (hv.and (hf.plain.tendsto.eventually (pp.and (ball_mem_nhds _ hη))))
  obtain ⟨V, hV, hi⟩ := hf.injectivity (line_injective hd he hn)
  obtain ⟨r, hr, hD⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU hV)
  refine ⟨_, hf, _, closedBall_mem_nhds 0 hr, ?_⟩
  filter_upwards [hI, hi] with i hI hi
  exact pack_of_profile hd ep hy pa h.rootOK wave (h.speed hw) rule
    (isCompact_closedBall ..) (convex_closedBall ..).isPreconnected
    (hi.mono (fun _ hu => (hD hu).2))
    (fun u hu => @ha (i, u) ⟨hI, (hD hu).1⟩)

end Construction

/-! ## Solving for a pair -/

/-- Make reflected choices from two solutions, with one
reflection fixed as false. -/
lemma reflected {α : Type*} {L R : Set α}
    {p : Bool → Bool → α → α → ℝ → Prop}
    (h : ∀ j, ∃ a b t, a ∈ L ∧ b ∈ R ∧ p false j a b t ∧ p true (!j) a b (-t)) :
    ∃ a b : Bool → Bool → α, ∃ t : Bool → Bool → ℝ,
      (∀ i j, a i j ∈ L) ∧ (∀ i j, b i j ∈ R) ∧
      ∀ i j, p i j (a i j) (b i j) (t i j) ∧
        a (!i) (!j) = a i j ∧ b (!i) (!j) = b i j ∧ t (!i) (!j) = -t i j := by
  choose a b t ha hb hp hp' using h
  refine ⟨fun i j => a (xor i j), fun i j => b (xor i j),
    fun i j => bif i then -t (!j) else t j,
    fun _ _ => ha _, fun _ _ => hb _, ?_⟩
  rintro (_ | _) (_ | _)
  · exact ⟨hp false, rfl, rfl, rfl⟩
  · exact ⟨hp true, rfl, rfl, rfl⟩
  · exact ⟨hp' true, rfl, rfl, (neg_neg _).symm⟩
  · exact ⟨hp' false, rfl, rfl, (neg_neg _).symm⟩

/-- Transfer the full test to a pair of chart accesses. -/
lemma to_pair (hd : d = 2 ∨ d = 3)
    {L R r c rule' w' D' f g} (hl : Pack P s b rule w z η D f L)
    (hr : Pack Q r c rule' w' z η D' g R)
    {a a' u v} (ha : a ∈ L) (ha' : a' ∈ R)
    (hu : Realizes f w u (a.orbit P) a.X)
    (hv : Realizes g w' v (a'.orbit Q) a'.X)
    {t i j} (ht : |t| < η) (h : Shape.Full i j f g t u v) :
    HyperPair P Q s r b c rule rule' w w' z η i j a a' t := by
  obtain ⟨eqn, jac⟩ := h.transfer hu hv
  obtain ⟨-, fixed, r₁, r₂⟩ := h.fixed.transfer hu hv
  obtain ⟨e₁, e₂⟩ := augmented_area hd eqn
  exact ⟨hl.ready _ ha e₁ r₁, hr.ready _ ha' e₂ r₂, ht, eqn, fixed, jac⟩

/-- Any two sources admit the simultaneous pairings. -/
public theorem Source.pair (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (hy : HyperAPI) (pa : PassageAPI d)
    {K ε K' ε'} (h : Source P K ε) (h' : Source Q K' ε') :
    Paired P K ε Q K' ε' := by
  intro s r hs hr w w' hw hw' z hz hz' hz₂ η hη b c rule rule'
  -- Realize profiles with suitable line directions.
  obtain ⟨f, hf, D, hD, left⟩ :=
    profiles hd ep hy pa h hs hw hz hz₂ hη b rule Shape.flat_ne Shape.flat_ne
  obtain ⟨g, hg, D', hD', right⟩ :=
    profiles hd ep hy pa h' hr hw' hz' hz₂ hη c rule'
      (Shape.tilt_ne hz₂) (Shape.tilt_ne hz₂)
  -- Solve both tests on common disks.
  have solve : ∀ᶠ n in atTop, ∀ j, ∃ u ∈ D, ∃ v ∈ D', ∃ t, |t| < η ∧
      Shape.Full false j (f n) (g n) t u v ∧
      Shape.Full true (!j) (f n) (g n) (-t) u v := by
    apply eventually_all.mpr
    intro j
    obtain ⟨u, v, t, hu, hv, ht, e⟩ := Shape.solve_full hd hf hg false j hz₂
    filter_upwards [hu hD, hv hD', ht (ball_mem_nhds 0 hη), e] with n hu hv ht e
    exact ⟨_, hu, _, hv, _, mem_ball_zero_iff.mp ht, e⟩
  obtain ⟨n, sol, ⟨L, hl⟩, R, hr⟩ := (solve.and (left.and right)).exists
  -- Transfer and assemble the reflected pairs.
  let p := HyperPair P Q s r b c rule rule' w w' z η
  have both (j) : ∃ a a' t, a ∈ L ∧ a' ∈ R ∧ p false j a a' t ∧ p true (!j) a a' (-t) := by
    obtain ⟨u, hu, v, hv, t, ht, h₁, h₂⟩ := sol j
    obtain ⟨a, ha, hu⟩ := hl.realizes u hu
    obtain ⟨a', ha', hv⟩ := hr.realizes v hv
    exact ⟨a, a', t, ha, ha', to_pair hd hl hr ha ha' hu hv ht h₁,
      to_pair hd hl hr ha ha' hu hv (by rw [abs_neg]; exact ht) h₂⟩
  obtain ⟨a, a', t, ha, ha', e⟩ := reflected both
  exact ⟨_, _, _, hl.same _ ha, hr.same _ ha', e⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
