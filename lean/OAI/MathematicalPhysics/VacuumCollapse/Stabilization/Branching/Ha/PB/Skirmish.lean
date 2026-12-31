module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLeaseProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB

open scoped Names

open_stabilization_methods

/-!
# Slab estimate from grid stability

A chamber may be smaller than the shop used for the stability estimate,
and we may only have the equation on a backward-invariant set. If this
set carries the feedback signals we can compare with machine solutions.

We lift initial data and forcing from a ball to the torus with controlled
cost using the stencil. No vanishing at the ball boundary is assumed.


-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped ContDiff Topology

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll

namespace Raid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact radial ball. -/
def ring (R : ℝ) := {x : V 3 | rad x ≤ R}

variable {T : Set ℝ} {K : Set (V 3)} {u : Ground E} {R A : ℝ}

structure Tight (n : ℕ) (T : Set ℝ) (R : ℝ) (u : Ground E) (A : ℝ) : Prop where
  nn : 0 ≤ A
  cd (z : V 4) : z 0 ∈ T → rad (sp z) ≤ R → ContDiffAt ℝ n u.uncurry z
  bound (z : V 4) : z 0 ∈ T → rad (sp z) ≤ R → jnorm n u.uncurry z ≤ A

variable {n : ℕ}

theorem jnorm_add_right (f : V 4 → E) (n : ℕ) (a x : V 4) :
    jnorm n (fun z => f (z + a)) x = jnorm n f (x + a) := by
  simp only [jnorm, jnormWithin, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right]

theorem Tight.of_le (h : Tight n T R u A) {j} (hj : j ≤ n) : Tight j T R u A :=
  ⟨h.nn, fun _ ht hx => (h.cd _ ht hx).of_le (Nat.cast_le.mpr hj),
    fun _ ht hx => (jnorm_mono hj).trans (h.bound _ ht hx)⟩

theorem Tight.dt (h : Tight (n+1) T R u A) : Tight n T R u.dt A := by
  rw [← u.derivSlice_zero]
  have he z ht hx := uncurry_derivSlice_eventuallyEq
    ((h.cd z ht hx).of_le (by simp)) 0
  refine ⟨h.nn, fun z ht hx => ((h.cd _ ht hx).pd 0 (by simp)).congr_of_eventuallyEq (he z ht hx),
    fun z ht hx => ?_⟩
  rw [jnorm_congr (he z ht hx)]
  exact (jnorm_pd (by simpa using h.cd z ht hx) _).trans (h.bound z ht hx)

theorem Tight.slice (h : Tight n T R u A) {a} (ha : a ∈ T) :
    Tight n univ R (fun _ => u a) A := by
  let L : V 4 →L[ℝ] V 4 := (txCLE 3).toContinuousLinearMap.comp
    (ContinuousLinearMap.prod 0 (spCLM 3))
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun z => ?_
    change ‖tx 0 (sp z)‖ ≤ _
    rw [norm_tx, norm_zero, one_mul]
    exact max_le (norm_nonneg z) (norm_sp_le z)
  have e (z : V 4) : L z + tx a 0 = tx a (sp z) := by
    change tx 0 (sp z) + _ = _
    rw [← tx_add, zero_add, add_zero]
  let g := fun y => u.uncurry (y + tx a 0)
  have hc z (hz : rad (sp z) ≤ R) : ContDiffAt ℝ n g (L z) :=
    (h.cd _ (by rw [e]; exact ha) (by simp [e, hz])).comp _ (contDiffAt_id.add contDiffAt_const)
  have he : Ground.uncurry (fun _ => u a) = g ∘ L := by ext; simp only [Function.comp_apply, g, e, uncurry_tx]; rfl
  refine ⟨h.nn, fun z _ hx => he.symm ▸ (hc z hx).comp z L.contDiff.contDiffAt, fun z _ hx => ?_⟩
  rw [he]
  refine (jnorm_comp_clm L (hc z hx)).trans ?_
  rw [max_eq_left hL, one_pow, one_mul, jnorm_add_right]
  exact h.bound _ (by rw [e]; exact ha) (by simp [e, hx])

/-! ### Preparing a stencil input -/

def center (x : V 3) := x + grid (exists_grid_cube x).choose

theorem center_unique (x : V 3) (k) (h : rad (x + grid k) < 1/2) :
    center x = x + grid k := by
  by_cases he : (exists_grid_cube x).choose = k
  · exact he ▸ rfl
  · have hn := one_le_norm_grid (sub_ne_zero.mpr he)
    rw [grid_sub, ← add_sub_add_left_eq_sub _ _ x] at hn
    refine False.elim ((hn.trans (norm_sub_le ..)).not_gt ?_)
    exact (add_lt_add_of_le_of_lt (mem_cube.mp (exists_grid_cube x).choose_spec)
      ((norm_le_rad _).trans_lt h)).trans_le (by norm_num)

theorem center_self {x : V 3} (h : rad x < 1/2) : center x = x := by
  simpa using center_unique x 0 (by simpa using h)

def copiesOf (u : Ground E) : Ground E :=
  fun t x => u t (center x)

omit [NormedSpace ℝ E] in
theorem copies_per (hi : R < 1/2) :
    Ground.Per (fun t => (ball R).indicator (copiesOf u t)) T := by
  intro t _ x k
  dsimp only
  have eq : x + grid k ∈ ball R ↔ x ∈ ball R := add_grid_mem_copies x k
  by_cases hx : x ∈ ball R
  · rw [indicator_of_mem hx, indicator_of_mem (eq.mpr hx)]
    obtain ⟨l,hl⟩ := hx
    have hl' := (show rad (x + grid l) < R from hl).trans hi
    have e : x + grid k + grid (l-k) = x + grid l := by rw [grid_sub]; abel
    unfold copiesOf
    rw [center_unique _ l hl', center_unique _ (l-k) (by rwa [e]), e]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt eq.mp hx)]

theorem copies_iso (hi : R < 1/2) (hu : Tight n T R u A) (hT : Span T)
    (ho : IsOpen K) (hc : Convex ℝ K) (hk : K ⊆ ball R) :
    IsoOn n T K (copiesOf u) A := by
  have h z (hz : z ∈ slabOn T K) : ContDiffAt ℝ n (copiesOf u).uncurry z ∧
      jnorm n (copiesOf u).uncurry z ≤ A := by
    obtain ⟨k, hx : rad (sp z + grid k) < R⟩ := hk hz.2
    have ht : (z + tx 0 (grid k)) 0 ∈ T := by simpa using hz.1
    have hr : rad (sp (z + tx 0 (grid k))) ≤ R := by simpa [sp_add] using hx.le
    have e : (copiesOf u).uncurry =ᶠ[𝓝 z] fun y => u.uncurry (y + tx 0 (grid k)) := by
      filter_upwards [((continuous_rad.comp (continuous_sp.add continuous_const)).continuousAt.eventually
        (gt_mem_nhds (hx.trans hi)))] with y hy
      simp [copiesOf, uncurry, center_unique _ k hy, sp_add]
    rw [jnorm_congr e, jnorm_add_right]
    refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ e, hu.bound _ ht hr⟩
    exact (hu.cd _ ht hr).comp z (contDiffAt_id.add contDiffAt_const)
  exact (IsoOn_jnorm_iff hT ho hc fun _ ht _ hx => (h _ ⟨ht, by simpa using hx⟩).1).mpr
    ⟨hu.nn, fun _ hz => (h _ hz).2⟩

/-- The two radii, or anywhere in between. -/
def Radius (R : ℝ) := R ∈ Icc (0.1324 : ℝ) 0.133

theorem Radius.pos (h : Radius R) : 0 < R := lt_of_lt_of_le (by norm_num) h.1

theorem lift [PanelAPI] [RegAPI] [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ {T R A} {u : Ground E}, Span T → Radius R → Tight 50 T R u A →
      ∃ v, WS 32 0 T v (C * A) ∧ ContinuousOn v T ∧ ∀ t ∈ T, EqOn (v t) (u t) (ring R) := by
  obtain ⟨C,hC,h⟩ := Tri_extendPhys_intrinsic (E := E) ballStencil 40
  refine ⟨C,hC, fun {T R A u} hT hr hu => ?_⟩
  have hi : R < 1/2 := hr.2.trans_lt (by norm_num)
  obtain ⟨hv, he⟩ := h (PanelAPI.forBall.2 R
    ⟨le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩)
    (copies_per hi) (fun _ => copies_iso hi hu hT)
  have hw := Tri_ws hv (s' := 32) (by norm_num) (Nat.zero_le _)
  obtain ⟨_,_,hi'⟩ := Tri_iso (E := E) 40
  obtain ⟨_,he',hc⟩ := Iso_class_rep (k := 39) (hi' (Tri_of_le hv (by norm_num) le_rfl)) hT
  refine ⟨_, hw, (continuousOn_pi.mpr (fun x _ ht =>
      (hc.time ht x).continuousAt.continuousWithinAt)).congr he'.symm,
    fun t ht => EqOn.of_subset_closure ?_
      (WS_apply hw ht).continuous.continuousOn ?_
      (fun x hx => (show rad x < R from hx).le : {x | rad x < R} ⊆ ring R) (closure_rad_lt hr.pos).ge⟩
  · intro x hx
    refine (he t ht (subset_copies _ hx)).trans ?_
    rw [copiesOf, center_self (lt_trans hx hi)]
  · intro x hx
    have c := (hu.cd (tx t x) ht (by simpa [ring] using hx)).continuousAt
    simpa only [Function.comp_def, uncurry_tx, id_eq] using (c.comp (continuousAt_const.tx continuousAt_id)).continuousWithinAt

variable {I : Type} [Fintype I]

theorem lift_slice [PanelAPI] [RegAPI] [StateAPI] :
    ∃ C > 0, ∀ {a R A} {u : Ground (I → ℝ)}, Radius R → Tight 51 {a} R u A →
      ∃ x, shopI.state 32 a x (C * A) ∧
        EqOn x.1 (u a) {y | rad y < R} ∧ EqOn x.2 (u.dt a) {y | rad y < R} := by
  obtain ⟨C,hC,h⟩ := lift (E := I → ℝ)
  obtain ⟨D,hD,hd⟩ := StateAPI.cut_bound I shopI.st 32
  refine ⟨D*C,mul_pos hD hC, fun {a R A u} hr hu => ?_⟩
  obtain ⟨g, hg, -, eg⟩ := h .univ hr ((hu.of_le (by decide)).slice rfl)
  obtain ⟨f, hf, -, ef⟩ := h .univ hr (hu.dt.slice rfl)
  have hv : Phase.gauge 32 (g a, f a) (C * A) :=
    ⟨WS_apply hg (mem_univ a), WS_apply (WS_of_le hf (by norm_num) le_rfl) (mem_univ a)⟩
  have hc := PanelAPI.goodI
  let x := shopI.cutPair (g a, f a)
  have hx : (shopI.state 32 a).mem x := hc.cutPair_mem (by norm_num) ⟨_, hv⟩ a
  have hv' := Phase.gauge_mem_of_le ⟨_, hv⟩ (show (20 : ℝ) ≤ 32 by norm_num)
  have e := (StateAPI.cut_congr hc
    (Phase.gauge_mem_of_le (Shop.state_mem.mp hx).2 (by norm_num)) hv').mp
      (Shop.cutPair_of_state hx)
  have out y (hy : rad y < R) : y ∈ shopI.out :=
    mem_ball.mpr ((torRad_le y).trans_lt (hy.trans_le hr.2))
  rw [mul_assoc]
  refine ⟨x, ⟨(Shop.state_mem.mp hx).1, hd hc rfl hv' hv⟩, fun y hy =>
    (e.1 (out y hy)).trans (eg a trivial (show rad y < R from hy).le),
    fun y hy => (e.2 (out y hy)).trans (ef a trivial (show rad y < R from hy).le)⟩

theorem same_jet {a} {v : Ground E} (hr : Radius R)
    (hu : Tight 51 {a} R u A) (ha : a ∈ T) (hv : v.Class 1 T)
    (hx : EqOn (v a) (u a) {y | rad y < R})
    (hy : EqOn (v.dt a) (u.dt a) {y | rad y < R}) :
    EqOn (u.j1 a) (v.j1 a) (ring R) := by
  have hl : {y | rad y < R} ⊆ ring R := fun y h => (show rad y < R from h).le
  have hc : u.ClassOn 1 {a} (ring R) := fun t ht x hx =>
    (hu.of_le (by decide)).cd _ ht (by simpa [ring] using hx)
  symm
  refine EqOn.of_subset_closure ?_ ((hv.j1 (k := 0)).space ha).continuous.continuousOn ?_
    hl (closure_rad_lt hr.pos).ge
  · intro x hx'
    refine Prod.ext (hx hx') (funext fun i => ?_)
    rw [hv.grad ha, hc.grad rfl (hl hx')]
    cases i using Fin.cases with
    | zero => rw [derivSlice_zero, derivSlice_zero]; exact hy hx'
    | succ i =>
      rw [derivSlice_succ, derivSlice_succ]
      exact (hx.eventuallyEq_of_mem (continuous_rad.continuousAt.eventually (gt_mem_nhds hx'))).pd_eq
  · intro x hx'
    have c : ContinuousAt u.j1.uncurry (tx a x) := by
      rw [uncurry_j1]
      exact (WJ.j1_cd (hc a rfl x hx') (m := 0) (by norm_num)).continuousAt
    simpa only [Function.comp_def, uncurry_tx, id_eq] using (c.comp (continuousAt_const.tx continuousAt_id)).continuousWithinAt

theorem phase_est [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ {T A} {u : Ground E}, u.Class 1 T → ∀ t ∈ T,
      Phase.gauge 32 (u.pair t) A → ∀ x, ‖u.j1 t x‖ ≤ C * A := by
  refine ⟨_, jetEmbedC_pos 3 0 (32-1), fun {T A v} hv t ht hp x => ?_⟩
  have e {f : V 3 → E} (h : TorBall (sob (32-1)) f A) :=
    (norm_le_jnorm 0 f x).trans (h.jnorm_le (by norm_num) _)
  rw [Prod.norm_def]
  refine max_le (e (TorBall.wmono hp.1 (Phase.sob_mono (by norm_num))))
    ((pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (e hp.2))).mpr fun i => ?_)
  rw [hv.grad ht]
  cases i using Fin.cases with
  | zero => rw [derivSlice_zero]; exact e hp.2
  | succ i =>
    rw [derivSlice_succ]
    exact e (TorBall.pd_lower hp.1 (hv.space ht) i)

open Branching.WJ SmoothBranching.WJ
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Carrier on a slab -/

def coneMet (c : Ground (LC I ℝ)) (z : V 4) : Mat 4 4 :=
  (c.uncurry z).a⁻¹

structure Domain (c : Ground (LC I ℝ)) (d : Delay I) (H : Set (V 4)) : Prop where
  closed : IsClosed H
  sub : H ⊆ sp ⁻¹' ki
  past : ∀ z ∈ H, PDE.PastStep (coneMet c) H z
  sensors (i : ℕ) : footprint (d.sensor i) ⊆ H

def box (H : Set (V 4)) (a b : ℝ) :=
  H ∩ {z | z 0 ∈ Icc a b}

theorem Domain.compare [PDE.FinitePropagation]
    {c : Ground (LC I ℝ)} {d : Delay I} {H} (h : Domain c d H)
    (hc : ∀ z ∈ H, ContDiffAt ℝ 1 c.uncurry z) (hg : ∀ z ∈ H, (c.uncurry z).good)
    (hd : d.count ≠ 0 → 0 < d.span ∧ ∃ p > 0, d.Timed p)
    {a b : ℝ} (ha : d.Aligned a)
    {w v : Ground (I → ℝ)}
    (hw : ∀ z ∈ box H a b, ContDiffAt ℝ 2 w.uncurry z)
    (hv : ∀ z ∈ box H a b, ContDiffAt ℝ 2 v.uncurry z)
    (he : EqOn (d.plus c w).uncurry (d.plus c v).uncurry (box H a b))
    (hi : ∀ z ∈ H, z 0 = a → w.j1.uncurry z = v.j1.uncurry z) :
    EqOn w.j1.uncurry v.j1.uncurry (box H a b) := by
  refine d.unique (B := {z | z 0 = a}) ?_ (fun _ hz => hg _ hz.1)
    (fun _ hz => (hc _ hz.1).continuousAt.continuousWithinAt)
    (fun _ hz => (hc _ hz.1).fst.matrix_inv (hg _ hz.1).1.det_ne)
    (fun g => (hd g).2) ?_ hw hv ?_ he (fun _ hz => hi _ hz.1.1 hz.2)
  · refine (((isCompact_Icc : IsCompact (Icc a b)).prod isCompact_ki).image (txCLE 3).continuous).of_isClosed_subset
      (h.closed.inter (isClosed_Icc.preimage (continuous_apply _))) ?_
    exact fun z hz => ⟨(z 0, sp z), ⟨hz.2, h.sub hz.1⟩, by change tx _ _ = z; simp⟩
  · intro z hz i hi' hn t ht x hx hx'
    have hp := ((Nat.zero_le _).trans_lt hi').ne'
    obtain ⟨hs, _, hp', ht'⟩ := hd hp
    obtain ⟨m, hm⟩ := ha hp
    exact ⟨h.sensors i (tx_mem_footprint hx hx'),
      (ht'.sender i).first hp' (hm.symm ▸ Listens.Icc hs m b) hz.2 hn ht⟩
  · intro z hz
    refine (lt_or_eq_of_le hz.2.1).imp (fun hz' => (h.past z hz.1).inter ?_) Eq.symm
    intro u hu _
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (div_pos (sub_pos.mpr hz') hu))] with t ht ht'
    exact ⟨le_sub_comm.mp ((lt_div_iff₀ hu).mp ht').le,
      (sub_le_self _ (mul_nonneg (le_of_lt ht) hu.le)).trans hz.2.2⟩

/-! ## Main estimate -/

def Estimate (l : Machine I) (P β C : ℝ) : Prop :=
  ∀ {H}, Domain l.lc l.delay H → ∀ {R}, Radius R → H ⊆ sp ⁻¹' ring R →
  ∀ {m : ℤ} {t}, m * P < t →
  ∀ {w f : Ground (I → ℝ)} {A B},
    (∀ z ∈ box H (m * P) t, ContDiffAt ℝ 2 w.uncurry z) →
    EqOn (l.raw w).uncurry f.uncurry (box H (m * P) t) →
    Tight 51 {m * P} R w A → Tight 50 (Icc (m * P) t) R f B →
    ∀ x, tx t x ∈ H →
      ‖w.j1 t x‖ ≤ C * (A * Real.exp (β * (t - m * P)) + B)

variable [PDE.FinitePropagation] [RunAPI] [RegAPI] [PanelAPI] [GridAPI] [StateAPI]

theorem estimate (P D : ℝ) {β : ℝ} (hβ : β < -2) :
    ∃ C > 0, ∀ {l : Machine I} {r : ℝ}, Service l shopI r →
      l.Grid shopI P 32 univ β D → Estimate l P β C := by
  obtain ⟨F,F0,hF⟩ := lift (E := I → ℝ)
  obtain ⟨G,G0,hG⟩ := lift_slice (I := I)
  obtain ⟨J,J0,hJ⟩ := phase_est (E := I → ℝ)
  let Z := Machine.toll P β D
  have Z0 : 0 < Z := by unfold Z Machine.toll; positivity
  refine ⟨J * (Z * max G F), by positivity,
    fun {l r} hl hg {H} h {R} hr hs {m t} ht {w f A B} hw he hA hB x hx => ?_⟩
  -- lift both
  let S := Icc (m*P) t
  have left : (m:ℝ)*P ∈ S := left_mem_Icc.mpr ht.le
  have right : t ∈ S := right_mem_Icc.mpr ht.le
  obtain ⟨g,hg',hc,hf⟩ := hF (Span.Icc ht) hr hB
  have force : shopI.force 32 S g (F*B) :=
    ⟨fun _ _ _ hy => hy.elim, hc, WS_of_le hg' (by norm_num) le_rfl⟩
  obtain ⟨y,hy,hy0,hy1⟩ := hG hr hA
  -- solve
  have ha := hg.aligned.int_mul m
  obtain ⟨v,hv,hvy⟩ : ∃ v, l.Sol shopI 20 S g v ∧ v.pair (m*P) = y :=
    ⟨_, (hl.ready.mono (subset_univ S)).solve ht ha
      ⟨_,Shop.state_of_le hy (by norm_num)⟩ ⟨_,Shop.force_of_le force (by norm_num)⟩⟩
  have ic : EqOn (w.j1 (m*P)) (v.j1 (m*P)) (ring R) := by
    rw [← hvy] at hy0 hy1
    exact same_jet hr hA left hv.class_one hy0 hy1
  -- compare
  have jet : EqOn w.j1.uncurry v.j1.uncurry (box H (m*P) t) := by
    obtain ⟨_,hlc⟩ := Cake_mem_iso hl.lc
    refine h.compare (fun _ _ => (((Iso_class (k := 200009) hlc isOpen_univ).of_le
      (by decide)).at (mem_univ _)))
      (fun _ _ => hl.layout.good ..) hl.layout.schedule ha hw (fun _ hz => hv.smooth.at hz.2)
      (fun z hz => ?_) (fun z hz he' => ?_)
    · have hv' := hl.eq_closure (Delay.window_Icc ha) hv.smooth hv.eqn hz.2
        (WS_apply hg' hz.2).continuous (staticI.subset (h.sub hz.1))
      have e := he hz
      unfold uncurry at e
      rw [hl.raw] at hv' e
      exact e.trans (hv'.trans (hf _ hz.2 (hs hz.1))).symm
    · unfold uncurry
      rw [he']
      exact ic (hs hz)
  rw [← uncurry_tx w.j1, jet (show tx t x ∈ box _ _ _ from ⟨hx, right⟩), uncurry_tx]
  -- apply grid weights
  have bp : Phase.gauge 32 (v.pair t)
      (Z * (Real.exp (β*(t-m*P)) * (G*A) + F*B*Real.exp (0*t)/(0-β))) := by
    obtain ⟨j,hj⟩ := exists_int_ge (t/P)
    apply GridAPI.weigh_exp hg (subset_univ _) ht.le ((div_le_iff₀ hg.period).mp hj)
      hv (hvy.symm ▸ hy.2) _ (by linarith)
    · intro t ht'
      simpa using WS_apply (Shop.forceBall force).ws ht'
    · rw [max_eq_left (by norm_num : (20:ℝ) ≤ 32)]
      exact ⟨_,Shop.force_erase force⟩
  rw [zero_mul, Real.exp_zero, mul_one] at bp
  refine (hJ hv.class_one _ right bp _).trans ?_
  rw [mul_assoc J, mul_assoc Z, mul_add (max G F)]
  apply mul_le_mul_of_nonneg_left _ J0.le
  apply mul_le_mul_of_nonneg_left _ Z0.le
  apply add_le_add
  · rw [← mul_assoc (max G F), mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hA.nn) (Real.exp_pos _).le
  · exact (div_le_self (mul_nonneg F0.le hB.nn) (by linarith only [hβ])).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hB.nn)

end Raid

open Raid Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ## Returning to the auxiliary equations

We need to switch between two notions of past set (differing by
the conformal factor in the wave equation).
-/

variable {u : Ground G} {H : Set (V 4)}

theorem conformal {z} (hg : Reduced.Good (u.uncurry z)) :
    ∃ c : ℝ, 0 < c ∧ (Reduced.psym (u.uncurry z))⁻¹ = c • met u z := by
  have hs : Sliced (met u z) := (Reduced.sliced_decode _).mpr hg
  refine ⟨_, neg_pos.mpr hs.inv_neg, ?_⟩
  rw [Reduced.psym_decode, mat_inv_real_smul, inv_inv]
  exact congrArg _ (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne))

theorem psym_past {I : Type} {c : Ground (LC I ℝ)} {z}
    (ha : (c.uncurry z).a = Reduced.psym (u.uncurry z))
    (hg : Reduced.Good (u.uncurry z))
    (hp : PDE.PastStep (met u) H z) :
    PDE.PastStep (coneMet c) H z := by
  obtain ⟨m, hm, e⟩ := conformal hg
  intro v hv h
  refine hp v hv ?_
  rw [coneMet, ha, e, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact neg_of_mul_neg_right h hm.le

theorem ring_past [PanelAPI] (hg : ∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))
    (hp : u.Per univ) (ho : Outflow (met u) (Icc 0.112 0.133)) {R} (hr : Radius R) :
    ∀ z ∈ sp ⁻¹' ring R, PDE.PastStep (met u) (sp ⁻¹' ring R) z := by
  have hi := hr.2.trans_lt (by norm_num : (0.133:ℝ) < 1/2)
  have h : Shop.Past (met u) univ (fun _ => ball R) :=
    PanelAPI.past_ball hr.pos hi
      (fun t x k => by simp only [met, uncurry_tx, hp _ trivial x k])
      ⟨fun _ e => (Reduced.sliced_decode _).mpr (hg _ ((le_of_eq (mem_singleton_iff.mp e)).trans hr.2)),
        fun _ e => by
          rw [one_smul]; exact ho _ ((mem_singleton_iff.mp e).symm ▸
            (show R ∈ Icc _ _ from ⟨le_trans (by norm_num) hr.1,hr.2⟩))⟩
  intro z hz
  have e {x} := mem_closure_ball (x := x) hr.pos hi
  refine ((h.step z (e.mpr ((torRad_le _).trans hz)) trivial).inter
    (PDE.PastStep.of_mem_nhds ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds (show rad (sp z) < _ from lt_of_le_of_lt hz hi))))).mono ?_
  exact fun _ hy => (torRad_eq (mem_cube_of_rad (le_of_lt hy.2))).ge.trans (e.mp hy.1)

variable [ClipAPI] {s : Scene} {γ : ℕ} {a : Aux} {P C β : ℝ}

theorem Harbor.domain (h : Harbor s γ u ki shopI)
    (hc : IsClosed H) (hs : H ⊆ sp ⁻¹' ki) (hp : ∀ z ∈ H, PDE.PastStep (met u) H z)
    (hr : s.setup.sensors ⊆ H) (a : Aux) :
    Domain (s.auxMach γ a u).lc (s.auxMach γ a u).delay H := by
  refine ⟨hc, hs, fun z hz =>
    psym_past ?_ (ClipAPI.safe_good (h.ready _ _ (hs hz))) (hp z hz),
    fun _ => a.sensors.trans hr⟩
  unfold uncurry
  rw [h.ready.windLC h.sensors a _ (hs hz)]
  cases a <;> rfl

theorem blackout_at (h : Harbor s γ u ki shopI) (hP : 0 < P)
    (hβ : β < -2) (hsiege : Estimate (s.auxMach γ a u) P β C)
    (hc : IsClosed H) (hs : H ⊆ sp ⁻¹' ki)
    (hp : ∀ z ∈ H, PDE.PastStep (met u) H z) (hr : s.setup.sensors ⊆ H)
    (w : Ground X) (hw : ∀ z ∈ H, ContDiffAt ℝ 2 w.uncurry z)
    (he : ∀ z ∈ H, (s.aux a u w).uncurry z = 0)
    (hcd : ∀ m : ℤ, m ≤ 0 → ∀ x ∈ ki, ContDiffAt ℝ 100 w.uncurry (tx (m * P) x))
    (hg : GridRate P 100 w) :
    ∀ z ∈ H, w.j1.uncurry z = 0 := by
  intro z hz
  obtain ⟨B,hB⟩ := hg
  have ht : Tendsto (fun m : ℤ => (m:ℝ) * P) atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hP
  have ht' : Tendsto (fun m : ℤ => C * (B * Real.exp
      ((-2-β) * (m * P) + β * z 0))) atBot (𝓝 0) := by
    have he' := Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ (β * z 0) (ht.const_mul_atBot (sub_pos.mpr hβ)))
    simpa using (he'.const_mul B).const_mul C
  refine norm_le_zero_iff.mp (ge_of_tendsto ht' ?_)
  filter_upwards [eventually_le_atBot 0, ht.eventually (eventually_lt_atBot (z 0))] with m hm htm
  have h0 : Tight 50 (Icc (m * P) (z 0)) 0.133 (0 : Ground X) 0 :=
    ⟨le_rfl, fun _ _ _ => contDiffAt_const, fun _ _ _ =>
      jnorm_zero_fun.le⟩
  have hi : Tight 100 {m*P} 0.133 w (B * Real.exp (-2*(m*P))) := by
    refine ⟨(jnorm_nonneg ..).trans (hB m hm _ (hs hz)),
      fun y hy hx => ?_, fun y hy hx => ?_⟩
    · simpa [← mem_singleton_iff.mp hy] using hcd m hm _ hx
    · simpa [← mem_singleton_iff.mp hy] using hB m hm _ hx
  refine (hsiege (f := 0) (h.domain hc hs hp hr a) ⟨by norm_num,le_rfl⟩ hs htm
    (fun _ hy => hw _ hy.1) (fun _ hy =>
      (h.ready.windRaw h.sensors _ _ _ (hs hy.1)).trans (he _ hy.1))
      (hi.of_le (by decide)) h0 (sp z) (by simpa using hz)).trans_eq ?_
  rw [add_zero, mul_assoc B, ← Real.exp_add]
  ring_nf

omit [ClipAPI] in
theorem act_cd {I : Type} [Fintype I] {d : Delay I} {z : V 4} {n : ℕ∞ω}
    (hs : 0 < d.span) {p} (hp : 0 < p) (hd : d.Timed p)
    (hc : ∀ i, ContDiffAt ℝ n (d.sender i).uncurry z)
    (w : Ground (I → ℝ)) :
    ContDiffAt ℝ n (d.act w).uncurry z := by
  unfold Delay.act
  rw [push_eq_sum]
  unfold uncurry
  simp_rw [Finset.sum_apply]
  apply ContDiffAt.sum
  intro i hi
  refine ContDiffAt.congr_of_eventuallyEq ?_ ((hd.sender i).poke_germ hs hp)
  exact (hc i).const_smul (d.readings w (slabNo d.span (z 0)) i)

omit [ClipAPI] in
theorem aux_cd (ht : s.setup.Tempo) (hq : s.setup.Smooth 101)
    {z} (he : ContDiffAt ℝ 100 (s.env u).uncurry z)
    (hu : ContDiffAt ℝ 101 u.uncurry z) (hg : Reduced.Good (u.uncurry z))
    {w} (hw : ContDiffAt ℝ 102 (Ground.uncurry w) z) (a : Aux) :
    ContDiffAt ℝ 100 (s.aux a u w).uncurry z := by
  have hc : ContDiffAt ℝ 100 (s.auxState u).uncurry z := by
    refine he.prodMk (show ContDiffAt ℝ 100 u.j1.uncurry z from ?_)
    rw [uncurry_j1]; exact j1_cd hu (by norm_num)
  have hj : ContDiffAt ℝ 100 w.j2.uncurry z := by rw [uncurry_j2]; exact j2_cd hw (by norm_num)
  obtain ⟨hs,p,hp,hd⟩ := ht
  have ha : (s.auxDelay a u).Timed p := a.delay_timed hd hs hp
  refine ((LC.resid_cd (n := 100)).contDiffAt.comp z ((a.wave_cd hc hg).prodMk hj)).add
    (act_cd hs hp ha (fun i => ?_) w)
  cases a
  · refine Aux.cSend_cd hc hg (show ContDiffAt ℝ 100 (s.setup.sendC i).j1.uncurry z from ?_)
    rw [uncurry_j1]; exact j1_cd (hq.sendC i).cd.contDiffAt (by norm_num)
  · exact Aux.xSend_cd hc hg ((hq.sendX i).cd.contDiffAt.of_le (by norm_num))

omit [ClipAPI] in
theorem normal_cd (a : Aux) {g} (hg : Reduced.Good g) {n : ℕ∞ω} :
    ContDiffAt ℝ n a.normal g := by
  cases a
  · exact Reduced.normC_cd contDiffAt_id hg
  · exact Reduced.normX_cd contDiffAt_id hg

def unscale (γ : ℕ) (a : Aux) (g : G) : X →L[ℝ] X :=
  mulVecB (a.normal (clipValue γ g))⁻¹

theorem unscale_cd (γ : ℕ) (a : Aux) : ContDiff ℝ ∞ (unscale γ a) :=
  contDiff_iff_contDiffAt.mpr fun g =>
    let h := ClipAPI.clips γ
    (mulVecB (m := Fin 4) (n := Fin 4)).contDiff.contDiffAt.comp g
      (((normal_cd a (h.good g)).comp g h.cd.contDiffAt).matrix_inv (a.normal_det (h.good g)))

def Repair (γ : ℕ) (a : Aux) (D F : ℝ) : Prop :=
    ∀ {T : Set ℝ} {R ε} {u : Ground G} {f : Ground X},
      T.Nonempty → Radius R → Tight 100 T R u D → Ready γ ki u →
      (∀ z : V 4, z 0 ∈ T → rad (sp z) ≤ R → ContDiffAt ℝ 100 f.uncurry z) →
      ((∀ z : V 4, z 0 ∈ T → rad (sp z) ≤ R → jnorm 100 f.uncurry z ≤ ε) ∨
        (∀ z : V 4, z 0 ∈ T → rad (sp z) ≤ R → jnorm 100 (a.N u f).uncurry z ≤ ε)) →
      ∃ g : Ground X, Tight 100 T R g (F * ε) ∧
        ∀ z : V 4, z 0 ∈ T → rad (sp z) ≤ R → f.uncurry z = g.uncurry z

theorem repair_force (γ : ℕ) (a : Aux) (D : ℝ) :
    ∃ F ≥ (1 : ℝ), Repair γ a D F := by
  have hc := (unscale_cd γ a).of_le (show (↑(100:ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B,B0,hB⟩ := Track.comp_bound hc D
  let F := max 1 (2^100 * B)
  have h1 : 1 ≤ F := le_max_left ..
  refine ⟨F,h1,fun {T R ε u f} hT hr hu hd hf he => ?_⟩
  obtain ⟨t,ht⟩ := hT
  have ht' : (tx t 0 : V 4) 0 ∈ T := ht
  have hr' : rad (sp (tx t 0 : V 4)) ≤ R := by simpa using hr.pos.le
  rcases he with he | he
  · have h0 := (jnorm_nonneg ..).trans (he _ ht' hr')
    exact ⟨f, ⟨mul_nonneg (zero_le_one.trans h1) h0, hf,
      fun _ hz hx => (he _ hz hx).trans (le_mul_of_one_le_left h0 h1)⟩, fun _ _ _ => rfl⟩
  · have h0 := (jnorm_nonneg ..).trans (he _ ht' hr')
    have good z (hx : rad (sp z) ≤ R) : Reduced.Good (u.uncurry z) :=
      ClipAPI.safe_good (hd _ _ (hx.trans hr.2))
    have hn z hz hx : ContDiffAt ℝ 100 (a.N u f).uncurry z :=
      ((normal_cd a (good z hx)).comp z (hu.cd z hz hx)).matrix_mulVec (hf z hz hx)
    refine ⟨(fun t x => unscale γ a (u t x) (a.N u f t x)),
      ⟨mul_nonneg (zero_le_one.trans h1) h0,
        fun z hz hx => (hc.contDiffAt.comp z (hu.cd z hz hx)).clm_apply (hn z hz hx),
        fun z hz hx => ?_⟩, fun z _ hx => ?_⟩
    · refine (jnorm_clm_apply (hc.contDiffAt.comp z (hu.cd z hz hx)) (hn z hz hx)).trans ?_
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (hB (hu.cd z hz hx) (hu.bound z hz hx))
        (by positivity)).trans (le_max_right ..))
        (he _ hz hx) (jnorm_nonneg ..) (zero_le_one.trans h1)
    · simp only [uncurry, unscale]
      rw [(ClipAPI.clips γ).eq _ (hd _ _ (hx.trans hr.2))]
      exact (a.invN_N (good z hx) f).symm

/-! ## Robustness -/

/-- A finite budget certificate at one equation. -/
def Certificate (a : Aux) (γ : ℕ) (s : Scene) (u : Ground G) (P D C β : ℝ) : Prop :=
  ∃ M > 0, ∃ b ≤ β, Estimate (s.auxMach γ a u) P b M ∧
    ∃ F ≥ (1 : ℝ), M * F ≤ C ∧ Repair γ a D F

variable [PanelAPI]

theorem kick_local (h : Harbor s γ u ki shopI)
    (ht : s.setup.Tempo) (hq : s.setup.Smooth 101)
    (he : ContDiff ℝ 100 (s.env u).uncurry) {D}
    (hu : Iso 102 univ u D) (hp : u.Per univ)
    (ho : Outflow (met u) (Icc 0.112 0.133))
    (hr : s.setup.sensors ⊆ sp ⁻¹' ring 0.1324)
    (hc : ∀ a, Certificate a γ s u P D C β) :
    s.Kick u P C β := by
  intro a w R hr' m t B ε hl hw hB he' x hx
  have hR : Radius R := by rcases hr' with rfl|rfl <;> constructor <;> norm_num
  let T := Icc (m*P) t
  have ht' : (m:ℝ)*P ∈ T := left_mem_Icc.mpr hl.le
  have hs : sp ⁻¹' ring R ⊆ sp ⁻¹' ki := fun _ hz => le_trans hz hR.2
  have hg z (hz : sp z ∈ ki) : Reduced.Good (u.uncurry z) :=
    ClipAPI.safe_good (h.ready _ _ hz)
  have dom := h.domain
    ((isClosed_le continuous_rad continuous_const).preimage continuous_sp)
    hs (ring_past hg hp ho hR) (fun _ hz => le_trans (hr hz) hR.1) a
  have hB0 := (jnorm_nonneg ..).trans (hB x hx)
  have hi : Tight 100 {m*P} R w B := by
    refine ⟨hB0,
      fun z hz hy => (hw z ((mem_singleton_iff.mp hz).symm ▸ ht') hy).of_le (by norm_num),
      fun z hz hy => ?_⟩
    simpa [← mem_singleton_iff.mp hz] using hB _ hy
  obtain ⟨M,hM,b,hb,hest,F,hF,hC,hf⟩ := hc a
  have hud := Iso_class (k := 101) hu isOpen_univ
  have hu' : Tight 101 T R u D :=
    ⟨hu.1, fun _ _ _ => hud.at (mem_univ _), fun _ _ _ =>
      Iso_jnorm hu isOpen_univ (mem_univ _)⟩
  obtain ⟨g, hB', hge⟩ := hf ⟨_,ht'⟩ hR (hu'.of_le (by decide)) h.ready
    (fun z hz hy => aux_cd ht hq he.contDiffAt (hu'.cd z hz hy)
      (hg z (hs hy)) ((hw z hz hy).of_le (by decide)) a) he'
  refine (hest dom hR Subset.rfl hl
    (fun z hz => (hw z hz.2 hz.1).of_le (by decide))
    (fun _ hz => (h.ready.windRaw h.sensors _ _ _ (hs hz.1)).trans (hge _ hz.2 hz.1))
    (hi.of_le (by decide)) (hB'.of_le (by decide)) x (by simpa [ring] using hx)).trans ?_
  have hε := nonneg_of_mul_nonneg_right hB'.nn (zero_lt_one.trans_le hF)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc M, mul_add F]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hM.le
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hl.le))) hB0)
    (le_mul_of_one_le_left (by positivity) hF)

open scoped ENat

variable {θ : Turf} {k : ℕ∞} {i : Setup}

structure Visitor (i : Setup) (u : Ground G) (δ : ℝ) (s : Scene) (v : Ground G) : Prop where
  same : s.setup = i
  field : Profile 500000 v
  env : Profile 500000 (s.env v)
  field_close : ∀ z, jnorm 500000 (Ground.uncurry (v - u)) z ≤ δ
  env_close : ∀ z, jnorm 500000 (Ground.uncurry (s.env v - i.shrink.env u)) z ≤ δ

omit [ClipAPI] [PanelAPI] in
theorem visitor_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : Hy ℝ} (hd : Near (𝓝[>] 0) δ) {u : Ground E} (hu : Profile 500000 u)
    {v : Hy (Ground E)} (hv : Ev (Profile 500000 v))
    (h : Ev (∀ z, jnorm 500000 (Ground.uncurry (v - u)) z ≤ δ)) :
    v - u ≺₀g[Iso 500000 univ] 1 := by
  have ht : Near (𝓝 0) δ := hd.tendsto.mono_right nhdsWithin_le_nhds
  refine ⟨δ, ?_, Budget.little_base.mpr (little_one_iff.mpr (near_zero_iff.mp ht))⟩
  filter_upwards [hv,h,hd.ev self_mem_nhdsWithin] with j hv h hp
  exact (Iso_jnorm_iff .univ (fun _ _ _ => (hv.cd.sub hu.cd).contDiffAt)).mpr
    ⟨le_of_lt hp,fun _ _ => h _⟩

omit [ClipAPI] [PanelAPI] in
theorem Track.congr {E : Type} [NormedAddCommGroup E]
    {u : Ground E} {v v' : Hy (Ground E)} {n} (h : Track P n u v) (hv : Ev (v = v')) :
    Track P n u v' :=
  ⟨h.pos, h.periodic, h.per, h.iso, filter_all _j => (¡hv) ▸ ¡(h.ev_per),
    h.close.congr (hv.mono fun hh => congrArg (· - _) hh)⟩

variable [LabelAPI]

theorem self_env (hi : HallI i u k P) (hk : 1000000 ≤ k)
    (hP : 1 ≤ P) : Profile 500000 (i.shrink.env u) := by
  obtain ⟨γ, hr⟩ := readyI hi
  have hb := boreasI hi hP hr (gap_250 hk)
  rw [← (ClipAPI.match_ready hr hb.sensors).env]
  obtain ⟨⟨_,g⟩,hp⟩ := ((stationI hi).label hP (n := 500002) (by decide)
    (le_trans (by norm_num) hk)).env γ
  exact ⟨contDiff_iff_contDiffAt.mpr (fun _ =>
    (Iso_class (k := 500000) g isOpen_univ).at (mem_univ _)), fun _ => hp _ trivial⟩

theorem self_visitor (hi : HallI i u k P) (hk : 1000000 ≤ k)
    (hP : 1 ≤ P) {δ} (hd : 0 < δ) : Visitor i u δ i.shrink u := by
  refine ⟨rfl, hi.profile.of_le (le_trans (by norm_num) hk),
    self_env hi hk hP, fun z => ?_, fun z => ?_⟩ <;>
    (rw [sub_self]; exact le_trans jnorm_zero_fun.le hd.le)

variable {r : Hy Scene} {v : Hy (Ground G)} {δ : Hy ℝ}

set_option synthInstance.maxSize 2048 in
theorem visitor_weather (hi : HallI i u k P) (hk : 1000000 ≤ k) (hP : 1 ≤ P)
    (hh : Harbor i.shrink γ u ki shopI) (hh' : Ev (Harbor r γ v ki shopI))
    (hd : Near (𝓝[>] 0) δ) (h : Ev (Visitor i u δ r v)) (ht : Track P 500000 u v) :
    Weather P 499998 i.shrink u r v γ := by
  have f := Forecast.refl ((stationI hi).label hP (n := 499998+2) (by decide)
    (le_trans (by norm_num) hk))
  have he := visitor_small hd (self_env hi hk hP) (h.mono Visitor.env) (h.mono Visitor.env_close)
  refine ⟨f.label, h.mono (fun g => g.same.symm ▸ f.label.shape.tempo),
    h.mono (fun g => g.same.symm ▸ (show i.shrink.setup.Keys i from ⟨rfl,rfl,rfl,rfl⟩)),
    Track.prod ?_ (ht.j1 (by norm_num)),
    fun j => (f.wires j).congr (h.mono fun g => congrArg (fun x : Setup => x.wires j) g.same.symm)⟩
  have he0 := (ClipAPI.match_ready hh.ready hh.sensors).env
  have he' : Ev ((clip γ).env r v = r.env v) :=
    hh'.mono fun g => (ClipAPI.match_ready g.ready g.sensors).env
  exact { (f.track_pair γ).fst with
    ev_per := filter_all _j => (¡he').symm ▸ (fun _ _ => (¡h).env.per _)
    close := (he.iso_of_le (by decide)).congr
      (he'.mono fun h => congrArg₂ (· - ·) h.symm he0.symm) }

variable [RegAPI] [RunAPI] [StabilityAPI] [BenchLAS] [Gear.TurnAPI]
  [ThermostatAPI] [Gear.ThermalLaw] [GridAPI] [PDE.FinitePropagation] [StateAPI]

theorem visitor_kick (hi : HallI i u k P) (hk : 1000000 ≤ k)
    (ha : ArmorI θ i u P) (hθ : θ.Valid)
    {cost rate : Hy ℝ} (hd : Near (𝓝[>] 0) δ)
    (hc : Near atTop cost) (hb : Near (𝓝 (-2)) rate)
    (h : Ev (Visitor i u δ r v)) :
    Ev (r.Kick v P cost rate) := by
  obtain ⟨γ,hr⟩ := readyI hi
  have m := mildI ha hθ
  have b := boreasI hi m.one hr (gap_250 hk)
  have hp := zero_lt_one.trans_le m.one
  have hu : Profile (↑(500000:ℕ)) u := hi.profile.of_le (le_trans (by norm_num) hk)
  have ht : Track P 500000 u v :=
    ⟨hp, hi.periodic, fun _ _ => hu.per _, hu.iso hi.periodic hp,
      h.mono (fun g _ _ => g.field.per _),
      visitor_small hd hu (h.mono Visitor.field) (h.mono Visitor.field_close)⟩
  have ho : Ev (Outflow (met v) (Icc 0.112 0.133)) := by
    obtain ⟨ε,he,he'⟩ := PanelAPI.outflow_open isCompact_Icc
      (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
      hu.cd.continuous hp hi.periodic (fun _ _ hx => hi.good _ _ hx.2) hi.out
    have hd' := hd.ev (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he))
    filter_upwards [h,hd'] with j h hd'
    refine he' _ fun t x _ => lt_of_le_of_lt ?_ hd'
    simpa using (norm_le_jnorm ..).trans (h.field_close (tx t x))
  have hr' := (stationI hi).ready_ev isCompact_ki hr ht.close
  have hi' : Ev (r.setup.RightI k P) := h.mono fun g => g.same.symm ▸ hi.setup
  have hh' : Ev (Harbor r γ v ki shopI) :=
    filter_all _j => harborI ¡hi' ¡ho ¡(ht.ev_per) ¡hr'
  have f := visitor_weather hi hk m.one b.toHarbor hh' hd h ht
  obtain ⟨D,_,hD⟩ := Iso_evValid.bound_one.mp (ht.of_le (show 102 ≤ 500000 by decide)).bound
  have cert (a) : Ev (Certificate a γ r v P D cost rate) := by
    obtain ⟨he,q,hq,d,hg⟩ := b.robust m ha.stable hh' (f.similar a (by norm_num))
    have hq : q < -2 := hq.trans (by norm_num)
    obtain ⟨M,hM,hest⟩ := estimate (I := Ix) P d hq
    obtain ⟨F,hF,hf⟩ := repair_force γ a D
    have hc' := hc.ev (eventually_ge_atTop (M*F))
    have hb' := hb.ev (le_mem_nhds hq)
    exact filter_all _j => ⟨M,hM,q,¡hb',hest ¡he ¡hg,F,hF,¡hc',hf⟩
  have hk' : 101 ≤ k := le_trans (by norm_num) hk
  filter_upwards [h,hh',ho,hi',ht.ev_per,hD, cert .c, cert .x]
    with _ h hh ho hi' hp hD hc hx
  exact kick_local hh hi'.shape.tempo (hi'.shape.of_le hk').smooth.setup
    (h.env.cd.of_le (by decide)) hD hp ho
    (fun y hy => (show rad (sp y) < 0.120 from hi'.supp (.inl hy)).le.trans (by norm_num))
    (by rintro (_|_) <;> assumption)

theorem kick (hi : HallI i u k P) (hk : 1000000 ≤ k)
    (ha : ArmorI θ i u P) (hθ : θ.Valid) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ β < (-2 : ℝ),
      i.shrink.Kick u P C β ∧
      ∀ s v, Visitor i u δ s v → s.Kick v P C β := by
  obtain ⟨d,hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨b,hb⟩ := exists_near (𝓝[<] (-2 : ℝ))
  obtain ⟨c,hc⟩ := exists_near (atTop (α := ℝ))
  have he : Ev (∀ s v, Visitor i u d s v → s.Kick v P c b) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr
      (visitor_kick hi hk ha hθ hd hc (hb.tendsto.mono_right nhdsWithin_le_nhds))
  obtain ⟨j, h₁,h₂,h₃,g⟩ := Ev.exists_point ((hd.ev self_mem_nhdsWithin).and
    ((hc.ev (eventually_gt_atTop 0)).and ((hb.ev self_mem_nhdsWithin).and he)))
  exact ⟨_,h₁,_,h₂,_,h₃,g _ _ (self_visitor hi hk (mildI ha hθ).one h₁), g⟩

omit [BenchLAS] in
theorem blackout [He.RenewalAPI]
    (hi : HallI i u k P) (hk : 1000000 ≤ k)
    (ha : ArmorI θ i u P) (hθ : θ.Valid)
    (hc : IsClosed H) (hs : H ⊆ sp ⁻¹' ki)
    (hp : ∀ z ∈ H, PDE.PastStep (met u) H z) (hr : i.sensors ⊆ H)
    (a : Aux) (w : Ground X) (hw : ∀ z ∈ H, ContDiffAt ℝ 2 w.uncurry z)
    (he : ∀ z ∈ H, (i.shrink.aux a u w).uncurry z = 0)
    (hcd : ∀ m : ℤ, m ≤ 0 → ∀ x ∈ ki, ContDiffAt ℝ 100 w.uncurry (tx (m * P) x))
    (hg : GridRate P 100 w) :
    ∀ z ∈ H, w.j1.uncurry z = 0 := by
  obtain ⟨_,hr'⟩ := readyI hi
  have m := mildI ha hθ
  have b := boreasI hi m.one hr' (gap_250 hk)
  obtain ⟨β,hb,D,hD⟩ := (b.powerful32 a m ha.stable).grid
  have hb : β < -2 := hb.trans (by norm_num)
  obtain ⟨_,_,gest⟩ := estimate (I := Ix) P D hb
  exact blackout_at b.toHarbor hD.period hb (gest (b.service _) hD) hc hs hp hr w hw he hcd hg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB
