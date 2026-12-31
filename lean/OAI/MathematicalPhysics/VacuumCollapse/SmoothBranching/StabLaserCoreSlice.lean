module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Torus localization and slice bounds

Periodic $L^p$ gauge bounds on a cube transplant to any bounded region.
We give some slab and slice tools to apply local energy estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open _root_.Set _root_.Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Stab.Laser.Core

theorem lattice_cover {n : ℕ} {K : Set (V n)} (h : IsCompact K) (c : V n) :
    ∃ F : Finset (Λ n), ∀ x ∈ K, ∃ k ∈ F, x + grid k ∈ Icc c (c+1) := by
  have g (i : Fin n) := h.image (f := fun x => c i - x i) (by fun_prop)
  choose l hl using fun i => (g i).bddBelow
  choose r hr using fun i => (g i).bddAbove
  let fin := Set.Finite.pi' fun i => finite_Icc ⌈l i⌉ ⌈r i⌉
  refine ⟨fin.toFinset, fun x hx => ⟨fun i => ⌈c i - x i⌉, fin.mem_toFinset.mpr fun i =>
    ⟨Int.ceil_mono (hl i ⟨x,hx,rfl⟩),Int.ceil_mono (hr i ⟨x,hx,rfl⟩)⟩, ?_, ?_⟩⟩
  · intro i
    exact sub_le_iff_le_add'.mp (Int.le_ceil _)
  · intro i
    change x i + ↑⌈c i - x i⌉ ≤ c i + 1
    linarith [Int.ceil_lt_add_one (c i - x i)]

end Stab.Laser.Core

namespace Ultra.GBound
open Stab.Laser Stab.Laser.Core

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b] {p : OneTwo}
  {n : ℕ} {E : Type*} [NormedAddCommGroup E] {M : Hy ℝ}

include rel

theorem llattice {α : Type*} [MeasurableSpace α] {μ : Hy (Measure α)}
    {f : Hy (α → E)} (π : α → V n) (hp : Measurable π) {c : V n}
    (hf : GBound R (L p (μ.restrict (π ⁻¹' Icc c (c+1)))) f M)
    (h : ∀ k : Λ n, ∃ τ : α → α,
      Ev (MeasurePreserving τ μ μ) ∧ (∀ x, π (τ x) = π x + grid k) ∧
        Ev (∀ᵐ x ∂μ, f (τ x) = f x))
    {K : Set (V n)} (hk : IsCompact K) :
    GBound R (L p (μ.restrict (π ⁻¹' K))) f M := by
  obtain ⟨F,g⟩ := lattice_cover hk c
  let d := Icc c (c+1)
  have md : MeasurableSet d := measurableSet_Icc
  let u (k : Λ n) := (fun x => π x + grid k) ⁻¹' d
  refine lcover F u (fun _ _ => .of_forall (md.preimage (hp.add_const _))) (.of_forall
    ((ae_restrict_mem (hk.measurableSet.preimage hp)).mono fun _ hx => g _ hx)) ?_
  intro k _
  obtain ⟨τ,m,e,t⟩ := h k
  have a := hf.lmp (m.mono fun m => m.restrict_preimage (md.preimage hp))
  have a' : GBound R (L p (μ.restrict (u k))) f M := by
    have w : u k = τ ⁻¹' π ⁻¹' d := by ext; simp [u,e]
    simp only [w]
    exact a.lcongr (t.mono fun t => ae_restrict_of_ae t)
  exact a'.lmeasure (.of_forall (Measure.restrict_mono subset_rfl Measure.restrict_le_self))

theorem ltorus {f : Hy (V n → E)} (hf : GBound R (L p tvol) f M)
    (hp : Ev (TPer f)) {K : Set (V n)} (hk : IsCompact K) :
    GBound R (L p (volume.restrict K)) f M :=
  llattice id measurable_id (c := 0) (by simp only [zero_add]; exact hf)
    (fun k => ⟨_,.of_forall (measurePreserving_add_right volume (grid k)),
      fun _ => rfl,hp.mono fun h => .of_forall fun x => h x k⟩) hk

end Ultra.GBound

namespace Stab.Laser.Core

def Per {E : Type*} (a b : ℝ) (u : V 4 → E) : Prop :=
  ∀ t ∈ Icc a b, TPer (slice u t)

abbrev cyl (a b : ℝ) : Measure (V 4) :=
  (bulkμ a b).restrict (sp ⁻¹' Icc 0 1)

end Stab.Laser.Core

namespace Ultra.GBound
open Stab.Laser Stab.Laser.Core

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [rel : GRel R B] {p : OneTwo}
  {a b : Hy ℝ} {E : Type*} [NormedAddCommGroup E] {M : Hy ℝ}

include rel

theorem lcylinder {f : Hy (V 4 → E)} {c : V 3}
    (hf : GBound R (L p ((bulkμ a b).restrict (sp ⁻¹' Icc c (c+1)))) f M)
    (hp : Ev (Per a b f)) {K : Set (V 3)} (hk : IsCompact K) :
    GBound R (L p ((bulkμ a b).restrict (sp ⁻¹' K))) f M := by
  apply llattice sp continuous_sp.measurable hf _ hk
  intro k
  refine ⟨fun x => x + tx 0 (grid k), ?_, by simp [sp_add], ?_⟩
  · filter_upwards [bulk_meas a b] with i h
    have z := (measurePreserving_add_right volume (tx 0 (grid k))).restrict_preimage h
    rwa [show (fun x => x + tx 0 (grid k)) ⁻¹' slab4 (Icc a b) = _ from ?_] at z
    ext; simp [slab4]
  · filter_upwards [hp,bulk_ae a b] with i p h
    filter_upwards [h] with x hx
    have e := p (x 0) hx (sp x) k
    unfold slice at e
    rw [show tx _ (_ + _) = _ by simpa only [add_zero] using tx_add (x 0) 0 (sp x) (grid k),
      tx_sp] at e
    exact e

theorem lcyl {f : Hy (V 4 → E)} (hf : GBound R (L p (cyl a b)) f M)
    (hp : Ev (Per a b f)) {K : Set (V 4)} (hk : IsCompact K) :
    GBound R (L p ((bulkμ a b).restrict K)) f M :=
  (lcylinder (c := 0) (by simp only [zero_add]; exact hf) hp
    (hk.image continuous_sp)).lsubset (.of_forall fun h => ⟨_,h,rfl⟩)

end Ultra.GBound

namespace Stab.Laser.Core

theorem meas_sp : Measurable (@sp 3) := continuous_sp.measurable

theorem meas_tx (t : ℝ) : Measurable (@tx 3 t) := Continuous.measurable (continuous_const.tx continuous_id)

theorem cyl_eq (a b : ℝ) : cyl a b = volume.restrict (txProd (Icc a b) (Icc 0 1)) := by
  unfold cyl bulkμ
  rw [Measure.restrict_restrict (measurableSet_Icc.preimage meas_sp), inter_comm]
  rfl

theorem cyl_ae (a b : Hy ℝ) : Ev (∀ᵐ x ∂cyl a b, x ∈ slab4 (Icc a b)) :=
  (bulk_ae a b).mono fun h => ae_restrict_of_ae h

theorem cyl_MP (a b : ℝ) :
    MeasurePreserving (txCLE 3) ((volume.restrict (Icc a b)).prod tvol) (cyl a b) := by
  rw [cyl_eq]; exact measure_txProd _ _

local notation "X4" => V 4

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cyl_spread {u : Hy (X4 → E)} {a b c : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop}
    {B : Budget} [GRel R B] (hab : Ev (a ≤ b))
    (m : Ev (AEStronglyMeasurable u (cyl a b)))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → GBound R (L2 tvol) (slice u t) c) :
    GBound R (L2 (cyl a b)) u (√(b-a) * c) :=
  spread hab (.of_forall (by intro; unfold tvol; infer_instance)) (.of_forall (cyl_MP ..)) m h

structure TField (n : ℕ∞ω) (a b : ℝ) (u : X4 → E) : Prop where
  cd : ∀ x ∈ slab4 (Icc a b), ContDiffAt ℝ n u x
  per : Per a b u

theorem uniqueDiff_slab {a b : ℝ} (hab : a < b) : UniqueDiffOn ℝ (slab4 (Icc a b)) := by
  apply uniqueDiffOn_convex
  · exact fun x hx y hy _ _ ha hb h => convex_Icc a b (x := x 0) (y := y 0) hx hy ha hb h
  · obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
    exact ⟨fun _ => t, mem_interior_iff_mem_nhds.mpr
      ((continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2))⟩

namespace TField

variable {m n : ℕ∞ω} {a b : ℝ} {u : X4 → E}

theorem of_le (h : TField n a b u) (l : m ≤ n) : TField m a b u :=
  ⟨fun x hx => (h.cd x hx).of_le l,h.per⟩

theorem pair (h : TField n a b u) {v : X4 → F} (g : TField n a b v) :
    TField n a b (fun x => (u x,v x)) :=
  ⟨fun x hx => (h.cd x hx).prodMk (g.cd x hx),
    fun t ht => (h.per t ht).map₂ (g.per t ht) _⟩

theorem comp (h : TField n a b u) (L : E →L[ℝ] F) :
    TField n a b (L ∘ u) :=
  ⟨fun x hx => L.contDiff.contDiffAt.comp x (h.cd x hx),
    fun t ht => (h.per t ht).map _⟩

theorem shift (h : TField n a b u) {x : X4} (hx : x ∈ slab4 (Icc a b))
    (k : Λ 3) : u (x + tx 0 (grid k)) = u x := by
  rw [← tx_sp x,← tx_add, add_zero]
  exact h.per _ hx _ _

theorem grad' (h : TField n a b u) (hab : a < b) (l : m+1 ≤ n) :
    TField m a b (grad u) := by
  refine ⟨fun x hx => (h.cd x hx).grad l, fun t ht y k => ?_⟩
  unfold slice
  let z := tx 0 (grid k)
  have e : tx t (y + grid k) = tx t y + z := by rw [← tx_add,add_zero]
  rw [e]
  let x := tx t y
  have hx : x ∈ slab4 (Icc a b) := by simpa [x]
  have hz : x+z ∈ slab4 (Icc a b) := by rw [← e]; simpa
  have hn : 0 < n := zero_lt_one.trans_le (le_add_self.trans l)
  have d w hw := ((h.cd w hw).differentiableAt hn.ne').hasFDerivAt
  have dz : HasFDerivAt (fun x => u (x+z)) (fderiv ℝ u (x+z)) x :=
    (d _ hz).comp x ((hasFDerivAt_id x).add_const z)
  have q := (uniqueDiff_slab hab x hx).eq
    (dz.hasFDerivWithinAt.congr (fun _ hw => (h.shift hw k).symm) (h.shift hx k).symm)
    (d x hx).hasFDerivWithinAt
  change grad u (x+z) = grad u x
  unfold grad pd
  rw [q]

theorem jet (h : TField n a b u) (hab : a < b) (l : m+1 ≤ n) :
    TField m a b (j1 u) :=
  (h.of_le (le_self_add.trans l)).pair (h.grad' hab l)

theorem partial' (h : TField n a b u) (hab : a < b) (l : m+1 ≤ n) (i : Fin 4) :
    TField m a b (pd i u) :=
  (h.grad' hab l).comp (ContinuousLinearMap.proj i)

theorem jet2 (h : TField n a b u) (hab : a < b) (l : m+2 ≤ n) :
    TField m a b (j2 u) := by
  refine ⟨fun x hx => j2_cd (h.cd x hx) l, fun t ht y k => ?_⟩
  have g : m+1+1 ≤ n := by rwa [add_assoc]
  exact Prod.ext ((h.jet hab g).per t ht y k) (funext fun i => funext fun j =>
    ((h.partial' hab g j).partial' hab le_rfl i).per t ht y k)

theorem slice_cd (h : TField n a b u) {t} (ht : t ∈ Icc a b) : ContDiff ℝ n (slice u t) :=
  contDiff_iff_contDiffAt.mpr fun y => (h.cd _ (by simpa)).comp y
    (contDiff_const.tx contDiff_id).contDiffAt

theorem bound (h : TField n a b u) : HasSliceBound a b tvol u := by
  unfold tvol
  refine .compact (fun x hx => (h.cd x hx).continuousAt)
    (isCompact_Icc (a := 0) (b := 1)) (ne_of_lt ((Measure.restrict_le_self _).trans_lt
      isCompact_Icc.measure_lt_top)) ?_
  exact fun _ _ => (ae_restrict_mem measurableSet_Icc).mono fun _ hy d => (d hy).elim

theorem meas (h : TField n a b u) : AEStronglyMeasurable u (cyl a b) := by
  rw [cyl_eq]
  exact ContinuousOn.aestronglyMeasurable (fun x hx => (h.cd x hx.1).continuousAt.continuousWithinAt)
    (measurableSet_txProd measurableSet_Icc measurableSet_Icc)

end TField

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem prod_sum (x : Hy E) (y : Hy F) : ‖(x,y)‖ ≐ ‖x‖ + ‖y‖ := by
  have a : Ev (‖x‖ ≤ ‖(x,y)‖) := .of_forall (le_max_left ..)
  have b : Ev (‖y‖ ≤ ‖(x,y)‖) := .of_forall (le_max_right ..)
  have c : Ev (‖(x,y)‖ ≤ ‖x‖ + ‖y‖) := .of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x)))
  ugrow [a,b,c]

theorem j1_sum (u : Hy (X4 → E)) (x : Hy X4) :
    ‖j1 u x‖ ≐ ‖u x‖ + ‖grad u x‖ := prod_sum ..

end

structure Cut {n : ℕ} (χ : V n → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ

namespace Cut

variable {n : ℕ} {χ : V n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem make {K U : Set (V n)} (hk : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) :
    ∃ χ, Cut χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball_lt 0 0
  let S := U ∩ Metric.ball 0 r
  have s : K ⊆ S := subset_inter sub hr.2
  obtain ⟨χ,c,-,w,z⟩ := PDE.exists_contDiff_cutoff_of_isClosed hk.isClosed
    (o.inter Metric.isOpen_ball).isClosed_compl (disjoint_compl_right.mono_left s)
  have t : tsupport χ ⊆ S := fun x hx => by_contradiction fun e =>
    notMem_tsupport_iff_eventuallyEq.mpr (z.filter_mono (nhds_le_nhdsSet e)) hx
  exact ⟨χ,⟨c,(isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _)
    (fun _ hx => Metric.ball_subset_closedBall (t hx).2)⟩,fun _ hx => (t hx).1,
    fun _ hx => w.filter_mono (nhds_le_nhdsSet hx)⟩

theorem c1 (h : Cut χ) : ContDiff ℝ 1 χ := h.cd.of_le (by decide)
theorem c2 (h : Cut χ) : ContDiff ℝ 2 χ := h.cd.of_le (by decide)

/-- Jet bounds on the support. -/
theorem bounds (h : Cut χ) {x : Hy (V n)} (hx : Ev (x ∈ tsupport χ)) :
    χ x ≲ 1 ∧ ‖grad χ x‖ ≲ 1 := by
  obtain ⟨p,-,t⟩ := h.compact.exists_near hx
  have c := limited_of_near (t.map_nhds h.cd.continuous.continuousAt)
  simp only [Real.norm_eq_abs] at c
  exact ⟨by ugrow [c], limited_of_near (t.map_nhds
    ((h.cd.contDiffAt (x := p)).grad (k := 0) (by decide)).continuousAt)⟩

theorem step (h : Cut χ) {u : Hy (V n → E)} {x : Hy (V n)}
    (hx : Ev (x ∈ tsupport χ)) (d : Ev (DifferentiableAt ℝ u x)) :
    ‖grad (χ • u) x - χ x • grad u x‖ ≲ ‖u x‖ := by
  apply pi_est
  intro i
  have e : Ev ((grad (χ • u) x - χ x • grad u x) i = grad χ x i • u x) := by
    filter_upwards [d] with _ d
    exact sub_eq_of_eq_add (pd_smul (h.cd.differentiable (by decide) _) d)
  have t : Ev (|grad χ x i| ≤ ‖grad χ x‖) := .of_forall (norm_le_pi_norm (grad χ x) i)
  vgrow [e,t,h.bounds hx]

theorem forward (h : Cut χ) {u : Hy (V n → E)} {x : Hy (V n)}
    (hx : Ev (x ∈ tsupport χ)) (d : Ev (DifferentiableAt ℝ u x)) :
    ‖grad (χ • u) x‖ ≲ ‖u x‖ + ‖grad u x‖ := by
  conv => lhs; intro; rw [← sub_add_cancel (grad (χ • u) x) (χ x • grad u x)]
  vgrow [h.step hx d,h.bounds hx]

theorem backward (h : Cut χ) {u : Hy (V n → E)} {x : Hy (V n)}
    (hx : Ev (x ∈ tsupport χ)) (d : Ev (DifferentiableAt ℝ u x)) :
    |χ x| * ‖grad u x‖ ≲ ‖grad (χ • u) x‖ + ‖u x‖ := by
  simp only [← Real.norm_eq_abs, ← norm_smul]
  conv => lhs; intro; rw [← sub_sub_self (grad (χ • u) x) (χ x • grad u x)]
  vgrow [h.step hx d]

variable {χ : X4 → ℝ}

theorem test (h : Cut χ) {a b : ℝ} {u : X4 → E} (hu : TField 2 a b u) :
    TestField 2 a b (χ • u) :=
  ⟨fun x hx => h.c2.contDiffAt.smul (hu.cd x hx),h.compact.smul_right⟩

theorem jet (h : Cut χ) {u : Hy (X4 → E)} {x : Hy X4}
    (hx : Ev (x ∈ tsupport χ)) (d : Ev (DifferentiableAt ℝ u x)) :
    ‖j1 (χ • u) x‖ ≲ ‖j1 u x‖ := by
  have n : Ev (‖(χ • u) x‖ = |χ x| * ‖u x‖) := .of_forall (norm_smul (χ x) _)
  ugrow [n,h.forward hx d,h.bounds hx,j1_sum (χ • u) x,j1_sum u x]

theorem jet_back (h : Cut χ) {u : Hy (X4 → E)} {x : Hy X4}
    (hx : Ev (x ∈ tsupport χ)) (d : Ev (DifferentiableAt ℝ u x)) :
    |χ x| * ‖j1 u x‖ ≲ ‖grad (χ • u) x‖ + ‖u x‖ := by
  ugrow [h.backward hx d,h.bounds hx,j1_sum u x]

end Cut
end Stab.Laser.Core

namespace Ultra.GBound

variable {R : Hy ℝ → Hy ℝ → Prop} {p : OneTwo}
  {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {f : Hy (α → E)} {μ : Hy (Measure α)} {A : Hy (Set α)} {M : Hy ℝ}

theorem lofSupport (m : Ev (MeasurableSet A))
    (z : Ev (∀ x ∉ A, f x = 0))
    (hf : GBound R (L p (μ.restrict A)) f M) : GBound R (L p μ) f M :=
  (hf.lindicator m).lcongr (z.mono fun z => .of_forall fun x => by
    by_cases d : x ∈ A
    · rw [indicator_of_mem d]
    · rw [indicator_of_notMem d,z x d])

end Ultra.GBound

namespace Stab.Laser.Core
open scoped FilterAll
local notation "X4" => V 4

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t M : Hy ℝ} {u : Hy (X4 → E)}
  {χ : X4 → ℝ}

theorem per_j1 (hu : Ev (TField 2 a b u)) (hab : Ev (a < b)) (ht : Ev (t ∈ Icc a b)) :
    Ev (TPer (slice (j1 u) t)) :=
  filter_all _ => ((¡hu).jet ¡hab (m := 1) (by decide)).per t ¡ht

theorem Cut.slice_bound {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    (h : Cut χ) (hu : Ev (TField 2 a b u)) (hab : Ev (a < b))
    (ht : Ev (t ∈ Icc a b)) (g : GBound R (L2 tvol) (slice (j1 u) t) M) :
    GBound R (L2 volume) (slice (j1 (χ • u)) t) M := by
  have m : Ev (MeasurableSet (tx t ⁻¹' tsupport χ)) :=
    .of_forall (h.compact.measurableSet.preimage (meas_tx t))
  apply GBound.lofSupport m (.of_forall fun _ hy => j1_vanish fun d =>
    hy (tsupport_smul_subset_left χ u d))
  have sub : Ev (tx t ⁻¹' tsupport χ ⊆ sp '' tsupport χ) :=
    .of_forall fun hy => ⟨tx t _,hy,sp_tx ..⟩
  apply ((g.ltorus (per_j1 hu hab ht) (h.compact.image continuous_sp)).lsubset sub).ldomSet m
  intro y hy
  have d : Ev (DifferentiableAt ℝ u (tx t y)) := by
    filter_upwards [hu,ht] with _ h ht
    exact (h.cd _ (by simpa)).differentiableAt (by decide)
  exact B.of_bound (h.jet hy d)

theorem grad_per {v : V 3 → E} (hp : TPer v) : TPer (grad v) := by
  intro x k
  have t : (fun x => v (x + grid k)) = v := funext fun y => hp y k
  unfold grad pd
  rw [← fderiv_comp_add_right, t]

variable [FiniteDimensional ℝ E]

theorem hardy_local {v : Hy (V 3 → E)} (hv : Ev (ContDiff ℝ 1 v))
    (hp : Ev (TPer v))
    (g : v ≲g[L2 tvol] M) (dg : grad v ≲g[L2 tvol] M)
    (z : Hy (V 3)) {k : Hy ℝ} (hk : Ev (0 < k)) {K : Set (V 3)} (c : IsCompact K) :
    (fun x => (k + ‖x-z‖)⁻¹ • v x) ≲g[L2 (volume.restrict K)] M := by
  obtain ⟨χ,h,-,one⟩ := Cut.make c isOpen_univ (subset_univ _)
  have bnd : grad (χ • v) ≲g[L2 volume] M := by
    have m : Ev (MeasurableSet (tsupport χ)) := .of_forall h.compact.measurableSet
    apply GBound.lofSupport m
    · apply Ev.of_forall
      intro _ x hx
      have z : x ∉ tsupport (χ • v) := fun d => hx (tsupport_smul_subset_left χ v d)
      exact funext fun i => ((notMem_tsupport_iff_eventuallyEq.mp z).pd_eq (i := i)).trans (by simp [pd])
    · apply ((g.ltorus hp h.compact).lnorm.ladd (dg.ltorus (hp.mono fun h => grad_per h) h.compact).lnorm).ldomSet m
      intro x hx
      have d := h.forward hx (hv.mono fun h => h.differentiable (by decide) x)
      simp only [Real.norm_eq_abs]
      ugrow [d]

  apply (hardy z hk (hv.mono fun g => h.c1.smul g)
    (.of_forall (by intro; exact h.compact.smul_right)) bnd).lrestrict.lcongr
  refine .of_forall ((ae_restrict_mem c.measurableSet).mono fun x hx => ?_)
  have : χ x = 1 := (one x hx).self_of_nhds
  change (k + ‖x-z‖)⁻¹ • (χ x • v x) = _
  rw [this,one_smul]

abbrev radius (s : Scale) (z : Hy (ℝ → V 3)) : Hy (X4 → ℝ) := ShockData.r s.K z

omit [FiniteDimensional ℝ E] in
theorem radius_pos (s : Scale) (z : Hy (ℝ → V 3)) (x : Hy X4) :
    Ev (0 < radius s z x) :=
  s.K_pos.mono fun h => add_pos_of_pos_of_nonneg (inv_pos.mpr h) (norm_nonneg _)

theorem hardy_radius (hu : Ev (TField 1 a b u)) (ht : Ev (t ∈ Icc a b))
    (g : slice (j1 u) t ≲g[L2 tvol] M)
    (s : Scale) (z : Hy (ℝ → V 3)) {K : Set (V 3)} (c : IsCompact K) :
    slice (fun x => (radius s z x)⁻¹ • u x) t ≲g[L2 (volume.restrict K)] M := by
  unfold slice
  simp only [radius,ShockData.r,sp_tx,tx_zero]
  apply hardy_local (v := slice u t) (filter_all _ => (¡hu).slice_cd ¡ht)
    (filter_all _ => (¡hu).per t ¡ht) (g.lle (.of_forall fun _ => le_max_left ..)) _
    _ (s.K_pos.mono fun h => inv_pos.mpr h) c
  apply GBound.lpi
  intro j
  apply g.lle
  filter_upwards [hu,ht] with _ h ht y
  have e : grad (slice u t) y j = grad u (tx t y) j.succ :=
    pd_tx_right ((h.cd _ (by simpa)).differentiableAt (by decide)) j
  rw [e]
  exact (norm_le_pi_norm _ _).trans (le_max_right ..)

omit [FiniteDimensional ℝ E] in
theorem local_bulk {f : Hy (X4 → E)} (hab : Ev (a ≤ b))
    {K : Set X4} (k : MeasurableSet K)
    (m : Ev (AEStronglyMeasurable f ((bulkμ a b).restrict K)))
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      slice f t ≲g[L2 (volume.restrict (tx t ⁻¹' K))] M) :
    f ≲g[L2 ((bulkμ a b).restrict K)] (√(b-a) * M) := by
  have e : K.indicator f ≲g[L2 (bulkμ a b)] (√(b-a) * M) := by
    apply bulk_spread hab
      (m.mono fun h => (aestronglyMeasurable_indicator_iff k).mpr h)
    intro t ht
    apply ((g t ht).lindicator (.of_forall (k.preimage (meas_tx t)))).lcongr
    refine .of_forall (.of_forall fun y => ?_)
    rfl
  exact e.lrestrict.lcongr (.of_forall ((ae_restrict_mem k).mono fun _ hx =>
    indicator_of_mem hx _))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem local_meas {a b : ℝ} {K : Set X4} (k : IsCompact K) {f : X4 → E}
    (c : ∀ x ∈ slab4 (Icc a b), x ∈ K → ContinuousAt f x) :
    AEStronglyMeasurable f ((bulkμ a b).restrict K) := by
  unfold bulkμ
  rw [Measure.restrict_restrict k.measurableSet]
  exact ContinuousOn.aestronglyMeasurable (fun x hx => (c x hx.2 hx.1).continuousWithinAt)
    (k.measurableSet.inter (isClosed_slab4 isClosed_Icc).measurableSet)

theorem hardy_bulk (hu : Ev (TField 1 a b u)) (hab : Ev (a ≤ b))
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 tvol] M)
    (s : Scale) {z : Hy (ℝ → V 3)} {K : Set X4} (c : IsCompact K)
    (hz : Ev (∀ x ∈ K, ContinuousAt z (x 0))) :
    (fun x => (radius s z x)⁻¹ • u x) ≲g[L2 ((bulkμ a b).restrict K)] (√(b-a) * M) := by
  apply local_bulk hab c.measurableSet
  · filter_upwards [hu,s.K_pos,hz] with _ hu pos hz
    refine local_meas c fun x hx h => ?_
    unfold radius ShockData.r
    exact ((continuousAt_const.add (continuous_sp.continuousAt.sub
      ((hz x h).comp (f := fun p : X4 => p 0) (continuous_apply 0).continuousAt)).norm).inv₀
      (by dsimp; positivity)).smul (hu.cd x hx).continuousAt
  · intro t ht
    exact (hardy_radius hu ht (g t ht) s z (c.image continuous_sp)).lsubset
      (.of_forall fun hy => ⟨tx t _,hy,sp_tx ..⟩)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jcomm_est (k : Hy (Jet2 ℝ)) (j : Hy (Jet1 E)) :
    ‖(jcomm k j).2‖ ≲ ‖k‖ * ‖j‖ := by
  apply pi_est; intro i; apply pi_est; intro a
  simp only [jcomm]
  have e : Ev (|k.2 i a| ≤ ‖k‖) := .of_forall
    ((norm_le_pi_norm (k.2 i) a).trans ((norm_le_pi_norm k.2 i).trans (norm_snd_le k)))
  have f r : Ev (|k.1.2 r| ≤ ‖k‖) := .of_forall
    ((norm_le_pi_norm k.1.2 r).trans ((norm_snd_le k.1).trans (norm_fst_le k)))
  have g r : Ev (‖j.2 r‖ ≤ ‖j‖) := .of_forall ((norm_le_pi_norm j.2 r).trans (norm_snd_le j))
  have g' : Ev (‖j.1‖ ≤ ‖j‖) := .of_forall (norm_fst_le j)
  vgrow [e,f i,f a,g i,g a,g']

theorem Cut.wave [FiniteDimensional ℝ E] {χ : X4 → ℝ} (h : Cut χ)
    {u : Hy (X4 → E)} {x : Hy X4} (hx : Ev (x ∈ tsupport χ))
    (hu : Ev (ContDiffAt ℝ 2 u x)) {a : Hy (Mat 4 4)} (ha : ‖a‖ ≲ 1) :
    ‖wavePrincipal a (χ • u) x‖ ≲ ‖j1 u x‖ + |χ x| * ‖wavePrincipal a u x‖ := by
  obtain ⟨p,-,n⟩ := h.compact.exists_near hx
  have lim := limited_of_near (n.map_nhds (j2_cd h.c2.contDiffAt (m := 0)
    (by decide)).continuousAt)
  have e : Ev (wavePrincipal a (χ • u) x =
      boxJetL E a (jcomm (j2 χ x) (j1 u x)).2 + χ x • wavePrincipal a u x) := by
    filter_upwards [hu] with _ hu
    change boxJetL E a (j2 _ x).2 = _
    rw [j2_smul h.c2.contDiffAt hu,Prod.snd_add,Prod.smul_snd,map_add,map_smul]
    rfl
  vgrow [e,jcomm_est (j2 χ x) (j1 u x),ha,lim]

end

/-! ## Regular and node regions -/

section

variable {I : Type} [Fintype I]

omit [Fintype I] in
abbrev principal (P : X4 → LC I ℝ) (x : X4) := (P x).a

def roughness (P : X4 → LC I ℝ) (x : X4) := 1 + ‖P x‖ + ‖grad (principal P) x‖

theorem rough_ineq (P : X4 → LC I ℝ) (x : X4) :
    1 ≤ roughness P x ∧ ‖P x‖ ≤ roughness P x ∧ ‖grad (principal P) x‖ ≤ roughness P x := by
  unfold roughness
  have := norm_nonneg (P x)
  have := norm_nonneg (grad (principal P) x)
  constructor; · linarith
  constructor <;> linarith

def defect (P₀ P : X4 → LC I ℝ) (x : X4) :=
  ‖P x - P₀ x‖ + ‖grad (principal P) x - grad (principal P₀) x‖

namespace Mild

abbrev FlatPatch (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ)) :=
  ShockData.Reg (slab T) (principal P₀) (principal P) (fun x => (P x).2 - (P₀ x).2)

abbrev Node (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ)) (p : X4) (s : Scale) (z : ℝ → V 3) :=
  ShockData.Node s (slab T) (principal P₀) (principal P)
    (fun x => (P x).2 - (P₀ x).2) p z

end Mild

open Mild

structure Still (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ)) : Prop where
  positive : 0 < T
  limit : Regular 1 T P₀
  actual : Ev (Regular 100000 T P)
  small : ∀ {x : Hy X4}, Ev (x ∈ slab T) → ‖x‖ ≲ 1 →
    ‖principal P x - principal P₀ x‖ ≺ 1

variable {T : ℝ} {P₀ : X4 → LC I ℝ} {P : Hy (X4 → LC I ℝ)} {x : Hy X4}

theorem Regular.of_le {m n} (h : Regular n T P₀) (l : m ≤ n) : Regular m T P₀ :=
  ⟨fun x hx => (h.cd x hx).of_le (by exact_mod_cast l),h.per,h.good⟩

theorem Regular.field {n} (h : Regular n T P₀) : TField n 0 T P₀ :=
  ⟨h.cd,h.per⟩

theorem Regular.principal_cd (h : Regular 1 T P₀) {x : X4} (hx : x ∈ slab T) :
    ContDiffAt ℝ 1 (principal P₀) x := (h.cd x hx).fst

theorem Still.actual' (h : Still T P₀ P) : Ev (Regular 1 T P) :=
  h.actual.mono fun a => a.of_le (by decide)

variable {p : X4}

theorem slab_closed : IsClosed (slab T) := isClosed_slab4 isClosed_Icc

theorem Still.near (h : Still T P₀ P) (hx : Ev (x ∈ slab T)) (n : Near (𝓝 p) x) :
    Near (𝓝 (principal P₀ p)) (principal P x) :=
  (n.map_nhds (h.limit.principal_cd (slab_closed.mem_of_tendsto n.tendsto hx)).continuousAt).trans_dist
    (near_zero_iff.mpr (by
      simpa only [dist_comm (principal P₀ _) _, dist_eq_norm] using h.small hx (limited_of_near n)))

theorem goodWave {a : Mat 4 4} (h : GoodA a) : Gate.GoodWave a :=
  ⟨h.1,by rw [h.2]; norm_num⟩

theorem Still.energy (h : Still T P₀ P) (hx : Ev (x ∈ slab T)) (b : ‖x‖ ≲ 1) :
    EnergyPoint (principal P) x := by
  obtain ⟨p,n⟩ := exists_shadow b
  exact ⟨filter_all _ => (¡h.actual').principal_cd ¡hx,
    filter_all _ => ((¡h.actual).good x ¡hx).1.isSymm,
    _,goodWave (h.limit.good p (slab_closed.mem_of_tendsto n.tendsto hx)), h.near hx n⟩

theorem EnergyPoint.limited {A : Hy (X4 → Mat 4 4)} (h : EnergyPoint A x) :
    ‖A x‖ ≲ 1 :=
  let ⟨_,_,n⟩ := h.good
  limited_of_near n

theorem compact_bound {K : Set X4} (k : IsCompact K) (hx : Ev (x ∈ K)) :
    ‖x‖ ≲ 1 :=
  let ⟨_,_,n⟩ := k.exists_near hx
  limited_of_near n

theorem defect_sum (P₁ P₂ : Hy (X4 → LC I ℝ)) (x : Hy X4) :
    defect P₁ P₂ x ≐ ‖principal P₂ x - principal P₁ x‖ +
      ‖(P₂ x).2 - (P₁ x).2‖ + ‖grad (principal P₂) x - grad (principal P₁) x‖ := by
  have e : ‖P₂ x - P₁ x‖ ≐ ‖principal P₂ x - principal P₁ x‖ + ‖(P₂ x).2 - (P₁ x).2‖ :=
    prod_sum (principal P₂ x - principal P₁ x) ((P₂ x).2 - (P₁ x).2)
  unfold defect
  ugrow [e]

theorem Still.rough (h : Still T P₀ P) (hx : Ev (x ∈ slab T)) (b : ‖x‖ ≲ 1) :
    roughness P x ≲ 1 + defect P₀ P x := by
  obtain ⟨p,n⟩ := exists_shadow b
  have c := h.limit.cd p (slab_closed.mem_of_tendsto n.tendsto hx)
  have f : ContDiffAt ℝ 0 (grad (principal P₀)) p := c.fst.grad (by decide)
  unfold roughness defect
  vgrow! [limited_of_near (n.map_nhds c.continuousAt),limited_of_near (n.map_nhds f.continuousAt)]

namespace Mild

open Mor

local notation "Op" => X4 → LC I ℝ

def lip (s : Scale) (f : Hy Mor.Frame) (δ : Hy ℝ) : Hy (X4 → ℝ) :=
  fun x => 1 + δ / radius s f.z x

structure PlainZone (T : ℝ) (P₀ : Op) (P : Hy (Op)) (K : Set X4) : Prop where
  compact : IsCompact K
  point : ∀ x : Hy X4, Ev (x ∈ slab T) → Ev (x ∈ K) →
    defect P₀ P x ≺ 1 ∧ roughness P x ≲ 1

structure NodeZone (T : ℝ) (P₀ : Op) (P : Hy (Op))
    (K : Set X4) (s : Scale) (f : Hy Mor.Frame) (δ ε : Hy ℝ) : Prop where
  compact : IsCompact K
  smooth : Ev (∀ y ∈ K, ContDiffAt ℝ 1 f.z (y 0))
  tiny : ε ≺ 1
  pos : Ev (0 < δ)
  small : δ ≺[s.sub] 1
  point : ∀ x : Hy X4, Ev (x ∈ slab T) → Ev (x ∈ K) →
    Point s f (principal P) x (lip s f δ x) ∧
    defect P₀ P x ≲ |ε| + δ / radius s f.z x ∧ roughness P x ≲ lip s f δ x

theorem plain (h : Still T P₀ P) (n : FlatPatch T P₀ P p) :
    ∃ K ∈ 𝓝 p, PlainZone T P₀ P K := by
  obtain ⟨U,hU,g⟩ := n
  obtain ⟨r,hr,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have c := isCompact_closedBall p r
  refine ⟨_,Metric.closedBall_mem_nhds _ hr,c,fun x hx hx' => ?_⟩
  ugrow [g x (hx'.mono fun t => m t) hx,defect_sum P₀ P x,h.rough hx (compact_bound c hx')]

def frame (A : X4 → Mat 4 4) (z : ℝ → V 3) : Mor.Frame :=
  ⟨z,fun t => A (tx t (z t))⟩

theorem velocity {a : Mat 4 4} (h : GoodA a) :
    Mor.vel a = tx 1 (fun i => -a 0 i.succ) := by
  funext i
  have e : Mor.vel a i = -a i 0 := by simp [Mor.vel,dt]
  rw [e,h.1.isSymm.apply]
  cases i using Fin.cases
  · simp [h.2]
  · simp

theorem compare {f : Hy Mor.Frame} (g : Mor.Frame.NearGood f x) (s : Scale) :
    Mor.Frame.R f s x ≐ radius s f.z x := by
  have e : Ev (‖f.X x‖ = ‖sp x - f.z (x 0)‖) := .of_forall (by
    intro
    unfold Mor.Frame.X Mor.Frame.line
    conv_lhs => arg 1; lhs; rw [← tx_sp x]
    rw [← tx_sub,norm_tx]; simp)
  unfold radius ShockData.r
  ugrow [g.r_eq s,e,s.K_pos]

/-- An intermediate field of frames, controlled through one derivative.
Can simply be the reference frame if principal coefficients are very close. -/
structure Harbor (T : ℝ) (A : Hy (X4 → Mat 4 4)) : Prop where
  cd : Ev (∀ x ∈ slab T, ContDiffAt ℝ 1 A x ∧ GoodA (A x))
  near : ∀ x : Hy X4, Ev (x ∈ slab T) → ‖x‖ ≲ 1 → ∃ m, GoodA m ∧ Near (𝓝 m) (A x)
  regular : ∀ x : Hy X4, Ev (x ∈ slab T) → ‖x‖ ≲ 1 → ‖grad A x‖ ≲ 1

theorem Harbor.reference (h : Regular 1 T P₀) : Harbor T (principal P₀) := by
  refine ⟨.of_forall (fun _ hx => ⟨h.principal_cd hx,h.good _ hx⟩),?_,?_⟩ <;>
    intro x hx bx <;> obtain ⟨p,n⟩ := exists_shadow bx <;>
    have hp := slab_closed.mem_of_tendsto n.tendsto hx
  · exact ⟨_,h.good p hp,n.map_nhds (h.principal_cd hp).continuousAt⟩
  · exact limited_of_near (n.map_nhds
      ((h.principal_cd hp).grad (k := 0) (by decide)).continuousAt)

variable {A : Hy (X4 → Mat 4 4)} {s : Scale} {δ ε : Hy ℝ}

theorem Harbor.fd (h : Harbor T A)
    (hx : Ev (x ∈ slab T)) (bx : ‖x‖ ≲ 1) : ‖fderiv ℝ A x‖ ≲ 1 :=
  (Frame.fder_est A x).trans (h.regular _ hx bx)

theorem Harbor.move (h : Harbor T A) {y : Hy X4}
    (hx : Ev (x ∈ slab T)) (bx : ‖x‖ ≲ 1)
    (hy : Ev (y ∈ slab T)) (by' : ‖y‖ ≲ 1) : ‖A x - A y‖ ≲ ‖x - y‖ := by
  let B : Hy (Set X4) := slab T ∩ Metric.closedBall 0 (‖x‖ + ‖y‖)
  have cv : Convex ℝ (slab T) := (convex_Icc 0 T).linear_preimage (LinearMap.proj 0 : X4 →ₗ[ℝ] ℝ)
  obtain ⟨C,-,b⟩ := uniformizeBound (fun z => z ∈ B) (fun z => ‖fderiv ℝ A z‖) (fun _ => 1)
    fun _ hz => h.fd (hz.mono fun hz => hz.1) (by
      simp only [B,mem_inter_iff,Metric.mem_closedBall,dist_zero_right] at hz
      ugrow [(ev_and.mp hz).2,bx,by'])
  have e : Ev (‖A x - A y‖ ≤ C * ‖x - y‖) := by
    filter_upwards [b,h.cd,hx,hy] with _ b c hx hy
    have cv' : Convex ℝ B := cv.inter (convex_closedBall ..)
    refine cv'.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (c _ hz.1).1.differentiableAt (by decide))
      (fun z hz => by simpa using b _ hz) ⟨hy,by simp⟩ ⟨hx,by simp⟩
  ugrow [e]

variable {z : Hy (ℝ → V 3)}

section
local notation "Fz" => frame A z
local notation "y" => tx (x 0) (z (x 0))

private theorem near_frame (h : Harbor T A)
    (hy : Ev (y ∈ slab T)) (bx : ‖x‖ ≲ 1) (by' : ‖y‖ ≲ 1)
    (cd : Ev (ContDiffAt ℝ 1 z (x 0)))
    (motion : ‖(Fz).speed x‖ ≲ 1) :
    Frame.NearGood Fz x := by
  obtain ⟨m,g,n⟩ := h.near _ hy by'
  have good : Ev ((Fz).Good (x 0)) := by
    filter_upwards [hy,cd,h.cd] with _ hy cz c
    obtain ⟨ca,ga⟩ := c _ hy
    have u : ContDiffAt ℝ 1 (Fz).line (x 0) := contDiffAt_id.tx cz
    have v : ContDiffAt ℝ 1 (Fz).m (x 0) := ca.comp (f := (Fz).line) _ u
    exact ⟨ga,v,u,v.matrix_inv ga.1.det_ne⟩
  refine ⟨good, ⟨_,g,n⟩, show ‖x - y‖ ≲ _ by vgrow [bx,by'], ?_,motion⟩
  let D := fun a : Mat 4 4 => a⁻¹
  have cm : ContDiffAt ℝ 1 D m := contDiffAt_id.matrix_inv g.1.det_ne
  have dn := limited_of_near (n.map_nhds (cm.continuousAt_fderiv (by decide)))
  intro i
  have e : Ev (pd i (Fz).g x =
      fderiv ℝ D (A y) (fderiv ℝ A y ((Pi.single i 1 : X4) 0 • (Fz).speed x))) := by
    filter_upwards [hy,h.cd,good] with _ hy c v
    obtain ⟨ca,ga⟩ := c _ hy
    have da := (ca.differentiableAt (by decide)).hasFDerivAt
    have d : ContDiffAt ℝ 1 D (A y) := contDiffAt_id.matrix_inv ga.1.det_ne
    have da' := ((d.differentiableAt (by decide)).hasFDerivAt.comp _ da)
    have u := v.deriv.hasFDerivAt.comp (f := fun p : X4 => p 0) x (hasFDerivAt_apply 0 x)
    exact DFunLike.congr_fun (da'.comp x u).fderiv (Pi.single i 1)
  vgrow [e,dn,h.fd hy by',motion]

private theorem drift
    (cd : Ev (ContDiffAt ℝ 1 z (x 0))) (g : Ev (GoodA (A y))) :
    Ev (‖(Fz).drift x‖ = ‖deriv z (x 0) + (fun i => A y 0 i.succ)‖) := by
  filter_upwards [cd,g] with _ cd g
  have dz := (cd.differentiableAt (by decide)).hasDerivAt
  have e : (Fz).speed x = tx 1 (deriv z (x 0)) := ((hasDerivAt_id' _).tx dz).deriv
  have v : Mor.vel ((Fz).mat x) = tx 1 (-(fun i => A y 0 i.succ)) := velocity g
  rw [Frame.drift,e,v,← tx_sub,norm_tx,sub_neg_eq_add]
  simp

end

theorem Harbor.node (h : Harbor T A) (u : Still T P₀ P)
    {K : Set X4} (k : IsCompact K)
    (smooth : Ev (∀ x ∈ K, ContDiffAt ℝ 1 z (x 0)))
    (tiny : ε ≺ 1) (pos : Ev (0 < δ)) (small : δ ≺[s.sub] 1)
    (cond : ∀ x : Hy X4, Ev (x ∈ slab T) → Ev (x ∈ K) →
      ‖tx (x 0) (z (x 0))‖ ≲ 1 ∧
      ‖deriv z (x 0) + (fun i => A (tx (x 0) (z (x 0))) 0 i.succ)‖ ≲ δ ∧
      ‖principal P x - A x‖ ≲ δ ∧
      (radius s z x ≲ 1 → defect P₀ P x ≲ |ε| + δ / radius s z x)) :
    NodeZone T P₀ P K s (frame A z) δ ε := by
  refine ⟨k,smooth,tiny,pos,small,?_⟩
  intro x hx xk
  let y : Hy X4 := tx (x 0) (z (x 0))
  have hy : Ev (y ∈ slab T) := hx.mono fun hx => by
    change tx (x 0) _ 0 ∈ Icc _ _
    rw [tx_zero]; exact hx
  have bx := compact_bound k xk
  let f : Hy Mor.Frame := frame A z
  obtain ⟨by',d,val,defect'⟩ := cond _ hx xk
  have cd : Ev (ContDiffAt ℝ 1 z (x 0)) := filter_all _ => (¡smooth) x ¡xk
  have g : Ev (GoodA (A y)) := filter_all _ => ((¡h.cd) _ ¡hy).2
  have dr : ‖f.drift x‖ ≲ δ := by ugrow [drift cd g,d]
  have motion : ‖f.speed x‖ ≲ 1 := by
    obtain ⟨_,_,n⟩ := h.near _ hy by'
    have v : ‖Mor.vel (f.mat x)‖ ≲ 1 := by
      change ‖-(A y *ᵥ dt)‖ ≲ _
      vgrow [mv_est (A y) dt, limited_of_near n]
    unfold Frame.drift at dr
    vgrow! [dr,v,small]
  have ng : Frame.NearGood f x := near_frame h hy bx by' cd motion
  have cmp : Frame.R f s x ≐ radius s z x := compare ng s
  have r := radius_pos s z x
  have err := defect' (by ugrow [cmp,ng.r_limited s])
  have q : roughness P x ≲ 1 + δ / radius s z x := by ugrow [u.rough hx bx,err,tiny,r,pos]
  have lip' : Ev (‖grad (principal P) x‖ ≤ roughness P x) :=
    .of_forall (rough_ineq P x).2.2
  change Point _ f _ _ (1 + δ / radius s z x) ∧ _
  refine ⟨⟨u.energy hx bx,ng,by ugrow [r,pos],by ugrow [lip',q],?_,?_⟩,err,q⟩
  · have e : Ev (‖principal P x - f.mat x‖ ≤ ‖principal P x - A x‖ + ‖A x - A y‖) :=
      .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
    have b : ‖x - y‖ ≲ Frame.R f s x := ng.X_est s
    ugrow [e,val,h.move hx bx hy by',b,r,pos,cmp]
  · ugrow [dr,cmp,r,pos]

theorem node (h : Still T P₀ P) {z : ℝ → V 3} (n : Node T P₀ P p s z) :
    ∃ K ∈ 𝓝 p, ∃ (f : Hy Mor.Frame) (δ ε : Hy ℝ), NodeZone T P₀ P K s f δ ε := by
  obtain ⟨δ,pos,sm,U,hU,d⟩ := ShockData.Node.fixed n
  have c := n.1.smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  obtain ⟨r,hr,G⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((continuous_apply 0).continuousAt.eventually ((c.eventually (by decide)).and n.1.slope)).and
      (eventually_mem_set.mpr hU))
  have k := isCompact_closedBall p r
  refine ⟨_,Metric.closedBall_mem_nhds _ hr,_,δ,0,
    (Harbor.reference h.limit).node h k (z := z)
    (.of_forall fun _ hx => (G hx).1.1) (by ugrow []) pos sm ?_⟩
  intro x hx xk
  obtain ⟨y,yk,t⟩ := k.exists_near xk
  have e : Ev (deriv z (x 0) = -(fun i => principal P₀ (tx (x 0) (z (x 0))) 0 i.succ)) :=
    xk.mono fun xk => (G xk).1.2.deriv
  have near := t.map_nhds (continuous_apply 0).continuousAt
  refine ⟨limited_of_near (near.map_nhds (continuousAt_id.tx (G yk).1.1.continuousAt)),?_,?_⟩
  · have u : Ev (‖deriv z (x 0) + (fun i => principal P₀ (tx (x 0) (z (x 0))) 0 i.succ)‖ = 0) :=
      e.mono fun e => by rw [e,neg_add_cancel,norm_zero]
    ugrow [u]
  · have b : Ev (‖principal P x - principal P₀ x‖ ≤ δ ∧
        radius s z x * ‖grad (principal P) x - grad (principal P₀) x‖ ≤ δ ∧
        radius s z x * ‖(P x).2 - (P₀ x).2‖ ≤ δ) :=
      filter_all _ => (¡d) x (G ¡xk).2 ¡hx
    refine ⟨by ugrow [b],fun l => ?_⟩
    ugrow [b,radius_pos s z x,pos,l,defect_sum P₀ P x]

end Mild

/-- Our mild propagation hypothesis. In node zones, coefficient concentrations
allow a power saving over inverse radius in addition to a uniformly infinitesimal
error. For energy, there is a more precise control of principal coefficients
and axes relative to a frame. -/
structure Calm (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ)) : Prop
    extends Still T P₀ P where
  zones : ∀ p ∈ slab T, ∃ K ∈ 𝓝 p,
    PlainZone T P₀ P K ∨
    ∃ (s : Scale) (f : Hy Mor.Frame) (δ ε : Hy ℝ), NodeZone T P₀ P K s f δ ε
theorem Calm.build (t : 0 < T) (l : Regular 1 T P₀) (a : Ev (Regular 100000 T P))
    (h : ∀ p ∈ slab T, FlatPatch T P₀ P p ∨ ∃ s z, Node T P₀ P p s z) :
    Calm T P₀ P := by
  have u : Still T P₀ P := by
    refine ⟨t,l,a,fun {x} hx b => ?_⟩
    obtain ⟨p,n⟩ := exists_shadow b
    rcases h p (slab_closed.mem_of_tendsto n.tendsto hx) with ⟨_,hp,g⟩|⟨_,_,_,g⟩
    · exact (g x (n.mem hp) hx).1
    · exact (g x n hx).1.strict
  refine ⟨u,fun p hp => ?_⟩
  rcases h p hp with n|⟨s,z,n⟩
  · obtain ⟨K,k,e⟩ := plain u n; exact ⟨K,k,.inl e⟩
  · obtain ⟨K,k,e⟩ := node u n; exact ⟨K,k,.inr ⟨s,e⟩⟩

theorem Calm.shock (p : 0 < T) (l : Regular 1 T P₀) (a : Ev (Regular 100000 T P))
    {s : Scale} (h : ShockBC s (slab T) P₀ P) :
    Calm T P₀ P :=
  Calm.build p l a (fun x _ => (h x).imp_right fun d => ⟨s,d⟩)

end
end Stab.Laser.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
