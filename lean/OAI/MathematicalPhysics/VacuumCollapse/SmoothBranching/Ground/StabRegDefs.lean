module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Regularity gauges on spacetime fields

In the annual-chamber PDE arguments we work with raw fields on spacetime,
usually space-periodic. Though derivatives and equations are pointwise,
for tracking *bounds* we use norms (more precisely extended seminorms or
`Gauge`s) defined by finite differences and Fourier analysis. Benefits include
natural closedness under weak limits, and composition with parameter
differencing in a largely uniform way.

* `Rg k j T`: bounded cube differences, through k in space **and** j in time.
* `Iso k T`: bounded spacetime cube differences through k total.
* `WS s j T`: temporal cube differences through j with values in spatial H^s.
* `Tri s j T`: triangular version: spatial exponent s−l on l temporal differences.
* `Class`: classical differentiability predicate for representatives.
* `Span`: nondegenerate time interval.

For estimates on a closed time interval the gauges depend only on values on
that interval. When speaking of classical derivatives, we still take two-sided
derivatives, so specify some differentiability for our representatives.
For a nondegenerate interval, any two such representatives of the same field
have the same jets (through common differentiability).

Cube order positive k corresponds to classical k−1 derivatives, Lipschitz, on open sets.
From classical derivative bounds through k one gets cube bounds of order k (convex domain).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Micro

/-- Nondegenerate time interval (needn't be bounded or closed). -/
structure Span (T : Set ℝ) : Prop where
  convex : Convex ℝ T
  nontrivial : T.Nontrivial

variable {E F : Type*}

/-- Spatial periodicity on the slab. -/
def Per (u : Ground E) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, TPer (u t)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- C^k at every point of the slab. No fixed collar/neighborhood required. -/
def Class (u : Ground E) (k : ℕ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, ContDiffAt ℝ k u.uncurry (tx t x)

/-- Space-local mixed regularity gauge. -/
abbrev RgOn (k j : ℕ) (T : Set ℝ) (X : Set (V 3)) : Gauge (Ground E) :=
  (Gauge.ofNorm.cube k X).cube j T

/-- Mixed regularity gauge, all space. -/
abbrev Rg (k j : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  RgOn k j T univ

/-- Isotropic spacetime regularity gauge. -/
abbrev Iso (k : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  (Gauge.ofNorm.cube k {z : V 4 | z 0 ∈ T}).pull Ground.uncurry

/-- Space-local isotropic gauge. -/
abbrev IsoOn (k : ℕ) (T : Set ℝ) (X : Set (V 3)) : Gauge (Ground E) :=
  (Gauge.ofNorm.cube k {z : V 4 | z 0 ∈ T ∧ sp z ∈ X}).pull Ground.uncurry

/-- Mixed spatial Sobolev and temporal cube gauge. -/
abbrev WS (s : ℝ) (j : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  (torGauge (sob s)).cube j T

/-- Triangular mixed spatial Sobolev and temporal cube gauge. -/
def Tri (s : ℝ) (j : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  Gauge.all (fun i : Fin (j+1) => WS (s - (i.val : ℝ)) i T)

variable {k k' j j' : ℕ} {s s' r : ℝ} {T T' : Set ℝ} {X X' : Set (V 3)} {u v : Ground E}

/-! ## Spans and classical representatives -/

theorem Span.nonempty (hT : Span T) : T.Nonempty := hT.nontrivial.nonempty

theorem Span.univ : Span univ := ⟨convex_univ, nontrivial_univ⟩

theorem Span.Icc {a b : ℝ} (hab : a < b) : Span (Icc a b) :=
  ⟨convex_Icc .., a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩

theorem Span.Ioo {a b : ℝ} (hab : a < b) : Span (Ioo a b) :=
  let ⟨x, hx, hx'⟩ := exists_between hab
  let ⟨y, hy, hy'⟩ := exists_between hx'
  ⟨convex_Ioo .., x, ⟨hx,hx'⟩, y, ⟨hx.trans hy, hy'⟩, hy.ne⟩

theorem Span.interior_nonempty (hT : Span T) : (interior T).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hT.nontrivial.exists_lt
  have h := interior_mono (hT.convex.ordConnected.out hx hy)
  rw [interior_Icc] at h
  exact (nonempty_Ioo.mpr hxy).mono h

theorem Span.uniqueDiffOn (hT : Span T) : UniqueDiffOn ℝ T :=
  uniqueDiffOn_convex hT.convex hT.interior_nonempty

theorem convex_slab (hT : Convex ℝ T) : Convex ℝ {z : V 4 | z 0 ∈ T} :=
  hT.linear_preimage (LinearMap.proj 0 : V 4 →ₗ[ℝ] ℝ)

theorem Span.interior_slab_nonempty (hT : Span T) :
    (interior {z : V 4 | z 0 ∈ T}).Nonempty :=
  let ⟨t,ht⟩ := hT.interior_nonempty
  ⟨tx t 0, preimage_interior_subset_interior_preimage (continuous_apply 0) ht⟩

theorem Span.uniqueDiffOn_slab (hT : Span T) : UniqueDiffOn ℝ {z : V 4 | z 0 ∈ T} :=
  uniqueDiffOn_convex (convex_slab hT.convex) hT.interior_slab_nonempty

variable {t : ℝ} {z : V 4}

theorem Class.at (hu : u.Class k T) (hz : z 0 ∈ T) : ContDiffAt ℝ k u.uncurry z := by
  simpa only [tx_sp] using hu _ hz (sp z)

theorem Class.of_le (hu : u.Class k T) (hk : k' ≤ k) : u.Class k' T :=
  fun _ ht x => (hu _ ht x).of_le (by exact_mod_cast hk)

theorem Class.mono (hu : u.Class k T) (hT : T' ⊆ T) : u.Class k T' :=
  fun _ ht => hu _ (hT ht)

theorem Class.contDiffOn (hu : u.Class k T) :
    ContDiffOn ℝ k u.uncurry {z | z 0 ∈ T} :=
  fun _ hz => (hu.at hz).contDiffWithinAt

theorem class_of_contDiffOn (hT : IsOpen T)
    (hu : ContDiffOn ℝ k u.uncurry {z | z 0 ∈ T}) : u.Class k T :=
  fun _ ht _ => hu.contDiffAt ((hT.preimage (continuous_apply 0)).mem_nhds ht)

theorem Class.zero : (0 : Ground E).Class k T :=
  fun _ _ _ => contDiffAt_const

theorem Class.add (hu : u.Class k T) (hv : v.Class k T) : (u+v).Class k T :=
  fun _ ht x => (hu _ ht x).add (hv _ ht x)

theorem Class.neg (hu : u.Class k T) : (-u).Class k T :=
  fun _ ht x => (hu _ ht x).neg

theorem Class.sub (hu : u.Class k T) (hv : v.Class k T) : (u-v).Class k T :=
  fun _ ht x => (hu _ ht x).sub (hv _ ht x)

theorem Class.smul (hu : u.Class k T) (a : ℝ) : (a • u).Class k T :=
  fun _ ht x => contDiffAt_const.smul (hu _ ht x)

theorem Class.comp [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hu : u.Class k T) {g : E → F}
    (hg : ∀ t ∈ T, ∀ x, ContDiffAt ℝ k g (u t x)) :
    Class (fun t x => g (u t x)) k T := by
  intro t ht x
  exact ContDiffAt.comp _ (by rw [sp_tx]; exact hg _ ht x) (hu _ ht x)

theorem Class.space (hu : u.Class k T) (ht : t ∈ T) : ContDiff ℝ k (u t) := by
  have : u t = u.uncurry ∘ tx t := funext fun x => (u.uncurry_tx t x).symm
  rw [this, contDiff_iff_contDiffAt]
  exact fun x => (hu _ ht x).comp _ ((txCLE 3).contDiff.contDiffAt.comp _
    (contDiffAt_const.prodMk contDiffAt_id))

theorem Class.time (hu : u.Class k T) (ht : t ∈ T) (x) :
    ContDiffAt ℝ k (fun s => u s x) t := by
  have : (fun s => u s x) = u.uncurry ∘ (fun s => tx s x) :=
    funext fun s => (u.uncurry_tx s x).symm
  rw [this]
  exact (hu _ ht x).comp (f := fun s => tx s x) _ ((txCLE 3).contDiff.contDiffAt.comp _
    (contDiffAt_id.prodMk contDiffAt_const))

theorem Class.iteratedFDeriv_congr (hu : u.Class k T) (hv : v.Class k T)
    (hT : Span T) (e : EqOn u v T) :
    EqOn (iteratedFDeriv ℝ k u.uncurry) (iteratedFDeriv ℝ k v.uncurry) {z | z 0 ∈ T} := by
  have e' : EqOn u.uncurry v.uncurry {z | z 0 ∈ T} := fun _ hz => congrFun (e hz) _
  intro z hz
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn_slab (hu.at hz) hz,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn_slab (hv.at hz) hz]
  exact iteratedFDerivWithin_congr e' hz k

theorem Class.hasDerivAt (hu : u.Class 1 T) (ht : t ∈ T) (x) :
    HasDerivAt (fun s => u s x) (u.dt t x) t :=
  ((hu.time ht x).differentiableAt (by simp)).hasDerivAt

theorem Class.dt_congr (hu : u.Class 1 T) (hv : v.Class 1 T)
    (hT : Span T) (e : EqOn u v T) : EqOn u.dt v.dt T :=
  fun _ ht => funext fun x => UniqueDiffWithinAt.eq_deriv T (hT.uniqueDiffOn _ ht)
    (hu.hasDerivAt ht x).hasDerivWithinAt
    ((hv.hasDerivAt ht x).hasDerivWithinAt.congr_of_mem (fun _ hs => congrFun (e hs) x) ht)

theorem Class.dt_add (hu : u.Class 1 T) (hv : v.Class 1 T) :
    EqOn (u+v).dt (u.dt + v.dt) T :=
  fun _ ht => funext fun x => ((hu.hasDerivAt ht x).add (hv.hasDerivAt ht x)).deriv

theorem Class.dt_sub (hu : u.Class 1 T) (hv : v.Class 1 T) :
    EqOn (u-v).dt (u.dt - v.dt) T :=
  fun _ ht => funext fun x => ((hu.hasDerivAt ht x).sub (hv.hasDerivAt ht x)).deriv

theorem Class.dt_smul (hu : u.Class 1 T) (a : ℝ) :
    EqOn (a • u).dt (a • u.dt) T :=
  fun _ ht => funext fun x => ((hu.hasDerivAt ht x).const_smul a).deriv

theorem dt_eq_fderiv (hu : DifferentiableAt ℝ u.uncurry z) :
    u.dt.uncurry z = fderiv ℝ u.uncurry z (tx 1 0) := by
  let t := z 0
  let x := sp z
  have e : tx t x = z := tx_sp z
  have hj : HasDerivAt (fun s => tx s x) (tx 1 0) t :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id t).prodMk (hasDerivAt_const _ _))
  have h := HasFDerivAt.comp_hasDerivAt t (f := fun s => tx s x)
    (show HasFDerivAt u.uncurry (fderiv ℝ u.uncurry z) (tx t x) from e.symm ▸ hu.hasFDerivAt)
    hj
  simp only [Function.comp_def, uncurry_tx] at h
  exact h.deriv

theorem Class.dt (hu : u.Class (k+1) T) : u.dt.Class k T := by
  intro t ht x
  have h := hu _ ht x
  have hd := h.fderiv_right (m := (k : WithTop ℕ∞)) (by simp)
  refine (hd.clm_apply (contDiffAt_const (c := tx 1 0))).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by simp)] with z hz
  exact dt_eq_fderiv (hz.differentiableAt (by simp))

/-! ## Basic gauge laws -/

open Gauge

theorem RgOn_valid : (RgOn (E := E) k j T X).Valid := (ofNorm_valid.cube ..).cube ..

theorem Rg_valid : (Rg (E := E) k j T).Valid := RgOn_valid

theorem IsoOn_valid : (IsoOn (E := E) k T X).Valid :=
  (ofNorm_valid.cube ..).pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem Iso_valid : (Iso (E := E) k T).Valid :=
  (ofNorm_valid.cube ..).pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem WS_valid : (WS (E := E) s j T).Valid := (torGauge_valid _).cube ..

theorem Tri_valid : (Tri (E := E) s j T).Valid := all_valid fun _ => WS_valid

section
omit [NormedSpace ℝ E]

theorem RgOn_of_le (hu : RgOn k j T X u r) (hk : k' ≤ k) (hj : j' ≤ j) :
    RgOn k' j' T X u r :=
  ⟨hu.1, fun b hd _ ha hs => cube_of_le (hu.2 b (hd.trans hj) _ ha hs) hk⟩

theorem RgOn_mono (hu : RgOn k j T X u r) (hT : T' ⊆ T) (hX : X' ⊆ X) :
    RgOn k j T' X' u r :=
  ⟨hu.1, fun b hd _ ha hs => cube_mono ((cube_mono hu hT).2 b hd _ ha hs) hX⟩

theorem RgOn_apply (hu : RgOn k j T X u r) (ht : t ∈ T) : ofNorm.cube k X (u t) r :=
  cube_apply hu ht

theorem RgOn_eval (hu : RgOn k j T X u r) (ht : t ∈ T) {x} (hx : x ∈ X) :
    ‖u t x‖ ≤ r :=
  cube_apply (RgOn_apply hu ht) hx

open Ultra in
theorem RgOn_congr (hu : RgOn k j T X u r) (h : ∀ t ∈ T, EqOn (u t) (v t) X) :
    RgOn k j T X v r := by
  refine ⟨hu.1, fun b hd _ ha hs => cube_congr (hu.2 b hd _ ha hs) fun x hx => ?_⟩
  rw [cdif_apply, cdif_apply]
  exact cdif_congr fun _ hi => h _ (hs hi) hx

theorem Rg_of_le (hu : Rg k j T u r) (hk : k' ≤ k) (hj : j' ≤ j) : Rg k' j' T u r :=
  RgOn_of_le hu hk hj

theorem IsoOn_univ : IsoOn (E := E) k T univ = Iso k T := by
  simp only [IsoOn, Iso, mem_univ, and_true]

theorem IsoOn_of_le (hu : IsoOn k T X u r) (hk : k' ≤ k) : IsoOn k' T X u r :=
  cube_of_le hu hk

theorem IsoOn_mono (hu : IsoOn k T X u r) (hT : T' ⊆ T) (hX : X' ⊆ X) :
    IsoOn k T' X' u r :=
  cube_mono hu (fun _ hz => ⟨hT hz.1, hX hz.2⟩)

theorem IsoOn_congr (hu : IsoOn k T X u r) (h : ∀ t ∈ T, EqOn (u t) (v t) X) :
    IsoOn k T X v r :=
  cube_congr hu (fun _ hz => h _ hz.1 hz.2)

theorem Iso_of_le (hu : Iso k T u r) (hk : k' ≤ k) : Iso k' T u r :=
  cube_of_le hu hk

theorem Iso_mono (hu : Iso k T u r) (hT : T' ⊆ T) : Iso k T' u r :=
  cube_mono hu (fun _ hz => hT hz)

theorem Iso_congr (hu : Iso k T u r) (h : EqOn u v T) : Iso k T v r :=
  cube_congr hu (fun _ hz => congrFun (h hz) _)

theorem Iso_eval (hu : Iso k T u r) (ht : t ∈ T) (x) : ‖u t x‖ ≤ r := by
  rw [← uncurry_tx u]
  exact cube_apply hu ht

end

private theorem sob_mono_aux (hs : s' ≤ s) : sob (n := 3) s' ≤ sob s := by
  intro i
  refine Real.rpow_le_rpow_of_exponent_le ?_ hs
  rw [brk, Real.one_le_sqrt]
  exact le_add_of_nonneg_right (by positivity)

theorem WS_of_le (hu : WS s j T u r) (hs : s' ≤ s) (hj : j' ≤ j) : WS s' j' T u r :=
  ⟨hu.1, fun b hd _ ha ht => TorBall.wmono (hu.2 b (hd.trans hj) _ ha ht) (sob_mono_aux hs)⟩

theorem WS_mono (hu : WS s j T u r) (hT : T' ⊆ T) : WS s j T' u r :=
  cube_mono hu hT

theorem WS_congr (hu : WS s j T u r) (h : EqOn u v T) : WS s j T v r :=
  cube_congr hu h

theorem WS_apply (hu : WS s j T u r) (ht : t ∈ T) : TorBall (sob s) (u t) r :=
  cube_apply hu ht

theorem WS_per (hu : WS s j T u r) : u.Per T :=
  fun _ ht => (WS_apply hu ht).per

theorem WS_zero_iff :
    WS s 0 T u r ↔ 0 ≤ r ∧ ∀ t ∈ T, TorBall (sob s) (u t) r :=
  cube_zero_iff

theorem Tri_iff :
    Tri s j T u r ↔ ∀ i ≤ j, WS (s-i) i T u r :=
  ⟨fun hu i hi => hu.2 ⟨i, Nat.lt_succ_iff.mpr hi⟩,
    fun h => ⟨(h j le_rfl).1, fun i => h i (Nat.lt_succ_iff.mp i.2)⟩⟩

theorem Tri_of_le (hu : Tri s j T u r) (hs : s' ≤ s) (hj : j' ≤ j) : Tri s' j' T u r :=
  Tri_iff.mpr fun i hi => WS_of_le (Tri_iff.mp hu i (hi.trans hj)) (by gcongr) le_rfl

theorem Tri_mono (hu : Tri s j T u r) (hT : T' ⊆ T) : Tri s j T' u r :=
  ⟨hu.1, fun i => WS_mono (hu.2 i) hT⟩

theorem Tri_congr (hu : Tri s j T u r) (h : EqOn u v T) : Tri s j T v r :=
  ⟨hu.1, fun i => WS_congr (hu.2 i) h⟩

theorem Tri_ws (hu : Tri s j T u r) (hs : s' ≤ s-j') (hj : j' ≤ j) : WS s' j' T u r :=
  WS_of_le (Tri_iff.mp hu j' hj) hs le_rfl

theorem Tri_ws_zero (hu : Tri s j T u r) : WS s 0 T u r :=
  Tri_ws hu (by simp) (Nat.zero_le _)

theorem Tri_apply (hu : Tri s j T u r) (ht : t ∈ T) : TorBall (sob s) (u t) r :=
  WS_apply (Tri_ws_zero hu) ht

theorem Tri_per (hu : Tri s j T u r) : u.Per T :=
  WS_per (Tri_ws_zero hu)

theorem WS_tri (hu : WS s j T u r) : Tri s j T u r :=
  Tri_iff.mpr fun _ hi => WS_of_le hu (sub_le_self _ (Nat.cast_nonneg _)) hi

/-! ## Isotropic vs mixed regularity -/

section
omit [NormedSpace ℝ E]

private theorem tx_norm (p : ℝ × V 3) : ‖txCLE 3 p‖ ≤ ‖p‖ := by
  rw [txCLE_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _), Prod.norm_def]
  intro i
  cases i using Fin.cases with
  | zero => exact le_max_left ..
  | succ i => rw [tx_succ]; exact (norm_le_pi_norm p.2 i).trans (le_max_right ..)

private theorem tx_symm_norm (z : V 4) : ‖(txCLE 3).symm z‖ ≤ ‖z‖ :=
  max_le (norm_le_pi_norm z 0) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm z i.succ)

theorem IsoOn_iff :
    IsoOn k T X u r ↔ ofNorm.cube k (T ×ˢ X) (Function.uncurry u) r := by
  constructor
  · intro h
    refine cube_congr (cube_comp (L := txCLE 3) h ?_ ?_) ?_
    · intro b y hy
      simpa only [one_mul] using hy.map (txCLE 3) zero_le_one fun z => by
        rw [one_mul]
        exact tx_norm z
    · intro p hp
      rw [txCLE_apply, mem_ofPred, sp_tx]
      exact hp
    · exact fun _ _ => uncurry_tx ..
  · intro h
    refine cube_comp (L := (txCLE 3).symm) h ?_ fun _ hz => hz
    intro b y hy
    simpa only [one_mul] using hy.map (txCLE 3).symm zero_le_one fun z => by
      rw [one_mul]
      exact tx_symm_norm z

theorem IsoOn_rg (hu : IsoOn k T X u r) (hk : k'+j ≤ k) : RgOn k' j T X u r :=
  cube_curry (f := Function.uncurry u) (cube_of_le (IsoOn_iff.mp hu) (by omega))

theorem Iso_rg (hu : Iso k T u r) (hk : k'+j ≤ k) : Rg k' j T u r :=
  IsoOn_rg (by rw [IsoOn_univ]; exact hu) hk

end

theorem IsoOn_of_rg (hu : ∀ k' j, k'+j = k → RgOn k' j T X u r) :
    IsoOn k T X u (2^k*r) :=
  IsoOn_iff.mpr (ofNorm_valid.cube_uncurry fun _ _ h => hu _ _ (by omega))

theorem Iso_of_rg (hu : ∀ k' j, k'+j = k → Rg k' j T u r) :
    Iso k T u (2^k*r) :=
  by rw [← IsoOn_univ]; exact IsoOn_of_rg hu

theorem RgOn_iso (hu : RgOn k k T X u r) : IsoOn k T X u (2^k*r) :=
  IsoOn_of_rg fun _ _ h => RgOn_of_le hu (by omega) (by omega)

theorem Rg_iso (hu : Rg k k T u r) : Iso k T u (2^k*r) :=
  Iso_of_rg fun _ _ h => Rg_of_le hu (by omega) (by omega)

/-! ## Operations on codomains -/

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem clm_op (L : E →L[ℝ] F) : (ofNorm.op ofNorm) L ‖L‖ :=
  ⟨norm_nonneg _, fun x _ hx =>
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))⟩

theorem IsoOn_clm (hu : IsoOn k T X u r) (L : E →L[ℝ] F) :
    IsoOn k T X (fun t x => L (u t x)) (‖L‖ * r) :=
  cube_map (f := u.uncurry) L (clm_op L) hu

theorem Iso_clm (hu : Iso k T u r) (L : E →L[ℝ] F) :
    Iso k T (fun t x => L (u t x)) (‖L‖ * r) :=
  cube_map (f := u.uncurry) L (clm_op L) hu

theorem RgOn_clm (hu : RgOn k j T X u r) (L : E →L[ℝ] F) :
    RgOn k j T X (fun t x => L (u t x)) (‖L‖ * r) :=
  cube_map (f := u) (L.toLinearMap.compLeft (V 3))
    ⟨norm_nonneg _, fun _ _ hx => cube_map L (clm_op L) hx⟩ hu

theorem WS_clm (hu : WS s j T u r) (L : E →L[ℝ] F) :
    WS s j T (fun t x => L (u t x)) (‖L‖ * r) :=
  cube_map (f := u) (L.toLinearMap.compLeft (V 3))
    ⟨norm_nonneg _, fun _ _ hx => TorBall.clm hx L⟩ hu

theorem Tri_clm (hu : Tri s j T u r) (L : E →L[ℝ] F) :
    Tri s j T (fun t x => L (u t x)) (‖L‖ * r) :=
  Tri_iff.mpr fun _ hi => WS_clm (Tri_iff.mp hu _ hi) L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground
