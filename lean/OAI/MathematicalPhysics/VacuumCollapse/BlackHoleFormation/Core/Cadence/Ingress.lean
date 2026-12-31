module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reprise
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Lane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreCadenceDrift

/-!
Bookkeeping for the fixed station, chamber domains, launch
estimates in I and the score for echo extraction. This file also gives
basic clock and window lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-!
# Interface for echo extraction

The merger will furnish a `Score`: uniform closeness at finite high order,
and exponential synchronization with self after the refrain and with an
external `Guide` at the same index. The `Guide` is chosen before launch
and determines the `Reprise`. It has no regularity requirements.
-/

@[expose] public section

def zone := {x : V 4 | rad (sp x) < 0.1302}

def inLane : Lane (V 4) := ⟨zone, fun p => p 0, fun t => tx t 0⟩
def outLane : Lane (V 4) := ⟨univ, fun p => -p 0, fun t => tx (-t) 0⟩
def driftLane : Lane ℝ := ⟨univ, id, id⟩

def high (r : ℕ) := order r + 2

lemma spare (r : ℕ) : high r + 6 ≤ reserve r := by
  unfold high order reserve; omega

lemma high_le (r : ℕ) : high r ≤ reserve r :=
  (Nat.le_add_right ..).trans (spare _)

lemma order_high (r : ℕ) : order r ≤ high r := Nat.le_add_right ..

def StableSlice (s : Set (V 4)) (g : V 4 → Mat 4 4) : Prop :=
  ∃ ε > 0, ∀ x ∈ s, ∀ a : Mat 4 4, a.IsSymm → ‖a - g x‖ ≤ ε → Sliced a

class UniformBase [Target] [BaseStation] : Prop where
  bounded_i : Bounded (reserve Target.r) zone BaseStation.i
  bounded_e : Bounded (reserve Target.r) univ BaseStation.e
  slice_i : StableSlice zone BaseStation.i
  slice_e : StableSlice univ BaseStation.e

class Guide where
  i : ℕ → V 4 → Mat 4 4
  e : ℕ → V 4 → Mat 4 4
  d : ℕ → ℝ → ℝ

class Score [BaseStation] [Stride] [Refrain] [Guide] [Run] [IField] [EField] : Prop where
  near_i : Close (high Run.r) inLane.forward IField.i BaseStation.i
  near_e : Close (high Run.r) univ EField.e BaseStation.e
  near_d : Close (high Run.r) univ (fun n => deriv (IField.c n)) 0
  lock_i : ∀ᶠ n in atTop, inLane.Lock (Refrain.T n) (IField.i n) (Guide.i n)
  lock_e : ∀ᶠ n in atTop, outLane.Lock (Refrain.T n) (EField.e n) (Guide.e n)
  lock_d : ∀ᶠ n in atTop, driftLane.Lock (Refrain.T n) (deriv (IField.c n)) (Guide.d n)

end

/-! Coordinates, clocks and periodicity. -/

public section

lemma open_zone : IsOpen zone :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma tx_sum (a b : ℝ) : (tx (a+b) 0 : V 4) = tx a 0 + tx b 0 := by
  rw [← tx_add, zero_add]

lemma tx_opp (a : ℝ) : (tx (-a) 0 : V 4) = -tx a 0 := by
  rw [← tx_neg, neg_zero]

lemma in_valid : inLane.Valid where
  open_domain := open_zone
  ct := continuous_apply 0
  shift _ _ := rfl
  mem t {x} hx := by
    change rad (sp (tx t 0 + x)) < _
    rw [sp_add, sp_tx, zero_add]
    exact hx
  add := tx_sum

lemma out_valid : outLane.Valid where
  open_domain := isOpen_univ
  ct := (continuous_apply 0).neg
  shift t x := by
    change -(-t + x 0) = _
    rw [neg_add, neg_neg]
    rfl
  mem _ _ _ := trivial
  add a b := by
    change (tx (-(a+b)) 0 : V 4) = _
    rw [neg_add, tx_sum]
    rfl

lemma drift_valid : driftLane.Valid :=
  ⟨isOpen_univ, continuous_id, fun _ _ => rfl, fun _ {_} _ => trivial, fun _ _ => rfl⟩

lemma out_decay {F : Type*} [SeminormedAddCommGroup F] (f : V 4 → F) :
    Decay outLane.tail outLane.clock f ↔
    Decay (comap (fun p => p 0) atBot) (fun p => p 0) f := by
  have ht : outLane.tail = comap (fun p => p 0) atBot := by
    change comap (Neg.neg ∘ fun p : V 4 => p 0) atTop ⊓ principal univ = _
    rw [principal_univ, inf_top_eq, ← comap_comap, comap_neg_atTop]
  rw [ht]
  simp only [Decay, outLane, abs_neg]

lemma drift_tail : driftLane.tail = atTop := by
  simp only [Lane.tail, driftLane, comap_id, principal_univ, inf_top_eq]

variable {F : Type*} {f : V 4 → F} {t : ℝ}

lemma period_n (h : Function.Periodic f (tx t 0)) (n : ℕ) :
    Function.Periodic f (tx (n*t) 0) := by
  change Function.Periodic f (inLane.step _)
  rw [in_valid.nsmul]
  exact h.nsmul _

lemma period_z (h : Function.Periodic f (tx t 0)) (n : ℤ) :
    Function.Periodic f (tx (n*t) 0) := by
  have he : (tx (n*t) 0 : V 4) = n • tx t 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
  rw [he]
  exact h.zsmul _

lemma period_neg (h : Function.Periodic f (tx t 0)) :
    Function.Periodic f (tx (-t) 0) := by
  rw [tx_opp]
  exact h.neg

end

/-!
Periodicity and uniformization lemmas. In particular it suffices to prove
window convergence on just one time interval of length P (endpoints included).
-/

@[expose] public section
open SmoothBranching.Extensions

variable [BaseStation]

def shift (k : ℤ) : V 4 := tx (k*P) 0

def frame (a : ℝ) := slabReps (Icc a (a+P))

lemma compact_frame (a : ℝ) : IsCompact (frame a) :=
  isCompact_slabReps isCompact_Icc

lemma center [BaseOK] (a : ℝ) (x : V 4) :
    ∃ k : ℤ, ∃ y : V 4, y 0 ∈ Icc a (a+P) ∧ x = shift k + y := by
  obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico BaseOK.P_pos (x 0) a).exists
  rw [zsmul_eq_mul] at hk
  exact ⟨k, x-shift k, Ico_subset_Icc_self hk, (add_sub_cancel _ _).symm⟩

lemma show_frame [BaseOK] (a : ℝ) (x : V 4) :
    ∃ k m, ∃ y ∈ frame a, x = shift k + y + latt4 m := by
  obtain ⟨k, y, hy, rfl⟩ := center a x
  obtain ⟨m, hm⟩ := exists_reduce4 y
  refine ⟨k, -m, reduce4 y, reduce4_mem_slabReps hy, ?_⟩
  rw [latt4_neg, hm, ← add_assoc, add_neg_cancel_right]

variable {F : Type*}

omit [BaseStation] in
lemma space_period {g : V 4 → F} (h : PerOn univ g) (m : Freq) :
    Function.Periodic g (latt4 m) :=
  fun _ => h.add_latt4 (by trivial) _

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {g : V 4 → F}

omit [BaseStation] in
lemma j_period {a : V 4} (h : Function.Periodic g a) :
    Function.Periodic (jnorm k g) a := by
  intro x
  rw [← jnorm_comp_add_right, funext h]

lemma close_frame [BaseOK] {f : ℕ → V 4 → F} {a : ℝ}
    (time : Function.Periodic g (tx P 0))
    (space : PerOn univ g)
    (cd : ∀ᶠ n in atTop, ContDiff ℝ k (f n) ∧ PerOn univ (f n))
    (h : ∀ x ∈ frame a, TendsCAt k shallow (fun i y => f i.1 (shift i.2 + y)) g x) :
    Close k univ f g := by
  intro ε he
  have hb : ∀ᶠ i in shallow, ∀ y ∈ frame a, jnorm k (f i.1 - g) (shift i.2+y) ≤ ε :=
    (compact_frame a).eventually_all fun x hx =>
      (((h x hx).tendsto_jnorm_sub le_rfl).eventually (ge_mem_nhds he)).mono fun z hz =>
        (shift_error _ _ _ _ (period_z time _)).symm.le.trans hz
  filter_upwards [cd, eventually_shallower.mp hb] with n hc hb x _
  refine ⟨hc.1.contDiffAt, ?_⟩
  obtain ⟨i, m, y, hy, rfl⟩ := show_frame a x
  rw [j_period (g := f n - g) (space_period (hc.2.sub space) m)]
  exact hb i y hy

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
def Returns (s K : Set (V 4)) (g : V 4 → F) : Prop :=
  ∀ x ∈ s, ∃ a, Function.Periodic g a ∧ ∃ y ∈ K, x = y + a

variable {s K : Set (V 4)}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma returns_frame [BaseOK] (a : ℝ) (time : Function.Periodic g (tx P 0))
    (space : PerOn univ g) :
    Returns univ (frame a) g := by
  intro x _
  obtain ⟨k, m, y, hy, rfl⟩ := show_frame a x
  exact ⟨shift k + latt4 m, (period_z time k).add_period (space_period space m),
    y, hy, by abel⟩

omit [BaseStation] in
lemma Returns.bounded (h : Returns s K g) (hK : IsCompact K) (cd : ContDiff ℝ k g) :
    Bounded k s g := by
  obtain ⟨B, hB⟩ := (hK.image cd.continuous_jnorm).bddAbove
  refine ⟨B, fun x hx => ⟨cd.contDiffAt, ?_⟩⟩
  obtain ⟨a, ha, y, hy, rfl⟩ := h x hx
  rw [j_period ha]
  exact hB ⟨y, hy, rfl⟩

omit [BaseStation] in
lemma Returns.stable {g : V 4 → Mat 4 4} (h : Returns s K g) (hK : IsCompact K)
    (cd : Continuous g) (hs : ∀ x ∈ K, Sliced (g x)) :
    StableSlice s g := by
  have hi : g '' K ⊆ interior {a | a.IsSymm → Sliced a} := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hs x hx).eventually_symm
  obtain ⟨ε, he, hε⟩ := (hK.image cd).exists_cthickening_subset_open isOpen_interior hi
  refine ⟨ε, he, fun x hx b sym hb => ?_⟩
  obtain ⟨a, ha, y, hy, rfl⟩ := h x hx
  rw [ha y, ← dist_eq_norm] at hb
  exact interior_subset (hε (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨y, hy, rfl⟩ hb)) sym

end

/-!
Comparison information at launch. Uniform in the entire chamber domain;
drift increments can equally be viewed in fixed-size time windows.
-/

@[expose] public section

lemma cd_d {c : ℝ → ℝ} (h : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (deriv c) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

lemma finite (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

variable [Run] [BaseStation] [IField]

def tunnel := {x : V 4 | -IField.margin < x 0 ∧ x ∈ zone}

omit [Run] [BaseStation] in
lemma open_tunnel : IsOpen tunnel :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter open_zone

omit [Run] [BaseStation] in
lemma tunnel_maps {t : ℝ} (ht : 0 ≤ t) : MapsTo (fun y => tx t 0 + y) tunnel tunnel :=
  fun _ hx => ⟨hx.1.trans_le (le_add_of_nonneg_left ht), in_valid.mem _ hx.2⟩

class Trajectory : Prop where
  near_i : Close (reserve Run.r) tunnel IField.i i
  near_d : Close (reserve Run.r) univ (fun n => deriv (IField.c n)) 0
  drift : ∀ᶠ n in atTop, IField.c n 0 = 0 ∧ ContDiff ℝ ∞ (IField.c n)
  small : Tendsto Run.lambda atTop (𝓝 0)
  higher : ∀ᶠ n in atTop, Bounded (⌈P⌉₊ + 100) tunnel (IField.i n) ∧
    Bounded (⌈P⌉₊ + 100) univ (deriv (IField.c n))

namespace Trajectory

open scoped SmoothBranching.Assembly.Target
variable [Trajectory] {I : Type*} {l : Filter I} {n : I → ℕ}

lemma slide_d (hn : Tendsto n l atTop) (a : I → ℝ) (t : ℝ) :
    TendsCAt (reserve Run.r) l (fun j s => deriv (IField.c (n j)) (a j + s)) 0 t :=
  near_d.slide hn (fun _ _ => rfl) contDiffAt_const (.of_forall fun _ => trivial)

lemma slide_c (hn : Tendsto n l atTop) (a : I → ℝ) (t : ℝ) :
    TendsCAt (reserve Run.r) l
      (fun j s => IField.c (n j) (a j + s) - IField.c (n j) (a j)) 0 t :=
  increments ((hn.eventually drift).mono fun _ h =>
    ⟨(cd_d h.2).continuous, fun _ => (h.2.differentiable (by simp) _).hasDerivAt⟩) (slide_d hn a) t

lemma slide_i [UniformBase] (hn : Tendsto n l atTop) {a : I → ℝ}
    (ha : ∀ᶠ j in l, 0 ≤ a j) (hp : ∀ j, Function.Periodic i (tx (a j) 0))
    {x} (hx : x ∈ tunnel) :
    TendsCAt (reserve Run.r) l (fun j y => IField.i (n j) (tx (a j) 0 + y)) i x := by
  refine near_i.slide hn hp (UniformBase.bounded_i.cd x hx.2) ?_
  filter_upwards [tendsto_fst.eventually ha, tendsto_snd.eventually (open_tunnel.eventually_mem hx)]
    with ⟨j, y⟩ hj hy
  exact tunnel_maps hj hy

end Trajectory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
