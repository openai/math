module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-! ## Console rack

Input side of the environment controls. Uniformly over time and tracks
of calibration biases we estimate the contributions that go into the
linear actuator, based on field data at the listeners.

* A packet of signals can be checked out at the current cell against
  its fields and bias, linearly. Ignore allocator and only check
  when active.
* Volume at the cell is controlled by field values on listeners
  (and any bias). This in turn suffices to estimate the actuation
  in **any** jets.
* Fields for the actual and formally differentiated signals arise
  by the same local packing routine and its derivative, so packet
  bounds follow from ordinary Taylor bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter WJ PDE EAlg EAlg.Reduced Ha
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z
local notation "Track" => ℤ → ℝ

/-! ### Uniformity -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ground E} {T : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma periodic_pad (hp : Function.Periodic v T) (x : X) (m : ℤ) :
    v.uncurry (x + tx (m * T) 0) = v.uncurry x := by
  simp only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero]
  exact congrFun (period_add T hp m (x 0)) _

lemma profile_bound {k : ℕ} (hT : 0 < T)
    (hv : Profile k v) (hp : Function.Periodic v T) :
    ∃ B > 0, ∀ x, jnorm k v.uncurry x ≤ B := by
  obtain ⟨B, hB, e⟩ := per_bound (k := k) hv.cd (fun t => hv.per t)
    (isCompact_Icc (a := 0) (b := T))
  refine ⟨B, hB, fun x => ?_⟩
  let m := SmoothBranching.cycle T (x 0)
  let d : X := tx (m * T) 0
  have he : (fun z => v.uncurry (z + d)) = v.uncurry :=
    funext fun z => periodic_pad hp z m
  rw [← sub_add_cancel x d, ← jnorm_comp_add_right, he]
  exact e _ (Ico_subset_Icc_self (phase_mem hT (x 0)))

end

lemma fin_cap {n : ℕ} {p : ℕ → ℝ → Prop} (h : ∀ i < n, ∃ B > 0, p i B)
    (mo : ∀ i, Monotone (p i)) : ∃ B > 0, ∀ i < n, p i B := by
  induction n with
  | zero => exact ⟨_, zero_lt_one, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨C, hC, e⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨B, hB, f⟩ := h n (by omega)
    refine ⟨max C B, lt_max_of_lt_left hC, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact mo i (le_max_left ..) (e i hi)
    · exact mo i (le_max_right ..) f

/-! ### Taps -/

def OnAir (d : Console) (x : X) := d.active (x 0)

section
variable {n : ℕ} {v : Ground (V n)} {u w : V 4 → V n} {d : Console} {x : V 4}

def tap (d : Console) (x : X) (v : Ground (V n)) (u : X → V n) :=
  sample d.setup.span (d.cell (x 0)) (fun t z => v t z ⬝ᵥ u (tx t z))

structure Pickup (d : Console) (v : Ground (V n)) : Prop where
  profile : Profile ⊤ v
  per : Function.Periodic v d.T
  foot (x : X) : d.OnAir x →
    window d.setup.span (d.cell (x 0)) ∩ footprint v ⊆ d.listens x

def audible {E : Type} [TopologicalSpace E] (d : Console) (x : X) (f : X → E) :=
  ∀ y ∈ d.listens x, ContinuousAt f y

lemma Pickup.congr (h : d.Pickup v) (a : d.OnAir x)
    (e : EqOn u w (d.listens x)) : d.tap x v u = d.tap x v w := by
  refine sample_dot_congr (u := Ground.curry u) (u' := Ground.curry w) ?_
  simp only [Ground.uncurry_curry]
  exact fun y hy hy' => e (h.foot x a ⟨hy, hy'⟩)

lemma Pickup.cont (h : d.Pickup v) (a : d.OnAir x) (hu : d.audible x u) :
    sampleCont d.setup.span (d.cell (x 0)) (fun t z => v t z ⬝ᵥ u (tx t z)) := by
  refine sampleCont_dot (u := Ground.curry u) h.profile.cd.continuous ?_
  rw [Ground.uncurry_curry]
  exact fun y hy hy' => hu y (h.foot x a ⟨hy, hy'⟩)

lemma Pickup.sub (h : d.Pickup v) (a : d.OnAir x)
    (hu : d.audible x u) (hw : d.audible x w) :
    d.tap x v (u - w) = d.tap x v u - d.tap x v w := by
  simp only [tap, Pi.sub_apply, dotProduct_sub]
  exact sample_sub (h.cont a hu) (h.cont a hw)

lemma tap_smul (c : ℝ) : d.tap x v (c • u) = c • d.tap x v u := by
  simp only [tap, Pi.smul_apply, dotProduct_smul]
  exact sample_smul ..

lemma tap_zero : d.tap x v 0 = 0 := by
  simp only [tap, Pi.zero_apply, dotProduct_zero]
  exact sample_zero

def TapBound (d : Console) (v : Ground (V n)) (B : ℝ) : Prop :=
  ∀ {x}, d.OnAir x → ∀ {r}, 0 ≤ r → ∀ {u}, (∀ y ∈ d.listens x, ‖u y‖ ≤ r) →
    |d.tap x v u| ≤ B * r

lemma tap_mono : Monotone (d.TapBound v) :=
  fun _ _ e h _ a _ hr _ hu => (h a hr hu).trans (mul_le_mul_of_nonneg_right e hr)

lemma Pickup.bound (h : d.Pickup v) (t : d.Timing) : ∃ B > 0, d.TapBound v B := by
  obtain ⟨B, hB, b⟩ := profile_bound (k := 0) t.per.pos (h.profile.of_le le_top) h.per
  simp only [jnorm_zero] at b
  let C := (n + 1) * B
  have bs := t.per.span_pos
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C * (d.setup.span / 2), by positivity, fun {x} a {r} hr {u} hu => ?_⟩
  rw [mul_right_comm, ← Real.norm_eq_abs]
  apply sample_bound bs
  intro z hz q hq
  by_cases e : v z q = 0
  · rw [e, zero_dotProduct, norm_zero]; positivity
  have hv := b (tx z q)
  rw [Ground.uncurry_tx] at hv
  have hu := hu _ (h.foot x a ⟨tx_mem_window.mpr ⟨hz, hq⟩, tx_mem_footprint hq e⟩)
  calc
    _ ≤ ∑ i : Fin n, B * r := norm_sum_le_of_le _ fun i _ => by
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans hv) ((norm_le_pi_norm _ i).trans hu)
        (norm_nonneg _) hB.le
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C, mul_assoc]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end

namespace Mounted

variable {d : Console} (h : d.Mounted)
include h

lemma sensors : (d.deck 0).sensors ⊆ {y | rad (sp y) ≤ 0.120} :=
  union_subset (fun y hy => show rad (sp y) ≤ 0.120 from
      (h.right.supp (d.setup.sensors_subset hy)).le)
    (fun y hy => show rad (sp y) ≤ 0.120 from le_trans (d.roll.footprint_recv hy) (by norm_num))

lemma samples (x : X) (a : d.OnAir x) :
    window d.setup.span (d.cell (x 0)) ∩ (d.deck 0).sensors ⊆ d.listens x := by
  rintro y ⟨hy, hs⟩
  have pad := mul_pos (show (0 : ℝ)<4 by norm_num) h.pos
  have he := (h.timed 0).sensors pad h.per.span_pos hs
  refine ⟨a, ?_, h.sensors hs⟩
  rw [← h.first hy.1]
  exact he

lemma x_pickup (i) : d.Pickup (d.setup.recvX i) :=
  ⟨h.right.smooth.recvX i, h.per.recvX i, fun x a _ hy =>
    h.samples x a ⟨hy.1, Or.inl (d.setup.recvX_subset i hy.2)⟩⟩

lemma c_pickup (i) : d.Pickup (d.setup.recvC i) :=
  ⟨h.right.smooth.recvC i, h.per.recvC i, fun x a _ hy =>
    h.samples x a ⟨hy.1, Or.inl (d.setup.recvC_subset i hy.2)⟩⟩

lemma scale_pickup : d.Pickup d.roll.recv :=
  ⟨(h.valid.paint_smooth 0 ⊤).recv, h.valid.recv_periodic,
    fun x a _ hy => h.samples x a ⟨hy.1, Or.inr hy.2⟩⟩

end Mounted

/-! ### Packets -/

local notation "Sig" => Signals ℝ
local notation "F" => V 4 → V 10 × V 4

def first (b : F) (x : X) := (b x).1
def second (b : F) (x : X) := (b x).2

structure Packet (d : Console) (x : X) (m : Sig) (b : F) (α : ℝ) : Prop where
  cont : d.audible x b
  slotX : d.OnAir x → ∀ i, m.x (d.cell (x 0)) i = d.tap x (d.setup.recvX i) (first b)
  slotC : d.OnAir x → ∀ i, m.c (d.cell (x 0)) i = d.tap x (d.setup.recvC i) (second b)
  scale : d.OnAir x → m.scale (d.cell (x 0)) = d.tap x d.roll.recv (first b) - α

namespace Packet

variable {d : Console} {x : X} {m n : Sig} {b c : F} {α γ : ℝ}

lemma x_cont (p : d.Packet x m b α) : d.audible x (first b) :=
  fun _ hy => (p.cont _ hy).fst

lemma c_cont (p : d.Packet x m b α) : d.audible x (second b) :=
  fun _ hy => (p.cont _ hy).snd

lemma sub (h : d.Mounted) (p : d.Packet x m b α) (q : d.Packet x n c γ) :
    d.Packet x (m - n) (b - c) (α - γ) where
  cont y hy := (p.cont y hy).sub (q.cont y hy)
  slotX a i := (congrArg₂ _ (p.slotX a i) (q.slotX a i)).trans
    ((h.x_pickup i).sub a p.x_cont q.x_cont).symm
  slotC a i := (congrArg₂ _ (p.slotC a i) (q.slotC a i)).trans
    ((h.c_pickup i).sub a p.c_cont q.c_cont).symm
  scale a := by
    refine (congrArg₂ (· - ·) (p.scale a) (q.scale a)).trans ?_
    rw [sub_sub_sub_comm, ← h.scale_pickup.sub a p.x_cont q.x_cont]
    rfl

lemma smul (p : d.Packet x m b α) (t : ℝ) :
    d.Packet x (t • m) (t • b) (t • α) where
  cont y hy := (p.cont y hy).const_smul _
  slotX a i := (congrArg (t • ·) (p.slotX a i)).trans (tap_smul _).symm
  slotC a i := (congrArg (t • ·) (p.slotC a i)).trans (tap_smul _).symm
  scale a := by
    refine (congrArg (t • ·) (p.scale a)).trans ?_
    rw [smul_sub, ← tap_smul]
    rfl

end Packet

def ScaleOK (d : Console) (x : X) (m : Sig) (r : ℝ) : Prop :=
  d.OnAir x → |m.scale (d.cell (x 0))| ≤ r

structure Volume (d : Console) (x : X) (m : Sig) (r : ℝ) : Prop where
  slotX : d.OnAir x → ∀ i < d.setup.nx, |m.x (d.cell (x 0)) i| ≤ r
  slotC : d.OnAir x → ∀ i < d.setup.nc, |m.c (d.cell (x 0)) i| ≤ r
  scale : d.ScaleOK x m r

lemma Mounted.volume {d : Console} (h : d.Mounted) :
    ∃ L > 0, ∀ {x m b α}, d.Packet x m b α → ∀ {r}, 0 ≤ r →
      (α = 0 ∨ d.ScaleOK x m r) → (∀ y ∈ d.listens x, ‖b y‖ ≤ r) →
      d.Volume x m (L * r) := by
  obtain ⟨U, -, e⟩ := fin_cap (n := d.setup.nx)
    (fun i _ => (h.x_pickup i).bound h.toTiming) (fun _ => tap_mono)
  obtain ⟨V, -, f⟩ := fin_cap (n := d.setup.nc)
    (fun i _ => (h.c_pickup i).bound h.toTiming) (fun _ => tap_mono)
  obtain ⟨S, -, g⟩ := h.scale_pickup.bound h.toTiming
  let L := max 1 (max (max U V) S)
  have one : 1 ≤ L := le_max_left ..
  have bounds : (U ≤ L ∧ V ≤ L) ∧ S ≤ L := by
    rw [← max_le_iff, ← max_le_iff]
    exact le_max_right ..
  refine ⟨L, zero_lt_one.trans_le one, ?_⟩
  intro x m b α p r hr hs hb
  have bx : ∀ y ∈ d.listens x, ‖first b y‖ ≤ r :=
    fun y hy => (norm_fst_le _).trans (hb y hy)
  have bc : ∀ y ∈ d.listens x, ‖second b y‖ ≤ r :=
    fun y hy => (norm_snd_le _).trans (hb y hy)
  refine ⟨fun a i hi => ?_, fun a i hi => ?_, fun a => ?_⟩
  · rw [p.slotX a i]; exact tap_mono bounds.1.1 (e i hi) a hr bx
  · rw [p.slotC a i]; exact tap_mono bounds.1.2 (f i hi) a hr bc
  · rcases hs with rfl | hs
    · rw [p.scale a, sub_zero]; exact tap_mono bounds.2 g a hr bx
    · exact (hs a).trans (le_mul_of_one_le_left hr one)

/-! ### Small-change estimate -/

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure LocalCost (f : E → G) (K : Set E) (B : ℝ) : Prop where
  bound {x} : x ∈ K → ‖f x‖ ≤ B
  lip {x y r} : x ∈ K → y ∈ K → ‖x - y‖ ≤ r → ‖f x - f y‖ ≤ B * r
  deriv {x v r} : x ∈ K → ‖v‖ ≤ r → ‖fderiv ℝ f x v‖ ≤ B * r
  error {x y r} : x ∈ K → y ∈ K → ‖x - y‖ ≤ r →
    ‖f x - f y - fderiv ℝ f y (x - y)‖ ≤ B * r ^ 2

lemma local_cost [FiniteDimensional ℝ E] [CompleteSpace G] {f : E → G}
    {K} (hc : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ B ≥ 1, LocalCost f K B := by
  obtain ⟨S, hs, e, diag⟩ := exists_secant 1 hc hf
  obtain ⟨R, hr, g, -⟩ := exists_secant 0 (hc.prod hc) (fun _ _ => hs.contDiffAt)
  obtain ⟨u, hu⟩ := hc.exists_bound_of_continuousOn
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  obtain ⟨w, hw⟩ := (hc.prod hc).exists_bound_of_continuousOn hs.continuous.continuousOn
  obtain ⟨t, ht⟩ := ((hc.prod hc).prod (hc.prod hc)).exists_bound_of_continuousOn
    hr.continuous.continuousOn
  let B := max (max 1 u) (max w t)
  obtain ⟨⟨b, bu⟩, bw, bt⟩ : (1 ≤ B ∧ u ≤ B) ∧ w ≤ B ∧ t ≤ B := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨B, b, ⟨fun hx => (hu _ hx).trans bu, ?_, ?_, ?_⟩⟩
  · intro x y r hx hy h
    rw [e x hx y hy]
    exact (S _).le_of_opNorm_le_of_le ((hw _ ⟨hx, hy⟩).trans bw) h
  · intro x v r hx h
    rw [← diag _ hx]
    exact (S _).le_of_opNorm_le_of_le ((hw _ ⟨hx, hx⟩).trans bw) h
  · intro x y r hx hy h
    rw [e x hx y hy, ← diag _ hy, ← sub_apply, sq, ← mul_assoc]
    refine ContinuousLinearMap.le_of_opNorm_le_of_le _ ?_ h
    rw [g _ ⟨hx, hy⟩ _ ⟨hy, hy⟩]
    exact (R _).le_of_opNorm_le_of_le ((ht _ ⟨⟨hx, hy⟩, hy, hy⟩).trans bt)
      (by simpa [Prod.norm_def] using h)
end

/-! ### Local processing -/

local notation "Buffer" => Param × Jet1 Z

def pack (z : Buffer) : Z × X := (z.2.1, C z)

lemma pack_cd {z} (hz : Good z.2.1) : ContDiffAt ℝ ∞ pack z :=
  contDiffAt_snd.fst.prodMk (C_cd contDiffAt_id hz)

variable (d : Console)

def buf (u : Field) (x : X) : Buffer := (d.localEnv x, j1 u x)

def input (u : Field) : F := pack ∘ d.buf u

def dinput (u w : Field) (x : X) : Z × X :=
  (w x, fderiv ℝ C (d.buf u x) (0, j1 w x))

def impulse (δ : Track) (u : Field) : Sig := (d.deck δ).signals (Ground.curry u)
def dimpulse (u w : Field) : Sig :=
  (d.deck 0).dsignals (Ground.curry u) (Ground.curry w)

def bias (δ : Track) (x : X) : ℝ := d.roll.bias δ (d.cell (x 0))

lemma dinput_eq (u w : Field) (x : X) (hu : Good (u x)) :
    d.dinput u w x = fderiv ℝ pack (d.buf u x) (0, j1 w x) := by
  have h : DifferentiableAt ℝ C (d.buf u x) :=
    (C_cd (x := d.buf u x) (n := 1) contDiffAt_id hu).differentiableAt (by decide)
  have ht := (hasFDerivAt_snd.fst.prodMk h.hasFDerivAt).fderiv
  unfold pack
  rw [ht]
  rfl

lemma second_input (u) (δ) : second (d.input u) =
    ((d.deck δ).localC (Ground.curry u)).uncurry := by
  funext y
  change C (_, j1 u y) = C (_, (Ground.curry u).j1.uncurry y)
  rw [Ground.uncurry_j1, Ground.uncurry_curry]; rfl

lemma second_dinput (u w) : second (d.dinput u w) =
    ((d.deck 0).dlocalC (Ground.curry u) (Ground.curry w)).uncurry := by
  funext y
  change fderiv ℝ C (_, j1 u y) (_, j1 w y) =
    fderiv ℝ C (_, (Ground.curry u).j1.uncurry y) (_, (Ground.curry w).j1.uncurry y)
  rw [Ground.uncurry_j1, Ground.uncurry_curry, Ground.uncurry_j1, Ground.uncurry_curry]
  rfl

lemma impulse_c (δ u x i) :
    (d.impulse δ u).c (d.cell (x 0)) i = d.tap x (d.setup.recvC i) (second (d.input u)) := by
  rw [d.second_input _ δ, tap]
  simp only [Ground.uncurry_tx]
  rfl

lemma impulse_x (δ u x i) :
    (d.impulse δ u).x (d.cell (x 0)) i = d.tap x (d.setup.recvX i) u := rfl

lemma impulse_scale (δ u x) :
    (d.impulse δ u).scale (d.cell (x 0)) = d.tap x d.roll.recv u - d.bias δ x := rfl

lemma Timing.scale {d} (h : Timing d) (δ u) (x : X) :
    (d.impulse δ u).scale (d.cell (x 0)) =
    if d.cell (x 0) = d.roll.last (SmoothBranching.cycle d.T (x 0)) then
      d.reading δ u (SmoothBranching.cycle d.T (x 0)) else 0 := by
  change (d.deck δ).readScale _ _ - d.roll.bias _ _ = _
  have eq : d.cell (x 0) / d.roll.reps = SmoothBranching.cycle d.T (x 0) := by
    have ce : d.cell (x 0) = SmoothBranching.cycle d.roll.span (x 0) := by rw [h.span]; rfl
    rw [ce]
    exact h.valid.cycle_div _
  rw [deck, h.valid.readScale h.span.symm]
  simp only [Roll.bias, eq]
  split
  · rfl
  · exact sub_self _

/-! ### Rack interface -/

def act (m : Sig) : X → Param := ((d.deck 0).act m).uncurry

lemma env_eq (δ u) : d.env δ u = d.localEnv + d.act (d.impulse δ u) := rfl
lemma denv_eq (δ u w) : d.denv δ u w = d.act (d.dimpulse u w) := rfl

structure Stage : Prop extends d.Mounted where
  base_cd : ContDiff ℝ ∞ d.localEnv
  base_bdd (k : ℕ) : ∃ B > 0, ∀ x, jnorm k d.localEnv x ≤ B
  act_cd : ∀ m, ContDiff ℝ ∞ (d.act m)
  act_sub : ∀ m n, d.act (m - n) = d.act m - d.act n
  act_smul : ∀ (t : ℝ) m, d.act (t • m) = t • d.act m
  bound (k : ℕ) : ∃ B > 0, ∀ {x m r}, 0 ≤ r → d.Volume x m r → jnorm k (d.act m) x ≤ B * r

structure Budget (k : ℕ) (K : Set (Jet1 Z)) (B L : ℝ) (Γ : Set Buffer) : Prop
    extends d.Stage, ReadyK K where
  Lpos : 1 ≤ L
  Bpos : 0 < B
  base : ∀ x, jnorm k d.localEnv x ≤ B
  bound_packet {x m b α} : d.Packet x m b α →
    ∀ {r}, 0 ≤ r → (α = 0 ∨ d.ScaleOK x m r) → (∀ y ∈ d.listens x, ‖b y‖ ≤ r) →
      jnorm k (d.act m) x ≤ B * r
  buf_mem {u x} : j1 u x ∈ K → d.buf u x ∈ Γ
  local_cost : LocalCost pack Γ L

variable {d : Console}

lemma Stage.budget (h : d.Stage) (k K) (hk : ReadyK K) :
    ∃ B L Γ, d.Budget k K B L Γ := by
  obtain ⟨D, hD, g⟩ := h.base_bdd k
  let Γ := Metric.closedBall (0 : Param) D ×ˢ K
  obtain ⟨A, hA, e⟩ := h.volume
  obtain ⟨U, hU, f⟩ := h.bound k
  obtain ⟨L, hL, c⟩ := local_cost ((isCompact_closedBall ..).prod hk.compact)
    (fun z (hz : z ∈ Γ) => (pack_cd (hk.good _ hz.2)).of_le (by decide))
  refine ⟨max D (U * A), L, Γ, h, hk, hL, lt_max_of_lt_left hD,
    fun x => le_max_of_le_left (g x), ?_, ?_, c⟩
  · intro x m b α p r hr hs hb
    exact (f (mul_nonneg hA.le hr) (e p hr hs hb)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hr)
  · intro u x hu
    have hn : ‖d.localEnv x‖ ≤ D := (norm_le_jnorm ..).trans (g x)
    exact ⟨mem_closedBall_zero_iff.mpr hn, hu⟩

namespace Budget

variable {k : ℕ} {K : Set (Jet1 Z)} {B L : ℝ} {Γ : Set Buffer}
  {x : X} {u v w : Field} {δ ε : Track}
variable (h : d.Budget k K B L Γ)
include h

lemma bcont (hu : d.Clear x u) : d.audible x (d.buf u) :=
  fun y hy => h.base_cd.continuous.continuousAt.prodMk
    (j1_cd (hu y hy) (show (0 : ℕ∞ω) + 1 ≤ 1 by decide)).continuousAt

lemma raw (hu : d.Dry x K u) (δ) : d.Packet x (d.impulse δ u) (d.input u) (d.bias δ x) where
  cont y hy :=
    (pack_cd (z := d.buf u y) (h.good _ (hu.2 _ hy))).continuousAt.comp (h.bcont hu.1 _ hy)
  slotX _ _ := rfl
  slotC _ _ := d.impulse_c ..
  scale _ := rfl

lemma change (hu : d.Dry x K u) (hw : d.Clear x w) :
    d.Packet x (d.dimpulse u w) (d.dinput u w) 0 where
  cont y hy := by
    have hc : ContDiffAt ℝ 1 C (d.buf u y) :=
      C_cd (x := d.buf u y) contDiffAt_id (h.good _ (hu.2 _ hy))
    exact (hw _ hy).continuousAt.prodMk
      (((hc.fderiv_right (show (0 : ℕ∞ω) + 1 ≤ 1 by decide)).continuousAt.comp
        (h.bcont hu.1 _ hy)).clm_apply (continuousAt_const.prodMk (h.bcont hw _ hy).snd))
  slotX _ _ := rfl
  slotC _ _ := by
    rw [second_dinput, tap]
    simp only [Ground.uncurry_tx]
    rfl
  scale _ := (sub_zero _).symm

lemma env_bound (hu : d.Dry x K u)
    (hs : d.OnAir x → |d.reading δ u (SmoothBranching.cycle d.T (x 0))| ≤ 1) :
    jnorm k (d.env δ u) x ≤ B + B * L := by
  have l := zero_le_one.trans h.Lpos
  rw [env_eq]
  have f : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine (jnorm_add (h.base_cd.contDiffAt.of_le f) ((h.act_cd _).contDiffAt.of_le f)).trans
    (add_le_add (h.base _) (h.bound_packet (h.raw hu δ) l (Or.inr fun a => ?_) ?_))
  · rw [h.scale]; split
    · exact (hs a).trans h.Lpos
    · exact abs_zero.le.trans l
  · exact fun y hy => h.local_cost.bound (h.buf_mem (hu.2 y hy))

lemma difference (hu : d.Dry x K u) (hv : d.Dry x K v) {r} (hr : 0 ≤ r)
    (he : ∀ y ∈ d.listens x, ‖j1 u y - j1 v y‖ ≤ r)
    (hs : d.bias δ x = d.bias ε x ∨
      (d.OnAir x → |d.reading δ u (SmoothBranching.cycle d.T (x 0)) -
        d.reading ε v (SmoothBranching.cycle d.T (x 0))| ≤ r)) :
    jnorm k (d.env δ u - d.env ε v) x ≤ B * L * r := by
  rw [env_eq, env_eq, add_sub_add_left_eq_sub, ← h.act_sub, mul_assoc]
  refine h.bound_packet ((h.raw hu δ).sub h.toMounted (h.raw hv ε))
    (mul_nonneg (zero_le_one.trans h.Lpos) hr) ?_ ?_
  · refine hs.imp sub_eq_zero.mpr fun e a => ?_
    change |(d.impulse δ u).scale (d.cell (x 0)) - (d.impulse ε v).scale (d.cell (x 0))| ≤ _
    apply le_trans _ (le_mul_of_one_le_left hr h.Lpos)
    rw [h.scale, h.scale]; split
    · exact e a
    · simpa
  · intro y hy
    refine h.local_cost.lip (h.buf_mem (hu.2 _ hy)) (h.buf_mem (hv.2 _ hy)) ?_
    simpa [buf, Prod.norm_def] using (he y hy)

lemma taylor (hu : d.Dry x K u) (hv : d.Dry x K (u + w)) (hw : d.Clear x w)
    {r} (_ : 0 ≤ r) (he : ∀ y ∈ d.listens x, ‖j1 w y‖ ≤ r) :
    jnorm k (d.env δ (u + w) - d.env δ u - d.denv δ u w) x ≤ B * L * r ^ 2 := by
  rw [env_eq, env_eq, add_sub_add_left_eq_sub, denv_eq, ← h.act_sub, ← h.act_sub, mul_assoc]
  refine h.bound_packet (((h.raw hv δ).sub h.toMounted (h.raw hu δ)).sub
    h.toMounted (h.change hu hw)) (mul_nonneg (zero_le_one.trans h.Lpos) (sq_nonneg _))
    (Or.inl (by simp)) ?_
  intro y hy
  have eq : d.buf (u + w) y - d.buf u y = (0, j1 w y) :=
    Prod.ext (sub_self _) ((congrArg (· - j1 u y) (j1_add (hu.1 y hy) (hw y hy))).trans
      (add_sub_cancel_left ..))
  rw [Pi.sub_apply, dinput_eq _ _ _ _ (h.good _ (hu.2 _ hy)), ← eq]
  exact h.local_cost.error (h.buf_mem (hv.2 _ hy)) (h.buf_mem (hu.2 _ hy))
    (by simpa [eq, Prod.norm_def] using he y hy)

lemma push (hu : d.Dry x K u) (hw : d.Clear x w) {r} (hr : 0 ≤ r)
    (he : ∀ y ∈ d.listens x, ‖j1 w y‖ ≤ r) :
    jnorm k (d.denv δ u w) x ≤ B * L * r := by
  rw [denv_eq, mul_assoc]
  refine h.bound_packet (h.change hu hw)
    (mul_nonneg (zero_le_one.trans h.Lpos) hr) (Or.inl rfl) ?_
  intro y hy
  rw [dinput_eq _ _ _ _ (h.good _ (hu.2 _ hy))]
  exact h.local_cost.deriv (h.buf_mem (hu.2 _ hy)) (by simpa [Prod.norm_def] using he y hy)

private lemma nul {m b α} (p : d.Packet x m b α) (hz : α = 0)
    (he : ∀ y ∈ d.listens x, b y = 0) : d.act m x = 0 := by
  apply norm_le_zero_iff.mp
  apply (norm_le_jnorm k _ _).trans
  exact (h.bound_packet p le_rfl (Or.inl hz) (fun y hy => by rw [he y hy, norm_zero])).trans
    (mul_zero _).le

lemma add (hu : d.Dry x K u) (hv : d.Clear x v) (hw : d.Clear x w) :
    d.denv δ u (v + w) x = d.denv δ u v x + d.denv δ u w x := by
  rw [denv_eq, denv_eq, denv_eq, ← sub_eq_iff_eq_add, ← sub_eq_zero,
    ← Pi.sub_apply, ← Pi.sub_apply, ← h.act_sub, ← h.act_sub]
  have hp : d.Clear x (v + w) := fun y hy => (hv y hy).add (hw y hy)
  refine h.nul (((h.change hu hp).sub h.toMounted (h.change hu hw)).sub
    h.toMounted (h.change hu hv)) (by simp) ?_
  intro y hy
  have hg := h.good _ (hu.2 _ hy)
  rw [Pi.sub_apply, Pi.sub_apply, dinput_eq _ _ _ _ hg, dinput_eq _ _ _ _ hg, dinput_eq _ _ _ _ hg,
    ← map_sub, ← map_sub]
  have ez : ((0, j1 (v + w) y) : Buffer) - (0, j1 w y) - (0, j1 v y) = 0 := by
    simp [j1_add (hv _ hy) (hw _ hy)]
  rw [ez, map_zero]

lemma smul (hu : d.Dry x K u) (hw : d.Clear x w) (t : ℝ) :
    d.denv δ u (t • w) x = t • d.denv δ u w x := by
  rw [denv_eq, denv_eq, ← Pi.smul_apply, ← h.act_smul, ← sub_eq_zero,
    ← Pi.sub_apply, ← h.act_sub]
  have hp : d.Clear x (t • w) := fun y hy => (hw y hy).const_smul t
  refine h.nul ((h.change hu hp).sub h.toMounted ((h.change hu hw).smul t)) (by simp) ?_
  intro y hy
  have hg := h.good _ (hu.2 _ hy)
  rw [Pi.sub_apply, Pi.smul_apply, sub_eq_zero, dinput_eq _ _ _ _ hg,
    dinput_eq _ _ _ _ hg, ← map_smul, Ha.Roll.j1_smul]
  exact congrArg _ (Prod.ext (smul_zero _).symm rfl)

lemma cost (δ x) : d.Cost k K (B + B * L) δ x := by
  have pad {r : ℝ} (hr : 0 ≤ r) : B * L * r ≤ (B + B * L) * r :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h.Bpos.le) hr
  exact {
    env := fun hu => h.env_bound hu
    lip := fun hu hv hr he => (h.difference hu hv hr he (.inl rfl)).trans (pad hr)
    taylor := fun hu hv hw hr he => (h.taylor hu hv hw hr he).trans (pad (sq_nonneg _))
    push := fun hu hw hr he => (h.push hu hw hr he).trans (pad hr)
    add := fun hu => h.add hu
    smul := fun hu => h.smul hu }

end Budget

lemma Stage.cost (h : d.Stage) (k K) (hk : ReadyK K) :
    ∃ B > 0, ∀ δ x, d.Cost k K B δ x := by
  obtain ⟨B, L, _, p⟩ := h.budget k K hk
  exact ⟨_, add_pos p.Bpos (mul_pos p.Bpos (zero_lt_one.trans_le p.Lpos)), p.cost⟩

/-! ### Actuation bounds -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : Ground E} {x : X}

structure Column (d : Console) (v : Ground E) : Prop where
  profile : Profile ⊤ v
  per : Function.Periodic v d.T
  late : Late d.setup.span (4 * d.o) v

def send (d : Console) (v : Ground E) (s : Track) (x : X) :=
  s (d.cell (x 0)) • v.uncurry x

lemma Column.germ (hv : Column d v) (h : d.Timing)
    (s : Track) {t} (he : d.OnAir x → s (d.cell (x 0)) = t) :
    d.send v s =ᶠ[𝓝 x] (t • v.uncurry) := by
  by_cases a : d.OnAir x
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (h.active_cell a)]
      with y (hy : d.cell (y 0) = _)
    rw [send, hy, he a]; rfl
  · filter_upwards [h.off a hv.late] with y (hy : v.uncurry y = 0)
    rw [send, Pi.smul_apply, hy, smul_zero, smul_zero]

/-- Control just at one point and order. -/
def Hit (k : ℕ) (x : X) (v : X → E) (r : ℝ) : Prop :=
  ContDiffAt ℝ k v x ∧ jnorm k v x ≤ r

def Amp (d : Console) (k : ℕ) (v : Ground E) (B : ℝ) : Prop :=
  ∀ (x) (s : Track) {r}, 0 ≤ r →
    (d.OnAir x → |s (d.cell (x 0))| ≤ r) → Hit k x (d.send v s) (B * r)

lemma Column.amp (hv : d.Column v) (h : d.Timing) (k) : ∃ B > 0, d.Amp k v B := by
  have pr : Profile k v := hv.profile.of_le le_top
  obtain ⟨B, b, g⟩ := profile_bound h.per.pos pr hv.per
  refine ⟨B, b, ?_⟩
  intro x s r hr hs
  obtain ⟨t, he, ht⟩ : ∃ t, (d.OnAir x → s (d.cell (x 0)) = t) ∧ ‖t‖ ≤ r := by
    by_cases a : d.OnAir x
    · exact ⟨_, fun _ => rfl, hs a⟩
    · exact ⟨0, fun f => (a f).elim, by simpa⟩
  have eq := hv.germ h s he
  have cd : ContDiffAt ℝ k v.uncurry x := pr.cd.contDiffAt
  refine ⟨(cd.const_smul t).congr_of_eventuallyEq eq, ?_⟩
  rw [jnorm_congr eq, jnorm_const_smul t cd, mul_comm B]
  exact mul_le_mul ht (g x) (jnorm_nonneg ..) hr

lemma Hit.add {k f g b c} (hf : Hit k x (E := E) f b) (hg : Hit k x g c) :
    Hit k x (f + g) (b + c) :=
  ⟨hf.1.add hg.1, (jnorm_add hf.1 hg.1).trans (add_le_add hf.2 hg.2)⟩

lemma amp_push (h : d.Timing) {w : ℕ → Ground E} (hw : ∀ i, d.Column (w i)) (k n : ℕ) :
    ∃ B ≥ 0, ∀ x (s : Slots ℝ) {r}, 0 ≤ r →
      (d.OnAir x → ∀ i<n, |s (d.cell (x 0)) i| ≤ r) →
      Hit k x (push d.setup.span n w s).uncurry (B * r) := by
  choose b hb g using fun i => (hw i).amp h k
  refine ⟨∑ i ∈ Finset.range n, b i, Finset.sum_nonneg (fun i _ => (hb i).le), ?_⟩
  intro x s r hr hs
  let f i := d.send (w i) (fun m => s m i)
  have t (i) (hi : i ∈ Finset.range n) : Hit k x (f i) (b i * r) :=
    g i x _ hr (fun a => hs a i (Finset.mem_range.mp hi))
  rw [Finset.sum_mul]
  change Hit k x (fun y => ∑ i ∈ Finset.range n, f i y) _
  exact ⟨ContDiffAt.sum (fun i hi => (t i hi).1),
    (jnorm_fun_sum (fun i hi => (t i hi).1)).trans
      (Finset.sum_le_sum (fun i hi => (t i hi).2))⟩

end

lemma Mounted.amp (h : d.Mounted)
    (hx : ∀ i, d.Column ((d.deck 0).XWire i))
    (hc : ∀ i, d.Column ((d.deck 0).CWire i))
    (hs : d.Column (d.deck 0).scaleWire) (k) :
    ∃ B > 0, ∀ {x m r}, 0 ≤ r → d.Volume x m r → jnorm k (d.act m) x ≤ B * r := by
  obtain ⟨A, a, e⟩ := amp_push h.toTiming hx k d.setup.nx
  obtain ⟨B, b, f⟩ := amp_push h.toTiming hc k d.setup.nc
  obtain ⟨U, c, g⟩ := hs.amp h.toTiming k
  refine ⟨A + B + U, by positivity, ?_⟩
  intro x m r hr hv
  have zero : push (d.deck 0).setup.span (d.deck 0).setup.na (d.deck 0).AWire m.a = 0 := by
    rw [show (d.deck 0).setup.na = 0 from h.right.no_alloc]
    funext t x
    simp [push]
  rw [act, Ha.Scene.act, zero, add_zero, add_mul, add_mul]
  exact (((e x m.x hr hv.slotX).add (f x m.c hr hv.slotC)).add (g x m.scale hr hv.scale)).2

namespace Stage

variable (h : d.Stage) {x : X}
include h

lemma mute {m} (hv : d.Volume x m 0) : d.act m x = 0 := by
  obtain ⟨B, -, hb⟩ := h.bound 0
  simpa [jnorm_zero] using hb le_rfl hv

lemma idle (ha : ¬ d.OnAir x) (δ u) :
    d.env δ u x = d.localEnv x ∧ ∀ w, d.denv δ u w x = 0 := by
  have hz (m) := h.mute (x := x) (m := m)
    ⟨fun a => (ha a).elim, fun a => (ha a).elim, fun a => (ha a).elim⟩
  rw [env_eq, Pi.add_apply, hz, add_zero]
  exact ⟨rfl, fun _ => hz _⟩

lemma suppress (a : d.OnAir x) {δ u} (he : ∀ y ∈ d.listens x, d.alarm δ u y = 0) (i) :
    (d.impulse δ u).c (d.cell (x 0)) i = 0 := by
  rw [impulse_c]
  refine ((h.c_pickup i).congr a (w := 0) ?_).trans tap_zero
  intro y hy
  have hz := he y hy
  rw [alarm_eq, (h.idle (h.sites_idle hy.2) δ u).1] at hz
  exact hz

lemma congr (δ) {u v} (he : ∀ y ∈ d.listens x, j1 u y = j1 v y) :
    d.env δ u x = d.env δ v x := by
  rw [env_eq, env_eq, Pi.add_apply, Pi.add_apply, add_right_inj, ← sub_eq_zero, ← Pi.sub_apply,
    ← h.act_sub]
  have one : EqOn u v (d.listens x) := fun _ hy => congrArg Prod.fst (he _ hy)
  refine h.mute ⟨fun a i _ => ?_, fun a i _ => ?_, fun a => ?_⟩
  · change |(d.impulse δ u).x (d.cell (x 0)) i - (d.impulse δ v).x (d.cell (x 0)) i| ≤ _
    rw [impulse_x, impulse_x]
    rw [(h.x_pickup _).congr a one, sub_self, abs_zero]
  · change |(d.impulse δ u).c (d.cell (x 0)) i - (d.impulse δ v).c (d.cell (x 0)) i| ≤ _
    rw [impulse_c, impulse_c, (h.c_pickup _).congr a
      (w := second (d.input v)) ?_, sub_self, abs_zero]
    exact fun _ hy => congrArg (fun z => (pack z).2) (Prod.ext rfl (he _ hy))
  · change |(d.impulse δ u).scale (d.cell (x 0)) - (d.impulse δ v).scale (d.cell (x 0))| ≤ _
    rw [impulse_scale, impulse_scale]
    rw [h.scale_pickup.congr a one, sub_self, abs_zero]

end Stage

lemma Timing.env_add (h : d.Timing) (δ u x) :
    d.env δ u x = (d.setup.shrink.env (Ground.curry u)).uncurry x +
      d.reading δ u (SmoothBranching.cycle d.T (x 0)) • d.roll.column.uncurry x :=
  h.valid.env_add orthodox h.span.symm δ _ (h.valid.phase_open _) _

lemma Timing.env_congr (h : d.Timing) {δ ε} (u x)
    (he : δ (SmoothBranching.cycle d.T (x 0)) = ε (SmoothBranching.cycle d.T (x 0))) :
    d.env δ u x = d.env ε u x := by
  rw [h.env_add, h.env_add, reading, reading, he]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console
