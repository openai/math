module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopGlueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofQual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The seam resolvent and solving under twist

Given a `Stationary` machine with grid rate strictly below α and a complex twist z of
modulus at least exp(αP), solve the seam equation z x = monodromy x + y on the
complexification of its space of states. The a priori bound also works at the low
level (grid at level 1, solutions themselves level 20 or higher).

This gives twisted solutions on double slabs by linearity; we extend globally by
the overlap identity.

Also implements `QualAPI` using triangular regularity (`WaveChoice.boot_actual`).

The second part proves a low-level price (PRS III.G1).
Morawetz price on a full-space free field implies it on:
1. restriction to a wave chamber (including the price of extending canonically),
2. adding a cheap delay,
3. solving under twist in a frozen machine.

All prices are homogeneous and polynomial in input bounds (including periods and
the inverse **exponential** gap). Qualitative WP is always available at high levels;
prices use estimates only at wave level 1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roof

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set Micro Ground Ultra Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

/-! ## Slab regularity -/

section Slab

open WJ _root_.Filter Topology

section Regularity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} {a b : ℝ} {s : ℕ}

/-- On a compact time slab a class-s periodic field has finite Iso gauge;
uniformity in space costs nothing due to periodicity. -/
theorem iso_mem (h : a < b) (hu : u.Class s (Icc a b)) (hp : u.Per (Icc a b)) :
    (Iso s (Icc a b)).mem u := by
  let f (p : ℝ × V 3) := jnorm s u.uncurry (tx p.1 p.2)
  have hc (t : ℝ) (ht : t ∈ Icc a b) (x : V 3) : ContinuousAt f (t, x) :=
    (hu t ht x).continuousAt_jnorm.tendsto.comp (txCLE 3).continuous.continuousAt
  let B : Set (V 3) := Metric.closedBall 0 (1 / 2)
  obtain ⟨r, hr⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (show IsCompact B from isCompact_closedBall ..)).bddAbove_image
      (f := f) fun ⟨t, x⟩ h => (hc t h.1 x).continuousWithinAt
  have hi (t : ℝ) (ht : t ∈ Ioo a b) (x : V 3) : f (t, x) ≤ r := by
    obtain ⟨j, hj⟩ := exists_norm_add_grid_le x
    have he : u.uncurry =ᶠ[𝓝 (tx t x)] fun y => u.uncurry (y + tx 0 (grid j)) := by
      have ht' : tx t x 0 ∈ Ioo a b := by simpa
      filter_upwards [(continuous_apply _).continuousAt.eventually
        (isOpen_Ioo.mem_nhds ht')] with y hy
      rw [uncurry_apply, uncurry_apply, Pi.add_apply, tx_zero, add_zero,
        sp_add, sp_tx, hp _ (Ioo_subset_Icc_self hy)]
    change jnorm s u.uncurry (tx t x) ≤ _
    rw [jnorm_congr he, jnorm_comp_add_right, ← tx_add, add_zero]
    change f (t, x + grid j) ≤ _
    exact hr (mem_image_of_mem f (show (t, x + grid j) ∈ (Icc a b) ×ˢ B from
      ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.mpr hj⟩))
  have hj (t : ℝ) (ht : t ∈ Icc a b) (x : V 3) : f (t, x) ≤ r := by
    have ht' : t ∈ closure (Ioo a b) := by rwa [closure_Ioo h.ne]
    exact isClosed_Iic.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.mp ht').mono fun _ hy => hi _ hy x)
      ((hc t ht x).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const))
  refine ⟨max 0 r, (Iso_jnorm_iff (Span.Icc h) hu).mpr ⟨le_max_left _ _, fun q hq => ?_⟩⟩
  exact (show jnorm s u.uncurry q ≤ r from tx_sp q ▸ hj _ hq (sp q)).trans (le_max_right _ _)

variable [RegAPI] [FiniteDimensional ℝ E]

theorem tri_mem (h : a < b) (hu : u.Class (s+1) (Icc a b)) (hp : u.Per (Icc a b)) :
    (Tri s s (Icc a b)).mem u :=
  let ⟨_, _, ht⟩ := Iso_tri (E := E) s
  let ⟨_, hi⟩ := iso_mem h hu hp
  ⟨_, ht hi hp⟩

theorem ws_mem (h : a < b) (hu : u.Class (s+1) (Icc a b)) (hp : u.Per (Icc a b)) :
    (WS s 0 (Icc a b)).mem u :=
  (tri_mem h hu hp).imp fun _ => Tri_ws_zero

theorem wave_mem (h : a < b) (hs : 1 ≤ s)
    (hu : u.Class (s+1) (Icc a b)) (hp : u.Per (Icc a b)) :
    (Wave s (Icc a b)).mem u := by
  have hc := hu.of_le (show 1 ≤ s+1 by omega)
  exact (tri_mem h hu hp).imp fun _ ht =>
    Wave_iff.mpr ⟨hc, Tri_ws_zero ht, Tri_ws_zero
      (Tri_dt (j := 0) (Tri_of_le ht le_rfl hs) hc (Span.Icc h))⟩

end Regularity

variable {I : Type} [Fintype I] {a b : ℝ} {s : ℕ}

/-- Qualitative regularity boot on the open slab. -/
theorem lift_class [RegAPI] [TorBoxAPI]
    {L : Ground (LC I ℝ)} {u f : Ground (I → ℝ)} (h : a < b) (hs : 20 ≤ s)
    (hu : u.Class 2 (Icc a b)) (hw : (Wave s (Icc a b)).mem u)
    (hL : L.Class (s+1) (Icc a b)) (hp : L.Per (Icc a b))
    (hn : ∀ t ∈ Icc a b, ∀ x, (L t x).a 0 0 = -1)
    (hf : f.Class (s+1) (Icc a b)) (hfp : f.Per (Icc a b))
    (he : EqOn (WaveChoice.actual.op L u) f (Icc a b)) :
    u.Class (s-7) (Ioo a b) := by
  obtain ⟨M, hM⟩ := tri_mem h hL hp
  obtain ⟨A, hA⟩ := tri_mem h hf hfp
  obtain ⟨B, hB⟩ := hw
  have h8 : 8 ≤ s := by omega
  have hs' : ((s-8 : ℕ) : ℝ) + 8 ≤ s := by exact_mod_cast Nat.sub_add_cancel h8 |>.le
  obtain ⟨_, _, boot⟩ := WaveChoice.boot_actual (I := I) (K := ℝ) M hs'
  obtain ⟨_, hw, hd⟩ := Wave_iff.mp (Wave_valid.mono hB (le_max_right A B))
  have h₂ : (s : ℝ) - 2 ≤ s := sub_le_self _ zero_le_two
  have ht := boot (Span.Icc h) hu hw hd
    (Tri_of_le (Tri_valid.mono hA (le_max_left A B)) h₂ (Nat.sub_le _ _))
    (Tri_of_le hM h₂ (Nat.sub_le _ _)) hn he
  obtain ⟨_, _, hi⟩ := Tri_iso (E := I → ℝ) (s-7+1)
  have hk : ((s-7+1 : ℕ) : ℝ) + 2 ≤ s := by
    exact_mod_cast show s-7+1+2 ≤ s by omega
  exact Iso_class (Iso_mono (hi (Tri_of_le ht hk (by omega))) Ioo_subset_Icc_self) isOpen_Ioo

section Workshop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set ℝ} {c : Shop}

theorem continuous_field {u : Ground E} (hu : u.Class s T) : ContinuousOn u T := by
  apply continuousOn_pi.mpr
  intro x t ht
  have ht' : Continuous (fun t => tx t x) :=
    (txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)
  have hc : ContinuousAt (fun t => u.uncurry (tx t x)) t :=
    (hu t ht x).continuousAt.tendsto.comp ht'.continuousAt
  simpa only [uncurry_tx] using hc.continuousWithinAt (s := T)

variable [FiniteDimensional ℝ E]

theorem force_mem [RegAPI] {u : Ground E} (h : a < b) (hs : 1 ≤ s)
    (hu : u.Class s (Icc a b)) (hp : u.Per (Icc a b))
    (hf : ∀ t ∈ Icc a b, c.Safe t (u t)) :
    (c.force s (Icc a b)).mem u := by
  obtain ⟨A, hA⟩ := ws_mem h (hu.of_le (show s-1+1 ≤ s by omega)) hp
  refine ⟨A, hf, continuous_field hu, ?_⟩
  simpa only [Nat.cast_sub hs, Nat.cast_one] using hA

theorem canon_full [ParaPhysAPI] (hout : c.out = univ) {u : V 3 → E}
    {k : ℝ} (hk : 5 ≤ k) (hu : (torGauge (sob k)).mem u) : c.Canon u := by
  rw [Shop.Canon, Shop.cut, hout]
  exact funext fun _ =>
    (Shop.inward_univ _).eqOn_extendPhys (by norm_num; exact hk) hu (mem_univ _)

theorem fits_full [ParaPhysAPI] (hout : c.out = univ) {u : Ground E}
    {k : ℝ} (hk : 6 ≤ k) (hw : (Wave k T).mem u)
    (hf : ∀ t ∈ T, c.Safe t (u t)) (hd : ∀ t ∈ T, c.Safe t (u.dt t)) :
    c.FitsOn T u := by
  intro t ht
  obtain ⟨_, h₁, h₂⟩ := Wave_pair_mem hw ht
  exact ⟨⟨canon_full hout (by linarith) ⟨_, h₁⟩, hf t ht⟩,
    canon_full hout (by linarith) ⟨_, h₂⟩, hd t ht⟩

end Workshop

variable [RegAPI] [TorBoxAPI] [ParaPhysAPI]

omit [TorBoxAPI] in
theorem fit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} {u : Ground E} (h : a < b)
    (hu : u.Class 7 (Icc a b)) (hp : u.Per (Icc a b)) (hr : InBall r u) :
    (fshop r).FitsOn (Icc a b) u := by
  have hw := wave_mem (s := 6) h (by decide) hu hp
  refine fits_full rfl (by norm_num) hw (fun t _ => hr t) ?_
  intro t _ x hx
  simp [dt_apply, fun t => hr t x hx]

theorem makeQualAPI : QualAPI where
  iso := iso_mem
  wave := wave_mem
  force := force_mem
  fit := fit
  sol h hs hu hp hr L d w := by
    rw [pairing_op]
    have hc := Class_pairing hu w
    have hper := Per_pairing hp w
    exact ⟨wave_mem h (by omega) hc hper, fit h (hc.of_le (by omega)) hper (hr.pairing w),
      hc.of_le (by omega), fun _ _ _ _ => rfl⟩
  seam hu w := by
    rw [← funext (twist_iff_pairing.mp hu w)]
    change _ = (advance _ _).pair _
    rw [pair_advance, zero_add]
  boot h hs hu hw hL hp hn hf hfp he :=
    lift_class h hs hu hw hL hp hn hf hfp fun _ ht => by
      rw [← he ht]
      exact funext fun _ => by rw [WaveChoice.op_actual, mach_off _ hu ht]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.Roof.makeQualAPI

end Slab

/-! ## Abstract seam -/

section Lyapunov

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p q : Gauge E} {ρ : ℝ}
    {A : Module.End ℝ E}

/-- Renorming for one-step decay. -/
def lyap (p : Gauge E) (A : Module.End ℝ E) (ρ : ℝ) : Gauge E :=
  ⟨fun x r => ∀ n : ℕ, p ((A ^ n) x) (ρ ^ n * r)⟩

theorem of_lyap {x : E} {r : ℝ} (h : lyap p A ρ x r) : p x r := by simpa using h 0

theorem lyap_valid (hp : p.Valid) (hρ : 0 < ρ) : (lyap p A ρ).Valid where
  nonneg _ _ h := hp.nonneg (of_lyap h)
  mono _ _ _ h hh n := hp.mono (h n) (by gcongr)
  closed _ _ h n := hp.closed fun s hs => by
    have h0 := pow_pos hρ n
    simpa only [mul_div_cancel₀ _ h0.ne'] using h (s / ρ ^ n) ((lt_div_iff₀' h0).mpr hs) n
  zero n := by simpa using hp.zero
  add _ _ _ _ hx hy n := by rw [map_add, mul_add]; exact hp.add (hx n) (hy n)
  smul _ _ _ hx n := by rw [map_smul, mul_left_comm]; exact hp.smul _ (hx n)

theorem lyap_op (hρ : 0 < ρ) : (lyap p A ρ).op (lyap p A ρ) A ρ := by
  refine ⟨hρ.le, fun x r hx n => ?_⟩
  simpa only [pow_succ, mul_assoc] using! hx (n+1)

omit [Module ℝ E] in
/-- Completeness is preserved by equivalent renorming. -/
theorem replace_complete (hc : p.Complete) {C : ℝ} (hC : 0 < C)
    (ha : ∀ ⦃x r⦄, p x r → q x (C * r))
    (hb : ∀ ⦃x r⦄, q x r → p x r) : q.Complete := by
  intro f hf h
  obtain ⟨x, ⟨_, hx⟩, ht⟩ := hc f (fun n => (hf n).imp fun _ h => hb h)
    fun _ he => (h _ he).imp fun _ hn i hi j hj => hb (hn i hi j hj)
  refine ⟨x, ⟨_, ha hx⟩, fun ε he => (ht _ (div_pos he hC)).mono fun _ hi => ?_⟩
  simpa only [mul_div_cancel₀ _ hC.ne'] using ha hi

variable {x y : Cx E} {z : ℂ}

/-- Invert on a complete space. -/
theorem invert (hq : q.Valid) (hs : q.Separated) (hc : q.Complete)
    (hA : q.op q A ρ) (hz : ρ < ‖z‖) (hy : q.cx.mem y) :
    ∃ x, q.cx.mem x ∧ z • x = Cx.map A x + y := by
  let g (x : Cx E) := z⁻¹ • (Cx.map A x + y)
  have hz₀ := hA.1.trans_lt hz
  have hz₁ : ‖z⁻¹‖ * ρ < 1 := by
    rw [norm_inv, ← div_eq_inv_mul, div_lt_one hz₀]
    exact hz
  obtain ⟨b, hb⟩ := hy
  let R := (‖z⁻¹‖ * b) / (1 - ‖z⁻¹‖ * ρ)
  have hR : q.cx (g 0) ((1 - ‖z⁻¹‖ * ρ) * R) := by
    simpa only [g, map_zero, zero_add, R, mul_div_cancel₀ _ (sub_pos.mpr hz₁).ne']
      using hq.cx_smul z⁻¹ hb
  obtain ⟨x, hx, hx'⟩ := hq.cx.contraction (hq.cx_complete hc)
    (mul_nonneg (norm_nonneg _) hA.1) hz₁ hR fun _ _ _ _ _ ht => by
      unfold g
      rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub, mul_assoc]
      exact hq.cx_smul _ (((hq.cx_op hq A).mpr hA).2 ht)
  exact ⟨x, ⟨_, hx⟩, (eq_inv_smul_iff₀ (norm_pos_iff.mp hz₀)).mp
    (sub_eq_zero.mp (hq.cx_separated hs hx'))⟩

/-- A priori estimate (without completeness). -/
theorem inv_cost (hq : q.Valid) (hA : q.op q A ρ)
    {r b : ℝ} (hr : ρ < r) (hz : r ≤ ‖z‖) (hy : q.cx y b) (hx : q.cx.mem x)
    (he : z • x = Cx.map A x + y) :
    q.cx x (b / (r - ρ)) := by
  have hz₀ := hA.1.trans_lt (hr.trans_le hz)
  have hv := hq.cx.self hx
  have ha := hq.cx_smul z⁻¹ (hq.cx.add (((hq.cx_op hq A).mpr hA).2 hv) hy)
  rw [← he, inv_smul_smul₀ (norm_pos_iff.mp hz₀), norm_inv, ← div_eq_inv_mul] at ha
  apply hq.cx.mono hv
  rw [le_div_iff₀ (sub_pos.mpr hr), mul_sub, sub_le_iff_le_add', mul_comm _ ρ]
  exact le_trans (mul_le_mul_of_nonneg_left hz (hq.cx.nonneg hv))
    ((le_div_iff₀ hz₀).mp (hq.cx.norm_le ha))

end Lyapunov

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s α β C A : ℝ} {z : ℂ}

theorem cx_mem_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : Cx E} :
    p.cx.mem x ↔ ∀ w, p.mem (x w) :=
  ⟨fun ⟨_, h⟩ w => ⟨_, Gauge.cx_apply h w⟩,
    fun h => hp.cx_mem.mpr ⟨h _, h _⟩⟩

def phaseCost (P α β C : ℝ) : ℝ :=
  max C 1 / (Real.exp (α * P) - Real.exp (β * P))

section Seam
variable [RunAPI] (st : l.Stationary c P) (hp : l.Power c P s univ β C)
include st hp

theorem lyap_state {x : Phase (I → ℝ)}
    (hx : (c.state 20 0).mem x) (ha : Phase.gauge s x A) :
    lyap (c.state s 0) (l.monoMap c P) (Real.exp (β*P)) x (max C 1 * A) := by
  intro n
  refine ⟨(Shop.state_mem.mp (st.map_pow_mem hx n)).1, ?_⟩
  by_cases hn : 0 < n
  · have h := st.power_iff.mp (hp.mono (le_max_left C 1)) n hn hx ha
    rwa [mul_left_comm β, Real.exp_nat_mul, mul_comm (max C 1), mul_assoc] at h
  · simp only [Nat.eq_zero_of_not_pos hn, pow_zero, one_mul]
    exact Phase.gauge_valid.mono ha (le_mul_of_one_le_left
      (Phase.gauge_valid.nonneg ha) (le_max_right _ _))

theorem pick_state [StateAPI] (hs : 20 ≤ s) (hz : Real.exp (β*P) < ‖z‖)
    {y : Cx (Phase (I → ℝ))} (hy : ∀ w, (c.state s 0).mem (y w)) :
    ∃ x, (∀ w, (c.state s 0).mem (x w)) ∧ z • x = Cx.map (l.monoMap c P) x + y := by
  let q := lyap (c.state s 0) (l.monoMap c P) (Real.exp (β*P))
  have hq : q.Valid := lyap_valid Shop.state_valid (Real.exp_pos _)
  have hb : ∀ ⦃x r⦄, c.state s 0 x r → q x (max C 1 * r) :=
    fun _ _ h => lyap_state st hp ⟨_, Shop.state_of_le h hs⟩ h.2
  have hc : q.Complete := replace_complete
    (StateAPI.state_complete st.basic.shop hs)
    (lt_max_of_lt_right zero_lt_one) hb (fun _ _ h => of_lyap h)
  have hsep : q.Separated := fun _ h => Shop.state_sep (of_lyap h)
  have hym : q.cx.mem y := (cx_mem_iff hq).mpr fun w => by
    obtain ⟨_, h⟩ := hy w; exact ⟨_, hb h⟩
  obtain ⟨x, hx, he⟩ := invert hq hsep hc (lyap_op (Real.exp_pos _)) hz hym
  exact ⟨x, fun w => ((cx_mem_iff hq).mp hx w).imp fun _ h => of_lyap h, he⟩

theorem price_state (hs : s ≤ 20) (hr : β < α) (hz : Real.exp (α*P) ≤ ‖z‖)
    {x y : Cx (Phase (I → ℝ))}
    (hx : ∀ w, (c.state 20 0).mem (x w))
    (hy : ∀ w, (c.state 20 0).mem (y w))
    (ha : (Phase.gauge s).cx y A)
    (he : z • x = Cx.map (l.monoMap c P) x + y) :
    (Phase.gauge s).cx x (phaseCost P α β C * A) := by
  let q := lyap (c.state s 0) (l.monoMap c P) (Real.exp (β*P))
  have hq : q.Valid := lyap_valid Shop.state_valid (Real.exp_pos _)
  have hyq : q.cx y (max C 1 * A) := hq.cx_unit_iff.mpr fun w hw =>
    lyap_state st hp (hy w) (Phase.gauge_valid.cx_unit_iff.mp ha w hw)
  have hxq : q.cx.mem x := (cx_mem_iff hq).mpr fun w => by
    obtain ⟨_, h⟩ := Shop.state_mem_of_le (hx w) hs
    exact ⟨_, lyap_state st hp (hx w) h.2⟩
  have hi := inv_cost hq (lyap_op (Real.exp_pos _))
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hr st.pos)) hz hyq hxq he
  rw [phaseCost, div_mul_eq_mul_div]
  exact Phase.gauge_valid.cx_unit_iff.mpr fun w hw =>
    (of_lyap (hq.cx_unit_iff.mp hi w hw)).2

end Seam

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Cx (Ground E)}

/-- Twist of a complexified field expressed on probes. -/
def Spin (P : ℝ) (z : ℂ) (u : Cx (Ground E)) : Prop :=
  ∀ w, advance P (u w) = u (w*z)

theorem Spin.apply (hu : Spin P z u) (w : ℂ) (t : ℝ) :
    u w (t+P) = u (w*z) t :=
  congrFun (hu w) t

theorem Spin.power (hu : Spin P z u) (hz : z ≠ 0) (n : ℤ) :
    Spin (n*P) (z^n) u := by
  induction n using Int.induction_on with
  | zero =>
    intro w; simp [advance_zero_time]
  | succ n ih =>
    intro w
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm _ P, ← advance_advance,
      ih, hu, zpow_add₀ hz, zpow_one, mul_assoc]
  | pred n ih =>
    intro w
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, zpow_sub₀ hz, zpow_one]
    funext t
    rw [advance_apply, ← add_sub_assoc, add_sub_right_comm, ih.apply,
      ← div_mul_cancel₀ (w * z ^ (-(n:ℤ))) hz, ← hu.apply, sub_add_cancel, mul_div_assoc]

theorem Spin.cover (hu : Spin P z u) (hz : z ≠ 0) (n : ℤ) (w : ℂ) :
    advance (n*P) (u (w / z^n)) = u w := by
  rw [hu.power hz n, div_mul_cancel₀ _ (zpow_ne_zero _ hz)]

theorem translate_into (hp : 0 < P) (t : ℝ) :
    ∃! n : ℤ, t + n*P ∈ Ioc 0 P := by
  simpa only [zero_add, zsmul_eq_mul] using existsUnique_add_zsmul_mem_Ioc hp t 0

theorem Spin.smooth {k : ℕ} (hu : Spin P z u) (hp : 0 < P) (hz : z ≠ 0)
    (hs : ∀ w, (u w).Class k (Ioo 0 (2*P))) (w : ℂ) : (u w).Class k univ := by
  intro t _ x
  obtain ⟨n, hn⟩ := (translate_into hp t).exists
  rw [← hu.cover hz n]
  have hm : MapsTo (· + (n:ℤ)*P) {t} (Ioo 0 (2*P)) :=
    mapsTo_singleton.mpr ⟨hn.1, hn.2.trans_lt (lt_two_mul_self hp)⟩
  exact (hs _).advance hm t rfl x

/-- Extend a double slab, assuming the overlap identity. -/
theorem spin_extend (hp : 0 < P) (hz : z ≠ 0)
    (hu : ∀ w, EqOn (advance P (u w)) (u (w*z)) (Icc 0 P)) :
    ∃ v : Cx (Ground E), Spin P z v ∧ ∀ w, EqOn (u w) (v w) (Icc 0 (2*P)) := by
  choose n hn using fun t => (translate_into hp t).exists
  let v : Cx (Ground E) := Cx.ofLinear
    { toFun := fun w t => u (w / z^(n t)) (t + n t * P)
      map_add' := fun _ _ => funext fun t => by rw [add_div, map_add]; rfl
      map_smul' := fun _ _ => funext fun t => by rw [smul_div_assoc, map_smul]; rfl }
  have hv : Spin P z v := by
    intro w; funext t
    have he : t + P + ((n t - 1 : ℤ) : ℝ) * P = t + n t * P := by push_cast; ring
    have hnt : n (t+P) = n t - 1 :=
      (translate_into hp _).unique (hn _) (he.symm ▸ hn t)
    simp only [advance_apply, v, Cx.ofLinear_apply, LinearMap.coe_mk, AddHom.coe_mk,
      hnt, he, zpow_sub₀ hz, zpow_one, div_div_eq_mul_div]
  have h₁ (w : ℂ) : EqOn (u w) (v w) (Ioc 0 P) := by
    intro t ht
    have hnt : n t = 0 := (translate_into hp _).unique (hn _) (by simpa)
    simp [v, hnt]
  refine ⟨v, hv, fun w t ht => ?_⟩
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    specialize hu (w/z) (left_mem_Icc.mpr hp.le)
    rw [advance_apply, h₁ _ (by simpa), hv.apply, div_mul_cancel₀ _ hz] at hu
    exact hu.symm
  rcases le_or_gt t P with htt | htt
  · exact h₁ w ⟨ht0, htt⟩
  have ht' : t - P ∈ Ioc 0 P := ⟨sub_pos.mpr htt, by linarith [ht.2]⟩
  simpa only [h₁ _ ht', ← hv.apply, advance_apply, sub_add_cancel] using hu w (Ioc_subset_Icc_self ht')

end Shift

/-- Probe version of a twisted solution in the solver's class. -/
structure Spun (l : Machine I) (c : Shop) (s P : ℝ) (z : ℂ)
    (f u : Cx (Ground (I → ℝ))) : Prop where
  force : Spin P z f
  spin : Spin P z u
  sol : ∀ w, l.Sol c s (Icc 0 (2*P)) (f w) (u w)

def returnTrace (l : Machine I) (c : Shop) (P : ℝ)
    (f : Cx (Ground (I → ℝ))) : Cx (Phase (I → ℝ)) :=
  Cx.map ((Ground.trace P).comp ((l.solve c 0 P).comp (LinearMap.inr ℝ _ _))) f

section

variable {f u : Cx (Ground (I → ℝ))}

theorem Spun.of_le {s' : ℝ} (hu : Spun l c s P z f u) (hs : s' ≤ s) :
    Spun l c s' P z f u :=
  {hu with sol := fun w => (hu.sol w).of_le hs}

theorem Spun.cell (hu : Spun l c s P z f u) (hp : 0 < P) (w : ℂ) :
    l.Sol c s (Icc 0 P) (f w) (u w) :=
  (hu.sol w).mono (Icc_subset_Icc_right (lt_two_mul_self hp).le)

theorem Spun.smooth (hu : Spun l c s P z f u) (hp : 0 < P) (hz : z ≠ 0) (w : ℂ) :
    (u w).Class 2 univ :=
  hu.spin.smooth hp hz (fun w => (hu.sol w).smooth.mono Ioo_subset_Icc_self) w

variable [RunAPI] (st : l.Stationary c P)
include st

theorem Spun.global (hu : Spun l c s P z f u) (hz : z ≠ 0) (w : ℂ) (t : ℝ) :
    ∃ T : Set ℝ, t ∈ T ∧ l.Sol c s T (f w) (u w) := by
  obtain ⟨n, hn⟩ := (translate_into st.pos t).exists
  let T := Icc (-(n*P)) (P - n*P)
  have ht : t ∈ T := ⟨neg_le_iff_add_nonneg.mpr hn.1.le, le_sub_iff_add_le.mpr hn.2⟩
  have hm : MapsTo (· + n*P) T (Icc 0 P) := fun _ h =>
    ⟨neg_le_iff_add_nonneg.mp h.1, le_sub_iff_add_le.mp h.2⟩
  have hw : l.Window T := Delay.window_Icc (st.aligned n).neg
  exact ⟨T, ht, by
    rw [← hu.spin.cover hz n, ← hu.force.cover hz n]
    exact (hu.cell st.pos _).advance_period st.ready (st.periodic.int_mul n)
      (st.periodic_shop.int_mul n) hm hw⟩

theorem returnTrace_mem (hs : 20 ≤ s) (hc : l.Can c s univ)
    (hf : ∀ w, (c.force s (Icc 0 P)).mem (f w)) (w : ℂ) :
    (c.state s 0).mem (returnTrace l c P f w) := by
  obtain ⟨h, _⟩ := (hc.mono (subset_univ _)).solve st.pos Machine.aligned_zero hs
    Shop.state_valid.zero_mem (hf w)
  have hP := right_mem_Icc.mpr st.pos.le
  change (c.state s 0).mem (Ground.trace P (l.solve c 0 P (0, f w)))
  rw [h.class_one.trace_eq hP, ← st.end_state]
  exact h.pair_mem hP

theorem Spun.initial_cost (hu : Spun l c 20 P z f u)
    (hf : ∀ w, (c.force 20 (Icc 0 P)).mem (f w))
    (hs : s ≤ 20) (hp : l.Power c P s univ β C) (hr : β < α)
    (hz : Real.exp (α*P) ≤ ‖z‖)
    (ha : (Phase.gauge s).cx (returnTrace l c P f) A) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Phase.gauge s ((u w).pair 0) (phaseCost P α β C * A) := by
  let x := Cx.map (Ground.trace 0) u
  have h0 := left_mem_Icc.mpr st.pos.le
  have hx (w : ℂ) : x w = (u w).pair 0 := (hu.cell st.pos w).class_one.trace_eq h0
  have hm (w : ℂ) : (c.state 20 0).mem (x w) := hx w ▸ (hu.cell st.pos w).pair_mem h0
  rw [← hx]
  apply Phase.gauge_valid.cx_unit_iff.mp _ w hw
  refine price_state st hp hs hr hz hm (returnTrace_mem st le_rfl st.basic.can20 hf) ha ?_
  apply Cx.ext
  intro w
  rw [Cx.smul_apply, Cx.add_apply, hx, ← hu.spin w, pair_advance, zero_add]
  exact st.ready.endpoint st.pos Machine.aligned_zero (hu.cell st.pos w) (hx w).symm

theorem Spun.zero [StateAPI] (hu : Spun l c 20 P z 0 u)
    (hs : s ≤ 20) (hp : l.Power c P s univ β C) (hr : β < α)
    (hz : Real.exp (α*P) ≤ ‖z‖) : u = 0 := by
  have hi (w : ℂ) (hw : ‖w‖ ≤ 1) : (u w).pair 0 = 0 := by
    have ha : (Phase.gauge s).cx (returnTrace l c P 0) 0 := by
      rw [returnTrace, map_zero]
      exact Phase.gauge_valid.cx.zero
    apply StateAPI.phase_separated (s := s)
    simpa only [mul_zero] using hu.initial_cost st (fun _ => Shop.force_valid.zero_mem)
      hs hp hr hz ha w hw
  have he (w : ℂ) : EqOn (u w) 0 (Icc 0 P) := by
    apply (st.ready.runs st.pos Machine.aligned_zero).unique
      (hu.cell st.pos w) Machine.Sol.zero
    let x := Cx.map (Ground.trace 0) u
    have hx (w : ℂ) : x w = (u w).pair 0 :=
      (hu.cell st.pos w).class_one.trace_eq (left_mem_Icc.mpr st.pos.le)
    have hxz : x = 0 := by
      apply Cx.ext_pair
      · exact (hx 1).trans (hi 1 norm_one.le)
      · exact (hx _).trans (hi _ (by simp))
    rw [← hx, hxz, pair_zero]; rfl
  apply Cx.ext
  intro w
  funext t
  obtain ⟨n, hn⟩ := (translate_into st.pos t).exists
  have hz₀ := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  rw [← hu.spin.cover hz₀ n]
  exact he _ (Ioc_subset_Icc_self hn)

open _root_.Filter Topology

/-- Extend the double-slab solution in the solver class by using interior
regularity through each seam. -/
theorem extend_solution (hz : z ≠ 0) (hf : Spin P z f)
    (hu : ∀ w, l.Sol c s (Icc 0 (2*P)) (f w) (u w))
    (he : ∀ w, EqOn (advance P (u w)) (u (w*z)) (Icc 0 P)) :
    ∃ v, Spun l c s P z f v := by
  obtain ⟨v, hv, he⟩ := spin_extend st.pos hz he
  have hi : ∀ w, (v w).Class 2 (Ioo 0 (2*P)) := by
    intro w t ht x
    apply ((hu w).smooth t (Ioo_subset_Icc_self ht) x).congr_of_eventuallyEq
    have hm : Tendsto (fun a : V 4 => a 0) (𝓝 (tx t x)) (𝓝 t) := by
      simpa only [ContinuousAt, tx_zero] using (continuous_apply (0 : Fin 4)).continuousAt (x := tx t x)
    filter_upwards [hm.eventually (isOpen_Ioo.mem_nhds ht)] with _ ha
    exact congrFun (he w (Ioo_subset_Icc_self ha)).symm _
  refine ⟨v, hf, hv, fun w => ?_⟩
  have hs := (hv.smooth st.pos hz hi w).mono (subset_univ (Icc 0 (2*P)))
  have hs₁ := hs.of_le (by decide : 1 ≤ 2)
  have span := Span.Icc (mul_pos two_pos st.pos)
  refine ⟨(hu w).wave.imp (fun _ hw => Wave_congr hw span hs₁ (he w)), ?_, hs, ?_⟩
  · intro t ht
    change c.Fits t ((v w).pair t).1 ∧ c.Fits t ((v w).pair t).2
    rw [← (hu w).class_one.pair_congr hs₁ span (he w) ht]
    exact (hu w).fits t ht
  · intro t ht
    rw [← st.ready.op_congr (Delay.window_Icc Machine.aligned_zero) (hu w).smooth hs
      ((hu w).smooth.j2_congr hs span (he w)) ht]
    exact (hu w).eqn t ht

/-- High-level qualitative solution via the seam resolvent. -/
theorem spun_exists [StateAPI] (hs : 20 ≤ s) (g : l.Grid c P s univ β C)
    (hz : Real.exp (β*P) < ‖z‖) (hf : Spin P z f)
    (hfm : ∀ w, (c.force s (Icc 0 (2*P))).mem (f w)) :
    ∃ u, Spun l c s P z f u := by
  have sub : Icc 0 P ⊆ Icc 0 (2*P) := Icc_subset_Icc_right (lt_two_mul_self st.pos).le
  obtain ⟨x, hx, he⟩ := pick_state st g.power hs hz (returnTrace_mem st hs g.can
    fun w => Shop.force_mem_mono (hfm w) sub)
  let u : Cx (Ground (I → ℝ)) := Cx.ofLinear
    ((l.solve c 0 (2*P)).comp (x.toLinear.prod f.toLinear))
  have hu (w : ℂ) : l.Sol c s (Icc 0 (2*P)) (f w) (u w) ∧ (u w).pair 0 = x w :=
    (g.can.mono (subset_univ _)).solve (mul_pos two_pos st.pos)
      Machine.aligned_zero hs (hx w) (hfm w)
  have cu (w : ℂ) := ((hu w).1.mono sub).of_le hs
  have hz₀ := norm_pos_iff.mp ((Real.exp_pos _).trans hz)
  refine extend_solution st hz₀ hf (fun w => (hu w).1) fun w => ?_
  have hm : MapsTo (· + P) (Icc 0 P) (Icc 0 (2*P)) :=
    fun _ h => ⟨add_nonneg h.1 st.pos.le, by linarith [h.2]⟩
  have cv := ((hu w).1.advance_period st.ready st.periodic st.periodic_shop hm
    (Delay.window_Icc Machine.aligned_zero)).of_le hs
  rw [hf] at cv
  apply (st.ready.runs st.pos Machine.aligned_zero).unique cv (cu _)
  rw [pair_advance, zero_add,
    st.ready.endpoint st.pos Machine.aligned_zero (cu w) (hu w).2, (hu _).2]
  exact DFunLike.congr_fun he.symm w

omit st [RunAPI] in
theorem Spun.sub {g v : Cx (Ground (I → ℝ))}
    (hu : Spun l c s P z f u) (hv : Spun l c s P z g v) :
    Spun l c s P z (f - g) (u - v) where
  force w := by rw [Cx.sub_apply _ _ (w*z), ← hu.force, ← hv.force]; rfl
  spin w := by rw [Cx.sub_apply _ _ (w*z), ← hu.spin, ← hv.spin]; rfl
  sol w := (hu.sol w).sub (hv.sol w)

theorem Spun.unique [StateAPI] {v : Cx (Ground (I → ℝ))}
    (hu : Spun l c 20 P z f u) (hv : Spun l c 20 P z f v)
    (hs : s ≤ 20) (hp : l.Power c P s univ β C) (hr : β < α)
    (hz : Real.exp (α*P) ≤ ‖z‖) : u = v := by
  have h := hu.sub hv
  rw [sub_self] at h
  exact sub_eq_zero.mp (h.zero st hs hp hr hz)

end

/-! ## In the Storm convention -/

open WJ

variable {L : Ground (LC I ℝ)} {d : Delay I}
    {f u : Ground (I → ℂ)} {r : ℝ}

theorem twist_spin : Twist P z u ↔ Spin (E := I → ℝ) P z (pairing u) := by
  rw [twist_iff_pairing]
  exact ⟨fun h w => funext (h w), fun h => h.apply⟩

/-- Build the probe solution from a global classical solution above required regularity. -/
theorem spun_of [QualAPI] (hp : 0 < P) (hu : Twist P z u)
    (hc : u.Class 32 univ) (hper : u.Per univ) (hr : InBall r u)
    (hf : Twist P z f) (he : op L d u = f) :
    Spun (mach L d) (fshop r) 20 P z (pairing f) (pairing u) where
  spin := twist_spin.mp hu
  force := twist_spin.mp hf
  sol w := by
    rw [← he]
    exact_mod_cast QualAPI.sol (s := 20) (mul_pos two_pos hp) (by decide)
      ((hc.mono (subset_univ _)).of_le (by decide)) (fun t _ => hper t (mem_univ t)) hr L d w

theorem Spun.outcome [RunAPI]
    (hu : Spun (mach L d) c s P z (pairing f) (pairing u))
    (st : (mach L d).Stationary c P) (hz : z ≠ 0) :
    u.Class 2 univ ∧ u.Per univ ∧ Twist P z u ∧
    (∀ t, c.Safe t (u t)) ∧ ∀ t, EqOn (op L d u t) (f t) c.out := by
  refine ⟨Class_of_pairing (hu.smooth st.pos hz), Per_of_pairing ?_, twist_spin.mpr hu.spin, ?_, ?_⟩
  · intro w t _
    obtain ⟨_, ht, h⟩ := hu.global st hz w t
    obtain ⟨_, hw⟩ := h.wave
    exact WS_per (Wave_iff.mp hw).2.1 t ht
  · intro t x hx
    refine project_ext fun w => ?_
    obtain ⟨_, ht, h⟩ := hu.global st hz w t
    rw [map_zero]
    exact (h.fits t ht).1.2 x hx
  · intro t x hx
    refine project_ext fun w => ?_
    obtain ⟨_, ht, h⟩ := hu.global st hz w t
    rw [← pairing_project, pairing_op]
    exact h.eqn t ht hx

theorem Spun.outcome_forward [RunAPI]
    (hu : Spun (mach L d) (fshop r) s P z (pairing f) (pairing u))
    (st : (mach L d).Stationary (fshop r) P) (hz : z ≠ 0) :
    u.Class 2 univ ∧ u.Per univ ∧ Twist P z u ∧ InBall r u ∧ op L d u = f :=
  let ⟨hc, hp, ht, hs, he⟩ := hu.outcome st hz
  ⟨hc, hp, ht, hs, funext fun t => funext fun x => he t (mem_univ x)⟩

theorem spun_solution [QualAPI] [RunAPI] [StateAPI] {k : ℕ} (st : l.Stationary c P)
    (hk : 20 ≤ k) (g : l.Grid c P k univ β C) (hz : Real.exp (β*P) < ‖z‖)
    (hc : f.Class k univ) (hp : f.Per univ) (ht : Twist P z f) (hs : ∀ t, c.Safe t (f t)) :
    ∃ u : Ground (I → ℂ), Spun l c k P z (pairing f) (pairing u) := by
  have hm (w : ℂ) : (c.force k (Icc 0 (2*P))).mem (pairing f w) :=
    QualAPI.force (mul_pos two_pos st.pos) (by omega)
      ((Class_pairing hc w).mono (subset_univ _)) (fun t _ => Per_pairing hp w t (mem_univ t))
      (fun t _ x hx => by rw [pairing_project, hs t x hx, map_zero])
  obtain ⟨u, hu⟩ := spun_exists st (by exact_mod_cast hk) g hz (twist_spin.mp ht) hm
  exact ⟨pairing.symm u, by rwa [pairing.apply_symm_apply]⟩

end

open MeasureTheory WJ

/-! ## Weighted norms -/

section

variable {P : ℝ} {R S T : V 4 → ℝ} {A B : ℝ}
    {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : V 4 → E} {g : V 4 → F} {h : V 4 → G}

theorem dn_congr {f' : V 4 → E} (he : EqOn f f' (cell P)) :
    dn (cell P) R f = dn (cell P) R f' := by
  apply congrArg Real.sqrt
  exact setIntegral_congr_fun (compact_cell P).measurableSet (fun _ hx => by rw [he hx])

theorem dn_split
    (hR : Continuous R) (hS : Continuous S) (hT : Continuous T)
    (hf : ContinuousOn f (cell P)) (hg : ContinuousOn g (cell P))
    (hh : ContinuousOn h (cell P)) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ x ∈ cell P, R x * ‖f x‖ ^ 2 ≤
      A^2 * (S x * ‖g x‖ ^ 2) + B^2 * (T x * ‖h x‖ ^ 2)) :
    dn (cell P) R f ≤ A * dn (cell P) S g + B * dn (cell P) T h := by
  have hc := compact_cell P
  have hi := (((hS.continuousOn.mul (hg.norm.pow 2)).const_mul (A^2)).integrableOn_compact
    (μ := volume) hc)
  have hj := (((hT.continuousOn.mul (hh.norm.pow 2)).const_mul (B^2)).integrableOn_compact
    (μ := volume) hc)
  have hi' := setIntegral_mono_on
    ((hR.continuousOn.mul (hf.norm.pow 2)).integrableOn_compact hc)
    (hi.add hj) hc.measurableSet he
  simp only [Pi.add_apply] at hi'
  rw [integral_add hi hj, integral_const_mul, integral_const_mul] at hi'
  rw [dn, dn, dn]
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb]
  rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
  have h (x y : ℝ) : √(x + y) ≤ √x + √y := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt', Real.sq_sqrt']
    exact add_le_add ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      (le_max_left _ _)
  exact (Real.sqrt_le_sqrt hi').trans (h _ _)

theorem dn_ceiling (hR : Continuous R) (hf : ContinuousOn f (cell P)) (ha : 1 ≤ A)
    (he : ∀ x ∈ cell P, R x ≤ A) :
    dn (cell P) R f ≤ A * dn (cell P) 1 f :=
  dn_le_mul (compact_cell P) hR.continuousOn continuousOn_const hf hf
    (zero_le_one.trans ha) fun x hx => by
      rw [Pi.one_apply, one_mul]
      exact mul_le_mul_of_nonneg_right ((he x hx).trans (le_self_pow₀ ha (by decide))) (sq_nonneg _)

variable [NormedSpace ℝ E] {u : Ground E} {k : ℕ}

theorem zn_eq : zn (cell P) R f =
    dn (cell P) R⁻¹ (grad f) + dn (cell P) (R⁻¹ ^ 3) f := by
  simp only [zn, xn, dn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Pi.pow_apply,
    Pi.inv_apply, ← mul_assoc, ← pow_succ']

theorem cell_cont (hu : u.Class k (Icc 0 P)) : ContinuousOn u.uncurry (cell P) :=
  fun _ hx => (hu.at hx.1).continuousAt.continuousWithinAt

theorem cell_grad (hu : u.Class 1 (Icc 0 P)) : ContinuousOn (grad u.uncurry) (cell P) :=
  continuousOn_pi.mpr fun i _ hx =>
    ((hu.at hx.1).pd (m := 0) i (by decide)).continuousAt.continuousWithinAt

theorem max_sq (x y : ℝ) : (max x y)^2 ≤ x^2 + y^2 := by
  rcases max_choice x y with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem lower_zn (hu : u.Class 1 (Icc 0 P)) (hR : Weight P R)
    (ha : 1 ≤ A) (he : ∀ x ∈ cell P, R x ≤ A) :
    dn (cell P) 1 (WJ.j1 u.uncurry) ≤ A^2 * zn (cell P) R u.uncurry := by
  rw [zn_eq, mul_add]
  have hi : Continuous R⁻¹ := hR.cont.inv₀ fun x => (hR.pos x).ne'
  refine dn_split continuous_const hi (hi.pow 3)
    ((cell_cont hu).prodMk (cell_grad hu)) (cell_grad hu) (cell_cont hu)
    (sq_nonneg _) (sq_nonneg _) fun x hx => ?_
  have hp := hR.pos x
  have hl : R x ^ 3 ≤ A ^ 4 :=
    (pow_le_pow_left₀ hp.le (he x hx) 3).trans (pow_le_pow_right₀ ha (by decide))
  rw [Pi.one_apply, one_mul, Pi.inv_apply, Pi.pow_apply, ← pow_mul, ← mul_assoc,
    ← mul_assoc _ _ (‖u.uncurry x‖ ^ 2), Prod.norm_def]
  calc
    _ ≤ ‖grad u.uncurry x‖ ^ 2 + ‖u.uncurry x‖ ^ 2 :=
      (max_sq _ _).trans_eq (add_comm _ _)
    _ ≤ _ := by
      refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) ?_)
        (le_mul_of_one_le_left (sq_nonneg _) ?_)
      · rw [← div_eq_mul_inv, one_le_div hp]
        exact (he x hx).trans (le_self_pow₀ ha (by decide))
      · rwa [Pi.inv_apply, inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hp 3)]

omit [NormedSpace ℝ E] in
theorem outer_dn {g : V 4 → E}
    (hR : Continuous R) (hp : ∀ x, 0 ≤ R x)
    (hf : ContinuousOn f (cell P)) (hg : ContinuousOn g (cell P))
    (ha : 0 ≤ A) (he : ∀ x ∈ cell P, f x = g x ∨ R x ≤ A^2) :
    dn (cell P) R f ≤ dn (cell P) R g + A * dn (cell P) 1 f := by
  rw [← one_mul (dn _ _ g)]
  refine dn_split hR hR continuous_const hf hg hf zero_le_one ha fun x hx => ?_
  rw [one_pow, one_mul, Pi.one_apply, one_mul]
  rcases he x hx with h|h
  · rw [h]; exact le_add_of_nonneg_right (by positivity)
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (hp _) (sq_nonneg _)))

open _root_.Filter Topology

theorem outer_zn {Ω : Set (V 3)} {v : Ground E}
    (hu : u.Class 1 (Icc 0 P)) (hv : v.Class 1 (Icc 0 P))
    (ho : IsOpen Ω)
    (he : ∀ t ∈ Icc 0 P, EqOn (u t) (v t) Ω ∧ EqOn (u.dt t) (v.dt t) Ω)
    (hR : Weight P R)
    (ha : 1 ≤ A) (ha' : ∀ x ∈ cell P, sp x ∉ Ω → (R x)⁻¹ ≤ A) :
    zn (cell P) R u.uncurry ≤
      zn (cell P) R v.uncurry + A^2 * zn (cell P) 1 u.uncurry := by
  have hi : Continuous R⁻¹ := hR.cont.inv₀ fun x => (hR.pos x).ne'
  have hp : ∀ x, 0 ≤ R⁻¹ x := fun x => inv_nonneg.mpr (hR.pos x).le
  rw [zn_eq, zn_eq, zn_eq, inv_one, one_pow, mul_add, add_add_add_comm]
  refine add_le_add (outer_dn hi hp (cell_grad hu) (cell_grad hv) (sq_nonneg _) ?_)
    (outer_dn (hi.pow 3) (fun x => pow_nonneg (hp x) 3) (cell_cont hu) (cell_cont hv)
      (sq_nonneg _) ?_)
  · intro x hx
    by_cases h : sp x ∈ Ω
    · left
      have e : u (x 0) =ᶠ[𝓝 (sp x)] v (x 0) := (he _ hx.1).1.eventuallyEq_of_mem
        (ho.mem_nhds h)
      funext i
      change pd i u.uncurry x = pd i v.uncurry x
      rw [← uncurry_derivSlice_eq ((hu.at hx.1).differentiableAt (by decide)),
        ← uncurry_derivSlice_eq ((hv.at hx.1).differentiableAt (by decide))]
      cases i using Fin.cases with
      | zero => exact (he _ hx.1).2 h
      | succ j =>
        rw [derivSlice_succ, derivSlice_succ]
        exact e.pd_eq
    · right
      rw [← pow_mul]
      exact (ha' x hx h).trans (le_self_pow₀ ha (by decide))
  · intro x hx
    by_cases h : sp x ∈ Ω
    · exact .inl ((he _ hx.1).1 h)
    · right
      rw [Pi.pow_apply, ← pow_mul]
      exact (pow_le_pow_left₀ (hp x) (ha' x hx h) 3).trans
        (pow_le_pow_right₀ ha (by decide))

end

/-! ## Real probes -/

variable {I : Type} [Fintype I] {P : ℝ} {R : V 4 → ℝ}

section Probes

variable {f : Ground (I → ℂ)}

theorem probe_dn (hR : Weight P R) (hf : ContinuousOn f.uncurry (cell P))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    dn (cell P) R (pairing f w).uncurry ≤ dn (cell P) R f.uncurry := by
  rw [← one_mul (dn _ _ f.uncurry)]
  refine dn_le_mul (compact_cell P) hR.cont.continuousOn hR.cont.continuousOn
    ((project w).continuous.comp_continuousOn hf) hf zero_le_one fun x _ => ?_
  rw [one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_project w _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)) _) (hR.pos x).le

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem join_dn {C : ℝ} {f : V 4 → E} {g h : V 4 → F}
    (hR : Continuous R) (hp : ∀ x, 0 ≤ R x)
    (hf : ContinuousOn f (cell P))
    (hg : ContinuousOn g (cell P))
    (hh : ContinuousOn h (cell P)) (hc : 0 ≤ C)
    (he : ∀ x ∈ cell P, ‖f x‖ ≤ C * max ‖g x‖ ‖h x‖) :
    dn (cell P) R f ≤ C * (dn (cell P) R g + dn (cell P) R h) := by
  rw [mul_add]
  refine dn_split hR hR hR hf hg hh hc hc fun x hx => ?_
  rw [← mul_add, ← mul_add, mul_left_comm (C ^ 2)]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (he x hx) 2).trans ?_)
    (hp x)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (max_sq _ _) (sq_nonneg _)

theorem fuse_norm (v : I → ℂ) :
    ‖v‖ ≤ ‖fuse (I := I)‖ * max ‖project 1 v‖ ‖project (-Complex.I) v‖ :=
  (congrArg Norm.norm (fuse_project v)).ge.trans ((fuse (I := I)).le_opNorm _)

theorem fuse_zn (hR : Weight P R) (hf : f.Class 1 (Icc 0 P)) :
    zn (cell P) R f.uncurry ≤ ‖fuse (I := I)‖ *
      (zn (cell P) R (pairing f 1).uncurry +
       zn (cell P) R (pairing f (-Complex.I)).uncurry) := by
  have hi : Continuous R⁻¹ := hR.cont.inv₀ fun x => (hR.pos x).ne'
  have hp : ∀ x, 0 ≤ R⁻¹ x := fun x => inv_nonneg.mpr (hR.pos x).le
  rw [zn_eq, zn_eq, zn_eq, add_add_add_comm, mul_add]
  refine add_le_add
    (join_dn hi hp (cell_grad hf) (cell_grad (Class_pairing hf _))
      (cell_grad (Class_pairing hf _)) (norm_nonneg _) ?_)
    (join_dn (hi.pow 3) (fun x => pow_nonneg (hp x) 3) (cell_cont hf)
      (cell_cont (Class_pairing hf _)) (cell_cont (Class_pairing hf _))
      (norm_nonneg _) fun x _ => fuse_norm _)
  intro x hx
  have h (w : ℂ) (i : Fin 4) :
      ‖project w (grad f.uncurry x i)‖ ≤ ‖grad (pairing f w).uncurry x‖ := by
    have he : grad (pairing f w).uncurry x i = project w (grad f.uncurry x i) :=
      pd_clm_comp (i := i) (project (I := I) w) ((hf.at hx.1).differentiableAt (by decide))
    rw [← he]; exact norm_le_pi_norm _ _
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (fuse_norm _).trans (mul_le_mul_of_nonneg_left (max_le_max (h _ i) (h _ i)) (norm_nonneg _))

end Probes

/-! ## Elementary solution operations -/

variable {c : Shop} {L : Ground (LC I ℝ)} {d : Delay I}
    {f u : Ground (I → ℝ)}

theorem initial_pair_sub {v : Ground (I → ℝ)}
    (hu : u.Class 1 (Icc 0 P)) (hv : v.Class 1 (Icc 0 P)) (hp : 0 < P)
    (he : u.pair 0 = v.pair 0) : (u-v).pair 0 = 0 :=
  (show (u-v).pair 0 = u.pair 0 - v.pair 0 from
    Prod.ext rfl (hu.dt_sub hv (left_mem_Icc.mpr hp.le))).trans (sub_eq_zero.mpr he)

theorem full_ivp [RunAPI] [ParaPhysAPI] {x : Phase (I → ℝ)} {l : Machine I}
    (hp : 0 < P) (hr : l.Ready c Machine.threshold (Icc 0 P))
    (hx : (Phase.gauge 20).mem x) (hf : (c.force 20 (Icc 0 P)).mem f) :
    ∃ u, l.Sol c.full 20 (Icc 0 P) f u ∧ u.pair 0 = x := by
  refine (hr.full.runs hp Machine.aligned_zero).ex
    (Shop.state_mem.mpr ⟨?_, hx⟩) (hf.imp fun _ => Shop.force_full)
  obtain ⟨_, hx⟩ := hx
  exact ⟨⟨canon_full rfl (by norm_num) ⟨_, hx.1⟩, fun _ h => h.elim⟩,
    canon_full rfl (by norm_num) ⟨_, hx.2⟩, fun _ h => h.elim⟩

/-- Free solution in a chamber has data agreement with a full solution. -/
theorem full_lift [RunAPI] [ParaPhysAPI] [DelayAPI]
    (hp : 0 < P) (hr : (mach L .off).Ready c Machine.threshold (Icc 0 P))
    (hu : (mach L .off).Sol c 20 (Icc 0 P) f u)
    (hf : (c.force 20 (Icc 0 P)).mem f) :
    ∃ v, (mach L .off).Sol c.full 20 (Icc 0 P) f v ∧ v.pair 0 = u.pair 0 ∧
      ∀ t ∈ Icc 0 P, EqOn (u t) (v t) c.out ∧ EqOn (u.dt t) (v.dt t) c.out := by
  have h₀ := left_mem_Icc.mpr hp.le
  obtain ⟨v, hv, he⟩ := full_ivp hp hr (Wave_pair_mem hu.wave h₀) hf
  refine ⟨v, hv, he, ?_⟩
  have hv' : (mach L .off).Eqn c (Icc 0 P) f v :=
    fun t ht x _ => hv.eqn t ht (mem_univ x)
  have hw := hu.eqn.sub hv'
  rw [sub_self] at hw
  have hz := initial_pair_sub hu.class_one hv.class_one hp he.symm
  intro t ht
  obtain ⟨h₁, h₂⟩ := DelayAPI.vanish hr Machine.aligned_zero hp
    (fun _ hi => (Nat.not_lt_zero _ hi).elim) (hu.smooth.sub hv.smooth)
    (Wave_valid.sub_mem hu.wave hv.wave)
    (fun _ _ => congrFun (congrArg Prod.fst hz) _) (fun _ _ => congrFun (congrArg Prod.snd hz) _)
    hw t ht
  rw [hu.class_one.dt_sub hv.class_one ht] at h₂
  exact ⟨fun _ hx => sub_eq_zero.mp (h₁ hx), fun _ hx => sub_eq_zero.mp (h₂ hx)⟩

/-- Forces have continuous representatives, e.g. by running the free machine on them. -/
theorem source_cont [RunAPI] [ParaPhysAPI]
    (hp : 0 < P) (hr : (mach L .off).Ready c Machine.threshold (Icc 0 P))
    (hL : L.Class 0 (Icc 0 P)) (hf : (c.force 20 (Icc 0 P)).mem f) :
    ContinuousOn f.uncurry (cell P) := by
  obtain ⟨u, hu, _⟩ := full_ivp hp hr Phase.gauge_valid.zero_mem hf
  have hj : u.j2.Class 0 (Icc 0 P) := Class.j2 hu.smooth
  refine ((LC.resid_cd (I := I) (K := ℝ) (n := 0)).continuous.comp_continuousOn
    ((cell_cont hL).prodMk (cell_cont hj))).congr ?_
  intro x hx
  exact (hu.eqn _ hx.1 (mem_univ _)).symm.trans (mach_off _ hu.smooth hx.1 _)

/-- Free to delayed equation. -/
theorem delay_sol {T : Set ℝ} {s : ℝ}
    (hu : (mach L .off).Sol c s T f u) (d : Delay I) :
    (mach L d).Sol c s T (f + d.actL u) u :=
  ⟨hu.wave, hu.fits, hu.smooth, fun t ht x hx => by
    rw [mach_delay, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, hu.eqn t ht hx]; rfl⟩

/-- Delayed to free equation. -/
theorem undelay_sol {T : Set ℝ} {s : ℝ}
    (hu : (mach L d).Sol c s T f u) :
    (mach L .off).Sol c s T (f - d.actL u) u :=
  ⟨hu.wave, hu.fits, hu.smooth, fun t ht x hx => by
    rw [Pi.sub_apply, Pi.sub_apply, ← hu.eqn t ht hx, mach_delay L d,
      LinearMap.add_apply, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]⟩

theorem act_source [DelayAPI]
    (hr : (mach L d).Ready c Machine.threshold (Icc 0 P)) (hu : (Wave 1 (Icc 0 P)).mem u) :
    (c.force 20 (Icc 0 P)).mem (d.actL u) :=
  let ⟨_, h⟩ := hr
  h.delay.force_mem (Delay.window_Icc Machine.aligned_zero) hu
    (by norm_num [Machine.threshold])

/-! ## Price predicates -/

/-- Chamber price for a real solver. -/
def Local (c : Shop) (P : ℝ) (R : V 4 → ℝ) (l : Machine I) (C : ℝ) : Prop :=
  ∀ ⦃f u⦄ ⦃A : ℝ⦄, l.Sol c 20 (Icc 0 P) f u → (c.force 20 (Icc 0 P)).mem f →
    Phase.gauge 1 (u.pair 0) A → dn (cell P) R f.uncurry ≤ A →
    Wave 1 (Icc 0 P) u (C*A) ∧ zn (cell P) R u.uncurry ≤ C*A

variable {l : Machine I} {C H J N : ℝ}

/-- Obtaining the full-space price from a global free-field estimate. -/
theorem local_full
    (h : ∀ (u : Ground (I → ℝ)) (A : ℝ),
      u.Class 2 (Icc 0 P) → u.Per (Icc 0 P) →
      Phase.gauge 1 (u.pair 0) A → dn (cell P) R (l.op u).uncurry ≤ A →
      Wave 1 (Icc 0 P) u (C*A) ∧ zn (cell P) R u.uncurry ≤ C*A) :
    Local c.full P R l C := by
  intro f u A hu _ ha hb
  obtain ⟨_, hw⟩ := hu.wave
  apply h u A hu.smooth (WS_per (Wave_iff.mp hw).2.1) ha
  exact le_trans (dn_congr (fun _ hx => hu.eqn _ hx.1 (mem_univ _))).le hb

/-- Ceiling and exterior floor for the weight. -/
structure WeightLimit (c : Shop) (P : ℝ) (R : V 4 → ℝ) (N : ℝ) : Prop where
  weight : Weight P R
  one : 1 ≤ N
  max : ∀ x ∈ cell P, R x ≤ N
  min : ∀ x ∈ cell P, sp x ∉ c.out → (R x)⁻¹ ≤ N

/-- Trace costs to unweighted spacetime norms. -/
structure CellTrace (I : Type) [Fintype I] (P H : ℝ) : Prop where
  nonneg : 0 ≤ H
  source {u : Ground (I → ℝ)} {A : ℝ} :
    ContinuousOn u.uncurry (cell P) → WS 0 0 (Icc 0 P) u A → dn (cell P) 1 u.uncurry ≤ H*A
  field {u : Ground (I → ℝ)} {A : ℝ} :
    Wave 1 (Icc 0 P) u A → zn (cell P) 1 u.uncurry ≤ H*A

/-- Cutting cost at energy level. -/
structure Knife (I : Type) [Fintype I] (c : Shop) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  bound {x : Phase (I → ℝ)} {A : ℝ} :
    (Phase.gauge 20).mem x → Phase.gauge 1 x A → Phase.gauge 1 (c.cutPair x) (J*A)

/-! ## Restricting to a chamber -/

def cutCost (N H J C : ℝ) : ℝ := max (J*C) (C + N^2 * H * (J*C))

theorem Local.of_full [RunAPI] [ParaPhysAPI] [DelayAPI] [StateAPI]
    (hp : 0 < P) (hr : (mach L .off).Ready c Machine.threshold (Icc 0 P))
    (hn : WeightLimit c P R N) (ht : CellTrace I P H) (hj : Knife I c J)
    (h : Local c.full P R (mach L .off) C) :
    Local c P R (mach L .off) (cutCost N H J C) := by
  intro f u A hu hf ha hb
  obtain ⟨v, hv, hi, he⟩ := full_lift hp hr hu hf
  obtain ⟨hw, hz⟩ := h hv (hf.imp fun _ => Shop.force_full) (hi.symm ▸ ha) hb
  have hwu : Wave 1 (Icc 0 P) u (J*C*A) := by
    rw [mul_assoc]
    refine ⟨mul_nonneg hj.nonneg hw.nonneg, hu.class_one, fun t hm => ?_⟩
    have hvm := Wave_pair_mem hv.wave hm
    rw [← Shop.cutPair_of_state (hu.pair_mem hm),
      (StateAPI.cut_congr hr.shop (Wave_pair_mem hu.wave hm) hvm).mpr (he t hm)]
    exact hj.bound hvm (hw.pair t hm)
  have hzu := outer_zn hu.class_one hv.class_one hr.shop.out.torOpen.isOpen he
    hn.weight hn.one hn.min
  rw [cutCost]
  have hA := Phase.gauge_valid.nonneg ha
  refine ⟨Wave_valid.mono hwu (mul_le_mul_of_nonneg_right (le_max_left _ _) hA),
    hzu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hA))⟩
  rw [add_mul, mul_assoc (_ * H), mul_assoc _ H]
  exact add_le_add hz (mul_le_mul_of_nonneg_left (ht.field hwu) (sq_nonneg _))

/-! ## Adding delay -/

/-- Sender estimate on the first slab; only a low price. -/
def Cheap (P : ℝ) (d : Delay I) (D : ℝ) : Prop :=
  ∀ ⦃u : Ground (I → ℝ)⦄ ⦃A : ℝ⦄,
    Wave 1 (Icc 0 P) u A → WS 0 0 (Icc 0 P) (d.actL u) (D * A)

theorem delay_cheap {K B : ℝ} (hk : Delay.Bounds I K)
    (hp : 0 < P) (hr : (mach L d).Ready c Machine.threshold (Icc 0 P))
    (hb : d.Cost 0 (Icc 0 P) B) :
    Cheap P d (K * P * B^3) := by
  intro u A hu
  have hd : d.Runs c (Icc 0 P) := hr.delay_runs (Delay.window_Icc Machine.aligned_zero)
  have h := hk.force hd (Delay.lengths_Icc hp.le) (s := 1) (by simpa using hb) hu
  simpa only [sub_self, sub_zero] using h.ws

def waveCost (P C G D : ℝ) : ℝ := C + G*(P*(D*C))

section

variable [RunAPI] [DelayAPI] {G D A : ℝ}

/-- Price the wave first, using an ordinary IVP estimate for the difference. -/
theorem Local.get_wave
    (hp : 0 < P) (hr : (mach L d).Ready c Machine.threshold (Icc 0 P))
    (h : Local c P R (mach L .off) C) (hg : (mach L d).Estimate c 1 0 P G)
    (hd : Cheap P d D)
    (hu : (mach L d).Sol c 20 (Icc 0 P) f u) (hf : (c.force 20 (Icc 0 P)).mem f)
    (ha : Phase.gauge 1 (u.pair 0) A) (hb : dn (cell P) R f.uncurry ≤ A) :
    Wave 1 (Icc 0 P) u (waveCost P C G D * A) := by
  have hfree : (mach L .off).Ready c Machine.threshold (Icc 0 P) := hr.free
  obtain ⟨v, hv, he⟩ := (hfree.runs hp Machine.aligned_zero).ex
    (hu.pair_mem (left_mem_Icc.mpr hp.le)) hf
  obtain ⟨hw, _⟩ := h hv hf (he.symm ▸ ha) hb
  have hw' : Wave 1 (Icc 0 P) (v-u) (G * (0 + (P-0)*(D*(C*A)))) := by
    have hs := (delay_sol hv d).sub hu
    rw [add_sub_cancel_left] at hs
    refine hg.ws hs ?_ ?_ ?_
    · rw [initial_pair_sub hv.class_one hu.class_one hp he]
      exact Phase.gauge_valid.zero
    · simpa using act_source hr ⟨_, hw⟩
    · rw [sub_self]
      exact hd hw
  simpa only [sub_sub_cancel, zero_add, sub_zero, waveCost, add_mul, mul_assoc]
    using Wave_valid.sub hw hw'

def delayCost (P N H C G D : ℝ) : ℝ :=
  C * (1 + N * (H * (D * waveCost P C G D)))

theorem Local.with_delay [ParaPhysAPI]
    (hp : 0 < P) (hr : (mach L d).Ready c Machine.threshold (Icc 0 P))
    (hn : WeightLimit c P R N) (ht : CellTrace I P H)
    (hL : L.Class 0 (Icc 0 P))
    (h : Local c P R (mach L .off) C) (hg : (mach L d).Estimate c 1 0 P G)
    (hd : Cheap P d D) :
    Local c P R (mach L d) (delayCost P N H C G D) := by
  intro f u A hu hf ha hb
  have hw := h.get_wave hp hr hg hd hu hf ha hb
  have he := act_source hr ⟨_, hw⟩
  have hfc := source_cont hp hr.free hL hf
  have hec := source_cont hp hr.free hL he
  have hed : dn (cell P) R (-(d.actL u).uncurry) ≤ N * (H * (D * (waveCost P C G D * A))) :=
    (dn_ceiling hn.weight.cont hec.neg hn.one hn.max).trans
      (mul_le_mul_of_nonneg_left (ht.source (u := -(d.actL u)) hec.neg (WS_valid.neg (hd hw)))
        (zero_le_one.trans hn.one))
  simp only [delayCost, mul_assoc, add_mul, one_mul]
  refine h (undelay_sol hu) (Shop.force_valid.sub_mem hf he)
    (Phase.gauge_valid.mono ha (le_add_of_nonneg_right ((dn_nonneg ..).trans hed))) ?_
  rw [sub_eq_add_neg]
  exact (dn_add (compact_cell P) hn.weight.cont.continuousOn
    (fun _ _ => (hn.weight.pos _).le) hfc hec.neg).trans (add_le_add hb hed)

end

/-! ## Price under twist -/

def cycleCost (I : Type) [Fintype I] (P α β C G : ℝ) : ℝ :=
  ‖fuse (I := I)‖ * (2 * (C * max (phaseCost P α β G * C) 1))

variable {α β G : ℝ} {z : ℂ}

theorem spun_mor [RunAPI] {f u : Ground (I → ℂ)}
    (hu : Spun l c 20 P z (pairing f) (pairing u))
    (st : l.Stationary c P)
    (hR : Weight P R)
    (h : Local c P R l C)
    (hp : l.Power c P 1 univ β G) (hr : β < α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (hc : ContinuousOn f.uncurry (cell P))
    (hf : ∀ w, (c.force 20 (Icc 0 P)).mem (pairing f w)) :
    zn (cell P) R u.uncurry ≤ cycleCost I P α β C G * dn (cell P) R f.uncurry := by
  have hn := dn_nonneg (cell P) R f.uncurry
  have hret : (Phase.gauge 1).cx (returnTrace l c P (pairing f))
      (C * dn (cell P) R f.uncurry) := by
    refine Phase.gauge_valid.cx_unit_iff.mpr fun w hw => ?_
    obtain ⟨hv, hi⟩ := st.ready.solve st.pos Machine.aligned_zero
      Shop.state_valid.zero_mem (hf w)
    obtain ⟨hwave, _⟩ := h hv (hf w) (hi.symm ▸ Phase.gauge_valid.mono Phase.gauge_valid.zero hn)
      (probe_dn hR hc hw)
    have ht := right_mem_Icc.mpr st.pos.le
    change Phase.gauge 1 (Ground.trace P (l.solve c 0 P (0, pairing f w))) _
    rw [hv.class_one.trace_eq ht]
    exact hwave.pair P ht
  have hi (w : ℂ) (hw : ‖w‖ ≤ 1) :
      zn (cell P) R (pairing u w).uncurry ≤
        C * (max (phaseCost P α β G * C) 1 * dn (cell P) R f.uncurry) := by
    have hi := hu.initial_cost st hf (by norm_num) hp hr hz hret w hw
    rw [← mul_assoc] at hi
    exact (h (hu.cell st.pos w) (hf w)
      (Phase.gauge_valid.mono hi (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
      ((probe_dn hR hc hw).trans (le_mul_of_one_le_left hn (le_max_right _ _)))).2
  rw [cycleCost, mul_assoc, mul_assoc 2, mul_assoc C, two_mul]
  have hcu : u.Class 1 (Icc 0 P) := Class_of_pairing fun w => (hu.cell st.pos w).class_one
  exact (fuse_zn hR hcu).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hi 1 norm_one.le) (hi _ (by simp))) (norm_nonneg _))

/-! ## Applying a low grid -/

structure Locked (l : Machine I) (c : Shop) (P α : ℝ) : Prop where
  post : l.Post c P Machine.threshold
  grid : ∃ β < α, ∃ G, l.Grid c P 1 univ β G

def Cycle (l : Machine I) (c : Shop) (P α : ℝ) (R : V 4 → ℝ) (C : ℝ) : Prop :=
  ∀ ⦃z : ℂ⦄ ⦃f u : Ground (I → ℂ)⦄, Real.exp (α*P) ≤ ‖z‖ →
    f.Class 32 univ → f.Per univ → (∀ t, c.Safe t (f t)) →
    Spun l c 20 P z (pairing f) (pairing u) →
    zn (cell P) R u.uncurry ≤ C * dn (cell P) R f.uncurry

theorem Local.cycle [RunAPI] [QualAPI]
    (h : Local c P R l C) (st : l.Stationary c P) (hR : Weight P R)
    (g : l.Grid c P 1 univ β G) (hr : β < α) :
    Cycle l c P α R (cycleCost I P α β C G) := by
  intro z f u hz hf hp hs hu
  have hm := hf.mono (subset_univ (Icc 0 P))
  refine spun_mor hu st hR h g.power hr hz (cell_cont hm) ?_
  intro w
  have hsafe (t : ℝ) : c.Safe t (pairing f w t) :=
    fun x hx => by rw [pairing_project, hs t x hx, map_zero]
  exact_mod_cast QualAPI.force (s := 20) st.pos (by decide)
    ((Class_pairing hm w).of_le (by decide))
    (fun t _ => Per_pairing hp w t (mem_univ t)) (fun t _ => hsafe t)

namespace Locked

variable [RunAPI] [StateAPI] {f u v : Ground (I → ℂ)} {r : ℝ}

theorem unique (h : Locked l c P α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (hu : Spun l c 20 P z (pairing f) (pairing u))
    (hv : Spun l c 20 P z (pairing f) (pairing v)) : u = v :=
  let ⟨_, hr, _, g⟩ := h.grid
  pairing.injective (hu.unique h.post.stationary hv (by norm_num) g.power hr hz)

variable [QualAPI]

theorem inj (h : Locked (mach L d) (fshop r) P α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (hc : u.Class 32 univ) (hp : u.Per univ) (ht : Twist P z u)
    (hs : InBall r u) (he : op L d u = 0) : u = 0 := by
  have hP := h.post.stationary.pos
  refine h.unique hz (spun_of hP ht hc hp hs Twist.zero he) ?_
  exact spun_of hP Twist.zero Class.zero (fun _ _ _ _ => rfl) InBall.zero Twist.zero (map_zero _)

variable [DecidableEq I] [GridAPI] [StabilityAPI] [He.RenewalAPI]
    {s : ℝ} {k : ℕ}

/-- At high levels we need post and ray decay, but not estimates on them.
Absence of ancient solutions already follows from the low grid. -/
theorem pick_high (h : Locked l c P α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (post : l.Post c P s) (hk : 22 ≤ k) (hs : k ≤ s+1)
    (cold : l.Cold c P k α)
    (hf : f.Class k univ) (hp : f.Per univ) (ht : Twist P z f) (hv : ∀ t, c.Safe t (f t)) :
    ∃ u : Ground (I → ℂ), Spun l c k P z (pairing f) (pairing u) := by
  obtain ⟨_, hr, _, g⟩ := h.grid
  have hk' : (22 : ℝ) ≤ k := by exact_mod_cast hk
  have hk20 := le_trans (by norm_num : (20:ℝ) ≤ 22) hk'
  have van : l.Zero c P k α := (post.zero_iff hk20 hs).mpr
    (g.noTrail hr hk20 (le_trans (by norm_num) hk') (subset_univ _))
  obtain ⟨_, ha, _, g'⟩ := post.grid hk' hs cold van
  refine spun_solution post.stationary (by omega) g' ?_ hf hp ht hv
  exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ha post.stationary.pos)).trans_le hz

theorem pick (h : Locked l c P α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (cold : l.Cold c P 32 α)
    (hf : f.Class 32 univ) (hp : f.Per univ) (ht : Twist P z f) (hv : ∀ t, c.Safe t (f t)) :
    ∃ u : Ground (I → ℂ), Spun l c 20 P z (pairing f) (pairing u) := by
  obtain ⟨u, hu⟩ := h.pick_high hz h.post (k := 32) (by decide) (by norm_num [Machine.threshold])
    (by simpa) hf hp ht hv
  exact ⟨u, hu.of_le (by norm_num)⟩

/-- Forward solutions picked at low regularity also have the higher regularity,
whenever the local (undelayed) forcing is regular enough. -/
theorem lift (h : Locked (mach L d) (fshop r) P α) (hz : Real.exp (α*P) ≤ ‖z‖)
    (post : (mach L d).Post (fshop r) P s) (hk : 22 ≤ k) (hs : k ≤ s+1)
    (cold : (mach L d).Cold (fshop r) P k α)
    (hf : f.Class k univ) (hp : f.Per univ) (ht : Twist P z f) (hv : InBall r f)
    (hu : Spun (mach L d) (fshop r) 20 P z (pairing f) (pairing u))
    (he : (wcC L u).Class (k+1) univ)
    (hL : L.Class (k+1) univ) (hper : L.Per univ)
    (hn : ∀ t x, (L t x).a 0 0 = -1) :
    u.Class (k-7) univ := by
  have st := h.post.stationary
  have hk20 : 20 ≤ k := by omega
  obtain ⟨v, hw⟩ := h.pick_high hz post hk hs cold hf hp ht hv
  obtain rfl := h.unique hz hu (hw.of_le (by exact_mod_cast hk20))
  have hz₀ := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  obtain ⟨hc, hp, _⟩ := hu.outcome st hz₀
  have sm (w : ℂ) : (pairing u w).Class (k-7) (Ioo 0 (2*P)) := by
    have sub := subset_univ (Icc 0 (2*P))
    refine QualAPI.boot (mul_pos two_pos st.pos) hk20 (hw.sol w).smooth (hw.sol w).wave
      (hL.mono sub) (fun t _ => hper t (mem_univ t)) (fun t _ => hn t)
      ((Class_pairing he w).mono sub)
      (fun t _ => Per_pairing (per_wcC hper hp) w t (mem_univ t)) ?_
    rw [← op_off L hc, pairing_op]
    exact fun _ _ => rfl
  exact Class_of_pairing (hu.spin.smooth st.pos hz₀ sm)

end Locked

def totalCost (I : Type) [Fintype I] (P α β N H J C G K B : ℝ) : ℝ :=
  cycleCost I P α β (delayCost P N H (cutCost N H J C) G (K * P * B^3)) G

theorem cycle_of [RunAPI] [ParaPhysAPI] [DelayAPI] [StateAPI] [QualAPI]
    (st : (mach L d).Stationary c P)
    (hL : L.Class 0 (Icc 0 P))
    (hn : WeightLimit c P R N) (ht : CellTrace I P H) (hj : Knife I c J)
    (h : Local c.full P R (mach L .off) C)
    (g : (mach L d).Grid c P 1 univ β G) (hr : β < α)
    {K B : ℝ} (hk : Delay.Bounds I K) (hb : d.Cost 0 (Icc 0 P) B) :
    Cycle (mach L d) c P α R (totalCost I P α β N H J C G K B) := by
  have he : (mach L d).Estimate c 1 0 P G := by
    simpa using (g.price 0 (subset_univ _)).of_erase
  have hf := Local.of_full st.pos st.ready.free hn ht hj h
  have hd := Local.with_delay st.pos st.ready hn ht hL hf he
    (delay_cheap hk st.pos st.ready hb)
  exact hd.cycle st hn.weight g hr

theorem total_bound (I : Type) [Fintype I] {b : Budget}
    {P α β N H J C G K B : Hy ℝ}
    (hp : P ≲[b] 1) (hphase : phaseCost P α β G ≲[b] 1)
    (hn : N ≲[b] 1) (hh : H ≲[b] 1) (hj : J ≲[b] 1)
    (hc : C ≲[b] 1) (hg : G ≲[b] 1) (hk : K ≲[b] 1) (hb : B ≲[b] 1) :
    totalCost I P α β N H J C G K B ≲[b] 1 := by
  have hd : K * P * B^3 ≲[b] 1 :=
    (hk.mul_left hp).mul_left (Budget.PowClosed.const 3 hb)
  have hf : cutCost N H J C ≲[b] 1 :=
    (hj.mul_left hc).max (hc.add
      (((Budget.PowClosed.const 2 hn).mul_left hh).mul_left (hj.mul_left hc)))
  have hw := hf.add (hg.mul_left (hp.mul_left (hd.mul_left hf)))
  have h := hf.mul_left ((Budget.Bound.rfl (x := 1)).add
    (hn.mul_left (hh.mul_left (hd.mul_left hw))))
  exact (Budget.Bound.const ‖fuse (I := I)‖).mul_left
    ((Budget.Bound.const 2).mul_left (h.mul_left ((hphase.mul_left h).max .rfl)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roof
