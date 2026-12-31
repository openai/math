module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Construction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.HighMacroAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard.PicardAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc

/-!
# Final solvers

Invert through the parametrix (`High.Parametrix`) by Neumann series.
This provides

* `Awaken`: twist range at slow configurations, needed to upgrade
physical regularity, at any multiple period.
* `LinearAPI`: linear solver, with simultaneous estimates at requested
levels, on a compact family. Also continuity, with losses of regularity.

In the nonlinear case we use the Picard procedure, obtaining `Weave`:
actual retraction (with optional CSS preservation) and the extended
correction as a function also of the residual. We use the *same*
function for all levels in a range. Via `Render.Construction` this
gives the restoration and pacing results.

Cf. V.C, Ma2 and Xf1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Finalize

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open High Ultra Damping Filter Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

/-! # Linear solver -/

section Linear

variable {c : Mode} {p k : ℕ} {K : Set Data} {S : Finset ℝ} {Q : Parametrix}
  {s : ℝ}

local notation "a₀" => (baseLevel : ℝ)

structure Inverts (c : Mode) (p k : ℕ) (s : ℝ) (Q : Parametrix) (d : Data)
    (I : Force →ₗ[ℝ] Ctrl) : Prop where
  mem ⦃f⦄ : (forceH c s).mem f → (ctrlH c k s).mem (I f)
  solves ⦃f⦄ : (forceH c s).mem f → linOp d (I f) = f
  image ⦃f⦄ : (forceH c s).mem f → ∃ y, (forceH c s).mem y ∧ Q d 0 y = I f
  returns ⦃y⦄ : (forceH c s).mem y →
    (forceH c s).mem (linOp d (Q d 0 y)) ∧ I (linOp d (Q d 0 y)) = Q d 0 y
  comm ⦃q : ℕ⦄ : p ∣ q → Loops q d → ∀ ⦃f⦄, (forceH c s).mem f →
    I (scroll q f) = scroll q (I f)

theorem large_base' : 100 ≤ a₀ := by exact_mod_cast le_trans (by decide) large_base

theorem le_k (h : Setup c p k K) : 1100 + baseLevel ≤ k := by
  simpa only [densityLevel_eq', ← Nat.add_assoc] using h.hk

theorem high_order (h : Setup c p k K) : a₀ ≤ (k : ℝ) := by
  exact_mod_cast le_trans (Nat.le_add_left _ _) (le_k h)

def Half {E : Type*} (u : Gauge E) (e : E → E) :=
  ∀ ⦃x r⦄, u x r → u (e x) (1 / 2 * r)

theorem through (Q : Parametrix) (d : Data) (y : Force) :
    y - Q.err d 0 y = linOp d (Q d 0 y) := by
  rw [Parametrix.err, modOp_zero_metric, sub_sub_cancel]

/-- Core deterministic step. -/
theorem inverts_of_half [SpaceHAPI] {d : Data} {δ : ℝ}
    (hQ : ParametrixLaw c p k K S (1 / 2) Q) (ht : Tune c d)
    (hs : a₀ ≤ s) (hk : 8 ≤ k) (hδ : 0 < δ)
    (hm : ∀ y, (forceH c s).mem y → (ctrlH c k s).mem (Q d 0 y))
    (he : Half (forceMix c δ a₀ s) (Q.err d 0)) :
    ∃ I, Inverts c p k s Q d I := by
  have := large_base'
  have hv : Solid (forceMix c δ a₀ s) :=
    (forceH_solid (by linarith)).mixG (forceH_solid (by linarith)) _
  have hl := (forceH_drop (c := c) hs).to_mix δ
  have hr : Drop (forceMix c δ a₀ s) (forceH c s) :=
    drop_mix_right forceH_valid forceH_valid hδ
  have h8 {y} (hy : (forceMix c δ a₀ s).mem y) : (ctrlC c 8).mem (Q d 0 y) :=
    (drop_ctrlH_C (by push_cast; linarith) (fun _ => hk)).mem (hm _ (hr.mem hy))
  have hf : Friction (forceMix c δ a₀ s) (Q.err d 0) := {
    src := hv.valid
    add y y' hy hy' := by
      simp only [Parametrix.err, modOp_zero_metric, map_add,
        ht.linOp_linear.add (h8 hy) (h8 hy'), add_sub_add_comm]
    smul b y hy := by
      simp only [Parametrix.err, modOp_zero_metric, map_smul, smul_sub,
        ht.linOp_linear.smul b (h8 hy)]
    bound := he
  }
  obtain ⟨R, hR⟩ := hf.resolves hv.complete hv.separated
  have him {f} (hf : (forceH c s).mem f) := hr.mem (hR.mem (hl.mem hf))
  refine ⟨(Q d 0).comp R, {
    mem := fun _ hf => hm _ (him hf)
    solves := fun f hf => (through ..).symm.trans (hR.eqn (hl.mem hf))
    image := fun _ hf => ⟨_, him hf, rfl⟩
    returns := fun y hy => by
      rw [← through]
      have h := hl.mem hy
      exact ⟨hr.mem (hv.valid.sub_mem h (hf.mem h)), congrArg _ (hR.unique h rfl)⟩
    comm := ?_
  }⟩
  intro q hp hq f hff
  have hcomm (y) : Q d 0 (scroll q y) = scroll q (Q d 0 y) := by
    obtain ⟨i, rfl⟩ := hp
    have hh := hQ.shift i d 0 y
    rwa [mul_comm, ← Nat.cast_mul, hq.eq, map_zero] at hh
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hcomm]
  refine congrArg _ (hR.comm _ (fun _ hy => hy.imp (fun _ => hv.scroll _)) ?_ (hl.mem hff))
  intro y hy
  have heq := ht.linOp_scroll (h8 hy) q
  rw [hq.eq] at heq
  simp only [Parametrix.err, modOp_zero_metric, hcomm, heq, map_sub]

theorem standard_delta (P : Hy (ℝ → Prop))
    (h : ∀ δ : Hy ℝ, Ev (0 < δ) → δ ≺ 1 → Ev (P δ)) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (P δ) := by
  by_contra hn
  obtain ⟨n, hn', hp⟩ := overspill (fun n => ¬ P (1 / (n + 1 : ℝ)))
    (fun n => ev_not.mpr (fun hh => hn ⟨_, by positivity, hh⟩))
  apply ev_not.mp hp
  refine h _ (.of_forall (by intro; positivity)) ?_
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hn'.tendsto

section
variable {d : Hy Data}
  (hQ : ParametrixLaw c p k K S (1 / 2) Q) (hd : NearData c p k K d)
  (hb : d ≲g[dataC c (8 + ⌈s⌉₊)] 1)
  (h₀ : a₀ ∈ S) (h₁ : s ∈ S) (hs : a₀ ≤ s) (hk : s ≤ k)
include hQ hd hb h₀ h₁ hs hk

theorem half_mix : ∃ δ : ℝ, 0 < δ ∧ Ev (Half (forceMix c δ a₀ s) (Q.err d 0)) := by
  apply standard_delta
  intro δ hδ ht
  have hw : Weighted c p k K d δ a₀ s := by
    refine ⟨⟨le_rfl, by linarith⟩, ⟨hs, hk⟩, hd, hδ, ht, ?_⟩
    simpa only [one_mul] using dataC_solid.valid.evValid.smul_left
      (Budget.little_base.mpr ht.little) hb
  have hv : EvValid (metricMix δ a₀ s) := Ev.of_forall (mixG_valid hLoc_valid hLoc_valid)
  exact hQ.contract hw h₀ h₁ hv.zero

variable [SpaceHAPI] [TransferAPI] [Gas.StabilityAPI]

theorem inverts_ev (h : Setup c p k K) : Ev (∃ I, Inverts c p k s Q d I) := by
  obtain ⟨δ, hδ, he⟩ := half_mix hQ hd hb h₀ h₁ hs hk
  have hm := hQ.smooth hd hLoc_valid.evValid.zero k 0 (le_trans (by norm_num) (large_base'.trans hs))
  simp only [Nat.cast_zero, add_zero] at hm
  filter_upwards [he, h.tune_near hd, hm] with _ he ht hm using
    inverts_of_half hQ ht hs (by have := le_k h; omega) hδ
      (fun _ hy => (hm _ hy).apply_mem) he

end

/-! ## Twist range -/

theorem Inverts.range [SpaceHAPI] {d : Data} {I} {n : ℕ}
    (h : Inverts c p k n Q d I) (hn : 20 ≤ n) (hk : n ≤ k)
    (q : ℕ) (hp : p ∣ q) (hd : Loops q d) :
    Range c q n d := by
  intro z f ht hf
  have hm := fun i => (drop_forceC_H (by exact_mod_cast le_trans (by decide) hn) le_rfl).mem (hf i)
  refine ⟨_, ht.map I (fun i => h.comm hp hd (hm i)), ?_, fun i => h.solves (hm i)⟩
  exact fun i => (drop_ctrlH_C (by exact_mod_cast (by omega : n - 10 + 4 ≤ n))
    (fun _ => by omega)).mem (h.mem (hm i))

public theorem provideAwaken [SpaceHAPI] [TransferAPI] [Gas.StabilityAPI] [MacroAPI] :
    Awaken where
  range {c p k s _ _} h hd hs hk hb := by
    classical
    obtain ⟨Q, hQ⟩ := MacroAPI.parametrix h {a₀, (s : ℝ)} (ε := 1 / 2) (by norm_num)
    have hs' : a₀ ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
    have h' := inverts_ev hQ hd ((dataC_drop (by rw [Nat.ceil_natCast]; omega)).gbound hb)
      (by simp) (by simp) hs' (Nat.cast_le.mpr hk) h
    exact h'.mono fun he => he.choose_spec.range (by omega) hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Finalize.provideAwaken

/-! ## Estimates for other requested levels -/

theorem friction_gbound {E : Type*} [AddCommGroup E] [Module ℝ E] {u : Gauge E}
    (hv : u.Valid) {y : Hy E} {e : Hy (E → E)}
    (hy : Ev (u.mem y)) (h : Ev (∀ r, u y r → u (e y) (1 / 2 * r))) {r : Hy ℝ}
    (hr : y - e y ≲g[u] r) :
    y ≲g[u] r := by
  obtain ⟨C, hC, hb⟩ := hv.evValid.bound_iff.mp hr
  refine hv.evValid.bound_iff.mpr ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hy, h, hb] with _ hy h hb
  rw [mul_assoc]
  exact bound_of_friction hv hy (e := e) (fun _ => h _) hb

structure FamilyPlan (c : Mode) (p k : ℕ) (K : Set Data) (S : Finset ℝ)
    (Q : Parametrix) : Prop where
  setup : Setup c p k K
  compact : (dataC c (3000 + k)).Compact K
  law : ParametrixLaw c p k K S (1 / 2) Q
  base_mem : a₀ ∈ S
  k_mem : (k : ℝ) ∈ S
  below_mem : ((k - 100 : ℕ) : ℝ) ∈ S
  levels : ∀ s ∈ S, s ∈ Icc (1 / 2 : ℝ) (k : ℝ)

namespace FamilyPlan
variable (h : FamilyPlan c p k K S Q)
include h

theorem large : 1100 ≤ k := by have := le_k h.setup; omega

section
variable {d : Hy Data} (hd : Ev (d ∈ K))
include hd

theorem data_bound (hs : s ∈ S) : d ≲g[dataC c (8 + ⌈s⌉₊)] 1 := by
  have hk := Nat.ceil_le.mpr (h.levels s hs).2
  exact (dataC_drop (by omega)).gbound (compact_bound h.compact dataC_solid.valid hd)

theorem f_bound (hs : s ∈ S) {y : Hy Force} (hy : Ev ((forceH c k).mem y)) {r : Hy ℝ}
    (hf : linOp d (Q d 0 y) ≲g[forceH c s] r) :
    y ≲g[forceH c s] r := by
  simp only [← through] at hf
  have hk := (h.levels s hs).2
  have hm := hy.mono fun hy => (forceH_drop hk).mem hy
  rcases le_total a₀ s with hs'|hs'
  · obtain ⟨δ, hδ, he⟩ := half_mix h.law (h.setup.near hd) (h.data_bound hd hs) h.base_mem hs hs' hk
    have hl := (forceH_drop (c := c) hs').to_mix δ
    exact (drop_mix_right forceH_valid forceH_valid hδ).gbound
      (friction_gbound (e := Q.err d 0) hl.tgt (hm.mono fun h => hl.mem h)
        (he.mono fun h _ hy => h hy) (hl.gbound hf))
  · have he := h.law.contract_low (h.setup.near hd) hs ⟨(h.levels s hs).1, by linarith⟩
    have ht : (20 : ℝ) ≤ k := by exact_mod_cast le_trans (by decide) h.large
    exact friction_gbound forceH_valid hm
      (by filter_upwards [hy, he] with _ hy he r hr using he ((forceH_drop ht).mem hy) hr) hf

theorem i_bound (hs : s ∈ S) {I : Hy (Force →ₗ[ℝ] Ctrl)}
    (hI : Ev (Inverts c p k k Q d I))
    {f : Hy Force} (hf : Ev ((forceH c k).mem f)) {r : Hy ℝ} (hb : f ≲g[forceH c s] r) :
    I f ≲g[ctrlH c k s] r := by
  have he : Ev (∃ y, (forceH c k).mem y ∧ Q d 0 y = I f) := by
    filter_upwards [hI, hf] with _ hI hf using hI.image hf
  obtain ⟨y, hy⟩ := ev_exists.mp he
  have hm := hy.mono And.left
  have hly : linOp d (Q d 0 y) ≲g[forceH c s] r := hb.congr (by
    filter_upwards [hI, hf, hy] with _ hI hf hy
    rw [hy.2, hI.solves hf])
  have ht : (20 : ℝ) ≤ k := by exact_mod_cast le_trans (by decide) h.large
  exact (h.law.bound_low (h.setup.near hd) hLoc_valid.evValid.zero k (h.levels s hs).1
    (hm.mono fun hm => (forceH_drop ht).mem hm) (h.f_bound hd hs hm hly)).congr (hy.mono And.right)

end

def BoundAt (c : Mode) (k : ℕ) (K : Set Data) (I : Data → Force →ₗ[ℝ] Ctrl) (s C : ℝ) :=
  ∀ ⦃d⦄, d ∈ K → ∀ ⦃f⦄, (forceH c k).mem f → ∀ ⦃r⦄, forceH c s f r → ctrlH c k s (I d f) (C * r)

variable {I : Data → Force →ₗ[ℝ] Ctrl}
  (hI : ∀ d ∈ K, Inverts c p k k Q d (I d))
include hI

theorem bound_at (hs : s ∈ S) : ∀ᶠ C in atTop, BoundAt c k K I s C := by
  let ok (z : Data × Force × ℝ) := z.1 ∈ K ∧ (forceH c k).mem z.2.1 ∧ forceH c s z.2.1 z.2.2
  let P (C : ℝ) (z : Data × Force × ℝ) := ctrlH c k s (I z.1 z.2.1) (C * z.2.2)
  obtain ⟨C, -, hC⟩ := uniform_constant (fun C z => ok z → P C z) (by
    intro z
    by_cases hz : Ev (ok z)
    · have hd := hz.mono And.left
      have hf := hz.mono fun h => h.2.2
      have hi := h.i_bound hd hs (hd.mono (hI _)) (hz.mono fun h => h.2.1) (.of_ball hf)
      obtain ⟨C, -, hC⟩ := ctrlH_valid.evValid.bound_iff.mp hi
      refine ⟨C, ?_⟩
      filter_upwards [hf, hC] with _ hf hC C' hle _
      have hr := forceH_valid.nonneg hf
      rw [abs_of_nonneg hr] at hC
      exact ctrlH_valid.mono hC (mul_le_mul_of_nonneg_right hle hr)
    · exact ⟨0, (ev_not.mpr hz).mono fun h _ _ hz => (h hz).elim⟩)
  filter_upwards [eventually_ge_atTop C] with C' hle d hd f hf r hr
  exact ctrlH_valid.mono (ev_const.mp hC (d, f, r) ⟨hd, hf, hr⟩)
    (mul_le_mul_of_nonneg_right hle (forceH_valid.nonneg hr))

/-! ## Continuity

For f at d, write the solution as Q y. At nearby data the same y
is an approximate solution parameter; continue with it and use the
a priori bounds at a lower level to control the necessary correction.
-/

omit h hI in
theorem tiny_of_smooth {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {u : Gauge E} {v : Gauge F} {x : E} {f : E → F}
    (hf : u.SmoothNear v 1 f x) (y : Hy E) (hy : y - x ≺₀g[u] 1) : f y - f x ≺₀g[v] 1 :=
  hf.tgt.tendsto_uf_iff.mp (hf.tendsto le_rfl (hf.src.tendsto_uf_iff.mpr hy))

section
variable {d : Data} {e : Hy Data}
  (hd : d ∈ K) (he : e - d ≺₀g[dataC c (3000 + k)] 1)

omit hI

theorem drop_baseReg : baseReg c k ≤ 3000 + k := by
  have := le_k h.setup
  unfold baseReg; split <;> omega

variable [SpaceHAPI]
include hd he

theorem tiny_Q {y : Force} (hy : (forceH c k).mem y) :
    Q e 0 y - Q d 0 y ≺₀g[ctrlC c (k - 10)] 1 := by
  have hl := h.large
  have hs : 20 ≤ (k : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast le_trans (by decide) hl
  have hsn := ev_const.mp (h.law.smooth (h.setup.near (.of_forall hd))
    hLoc_valid.evValid.zero k 1 hs)
  rw [Nat.cast_one, sub_add_cancel] at hsn
  have ho : ((k - 10 : ℕ) : ℝ) + 4 ≤ k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  apply (drop_ctrlH_C (l := k) ho (fun _ => by omega)).gbound
  apply tiny_of_smooth (hsn _ hy) ((e, 0), y)
  simp only [Prod.mk_sub_mk, sub_self]
  apply ((dataC_solid.valid.prod hLoc_valid).evValid.prod_iff forceH_valid.evValid).mpr
  exact ⟨(dataC_solid.valid.evValid.prod_iff hLoc_valid.evValid).mpr
    ⟨(dataC_drop h.drop_baseReg).gbound he, hLoc_valid.evValid.zero⟩, forceH_valid.evValid.zero⟩

variable [SystemAPI] [TransferAPI]

theorem tiny_lin {x : Ctrl} (hx : (ctrlH c k k).mem x) {z : Hy Ctrl}
    (hz : z - x ≺₀g[ctrlC c (k - 10)] 1) :
    linOp e z - linOp d x ≺₀g[forceH c ((k - 100 : ℕ) : ℝ)] 1 := by
  have hl := h.large
  apply (drop_forceC_H (by exact_mod_cast (by omega : 5 ≤ k - 100)) le_rfl).gbound
  have hc := (h.setup.climate_near (h.setup.near (.of_forall hd))).drop
    (show k - 10 ≤ gasBudget k by have := le_gasBudget k; omega)
  have vd := dataC_drop (c := c) (show k - 10 ≤ 3000 + k by omega)
  have hx' : (ctrlC c (k - 10)).mem x :=
    (drop_ctrlH_C (by exact_mod_cast (by omega : k - 10 + 4 ≤ k)) (fun _ => by omega)).mem hx
  have hsn := ev_const.mp ((SystemAPI.linOp_couples (m := k - 100) (D := 1)
    (x := (d, x)) (y := (d, x)) (by omega) hc hc).smooth
      (.of_forall ((mem_prod vd.tgt ctrlC_solid.valid).mpr ⟨vd.mem (h.compact.mem hd), hx'⟩)))
  exact tiny_of_smooth hsn (e, z)
    ((vd.tgt.evValid.prod_iff ctrlC_solid.valid.evValid).mpr ⟨vd.gbound he, hz⟩)

include hI

theorem tiny_inv {n : ℕ} (hn : 1000 + n ≤ k) (he' : Ev (e ∈ K))
    {f : Force} (hf : (forceH c k).mem f) {g : Hy Force}
    (hg : g - f ≺₀g[forceH c k] 1) :
    I e g - I d f ≺₀g[ctrlC c n] 1 := by
  have id' := hI d hd
  obtain ⟨y, hy, heq⟩ := id'.image hf
  let z : Hy Ctrl := Q e 0 y
  have hz : z - I d f ≺₀g[ctrlC c (k - 10)] 1 := by rw [← heq]; exact h.tiny_Q hd he hy
  let s : ℝ := ((k - 100 : ℕ) : ℝ)
  have hlin : linOp e z - f ≺₀g[forceH c s] 1 :=
    id'.solves hf ▸ h.tiny_lin hd he (id'.mem hf) hz
  have ht : g - linOp e z ≺₀g[forceH c s] 1 := by
    have hl : s ≤ k := Nat.cast_le.mpr (by omega)
    simpa only [sub_sub_sub_cancel_right] using
      forceH_valid.evValid.sub ((forceH_drop hl).gbound hg) hlin
  have hi := he'.mono (hI _)
  have hm : Ev ((forceH c k).mem (g - linOp e z)) := by
    filter_upwards [hi, hg.mem] with _ hi hg
    exact forceH_valid.sub_mem (by simpa only [sub_add_cancel] using forceH_valid.add_mem hg hf)
      (hi.returns hy).1
  obtain ⟨r, hr, hr'⟩ := ht
  have ht' := (h.i_bound he' h.below_mem hi hm (.of_ball hr)).trans_rel hr'
  have hc : I e g - z ≺₀g[ctrlC c n] 1 := by
    have hs : (n : ℝ) + 4 ≤ s := by unfold s; exact_mod_cast (by omega : n + 4 ≤ k - 100)
    apply (drop_ctrlH_C (l := k) hs (fun _ => by omega)).gbound
    refine ht'.congr ?_
    filter_upwards [hi] with _ hi
    rw [map_sub]
    exact congrArg _ (hi.returns hy).2
  simpa only [sub_add_sub_cancel] using
    ctrlC_solid.valid.evValid.add hc ((ctrlC_drop (by omega)).gbound hz)

end

variable [SpaceHAPI] [SystemAPI] [TransferAPI]

theorem solver {T : Finset ℝ} (hT : T ⊆ S) : Solver c p k K T I where
  solves _ hd _ hf := (hI _ hd).solves hf
  shift _ hd _ hf := (hI _ hd).comm dvd_rfl (h.setup.loops hd) hf
  bound := by
    have he : ∀ᶠ C in atTop, ∀ s ∈ S, BoundAt c k K I s C :=
      S.finite_toSet.eventually_all.mpr fun _ => h.bound_at hI
    obtain ⟨C, hC, hh⟩ := ((eventually_gt_atTop 0).and he).exists
    refine ⟨C, hC, fun d hd _ hf s hs _ hr => hh s ?_ hd hf hr⟩
    exact hs.elim (fun he => he.symm ▸ h.k_mem) (fun hs => hT hs)
  continuous {d} hd {f} hf n hn ε hε := by
    have vd := (dataC_solid (c := c) (k := 3000 + k)).valid
    have he : ∀ᶠ z in ((dataC c (3000 + k)).prod (forceH c k)).around (d, f),
        z.1 ∈ K → ctrlC c n (I z.1 z.2 - I d f) ε := by
      apply (vd.prod forceH_valid).around_uf_iff.mpr
      intro z hz
      obtain ⟨hd', hf'⟩ := (vd.evValid.prod_iff forceH_valid.evValid).mp hz
      exact ev_imp.mpr fun he => ctrlC_solid.valid.evValid.little_one.mp
        (h.tiny_inv hI hd hd' hn he hf hf') ε hε
    obtain ⟨δ, hδ, hz⟩ := (vd.prod forceH_valid).around_iff.mp he
    exact ⟨δ, hδ, fun d' he hd' f' hf' => hz (d', f') ⟨hd', hf'⟩ he⟩

omit hI in
theorem exists_solver [Gas.StabilityAPI] {T : Finset ℝ} (hT : T ⊆ S) :
    ∃ I, Solver c p k K T I := by
  have he (d) (hd : d ∈ K) : ∃ I, Inverts c p k k Q d I :=
    ev_const.mp (inverts_ev h.law (h.setup.near (.of_forall hd))
      (h.data_bound (.of_forall hd) h.k_mem) h.base_mem h.k_mem (high_order h.setup) le_rfl h.setup)
  choose! I hI using he
  exact ⟨I, h.solver hI hT⟩

end FamilyPlan

public theorem provideLinear [SpaceHAPI] [SystemAPI] [TransferAPI] [Gas.StabilityAPI]
    [MacroAPI] : LinearAPI where
  solver {_ _ k _} _ hs hc T hT := by
    classical
    let t : ℝ := ((k - 100 : ℕ) : ℝ)
    obtain ⟨Q, hQ⟩ := MacroAPI.parametrix hs (insert a₀ (insert (k : ℝ) (insert t T)))
      (ε := 1 / 2) (by norm_num)
    refine (FamilyPlan.exists_solver ⟨hs, hc, hQ, by simp, by simp, by simp [t], ?_⟩
      (fun _ hz => by simp [hz]))
    simp only [Finset.forall_mem_insert]
    have hl : a₀ ≤ t := Nat.cast_le.mpr (by have := le_k hs; omega)
    have hk : t ≤ k := Nat.cast_le.mpr (by omega)
    have hb : 1 / 2 ≤ a₀ := le_trans (by norm_num) large_base'
    exact ⟨⟨hb, hl.trans hk⟩, ⟨(hb.trans hl).trans hk, le_rfl⟩, ⟨hb.trans hl, hk⟩, hT⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Finalize.provideLinear

end Linear

/-! # Nonlinear solver -/

open Picard

variable {c : Mode} {p k D : ℕ} {S : Set Data}

variable {steady : Bool}
public class ProcessAPI : Prop where
  stableLoc : StableLoc

/-- What we get after postprocessing. -/
structure Response (c : Mode) (p k D : ℕ) (S : Set Data) (B : Data × Force → Ctrl)
    (steady : Bool) :
    Prop where
  result {s} {d : Hy Data} {w : Hy Force} :
    Ticket c p k D S s d w → Result c p k D s B d w
  css {s} {d : Hy Data} {w : Hy Force} :
    Ticket c p k D S s d w →
    Ev (steady = true → Loops p d → Loops p w → IsCSS (B (d, w)))
  solves {s} {d : Hy Data} {w : Hy Force} :
    Ticket c p k D S s d w →
    Ev ((steady = true → IsCSS d ∧ IsCSS w) → incOp d (B (d, w)) + w = 0)

section

theorem eq_process {d : Data} {w : Force} {b x : Ctrl}
    (hp : 0 < p) (hd : Tune c d) (hb : (ctrlC c 20).mem b)
    (hx : (ctrlC c 8).mem x) (ha : Harmony c (d.1 + x.1))
    (hx' : x = process true p b) (hl : Loops p b)
    (hd' : IsCSS d) (hw : IsCSS w)
    (h : BoundOp (ctrlC c 19) (forceC c 0) (modOp d x.1.1))
    (he : modOp d x.1.1 b + remainder d x + w = 0) :
    incOp d x + w = 0 := by
  have css : IsCSS x := hx' ▸ process_css hp hb hl
  rw [add_assoc, add_eq_zero_iff_eq_neg] at he
  rw [incOp_split, add_assoc, add_eq_zero_iff_eq_neg]
  nth_rw 2 [hx']
  refine process_eq hp h hb hl fun a ha' => ?_
  have hr := hd.remainder_dilate hx ha ha'
  have hm := hd.modOp_dilate ((ctrlC_drop (by decide)).mem hb) ha' x.1.1
  rw [hd' a ha', css a ha'] at hr
  rwa [hd' a ha', css.fst.fst a ha', he, map_neg, map_add, ← hr, hw a ha'] at hm

variable [SpaceHAPI]

theorem deck_drop : Drop (stateH c k deck) (ctrlC c 20) :=
  drop_ctrlH_C (by
    have : 100 ≤ deck := le_trans (by decide) (large_base.trans base_deck)
    exact_mod_cast Nat.le_trans (by decide : 20 + 4 ≤ 100) this)
    (fun _ => by omega)

open Cyl

variable [SystemAPI] [Gas.StabilityAPI] [TransferAPI]

omit [SpaceHAPI] in
theorem solve_process (h : Setup c p k S) {d : Hy Data} {w : Hy Force} {b x : Hy Ctrl}
    (hd : NearData c p k S d) (hb : Ev ((ctrlC c 20).mem b))
    (hx : x ≺₀g[ctrlC c 20] 1) (hx' : Ev (x = process steady p b))
    (hl : Ev (Loops p d → Loops p w → Loops p b))
    (he : Ev (modOp d x.1.1 b + remainder d x + w = 0)) :
    Ev ((steady = true → IsCSS d ∧ IsCSS w) → incOp d x + w = 0) := by
  have hd' := h.tune_near hd
  have hc : Climate c 19 d.1.1 :=
    (h.climate_near hd).drop (by have := h.le_budget; omega)
  have hj : x.1.1 ≺₀g[cdGauge 20] 1 :=
    hx.map (.of_forall fun _ h => h.1.1)
  have hc' := hc.add_tiny ((cdGauge_drop (by decide)).gbound hj)
  have hm := hc.modOp_boundOp hc'.base (m := 0) (by decide)
    (((hd.drop (dataC_drop (by have := h.le_baseReg; omega))).bound).mem)
    ((cdGauge_drop (by decide)).gbound hj).mem
  have h8 : x ≺₀g[ctrlC c 8] 1 := (ctrlC_drop (by decide)).gbound hx
  have hz : x.1 ≺₀g[seedC c 8] 1 := h8.map (.of_forall fun _ h => h.1)
  have ha : Ev (Harmony c (d.1 + x.1)) :=
    Climate.harmony hc' (by decide) (by
      filter_upwards [hd', hz.mem] with _ hd hz
      exact seedC_solid.valid.add_mem hd.harmony.mem hz)
  filter_upwards [hd', hb, hx', hl, he, hm, h8.mem, ha] with _ hd hb hx' hl he hm h8 ha hg
  cases eq : steady with
  | false =>
    rw [eq, process_false, LinearMap.id_apply] at hx'
    rw [← hx'] at he
    rwa [incOp_split]
  | true =>
    rw [eq] at hx'
    obtain ⟨hd', hw⟩ := hg eq
    exact eq_process h.hp hd hb h8 ha hx' (hl (hd'.loops p) (hw.loops p)) hd' hw hm he

theorem response [ProcessAPI] [Picard.API] (h : Setup c p k S) (hD : 1 ≤ D) (steady : Bool) :
    ∃ B, Response c p k D S B steady := by
  have post : Post c k (process steady p) :=
    ⟨fun hs _ => (process_ctrlH ProcessAPI.stableLoc h.hp (base_four hs)).op,
     fun i {_} _ => process_scroll h.hp i _⟩
  obtain ⟨B, hB⟩ := Picard.API.reply h hD post
  exact ⟨_, {
    result t := (hB t).1.post t.level post
    css t := by
      filter_upwards [(deck_drop.gbound (hB t).1.tiny).mem, (hB t).1.loops]
        with _ hb hl hg hd hw
      rw [Function.comp_apply, hg]
      exact process_css h.hp hb (hl hd hw)
    solves t :=
      solve_process h t.near (deck_drop.gbound (hB t).1.tiny).mem
        (deck_drop.gbound ((hB t).1.post t.level post).tiny)
        (.of_forall rfl) (hB t).1.loops (hB t).2
  }⟩
end

open Cyl

variable {m M n : ℕ} {K : Set Seed}

/-! Given a Cloud, data y tracking at level m, ceiling M, we use the Setup at ceiling
play(D,M). At every level m ≤ n ≤ M we can apply the Picard response (ticket with
solve level play(D,n)). There is room for the losses building the residual, the loss in
the Picard iteration, and the embeddings back to C spaces. -/

def play (D n : ℕ) := n - cost D

theorem price (D : ℕ) : D + 10000 ≤ cost D ∧ loss D = 100 * cost D := by
  rw [cost_eq, loss_eq]
  constructor
  · rw [pow_two]
    have he : D + 1 ≤ (D + 1) * (D + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · omega

namespace Cloud
variable (h : Cloud c p D m M K)
include h

theorem floor : coreLevel ≤ m - loss D := by
  have := h.hm
  omega

theorem play_min : 10000 + baseLevel + cost D ≤ play D m := by
  unfold play
  have := price D
  have := h.hm
  have := core_room
  omega

theorem play_pay (hn : m ≤ n) : play D n + D + 10000 ≤ n := by
  have := h.play_min
  unfold play at *
  have := price D
  omega

theorem prepare : 1000 + baseReg c (play D M) ≤ m := by
  unfold baseReg
  split
  · rename_i hg
    rw [← h.flat hg]
    have := h.play_pay le_rfl
    omega
  · have := h.ample
    omega

theorem plan [StationAPI] [BridgeAPI] :
    Setup c p (play D M) (stationed '' K) := by
  refine h.setup ?_ h.prepare (by have := h.play_pay h.high; omega)
  refine le_trans ?_ (h.play_min.trans (Nat.sub_le_sub_right h.high _))
  rw [densityLevel_eq']
  omega

theorem level (hn : n ∈ Icc m M) : Level c (play D M) D (play D n) where
  low := le_trans (le_trans (by omega) h.play_min) (Nat.sub_le_sub_right hn.1 (cost D))
  high := Nat.sub_le_sub_right hn.2 _
  gas hg := congrArg _ (le_antisymm hn.2 ((h.flat hg).ge.trans hn.1))

theorem bot : m ∈ Icc m M := ⟨le_rfl, h.high⟩

variable [SpaceHAPI]

theorem force_drop (hn : n ∈ Icc m M) :
    Drop (forceC c (play D n)) (forceH c (play D n)) :=
  drop_forceC_H (base_five (h.level hn).base) le_rfl

theorem out_drop (hn : n ∈ Icc m M) (hk : play D n - cost D ≤ k) :
    Drop (stateH c (play D M) k) (ctrlC c (n - loss D)) := by
  have hi := (h.level hn).high
  have h0 : n - loss D + 4 ≤ play D n - cost D := by
    clear hi hk
    have := hn.1
    have := price D
    have := h.hm
    unfold play; omega
  exact drop_ctrlH_C (by exact_mod_cast (h0.trans hk)) (fun _ => by omega)

variable {y : Hy Seed}

variable [SystemAPI] [TransferAPI] [Gas.StabilityAPI]

omit [SpaceHAPI] in
theorem ticket (hn : n ∈ Icc m M) (hy : Tracks p (seedC c m) K y)
    {w : Hy Force}
    (hmem : Ev ((domG c (play D n)).mem (draft c.α M y, w)))
    (hw : w ≺₀g[forceH c (play D m)] 1) :
    Ticket c p (play D M) D (stationed '' K) (play D n) (draft c.α M y) w where
  level := h.level hn
  near := h.near_draft hy h.prepare h.high
  mem_data := hmem.mono fun ⟨r, hr⟩ => ⟨r, hr.1⟩
  mem_force := hmem.mono fun ⟨r, hr⟩ => ⟨r, hr.2⟩
  tiny := (forceH_drop (Nat.cast_le.mpr (h.level h.bot).deck_le)).gbound hw
  tiny_gas hg := by rwa [(h.level hn).gas hg, ← h.flat hg]

theorem tiny_w (hy : Tracks p (seedC c m) K y) :
    demand c.α M y ≺₀g[forceH c (play D m)] 1 :=
  (h.force_drop h.bot).gbound (h.tiny_demand hy (by have := h.play_pay le_rfl; omega) h.high)

section
variable (hn : n ∈ Icc m M) (hy : Tracks p (seedC c m) K y)
include hn hy

omit [SpaceHAPI] [Gas.StabilityAPI] in
theorem data_smooth (hm : Ev ((seedC c n).mem y)) :
    Ev ((seedC c n).SmoothNear (dataC c (3000 + play D n)) D (draft c.α M) y) := by
  have hc := (h.climate_budget hy).drop (hn.2.trans (le_gasBudget _))
  have := hn.2
  have := h.play_pay hn.1
  exact (draft_couples h.ha (by omega) (by omega) hc hc).smooth hm

omit [Gas.StabilityAPI] in
theorem actual_smooth (hm : Ev ((seedC c n).mem y)) :
    Ev ((seedC c n).SmoothNear (domG c (play D n)) D
      (fun z => (draft c.α M z, demand c.α M z)) y) := by
  have hc := (h.climate_budget hy).drop (hn.2.trans (le_gasBudget _))
  have := hn.2
  have := h.play_pay hn.1
  have hw := ((demand_couples (D := D) (N := M) h.ha (by omega) (by omega) hc hc).drop
    (h.force_drop hn)).smooth hm
  filter_upwards [h.data_smooth hn hy hm, hw] with _ hd hw
  exact hd.pair hw

theorem actual (hm : Ev ((seedC c n).mem y)) :
    Ticket c p (play D M) D (stationed '' K) (play D n) (draft c.α M y) (demand c.α M y) :=
  h.ticket hn hy ((h.actual_smooth hn hy hm).mono fun h => h.apply_mem) (h.tiny_w hy)

variable {R : Hy Tensor}

omit [Gas.StabilityAPI] in
theorem pretend_smooth (hm : Ev ((seedC c n).mem y)) (hR : Ev ((cdGauge (n - 2)).mem R)) :
    Ev (((seedC c n).prod (cdGauge (n - 2))).SmoothNear (domG c (play D n)) D
      (fun z => (draft c.α M z.1, urge c.α M z.1 z.2)) (y, R)) := by
  have hc := (h.climate hy).base
  have := hn.2
  have := h.play_pay hn.1
  have hp : Ev (((seedC c n).prod (cdGauge (n - 2))).mem (y, R)) := by
    filter_upwards [hm, hR] with _ hy hR
    exact (mem_prod seedC_solid.valid (cdGauge_valid _)).mpr ⟨hy, hR⟩
  have hw := ((urge_couples (D := D) (N := M) (z := (y, R)) h.ha
    (by omega) (by omega) (by omega) hc hc).drop (h.force_drop hn)).smooth hp
  filter_upwards [h.data_smooth hn hy hm, hw] with _ hd hw
  exact (hd.comp (f := Prod.fst) (x := (y, R))
    ((Gauge.SmoothNear.id hw.src hw.mem).fst hd.src) h.hd).pair hw

theorem pretend (hm : Ev ((seedC c n).mem y)) (hR : R ≺₀g[cdGauge (n - 2)] 1) :
    Ticket c p (play D M) D (stationed '' K) (play D n) (draft c.α M y) (urge c.α M y R) :=
  h.ticket hn hy ((h.pretend_smooth hn hy hm hR.mem).mono fun h => h.apply_mem)
    ((h.force_drop h.bot).gbound (h.tiny_urge hy
      ((cdGauge_drop (Nat.sub_le_sub_right hn.1 _)).gbound hR)
      (by have := h.play_pay le_rfl; omega) h.high))
end

variable {B : Data × Force → Ctrl}

def project (c : Mode) (M : ℕ) (B : Data × Force → Ctrl) (z : Seed) :=
  z + (B (draft c.α M z, demand c.α M z)).1

def phantom (c : Mode) (M : ℕ) (B : Data × Force → Ctrl) (z : Seed × Tensor) :=
  (B (draft c.α M z.1, urge c.α M z.1 z.2)).1

/-! Fix a response for our cloud. At level m the residual is tiny: the correction is
tiny as well. With y.CSS in steady mode we get CSS and the equation. Hence, by the
Bianchi step and stability, we have the full `Solved`.

Higher levels do not require any more smallness of the residual (in gas mode there
is just one level). Therefore we get smoothness at every level for free.

Invoking the Picard guarantee instead at urge(y,R) with R tiny gives the fake
correction and its loop and CSS properties. At R=0 itself we get smoothness and zero.
At **any** appropriate extension R of the residual we have urge(y,R)=demand(y)
and thus automatically recover the true correction, regardless of the size of R. -/

variable (hB : Response c p (play D M) D (stationed '' K) B steady)
include hB

section

variable (hy : Tracks p (seedC c m) K y)
include hy

theorem tiny_x : B (draft c.α M y, demand c.α M y) ≺₀g[ctrlC c (m - loss D)] 1 :=
  (h.out_drop h.bot (Nat.sub_le ..)).gbound
    ((hB.result (h.actual h.bot hy hy.bound.mem)).top
      (h.tracks_draft hy (by have := h.play_pay le_rfl; omega)
        (by have := h.play_pay le_rfl; exact le_trans (by omega) h.high)).bound
      (h.tiny_w hy))

theorem small : project c M B y - y ≺₀g[seedC c (m - loss D)] 1 := by
  simp only [project, add_sub_cancel_left]
  exact (h.tiny_x hB hy).map (.of_forall fun _ h => h.1)

theorem tracks : Tracks p (seedC c (m - loss D)) K (project c M B y) :=
  (hy.drop (seedC_drop (Nat.sub_le ..))).perturb seedC_solid (h.small hB hy)

theorem fake_loops {R : Hy Tensor} (hR : R ≺₀g[cdGauge (m - 2)] 1)
    (hy' : Ev (Loops p y)) (hr : Ev (Loops p R)) :
    Ev (Loops p (phantom c M B (y, R)) ∧ (steady = true → IsCSS (phantom c M B (y, R)))) := by
  have t := h.pretend h.bot hy hy.bound.mem hR
  filter_upwards [hy', hr, h.harmony hy, (hB.result t).loops, hB.css t] with _ hy hr ha hb hc
  have hd := draft_loops (α := c.α) (N := M) ha hy
  have hw : Loops p (urge c.α M y R) := by rw [Loops, ← urge_scroll, hy.eq, hr.eq]
  exact ⟨(hb hd hw).fst, fun hg => (hc hg hd hw).fst⟩

theorem shift :
    Ev (∀ i : ℤ, project c M B (scroll (i * p) y) = scroll (i * p) (project c M B y)) := by
  have t := h.actual h.bot hy hy.bound.mem
  filter_upwards [h.harmony hy, (hB.result t).shift] with _ ha hb i
  rw [project, draft_scroll ha, demand_scroll ha, hb, project, map_add]
  rfl

omit hB [SpaceHAPI] [SystemAPI] in
theorem input_css : Ev (IsCSS y → IsCSS (draft c.α M y) ∧ IsCSS (demand c.α M y)) := by
  filter_upwards [h.harmony hy] with _ ha hc
  constructor <;> intro a ha'
  · rw [← draft_dilate ha ha', hc a ha']
  · rw [← demand_dilate ha ha', hc a ha']

theorem css : Ev (steady = true → IsCSS y → IsCSS (project c M B y)) := by
  have t := h.actual h.bot hy hy.bound.mem
  filter_upwards [h.input_css hy, hB.css t] with _ hc hb hg hy
  exact hy.add (hb hg ((hc hy).1.loops _) ((hc hy).2.loops _)).fst

theorem fake_zero : Ev (phantom c M B (y, 0) = 0) := by
  have t := h.pretend h.bot hy hy.bound.mem (R := 0) (cdGauge_valid _).evValid.zero
  filter_upwards [(hB.result t).zero] with _ hb
  exact congrArg Prod.fst (hb (urge_zero _))

theorem smooth (hn : n ∈ Icc m M) (hm : Ev ((seedC c n).mem y)) :
    Ev ((seedC c n).SmoothNear (seedC c (n - loss D)) D (project c M B) y) := by
  have t := h.actual hn hy hm
  have da := h.out_drop hn le_rfl
  have db := seedC_drop (c := c) (Nat.sub_le n (loss D))
  filter_upwards [h.actual_smooth hn hy hm, (hB.result t).smooth] with _ hs hb
  refine ((Gauge.SmoothNear.id hs.src hs.mem).change_tgt db.tgt db.op).add ?_
  exact ((hb.change_tgt da.tgt da.op).fst db.tgt).comp
    (f := fun z => (draft c.α M z, demand c.α M z))
    (x := y) hs h.hd

theorem fake_smooth (hn : n ∈ Icc m M) (hm : Ev ((seedC c n).mem y)) :
    Ev (((seedC c n).prod (cdGauge (n - 2))).SmoothNear (seedC c (n - loss D)) D
      (phantom c M B) (y, 0)) := by
  have h0 : (0 : Hy Tensor) ≺₀g[cdGauge (n - 2)] 1 := (cdGauge_valid _).evValid.zero
  have t := h.pretend hn hy hm h0
  have da := h.out_drop hn le_rfl
  filter_upwards [h.pretend_smooth hn hy hm h0.mem, (hB.result t).smooth] with _ hs hb
  exact ((hb.change_tgt da.tgt da.op).fst seedC_solid.valid).comp
    (f := fun z => (draft c.α M z.1, urge c.α M z.1 z.2)) (x := (y, 0)) hs h.hd
end

variable [StationAPI] [Cap.DZAPI] [Gravity.API] [Gas.Conservation]

theorem exactSeed (hy : Tracks p (seedC c m) K y) :
    Ev ((steady = true → IsCSS y) → ExactSeed c.α (project c M B y)) := by
  have t := h.actual h.bot hy hy.bound.mem
  have hd : Ev ((dataC c 8).mem (draft c.α M y)) :=
    t.mem_data.mono fun h => (dataC_drop (by omega)).mem h
  have hx : B (draft c.α M y, demand c.α M y) ≺₀g[ctrlC c 8] 1 :=
    (ctrlC_drop (by have := core_room.trans h.floor; omega)).gbound (h.tiny_x hB hy)
  have hz := ((h.thin h.floor (Nat.sub_le ..)).harmony (h.tracks hB hy))
  have hj : (B (draft c.α M y, demand c.α M y)).1.1 ≺₀g[cdGauge 8] 1 :=
    hx.map (.of_forall fun _ h => h.1.1)
  have ht := h.triker hy ((cdGauge_drop (by decide)).gbound hj)
  have hM : 1 ≤ M := by have := h.ample.trans h.high; omega
  filter_upwards [hd, hx.mem, hz, ht, h.harmony hy, h.input_css hy, hB.solves t]
    with _ hd hx hz ht ha hc he hg
  refine exact_of_inc hd hx hz ht ?_
  rw [residual_draft h.ha hM ha]
  exact he fun g => hc (hg g)

variable [Awaken] [BridgeAPI] [Witness.API]

theorem solved (hy : Tracks p (seedC c m) K y) :
    Ev ((steady = true → IsCSS y) → Solved c p M (project c M B y)) := by
  have t := h.thin h.floor (Nat.sub_le ..)
  have ht := h.tracks hB hy
  filter_upwards [h.exactSeed hB hy, t.ev_damped ht, t.standing ht] with _ he hd hs hg
  exact ⟨he hg, hd, fun _ => hs (he hg) _⟩

theorem weave : Weave c p D m M K (project c M B) (phantom c M B) steady where
  small := h.small hB
  fake_loops hx := h.fake_loops hB hx
  works {_} hn {_} hy hm := by
    filter_upwards [h.smooth hB hy hn hm, h.shift hB hy, h.css hB hy, h.solved hB hy,
      h.fake_zero hB hy, h.fake_smooth hB hy hn hm, h.harmony hy]
      with _ hs hh hc hv hz hf ha
    refine ⟨hs, hh, hc, hv, hz, fun R hR he => ?_, hf⟩
    rw [project, demand_eq h.ha ha hR he]
    rfl
end Cloud

variable [SpaceHAPI] [SystemAPI] [TransferAPI] [Gas.StabilityAPI]
  [ProcessAPI] [Picard.API] [StationAPI] [Cap.DZAPI] [Gravity.API] [Gas.Conservation]
  [Awaken] [BridgeAPI] [Witness.API]

public theorem provideWeave : WeaveAPI where
  make h steady := by
    obtain ⟨_, hB⟩ := response h.plan h.hd steady
    exact ⟨_, _, h.weave hB⟩

public theorem construction : Construction := by
  intro c _ _ _ _ _ h
  let := provideWeave
  exact WeaveAPI.make h c.gas

public theorem providePace : PaceAPI := pace construction

public theorem provideRetract : RetractAPI := retract construction

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Render.Finalize.provideWeave
  SmoothBranching.Render.Finalize.providePace SmoothBranching.Render.Finalize.provideRetract

end

open Cyl

/-! ## Inputs on the space scales -/

variable {s : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem locToCd {k : ℕ} (h : (k : ℝ) + 4 ≤ s) :
    Drop (hLoc (n := 4) (E := E) s) (cdGauge k) := by
  obtain ⟨_, hC, hb⟩ := loc_cd_bound (E := E) (n := 4) (k := k) (s := s) (by linarith)
  exact ⟨loc_valid _, cdGauge_valid _, _, hC, fun _ _ => hb⟩

theorem locSolid (hs : 4 ≤ s) : Solid (hLoc (n := 4) (E := E) s) where
  valid := loc_valid _
  complete := loc_complete (by linarith)
  fine x := (locToCd (k := 0) (by simpa)).around.trans (cdGauge_solid.fine x)
  scroll j _ _ h := LocBall.recenter h j
  continuous_dilate _ := continuous_pi (fun _ => continuous_apply _)

public theorem provideSpaceH : SpaceHAPI where
  hLoc_solid := locSolid
  hLoc_gate hs h :=
    ⟨loc_valid _, loc_valid _, fun hf => LocBall.of_le hf h, fun ht hb =>
      LocBall.of_tendsto (by linarith) ((locSolid hs).tendsto ht) hb⟩
  drop_cd_hLoc {E} _ _ _ {k s} _ h := by
    obtain ⟨_, hC, hb⟩ := cd_loc_bound (n := 4) (E := E) k
    exact ⟨cdGauge_valid _, loc_valid _, _, hC, fun _ _ hf => (hb hf).of_le h⟩
  drop_hLoc_cd := locToCd

public theorem provideProcess [DilationAPI] : ProcessAPI where
  stableLoc := {
    bound E _ _ _ {s} _ := by
      obtain ⟨_, hC, hb⟩ := dilate_loc_bound (n := 4) (E := E) s
      exact ⟨_, hC.le, fun _ _ hf _ => hb hf⟩
    closed hs _ _ _ h hb := LocBall.of_tendsto (by linarith) h (.of_forall hb)
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Render.Finalize.provideSpaceH SmoothBranching.Render.Finalize.provideProcess

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Finalize
