module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.CenterBlock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Approximate solving and smoothing

Cf. PRS I.G, the density tests on gauges and admissible perturbations.

* `clothe`: weight-conjugate a local operator. Boundedness on finite
  jet norms by locality/linearity.
* `stressRow`: first (only nontrivial) force slot of `Engine.Pattern.L`.
* `WindowLocal`: moderate conditions for working with this system. In
  particular, the gas term is bounded (between specified levels)
  and effectively local in window limits. Under these conditions
  we can test density with finite regularity payment on controls.
* `smoothCtrl`: smooth all fields of a control respecting twisting.
  `WindowLocal.twist` deduces twisted density.
* `dressCtrl`: scalar modification, in particular to cut off a control.
  Commutation with `stressRow` holds in the limit as the cutoff
  varies sufficiently slowly: analyze in each recentered window,
  where the cutoff can be frozen as a constant up to a term
  controlled uniformly by a tiny bound globally.
  `Workable.compact` deduces compact-source density.
* `memory`: the quantitative parametrix fed by density on profile
  limits gives density for actual systems as well. Iterate the
  error in mixed norm through finite steps.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Render Render.Gravity Cyl Gauge
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Weight conjugation of the local operators -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Ω : Weight} {k : ℕ}

theorem here_smul {x : V 4} {w : V 4 → ℝ} {u : V 4 → E} {M N : ℝ}
    (hw : here k x w M) (hu : here k x u N) :
    here k x (w • u) (2^k * M * N) := by
  have hw' : ContDiffAt ℝ k (fun y => w (rad x • y)) (dir x) :=
    ContDiffAt.fun_comp _ (by simpa [rad_smul_dir] using hw.1)
      (contDiffAt_const.fun_smul contDiffAt_id)
  have hu' : ContDiffAt ℝ k (fun y => u (rad x • y)) (dir x) :=
    ContDiffAt.fun_comp _ (by simpa [rad_smul_dir] using hu.1)
      (contDiffAt_const.fun_smul contDiffAt_id)
  refine ⟨hw.1.smul hu.1, (jnorm_smul hw' hu').trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (by positivity)) hu.2
    (cnorm_nonneg ..) (mul_nonneg (by positivity) ((cnorm_nonneg ..).trans hw.2))

/-- Weight conjugation. -/
def clothe (Ω : Weight) (D : (V 4 → E) → V 4 → F) (u : V 4 → E) : V 4 → F :=
  Ω.val⁻¹ • D (Ω.val • u)

@[simp] theorem smul_clothe (Ω : Weight) (D : (V 4 → E) → V 4 → F) (u : V 4 → E) :
    Ω.val • clothe Ω D u = D (Ω.val • u) := by
  funext x
  exact smul_inv_smul₀ (Ω.pos x).ne' _

attribute [irreducible] clothe

open scoped ContDiff

theorem leInf (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  (WithTop.coe_natCast (α := ℕ∞) j).ge.trans (WithTop.coe_le_coe.mpr le_top)

theorem dress_cd {u : V 4 → E} (hΩ : Ω.Proper) (h : IsCd k u) :
    IsCd k (Ω.val • u) :=
  ⟨by simp [h.1], fun hx => ((hΩ.smooth_val hx).of_le (leInf _)).smul (h.2 hx)⟩

theorem clothe_linear (hΩ : Ω.Proper) {D : (V 4 → E) → V 4 → F} (h : Linear k D) :
    Linear k (clothe Ω D) where
  add hu hv := by
    simp only [clothe, smul_add, h.add (dress_cd hΩ hu) (dress_cd hΩ hv)]
  smul c u := by
    rw [clothe, smul_comm _ c, h.smul, smul_comm _ c, ← clothe]

/-- Conjugation preserves boundedness of a differential operator
with controlled local coefficients here. -/
theorem clothe_mem {A : Type} [AddCommGroup A] [Module ℝ A]
    {D : A → (V 4 → E) → V 4 → F} {a : A} {s : Source A} {n : ℕ}
    (h : Controls (s.withRight (.field n)) k (fun p => D p.1 p.2))
    (ha : s.space.mem a) (safe : ∃ N, ∀ x, x ≠ 0 → s.safe x N a)
    (hom : ∀ (c : ℝ) u, D a (c • u) = c • D a u)
    (zero : ∀ u, D a u 0 = 0)
    (hΩ : Ω.Proper) :
    ((cdGauge n).op (cdGauge k)).mem (clothe Ω (D a)) := by
  obtain ⟨M, ha⟩ := ha
  obtain ⟨N, safe⟩ := safe
  obtain ⟨C, hC, h⟩ := h.point (max M 1) N
  obtain ⟨B, hB⟩ := hΩ.control n
  obtain ⟨B', hB'⟩ := hΩ.control k
  have hp : 0 < B := zero_lt_one.trans_le hB.one_le
  have hp' : 0 < B' := zero_lt_one.trans_le hB'.one_le
  let K := 2^k * B' * C * (2^n * B)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro u r hu
  have each (x : V 4) (hx : x ≠ 0) :
      here k x (clothe Ω (D a) u) (K*r) := by
    have op : (here n x).op (here k x) (D a) C := by
      refine op_of_unit (here_valid _ hx) (here_valid _ hx) (fun c v _ => hom c v) ?_
      intro v hv
      exact h hx (a := (a, v)) ⟨(s.locValid hx).mono (s.drop hx ha) (le_max_left ..),
        (here_valid _ hx).mono hv (le_max_right ..)⟩ (safe x hx)
    have h1 : here n x Ω.val (B * Ω x) :=
      ⟨(hΩ.smooth_val hx).of_le (leInf _), hB.cnorm_val hx⟩
    have h2 : here k x Ω.val⁻¹ (B' * (Ω x)⁻¹) :=
      ⟨((hΩ.smooth_val hx).of_le (leInf _)).inv (Ω.pos x).ne', hB'.cnorm_inv hx⟩
    rw [clothe]
    apply (here_valid _ hx).mono
      (here_smul h2 (op.2 (here_smul h1 ((Source.field n).drop hx hu))))
    apply le_of_eq
    unfold K
    field_simp [(Ω.pos x).ne']
  exact ⟨⟨by simp [clothe, zero], fun hx => (each _ hx).1⟩,
    mul_nonneg hK hu.2, fun hx => (each _ hx).2⟩

variable {g : Tensor} {b : BlockField}

theorem clothe_gravLin (hΩ : Ω.Proper) (hg : (cdGauge (k+2)).mem g) (hr : WDZ.Robust g) :
    ((cdGauge (k+2)).op (cdGauge k)).mem (clothe Ω (gravLin g)) :=
  clothe_mem (gravLin_controls k) hg (let ⟨_, _, hd⟩ := hr.det; ⟨_, hd⟩)
    (gravLin_linear g).smul (gravLin_at_zero g) hΩ

theorem clothe_gaugeC (hΩ : Ω.Proper) (hb : (cdGauge (k+1)).mem b) :
    ((cdGauge (k+1)).op (cdGauge k)).mem (clothe Ω (gaugeC b)) :=
  clothe_mem (gaugeC_controls k) hb ⟨0, fun _ _ => trivial⟩
    (gaugeC_linear b).smul (gaugeC_at_zero b) hΩ

theorem clothe_gaugeZ (hΩ : Ω.Proper) (hb : (cdGauge k).mem b) :
    ((cdGauge (k+1)).op (cdGauge k)).mem (clothe Ω (gaugeZ b)) :=
  clothe_mem (gaugeZ_controls k) hb ⟨0, fun _ _ => trivial⟩
    (gaugeZ_linear b).smul (gaugeZ_at_zero b) hΩ

theorem scroll_clothe {D : (V 4 → E) → V 4 → F}
    (hom : ∀ (c : ℝ) u, D (c • u) = c • D u) (zero : ∀ u, D u 0 = 0)
    {p : ℤ} (h : ∀ u, D (scroll p u) = scroll p (D u))
    (σ : ℝ) {u : V 4 → E} (hu : u 0 = 0) :
    scroll p (clothe (Weight.ofPerm σ) D u) =
      clothe (Weight.ofPerm σ) D (scroll p u) := by
  let W := Weight.ofPerm σ
  let c := Real.exp (σ * Real.log (2^p))
  have hsc (x : V 4) (hx : x ≠ 0) : W (dy p x) = c * W x :=
    Weight.val_ofPerm_smul _ (by positivity) hx
  have he : scroll p (W.val • u) = c • (W.val • scroll p u) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, scroll_apply, hu]
    · simp only [scroll_apply, Pi.smul_apply, Pi.smul_apply', hsc x hx, mul_smul]
  change scroll p (clothe W D u) = clothe W D _
  funext x
  by_cases hx : x = 0
  · simp [clothe, hx, scroll_apply, zero]
  simp only [clothe, scroll_apply, Pi.smul_apply', Pi.inv_apply, hsc x hx]
  rw [← scroll_apply p (D _), ← h, he, hom, Pi.smul_apply, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (Real.exp_pos _).ne']

theorem twist_clothe {D : (V 4 → E) → V 4 → F} (lin : Linear k D) (zero : ∀ u, D u 0 = 0)
    {p : ℕ} (h : ∀ u, D (scroll p u) = scroll p (D u))
    {σ : ℝ} (hσ : 0 ≤ σ) {u : Fin 2 → V 4 → E} {z : Circle}
    (ht : LoopTwist p z u) (hu : ∀ i, IsCd k (u i)) :
    LoopTwist p z (fun i => clothe (Weight.ofPerm σ) D (u i)) := by
  intro i
  have L := clothe_linear (Weight.proper_ofPerm hσ) lin
  rw [scroll_clothe lin.smul zero h _ (hu i).1, ht.eq, cscale_apply, Fin.sum_univ_two,
    cscale_apply, Fin.sum_univ_two, L.add ((hu _).const_smul _) ((hu _).const_smul _),
    L.smul, L.smul]

theorem twist_clothe_C {p : ℕ} (hb : Loops p b) {σ : ℝ} (hσ : 0 ≤ σ)
    {u : Fin 2 → Tensor} {z : Circle} (ht : LoopTwist p z u) (hu : ∀ i, IsCd 1 (u i)) :
    LoopTwist p z (fun i => clothe (Weight.ofPerm σ) (gaugeC b) (u i)) := by
  refine twist_clothe (k := 1) (by simpa using gaugeC_linear b) (gaugeC_at_zero b) ?_
    hσ ht (by simpa using hu)
  intro v
  calc
    _ = gaugeC (scroll p b) (scroll p v) := by rw [hb]
    _ = _ := gaugeC_dilate (by positivity) b v

end

/-! ## The stress slot and window locality -/

open Ultra Engine
open scoped Render.ModuleShortcut Render.SystemCache

-- Residual test level; one spare derivative gets us convergence of
-- jets by Ascoli. Input level needed for gas bounds. The payment level
-- is chosen higher still to make smoothing in input norm easy.

abbrev testLevel := 200 + baseLevel
abbrev soft := testLevel + 1
abbrev input := soft + 8
abbrev pay := input + 100

def stressRow (P : Pattern) (x : Ctrl) : Tensor :=
  (P.L x).1

/-- Feasibility with finite payment on the controls; no support restriction. -/
def Workable (c : Mode) (P : Pattern) : Prop :=
  ∀ f : Tensor, (∀ m, (cdGauge m).mem f) → ∀ ε > (0 : ℝ),
    ∃ x, (ctrlC c pay).mem x ∧ cdGauge testLevel (stressRow P x - f) ε

/-- We ask the gas term to have the following locality on window sequences:
if bounded inputs vanish pointwise in a recentered limit, the output
does too. This will be used for convergence of a cutoff commutator. -/
structure WindowLocal (c : Mode) (P : Pattern) : Prop where
  alpha : c.α = 2
  proper : P.Ω.Proper
  g : (cdGauge input).mem P.g
  b : (cdGauge input).mem P.b
  robust : WDZ.Robust P.g
  gas : BoundOp (seedC c input) (cdGauge soft) P.gas
  flight (i : Hy ℤ) (e : Hy Seed) :
    (e ≲g[seedC c input] 1) → Near (𝓝 0) (scroll i e) → Near (𝓝 0) (scroll i (P.gas e))

variable {c : Mode} {P : Pattern}

theorem L_eq (P : Pattern) (x : Ctrl) : P.L x = (stressRow P x, 0) := by
  rw [stressRow, Pattern.L]

attribute [irreducible] stressRow

theorem stressRow_eq (P : Pattern) (x : Ctrl) :
    stressRow P x =
      clothe P.Ω (gravLin P.g) x.1.1 - (P.gas x.1 -
        clothe P.Ω (gaugeZ P.b) (clothe P.Ω (gaugeC P.b) x.1.1 - x.2.2)) := by
  rw [clothe, clothe, smul_sub, smul_clothe, stressRow, Pattern.L, smul_add]
  dsimp
  abel

private theorem op_sub {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F} {f g : E → F}
    (hf : BoundOp p q f) (hg : BoundOp p q g) :
    BoundOp p q (fun x => f x - g x) where
  src := hf.src
  tgt := hf.tgt
  op := by
    obtain ⟨_, bf⟩ := hf.op
    obtain ⟨_, bg⟩ := hg.op
    exact ⟨_, (hf.src.op hf.tgt).sub bf bg⟩
  add _ _ hx hy := by rw [hf.add hx hy, hg.add hx hy]; abel
  smul a _ hx := by rw [hf.smul a hx, hg.smul a hx, smul_sub]

private theorem cloth_op {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : (V 4 → E) → V 4 → F} {Ω : Weight}
    {m n : ℕ} (k : ℕ) (hk : k ≤ n) (hΩ : Ω.Proper) (lin : Linear k D)
    (bound : ((cdGauge n).op (cdGauge m)).mem (clothe Ω D)) :
    BoundOp (cdGauge n) (cdGauge m) (clothe Ω D) where
  src := cdGauge_valid _
  tgt := cdGauge_valid _
  op := bound
  add _ _ hx hy :=
    let ⟨_, hx⟩ := hx
    let ⟨_, hy⟩ := hy
    (clothe_linear hΩ lin).add (CdBall.lower hx hk).1 (CdBall.lower hy hk).1
  smul a _ _ := (clothe_linear hΩ lin).smul a _

theorem ctrl_head {k : ℕ} : BoundOp (ctrlC c k) (seedC c k) Prod.fst :=
  BoundOp.of_ball ctrlC_solid.valid seedC_solid.valid (LinearMap.fst ..) (fun _ _ h => h.1)

theorem seed_head {k : ℕ} : BoundOp (seedC c k) (cdGauge k) Prod.fst :=
  BoundOp.of_ball seedC_solid.valid (cdGauge_valid _) (LinearMap.fst ..) (fun _ _ h => h.1)

theorem ctrl_tail {k : ℕ} : BoundOp (ctrlC c k) (cdGauge k) (fun x => x.2.2) :=
  BoundOp.of_ball ctrlC_solid.valid (cdGauge_valid _)
    ((LinearMap.snd ..).comp (LinearMap.snd ..)) (fun _ _ h => h.2.2)

theorem WindowLocal.bound (h : WindowLocal c P) :
    BoundOp (ctrlC c input) (cdGauge soft) (stressRow P) := by
  have e : soft+2 ≤ input := Nat.add_le_add_left (by decide) _
  have gv := cloth_op 2 (by omega) h.proper (by simpa using gravLin_linear P.g)
    (clothe_gravLin h.proper ((cdGauge_drop e).mem h.g) h.robust)
  have cc := cloth_op 1 (by omega) h.proper (by simpa using gaugeC_linear P.b)
    (clothe_gaugeC (k := soft+1) h.proper ((cdGauge_drop e).mem h.b))
  have zz := cloth_op 1 (by omega) h.proper (by simpa using gaugeZ_linear P.b)
    (clothe_gaugeZ (k := soft) h.proper ((cdGauge_drop (by omega)).mem h.b))
  have hx := ((seed_head (c := c)).comp ctrl_head).post (cdGauge_drop e)
  have hz := zz.comp (op_sub (cc.comp hx)
    (ctrl_tail.post (cdGauge_drop (by omega))))
  exact (op_sub (gv.comp hx) (op_sub (h.gas.comp ctrl_head) hz)).congr
    (fun x _ => (stressRow_eq P x).symm)

open Dial Carve Filter

section
variable {E : Type} [NormedAddCommGroup E] {x : Hy E} {a : E}

theorem near_iff : Near (𝓝 a) x ↔ ‖x-a‖ ≺₀ 1 := by
  refine ⟨fun h => little_one_iff.mpr (infinitesimal h), fun h => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [h (half_pos hε)] with _ h
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (by simpa using h) (half_lt_self hε)

theorem close_seed {s t : Hy Seed} {e : Seed} (hs : Near (𝓝 e) s) (ht : Near (𝓝 e) t) :
    Gas.Close s t := by
  have h : Near (𝓝 0) (s-t) := by simpa [Near] using! hs.tendsto.sub ht
  constructor
  · intro x
    simpa using near_iff.mp (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp h) x)
  · intro y p
    have h := near_iff.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp h) y) p)
    exact fun C hC => (h hC).mono fun h => by simpa using h

end

theorem WindowLocal.vac (ha : c.α = 2) (hp : P.Ω.Proper)
    (hg : Cb input P.g) (hb : Cb input P.b) (hr : WDZ.Robust P.g)
    (he : ∀ e, P.gas e = 0) : WindowLocal c P where
  alpha := ha
  proper := hp
  g := hg
  b := hb
  robust := hr
  gas :=
    (BoundOp.linear seedC_solid.valid (cdGauge_valid _) 0
      (seedC_solid.valid.op (cdGauge_valid _)).zero_mem).congr fun e _ => (he e).symm
  flight _ _ _ _ := by simp only [he, map_zero]; exact tendsto_const_nhds

theorem WindowLocal.haven [GasTheory] {k : ℕ} {y f : Seed}
    (hy : Haven k k y f) (hk : input ≤ k) (ha : c.α = 2) (hp : P.Ω.Proper)
    (hg : Cb input P.g) (hb : Cb input P.b) (hr : WDZ.Robust P.g)
    (he : P.gas = dg P.Ω.val y) : WindowLocal c P := by
  obtain ⟨C, hC⟩ := hp.outward input
  have h8 : 8 ≤ input := Nat.le_add_left ..
  have hc := hC.lower h8
  have hd : Drop (seedC c input) (Gas.srcG 1 8) :=
    (seedC_drop h8).trans seedC_srcG
  have hrsp := hy.response hc
  refine ⟨ha, hp, hg, hb, hr, ?_, ?_⟩
  · obtain ⟨K, hK, h⟩ := hy.bound soft hk hk C
    rw [he]
    refine ⟨⟨seedC_solid.valid,
      fun _ _ h1 h2 => hrsp.add (hd.mem h1) (hd.mem h2),
      fun a _ h1 => hrsp.smul (hd.mem h1) a⟩, cdGauge_valid _, K, hK.le, fun e r h1 =>
        (h _ hC _ _ (hd.mem ⟨_, h1⟩)
          (Gas.srcG_lower (Nat.add_le_add_left (by decide : 3 ≤ 8) soft)
            ⟨h1.1, h1.2.2⟩)).2⟩
  intro i e hb ht
  simp only [he]
  have ht' : Near (𝓝 (0 : Seed)) (scroll i 0) := by
    simp only [map_zero]; exact tendsto_const_nhds
  refine tendsto_pi_nhds.mpr fun x => ?_
  have h := hy.locality hy (.of_forall hc) (.of_forall hc)
    (hd.gbound hb) Gas.srcG_valid.evValid.zero
    ⟨fun _ => by simp [Little.zero], fun _ _ => by simp [Little.zero]⟩
    (fun _ _ _ _ => by simp [Little.zero])
    (close_seed ht ht') x
  exact near_iff.mpr (by simpa [hy.dg_zero_dir hc] using h)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ}

theorem cap_zero {u : V 4 → E} {α : ℝ} (hα : α = 2) (h : (capG α (cdGauge k)).mem u) :
    u = 0 := by
  subst α
  obtain ⟨_, h⟩ := h
  exact Cap.eq_zero_two h.1 h.2.1.1

theorem ctrl_cap {x : Ctrl} (ha : c.α = 2) (h : (ctrlC c k).mem x) :
    x.2.1 = 0 :=
  cap_zero ha (mem_ctrlC.mp h).2.1

theorem force_cap {x : Force} (ha : c.α = 2) (h : (forceC c k).mem x) :
    x.2 = 0 :=
  cap_zero ha (mem_forceC.mp h).2

theorem force_ball {x : Force} {r : ℝ} (hx : cdGauge k x.1 r) (hx' : x.2 = 0) :
    forceC c k x r :=
  ⟨hx, show capG _ (cdGauge _) x.2 r by
    rw [hx']; exact ((cdGauge_solid.capG _).valid).zero_of_nonneg hx.2⟩

theorem ctrl_make {s : Seed} {v : VField}
    (hs : (seedC c k).mem s) (hv : (cdGauge k).mem v) :
    (ctrlC c k).mem (s, 0, v) :=
  mem_ctrlC.mpr ⟨hs, (cdGauge_solid.capG _).valid.zero_mem, hv⟩

end

open Render.Gas

section

/-! ## Smoothing (twisted or not)

Use dyadic-equivariant regularization. For launch, regularize via
the packing trick. Use the spare regularity from the payment level,
so we don't have to worry about failure of density in the relevant
uniform norms.
-/

def smoothLaunch (B : ℝ) (l : Launch) : Launch :=
  unpack 1 (trimLoc B (pack l))

def smoothCtrl (B : ℝ) (x : Ctrl) : Ctrl :=
  ((trimLoc B x.1.1, smoothLaunch B x.1.2), 0, trimLoc B x.2.2)

theorem smoothCtrl_twist {z : Circle} {p : ℕ} {x : Fin 2 → Ctrl} (hx : LoopTwist p z x)
    (B : ℝ) : LoopTwist p z (fun i => smoothCtrl B (x i)) :=
  ((hx.fst.fst.map (trimLoc B) (fun _ => (recenter_trimLoc ..).symm)).prod
    (((hx.fst.snd.map pack (fun _ => pack_scroll _)).map (trimLoc B)
      (fun _ => (recenter_trimLoc ..).symm)).map (unpack 1) (fun _ => unpack_scroll _))).prod
    (LoopTwist.zero.prod (hx.snd.snd.map (trimLoc B) (fun _ => (recenter_trimLoc ..).symm)))

variable [DilationAPI]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {f : V n → E}

theorem trim_mem {B : ℝ} (hB : 0 < B) (hf : (cdGauge pay).mem f) (k : ℕ) :
    (cdGauge k).mem (trimLoc B f) := by
  let t : ℝ := k + n/2 + 1
  obtain ⟨_, hs⟩ := loc_mem_of_cd hf (Nat.cast_nonneg _)
  obtain ⟨_, _, hb⟩ := trimLoc_bound (E := E) (n := n) t
  exact cd_mem_of_loc ((hb hB hs).1 (by unfold t; positivity)).mem (lt_add_one _)

theorem trim_tends (hn : n ≤ 10) (hf : (cdGauge pay).mem f) :
    (cdGauge input).Tendsto (fun B => trimLoc B f) atTop f := by
  let t : ℝ := input + 10
  obtain ⟨s, hs⟩ := loc_mem_of_cd hf (show t+1 ≤ pay from by
    unfold pay t; push_cast; linarith)
  obtain ⟨C, _, hb⟩ := trimLoc_bound (E := E) (n := n) t
  have hn' : (input : ℝ) + n/2 < t := by
    unfold t; linarith [show (n : ℝ) ≤ 10 by exact_mod_cast hn]
  obtain ⟨D, _, hd⟩ := loc_cd_bound (E := E) hn'
  intro ε hε
  have ht : Filter.Tendsto (fun B : ℝ => D * (C * (B ^ (t-(t+1)) * s))) atTop (𝓝 0) := by
    simp only [show t-(t+1) = -1 by ring, Real.rpow_neg_one]
    simpa using ((tendsto_inv_atTop_zero.mul_const s).const_mul C).const_mul D
  filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds hε)] with B hB h
  rw [← neg_sub]
  exact (cdGauge_valid _).neg ((hd ((hb hB hs).2 (lt_add_one _).le)).mono h)

end

omit [DilationAPI] in
private theorem smoothLaunch_zero (B) : smoothLaunch B 0 = 0 := by simp [smoothLaunch]

private theorem smoothLaunch_mem {B : ℝ} (hB : 0 < B) {l : Launch}
    (h : (launchC c pay).mem l) (k : ℕ) : (launchC c k).mem (smoothLaunch B l) := by
  obtain ⟨_, h⟩ := h
  have hm := (pack_boundOp one_ne_zero).mem ⟨_, h.2⟩
  obtain ⟨_, hb⟩ := (unpack_boundOp one_ne_zero).mem (trim_mem hB hm k)
  exact ⟨_, fun e => by rw [h.1 e, smoothLaunch_zero], hb⟩

private theorem smoothLaunch_tends {l : Launch}
    (h : (launchC c pay).mem l) :
    (launchC c input).Tendsto (fun B => smoothLaunch B l) atTop l := by
  obtain ⟨_, h⟩ := h
  have hg : (phaseGauge 1 pay).mem l := ⟨_, h.2⟩
  have hm := (pack_boundOp one_ne_zero).mem hg
  have ht := (unpack_boundOp one_ne_zero).tendsto
    ((cdGauge_drop (Nat.le_add_right _ 100)).mem hm)
    (trim_tends (by decide) hm)
  rw [unpack_pack_of_mem hg] at ht
  exact fun ε hε => (ht ε hε).mono fun _ hB =>
    ⟨fun e => by simp [h.1 e, smoothLaunch_zero], hB⟩

variable {x : Ctrl}

theorem smoothCtrl_mem (hx : (ctrlC c pay).mem x) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    (ctrlC c k).mem (smoothCtrl B x) :=
  let ⟨hs, _, hv⟩ := mem_ctrlC.mp hx
  let ⟨hg, hl⟩ := mem_seedC.mp hs
  ctrl_make (mem_seedC.mpr ⟨trim_mem hB hg k, smoothLaunch_mem hB hl k⟩) (trim_mem hB hv k)

theorem smoothCtrl_tends (ha : c.α = 2) (hx : (ctrlC c pay).mem x) :
    (ctrlC c input).Tendsto (fun B => smoothCtrl B x) atTop x := by
  obtain ⟨hs, _, hv⟩ := mem_ctrlC.mp hx
  obtain ⟨hg, hl⟩ := mem_seedC.mp hs
  intro ε hε
  filter_upwards [trim_tends (by decide) hg ε hε, smoothLaunch_tends hl ε hε,
    trim_tends (by decide) hv ε hε] with _ hg hl hv
  refine ⟨⟨hg, hl⟩, ?_, hv⟩
  change capG _ _ (0 - x.2.1) ε
  rw [ctrl_cap ha hx, sub_self]
  exact (cdGauge_solid.capG _).valid.zero_of_nonneg hε.le

attribute [irreducible] smoothCtrl

theorem WindowLocal.smooth (h : WindowLocal c P) (hx : (ctrlC c pay).mem x) {f : Tensor} {ε : ℝ}
    (hε : 0 < ε) (he : cdGauge testLevel (stressRow P x - f) (ε/2)) :
    ∀ᶠ B in atTop, cdGauge testLevel (stressRow P (smoothCtrl B x) - f) ε := by
  have ht := (h.bound.post (cdGauge_drop (Nat.le_succ testLevel))).tendsto
    ((ctrlC_drop (Nat.le_add_right _ 100)).mem hx) (smoothCtrl_tends h.alpha hx)
  filter_upwards [ht _ (half_pos hε)] with B hB
  simpa only [sub_add_sub_cancel, add_halves, Function.comp_apply] using! (cdGauge_valid _).add hB he

theorem Workable.smooth (hw : Workable c P) (h : WindowLocal c P)
    (f : Tensor) (hf : ∀ m, (cdGauge m).mem f) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, (∀ m, (ctrlC c m).mem y) ∧ cdGauge testLevel (stressRow P y - f) ε :=
  let ⟨_, hx, he⟩ := hw f hf _ (half_pos hε)
  let ⟨_, hB, h⟩ := ((eventually_gt_atTop 0).and (h.smooth hx hε he)).exists
  ⟨_, smoothCtrl_mem hx hB, h⟩

theorem WindowLocal.twist (h : WindowLocal c P) {p : ℕ}
    (hw : ∀ (z : Circle) (f : Fin 2 → Tensor), LoopTwist p z f →
      (∀ i m, (cdGauge m).mem (f i)) →
      ∀ ε > (0 : ℝ), ∃ x : Fin 2 → Ctrl, LoopTwist p z x ∧
        (∀ i, (ctrlC c pay).mem (x i)) ∧
        ∀ i, cdGauge testLevel (stressRow P (x i) - f i) ε) :
    TwistDense c p P := by
  intro z f ht hf ε hε
  obtain ⟨x, ht, hx, he⟩ := hw z _ ht.fst (fun i m => (mem_forceC.mp (hf i m)).1) _ (half_pos hε)
  obtain ⟨B, hB, hf'⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun i => h.smooth (hx i) hε (he i))).exists
  refine ⟨_, smoothCtrl_twist ht B, fun i => smoothCtrl_mem (hx i) hB, fun i => ?_⟩
  rw [L_eq]
  refine force_ball (hf' i) ?_
  simp [force_cap h.alpha (hf i 0)]

end

/-! ## Scalar dressings -/

variable {k : ℕ} {r s : ℝ} {v : V 4 → ℝ}

theorem slice_rad (y : V 3) : rad (tx 0 y) = rad y := by
  simp [rad_tx, Real.sqrt_sq, rad_nonneg]

theorem slice_ne {y : V 3} (hy : y ≠ 0) : tx 0 y ≠ 0 :=
  rad_pos_iff.mp (by rw [slice_rad]; exact rad_pos_iff.mpr hy)

theorem slice_smul (c : ℝ) (y : V 3) : tx 0 (c • y) = c • tx 0 y := by
  simpa using! (txCLE 3).map_smul c (0, y)

/-- Bearing on both space-time and launch plane, via linear restriction.
Compare the phase lift in the low frequency solver. -/
theorem phase_slice (h : CdBall k v r) :
    PhaseBall 0 k (fun y : V 3 => fun _ => v (tx 0 y)) r := by
  let L := (txCLE 3).toContinuousLinearMap.comp
    ((0 : V 3 × V 3 →L[ℝ] ℝ).prod
      (ContinuousLinearMap.fst ℝ (V 3) (V 3)))
  have hL (z) : L z = tx 0 z.1 := rfl
  refine ⟨⟨funext fun _ => by simp [h.1.1], fun x p => by rw [pow_zero, one_mul],
    fun hx => (h.1.contDiffAt (slice_ne hx)).comp (f := ⇑L) _ L.contDiff.contDiffAt⟩, h.nonneg, ?_⟩
  intro y p hy
  have hL1 : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul, hL, norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    exact le_max_left ..
  let F := fun z => v (rad (tx 0 y) • z)
  have hd : L (dir y, p) = dir (tx 0 y) := by
    rw [hL, dir, dir, slice_smul, slice_rad]
  have he : (fun z : V 3 × V 3 => v (tx 0 (rad y • z.1))) = F ∘ L := by
    simp only [F, Function.comp_def, slice_rad, slice_smul, hL]
  change jnorm k (fun z : V 3 × V 3 => v (tx 0 (rad y • z.1))) _ ≤ _
  rw [he]
  have hc : ContDiffAt ℝ k F (L (dir y, p)) := hd.symm ▸ h.1.unit (slice_ne hy)
  apply le_trans (jnorm_comp_clm L hc)
  rw [max_eq_left hL1, one_pow, one_mul, hd]
  exact h.bound (slice_ne hy)

theorem slice_launch (h : cdGauge k (puncture v) r) {l : Launch}
    (hl : launchC c k l s) :
    launchC c k ((v ∘ tx 0) • l) (2^k * r * s) := by
  refine ⟨fun e => by rw [hl.1 e, smul_zero], ?_⟩
  have he : (v ∘ tx 0) • l = (fun y : V 3 => fun _ => puncture v (tx 0 y)) * l := by
    funext y p
    by_cases hy : y = 0
    · simp [hy, show l 0 = 0 from hl.2.1.1]
    · exact congrArg (· * l y p) (puncture_eq v (slice_ne hy)).symm
  rw [he]
  exact (phase_slice h).mul hl.2

def dressCtrl (v : V 4 → ℝ) (x : Ctrl) : Ctrl :=
  (dress v x.1, v • x.2.1, v • x.2.2)

theorem dressCtrl_ball {x : Ctrl} (h : cdGauge k (puncture v) r)
    (hx : ctrlC c k x s) :
    ctrlC c k (dressCtrl v x) (2^k * r * s) :=
  ⟨⟨Weight.cdGauge_smul h hx.1.1, slice_launch h hx.1.2⟩,
    ⟨fun y hy => by
      show v y • x.2.1 y = 0
      rw [hx.2.1.1 y hy, smul_zero],
      Weight.cdGauge_smul h hx.2.1.2⟩, Weight.cdGauge_smul h hx.2.2⟩

theorem dressCtrl_mem {x : Ctrl} (h : Cb k (puncture v)) (hx : (ctrlC c k).mem x) :
    (ctrlC c k).mem (dressCtrl v x) :=
  let ⟨_, h⟩ := h
  let ⟨_, hx⟩ := hx
  ⟨_, dressCtrl_ball h hx⟩

/-! ## Commutation with slow cutoffs -/

private theorem dressCtrl_sub (v v' : V 4 → ℝ) (x : Ctrl) :
    dressCtrl (v-v') x = dressCtrl v x - dressCtrl v' x := by
  unfold dressCtrl dress
  rw [show (v-v') ∘ tx 0 = v ∘ tx 0 - v' ∘ tx 0 by rfl]
  simp only [sub_smul]
  rfl

private def comm (P : Pattern) (x : Ctrl) (v : V 4 → ℝ) : Tensor :=
  stressRow P (dressCtrl v x) - v • stressRow P x

variable {x : Ctrl}

private theorem WindowLocal.comm_bound (h : WindowLocal c P) (hx : (ctrlC c input).mem x) :
    ∃ C : ℝ, ∀ (v : V 4 → ℝ) r, cdGauge input (puncture v) r →
      CdBall soft (comm P x v) (C * r) := by
  obtain ⟨C, _, hb⟩ := h.bound.bound
  obtain ⟨M, hx⟩ := hx
  refine ⟨C * 2^input * M + 2^soft * (C*M), fun v r hv => ?_⟩
  exact ((cdGauge_valid _).mono
    ((cdGauge_valid _).sub (hb (dressCtrl_ball hv hx))
      (Weight.cdGauge_smul (CdBall.lower hv (Nat.le_add_right _ 8)) (hb hx)))
    (by apply le_of_eq; ring))

theorem stressRow_local_zero {z : V 4} (hg : x.1.1 =ᶠ[𝓝 z] 0) (hv : x.2.2 =ᶠ[𝓝 z] 0) :
    stressRow P x z = -P.gas x.1 z := by
  have hg' : P.Ω.val • x.1.1 =ᶠ[𝓝 z] 0 := by
    simpa using! (EventuallyEq.rfl (f := P.Ω.val)).smul hg
  have hv' : P.Ω.val • x.2.2 =ᶠ[𝓝 z] 0 := by
    simpa using! (EventuallyEq.rfl (f := P.Ω.val)).smul hv
  have hc : gaugeC P.b (P.Ω.val • x.1.1) =ᶠ[𝓝 z] 0 := by
    rw [← (gaugeC_linear P.b).zero]
    exact hg'.eventuallyEq_nhds.mono fun _ h => gaugeC_congr .rfl h
  have he : gaugeC P.b (P.Ω.val • x.1.1) - P.Ω.val • x.2.2 =ᶠ[𝓝 z] 0 :=
    by simpa using hc.sub hv'
  simp [stressRow, Pattern.L, gravLin_congr (.rfl (f := P.g)) hg', gaugeZ_congr (.rfl (f := P.b)) he,
    (gravLin_linear P.g).zero, (gaugeZ_linear P.b).zero]

private def remV (w e : V 4 → ℝ) (t : ℝ) := w - e - fun _ => t

private theorem dressCtrl_rem (w e : V 4 → ℝ) (t : ℝ) (x : Ctrl) :
    dressCtrl (remV w e t) x = dressCtrl w x - dressCtrl e x - t • x := by
  rw [remV, dressCtrl_sub, dressCtrl_sub]; rfl

private theorem WindowLocal.comm_rem (h : WindowLocal c P) (hx : (ctrlC c input).mem x)
    {w e : V 4 → ℝ} (hw : Cb input (puncture w)) (he : Cb input (puncture e)) (t : ℝ) :
    comm P x w = comm P x (remV w e t) + comm P x e := by
  have hxw := dressCtrl_mem hw hx
  have hxe := dressCtrl_mem he hx
  have hs := h.bound.src.smul_mem t hx
  have hv : (fun _ : V 4 => t) • stressRow P x = t • stressRow P x := rfl
  unfold comm
  rw [dressCtrl_rem, h.bound.sub (h.bound.src.sub_mem hxw hxe) hs,
    h.bound.sub hxw hxe, h.bound.smul t hx, remV, sub_smul, sub_smul, hv]
  abel

private theorem WindowLocal.comm_near (h : WindowLocal c P) (hx : (ctrlC c input).mem x)
    {i : Hy ℤ} {u : Hy (V 4 → ℝ)} {C : ℝ}
    (hu : Ev (ctrlC c input (dressCtrl u x) C))
    (hz : ∀ z : V 4, z ≠ 0 → Ev (u =ᶠ[𝓝 (dy i z)] 0)) :
    Near (𝓝 0) (scroll i (comm P x u)) := by
  have hv := (seedC_solid (k := input) (c := c)).valid
  have hb : (dressCtrl u x).1 ≲g[seedC c input] 1 :=
    hv.evValid.bound_one.mpr
      ⟨max 1 C, lt_max_of_lt_left one_pos, hu.mono fun hu => hv.mono hu.1 (le_max_right ..)⟩
  have ht1 : Near (𝓝 0) (scroll i (dressCtrl u x).1.1) := by
    refine tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ?_
    by_cases h0 : z = 0
    · subst z
      filter_upwards [hu] with _ hu
      rw [scroll_apply, dy_of_zero]
      exact hu.1.1.1.1.symm
    · filter_upwards [hz z h0] with _ he
      simp [scroll_apply, dressCtrl, dress, he.eq_of_nhds]
  have ht2 : Near (𝓝 0) (scroll i (dressCtrl u x).1.2) := by
    refine tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.congr' ?_
    by_cases h0 : y = 0
    · subst y
      filter_upwards [hu] with _ hu
      rw [scroll_apply, dy_of_zero]
      exact hu.1.2.2.1.1.symm
    · filter_upwards [hz (tx 0 y) (slice_ne h0)] with _ he
      have htx : tx 0 (dy i y) = dy i (tx 0 y) := slice_smul ..
      simp [scroll_apply, dressCtrl, dress, htx, he.eq_of_nhds]
  have hf := h.flight i (dressCtrl u x).1 hb (ht1.tendsto.prodMk_nhds ht2)
  refine tendsto_pi_nhds.mpr fun z => ?_
  by_cases h0 : z = 0
  · subst z
    have hc := Cb.origin (h.bound.mem hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu] with _ hu
    simp [scroll_apply, comm, Cb.origin (h.bound.mem ⟨_, hu⟩), hc]
  · have hn := (tendsto_pi_nhds.mp hf z).neg
    rw [Pi.zero_apply, neg_zero] at hn
    refine hn.congr' ?_
    filter_upwards [hz z h0] with _ he
    rw [scroll_apply, scroll_apply, comm, Pi.sub_apply, Pi.smul_apply', he.eq_of_nhds,
      Pi.zero_apply, zero_smul, sub_zero]
    exact (stressRow_local_zero
      (he.mono fun _ h => by simp [dressCtrl, dress, h])
      (he.mono fun _ h => by simp [dressCtrl, h])).symm

private theorem WindowLocal.comm_slide (h : WindowLocal c P) (hx : (ctrlC c input).mem x)
    {i : Hy ℤ} {w e : Hy (V 4 → ℝ)} {t : Hy ℝ} {C : ℝ}
    (hw : Ev (cdGauge input (puncture w) C))
    (he : Tiny input (puncture e)) (ht : Ev (|t| ≤ 1))
    (hz : ∀ z : V 4, z ≠ 0 → Ev (remV w e t =ᶠ[𝓝 (dy i z)] 0)) :
    Near (𝓝 0) (scroll i (comm P x w)) := by
  have he1 := tiny_iff.mp he 1 one_pos
  have hu : ∃ D : ℝ, Ev (ctrlC c input (dressCtrl (remV w e t) x) D) := by
    obtain ⟨M, hx⟩ := hx
    have hv := h.bound.src
    refine ⟨2^input*C*M + 2^input*1*M + 1*M, ?_⟩
    filter_upwards [hw, he1, ht] with _ hw he ht
    rw [dressCtrl_rem]
    exact hv.sub (hv.sub (dressCtrl_ball hw hx) (dressCtrl_ball he hx))
      (hv.mono (hv.smul t hx) (mul_le_mul_of_nonneg_right ht (hv.nonneg hx)))
  obtain ⟨_, hu⟩ := hu
  have hn := h.comm_near hx hu hz
  have ha : Tiny soft (comm P x e) := by
    obtain ⟨K, hb⟩ := h.comm_bound hx
    refine tiny_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hle⟩ := gap (abs_nonneg K) hε
    exact (tiny_iff.mp he _ hδ).mono fun he => (hb _ _ he).mono
      ((mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le).trans hle)
  have hd : Near (𝓝 0) (scroll i (comm P x e)) := (ha.recenter i).near
  have hm := hn.tendsto.add hd
  rw [zero_add] at hm
  refine hm.congr' ?_
  filter_upwards [hw, he1] with _ hw he
  rw [h.comm_rem hx ⟨_, hw⟩ ⟨_, he⟩ t, map_add]

private theorem punctured (h : CdBall k v r) : cdGauge k (puncture v) r := by
  have he : puncture v = v := by
    funext y
    by_cases hy : y = 0
    · simp [hy, h.1.1]
    · exact puncture_eq _ hy
  rwa [he]

open Cone.Slow Render.Slow

private theorem win_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, cdGauge k (puncture (window n : V 4 → ℝ)) C :=
  let ⟨C, h⟩ := window_cd 4 k
  ⟨C, (h 0).2, fun n => punctured (h n)⟩

private theorem WindowLocal.comm_window (h : WindowLocal c P) (hx : (ctrlC c input).mem x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, cdGauge testLevel (comm P x (window n)) ε := by
  obtain ⟨K, hK⟩ := h.comm_bound hx
  obtain ⟨D, _, hD⟩ := win_bound input
  refine eventually_iff_near.mpr fun n hn => ?_
  have hb : Bounded soft (comm P x (window n)) :=
    .of_ball (.of_forall (hK _ D (hD n)))
  apply tiny_iff.mp _ ε hε
  refine hb.vanish (p := 1) one_pos (Nat.lt_succ_self _) fun i => ?_
  simp only [Dial.jump, Nat.cast_one, mul_one]
  obtain ⟨B, hf⟩ := window_freeze
  obtain ⟨t, ht⟩ := ev_exists.mp (Ev.of_forall (hf n (Cyl.shift i)))
  obtain ⟨e, he⟩ := ev_exists.mp (ht.mono fun h => h.2 4)
  have hn' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
  refine h.comm_slide (i := i) (e := e) hx (.of_forall (hD n)) ?_
    (ht.mono fun h => h.1) ?_
  · have hδ := tendsto_const_nhds (x := B 4 input) |>.div_atTop
      (hn'.atTop_add (tendsto_const_nhds (x := 1)))
    refine tiny_iff.mpr fun δ hδ' => ?_
    filter_upwards [he, hδ.eventually (ge_mem_nhds hδ')] with _ he hδ
    exact (cdGauge_valid _).mono (punctured (he.1 input)) hδ
  intro z hz
  filter_upwards [he, hn'.eventually (eventually_gt_atTop |ell z|)] with _ he hn
  have hx : dy i z ≠ 0 := by simpa
  have hc := ((contDiffAt_ell (m := 0) hx).continuousAt.sub
    (continuousAt_const (y := Cyl.shift i))).abs
  have hl : |ell (dy i z) - Cyl.shift i| < (n : ℝ) := by rw [ell_dy hz, add_sub_cancel_right]; exact hn
  filter_upwards [eventually_ne_nhds hx, hc.eventually (ge_mem_nhds hl)] with y hy he'
  simp [remV, he.2 y hy he']

theorem dressCtrl_support (hv : Annular v) (x : Ctrl) :
    SilentCtrl (dressCtrl v x) ∧ HushCtrl (dressCtrl v x) := by
  have hs : Silent v := by
    obtain ⟨r, hr⟩ := hv.compact.bddAbove_image continuous_rad.continuousOn
    refine ⟨r+1, fun y hy => ?_⟩
    by_contra hn
    exact (lt_add_one r).not_ge (hy.trans (hr ⟨y, subset_tsupport _ hn, rfl⟩))
  have hh : Hush v := by
    obtain ⟨r, hp, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv.ev_zero
    exact ⟨r, hp, fun y hy => hr (mem_closedBall_zero_iff.mpr ((norm_le_rad y).trans hy))⟩
  have hs' : Silent (v ∘ tx 0) :=
    hs.imp fun _ h y hy => h _ (by rwa [slice_rad])
  have hh' : Hush (v ∘ tx 0) :=
    hh.imp fun _ h => ⟨h.1, fun y hy => h.2 _ (by rwa [slice_rad])⟩
  refine ⟨⟨hs.of_zero ?_, hs'.of_zero ?_, hs.of_zero ?_, hs.of_zero ?_⟩,
    ⟨hh.of_zero ?_, hh'.of_zero ?_, hh.of_zero ?_, hh.of_zero ?_⟩⟩ <;>
    intro y hy <;> (try simp only [Function.comp_apply] at hy) <;> simp [dressCtrl, dress, hy]

private theorem win_same {f : Tensor} (hs : Silent f) (hh : Hush f) :
    ∀ᶠ n in atTop, (window n : V 4 → ℝ) • f = f := by
  obtain ⟨r, hr⟩ := hs
  obtain ⟨b, hp, hb⟩ := hh
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log r)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-Real.log b))]
    with n hn hn'
  funext x
  rw [Pi.smul_apply']
  rcases le_or_gt r (rad x) with h | h
  · rw [hr x h, smul_zero]
  rcases le_or_gt (rad x) b with h' | h'
  · rw [hb x h', smul_zero]
  have hx := hp.trans h'
  have he : |ell x| ≤ n :=
    abs_le.mpr ⟨(neg_le.mp hn').trans (Real.log_le_log hp h'.le), (Real.log_le_log hx h.le).trans hn⟩
  rw [window_middle (rad_pos_iff.mp hx) he, one_smul]

theorem Workable.compact [DilationAPI] (hw : Workable c P) (h : WindowLocal c P) :
    CompactDense c P := by
  intro f hf hs hh ε hε
  obtain ⟨D, hD, hb⟩ := win_bound testLevel
  obtain ⟨δ, hδ, hle⟩ := gap (by positivity : 0 ≤ 2^testLevel * D) (half_pos hε)
  obtain ⟨x, hx, he⟩ := hw.smooth h f.1 (fun m => (mem_forceC.mp (hf m)).1) hδ
  obtain ⟨n, hf', hc⟩ := ((win_same hs.stress hh.stress).and
    (h.comm_window (hx _) (half_pos hε))).exists
  obtain ⟨h1, h2⟩ := dressCtrl_support (window_annular n) x
  refine ⟨_, fun m => dressCtrl_mem ?_ (hx m), h1, h2, ?_⟩
  · obtain ⟨_, _, h⟩ := win_bound m
    exact ⟨_, h n⟩
  rw [L_eq]
  refine force_ball ?_ (by simp [force_cap h.alpha (hf 0)])
  have hy := (Weight.cdGauge_smul (hb n) he)
  have hz := (cdGauge_valid _).add hc ((cdGauge_valid _).mono hy hle)
  rwa [comm, smul_sub, hf', sub_add_sub_cancel, add_halves] at hz

/-! ## From a meter to lasting density -/

open Render.High

section
variable [SpaceHAPI]

omit [SpaceHAPI] in
private theorem small_base : (20 : ℝ) ≤ baseLevel := by rw [baseLevel_eq]; norm_num

/-- An ordinary-scale contraction in the mixed norm on sources suffices,
given any desired accuracy, by taking sufficiently many steps. We're
not trying for a bound on the number of steps uniform in δ: a *fixed*
mixed norm sees full top-slot regularity. -/
private theorem work_of_contraction (h : LinOn (ctrlC c 8) P.L)
    {δ s : ℝ} (hδ : 0 < δ) (hs : (pay : ℝ) + 5 ≤ s)
    (Q : Meter) (hq : ∀ f, (forceH c s).mem f → (ctrlH c pay s).mem (Q 0 f))
    (he : ∀ ⦃f : Force⦄ ⦃r : ℝ⦄, forceMix c δ baseLevel s f r →
      forceMix c δ baseLevel s (Q.err P 0 f) (1/2 * r)) :
    Workable c P := by
  let a : ℝ := baseLevel
  have ha : 5 ≤ a := le_trans (by norm_num) small_base
  have hs5 : 5 ≤ s := by linarith [(Nat.cast_nonneg (α := ℝ) pay)]
  have va := (forceH_solid (c := c) ha).valid
  have vs := (forceH_solid (c := c) hs5).valid
  have top {f : Force} {r : ℝ} (hf : forceMix c δ a s f r) : forceH c s f (r/δ) :=
    ((mixG_ball_div vs hδ).mp hf).2
  have qc : Drop (ctrlH c pay s) (ctrlC c pay) :=
    drop_ctrlH_C (by linarith) (fun _ => le_rfl)
  have qc8 : Drop (ctrlC c pay) (ctrlC c 8) := ctrlC_drop (by unfold pay; omega)
  intro f hf ε hε
  have low {t : ℝ} (ht : 5 ≤ t) : (forceH c t).mem (f, 0) :=
    (drop_forceC_H ht (Nat.le_ceil t)).mem (mem_forceC.mpr
      ⟨hf _, (cdGauge_solid.capG _).valid.zero_mem⟩)
  obtain ⟨r, hr⟩ : (forceMix c δ a s).mem (f, 0) :=
    let ⟨_, hx⟩ := low ha
    let ⟨_, hy⟩ := vs.smul_mem δ (low hs5)
    ⟨_, va.mono hx (le_max_left ..), vs.mono hy (le_max_right ..)⟩
  have iter (n : ℕ) : ∃ x, (ctrlC c pay).mem x ∧
      forceMix c δ a s ((f, 0) - P.L x) ((1/2)^n * r) := by
    induction n with
    | zero => exact ⟨0, qc.tgt.zero_mem, by simpa [h.zero]⟩
    | succ n ih =>
      obtain ⟨x, hx, he'⟩ := ih
      have hy := qc.mem (hq _ ⟨_, top he'⟩)
      refine ⟨_, qc.tgt.add_mem hx hy, ?_⟩
      rw [h.add (qc8.mem hx) (qc8.mem hy), ← sub_sub, pow_succ', mul_assoc]
      simpa only [Meter.err, Pattern.M_zero] using he he'
  have drop : Drop (forceH c s) (forceC c testLevel) :=
    drop_forceH_C ((add_le_add_left (Nat.cast_le.mpr
      (by unfold pay input soft; omega : testLevel ≤ pay)) _).trans hs)
  obtain ⟨C, _, hb⟩ := drop.bound
  have ht : Filter.Tendsto (fun n : ℕ => C * ((1/2)^n * r / δ)) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa using ((ht.mul_const r).div_const δ).const_mul C
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  obtain ⟨x, hx, he'⟩ := iter n
  have hf := drop.tgt.mono (hb _ _ (top he')) hn
  rw [L_eq] at hf
  refine ⟨x, hx, ?_⟩
  rw [← neg_sub]
  exact (cdGauge_valid _).neg hf.1

end

theorem body_drop {m n : ℕ} (h : m ≤ n) : Drop (bodyC n) (bodyC m) :=
  (cdGauge_drop h).prod ((cdGauge_drop h).prod (cdGauge_drop h))

section
variable {p : ℕ} {i : Hy ℤ} {pattern : Hy Pattern}

theorem spare (h : Stock c p k i pattern) :
    600 + baseLevel ≤ k ∧ 700 + baseLevel ≤ baseReg c k := by
  have hk := h.hk
  rw [densityLevel_eq] at hk
  unfold baseReg
  split <;> omega

/-- From the estimate on a hyper-system to actual conclusions
(`Workable`, an internal property of a single system). -/
theorem memory [SpaceHAPI] [MeterAPI] (h : Stock c p k i pattern) :
    Ev (Workable c pattern) := by
  let a : ℝ := baseLevel
  let s : ℝ := ((600+baseLevel : ℕ) : ℝ)
  have has : a ≤ s := Nat.cast_le.mpr (Nat.le_add_left ..)
  have hs : (pay : ℝ) + 5 ≤ s := by unfold s pay input soft testLevel; push_cast; linarith
  obtain ⟨Q, hQ⟩ := MeterAPI.meter h {a, s} (show (0 : ℝ) < 1/2 by norm_num)
  have hq : Ev (∀ f, (forceH c s).mem f → (ctrlH c pay s).mem (Q 0 f)) := by
    refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
    obtain ⟨r, hr⟩ := ev_exists.mp hf
    exact (hQ.bound hLoc_valid.evValid.zero pay (small_base.trans has)
      ⟨_, hr, Budget.bound_base.mpr (Bound.refl r)⟩).mem
  obtain ⟨N, _, hp, ht⟩ := exists_large_scale
  have hd : Ev (0 < N⁻¹) := hp.mono inv_pos.mpr
  obtain ⟨hk, hr⟩ := spare h
  have pair : Engine.Pair k pattern N⁻¹ a s := by
    refine ⟨⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩, ⟨has, Nat.cast_le.mpr hk⟩,
      hd, little_one_iff.mp ht, ?_⟩
    have e : 8 + ⌈s⌉₊ ≤ baseReg c k := by unfold s; rw [Nat.ceil_natCast]; omega
    simpa only [one_mul] using (body_drop e).tgt.evValid.smul_left
      (Budget.little_base.mpr ht) ((body_drop e).gbound h.reg)
  have he := hQ.contract pair (by simp) (by simp)
    (EvValid.zero (show Ev ((metricMix N⁻¹ a s).Valid) from
      .of_forall (mixG_valid hLoc_valid hLoc_valid)))
  filter_upwards [MeterAPI.op_linear h, hd, hq, he] with _ hl hd hq he
  exact work_of_contraction ((hl 0).congr (fun _ _ => pattern.M_zero _)) hd hs Q hq he

end

theorem makeMemoryAPI [DilationAPI] [SpaceHAPI] [MeterAPI] : MemoryAPI where
  remember h hr he := by
    obtain ⟨_, hc⟩ := h.control
    obtain ⟨_, hs⟩ := spare h
    have hb := ((body_drop (m := input) (by unfold input soft testLevel; omega)).gbound h.reg).mem
    filter_upwards [hc, hb, hr, he, memory h] with _ hc hb hr he hw
    obtain ⟨_, hb⟩ := hb
    exact hw.compact (.vac rfl hc.proper ⟨_, hb.1⟩ ⟨_, hb.2.1⟩ hr he)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Center.makeMemoryAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center
