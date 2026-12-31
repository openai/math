module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rank on each grade

Implements the triangular lemmas of `Knot.API`:

* phase grades: socket powers and quotient knob;
* metric grades: gauge via chart knob, TT waves.

We calculate through a given grade on the readings using radial Taylor
limits. In particular, in the through-grade calculation the effect of
a relevant knob perturbation is already linear, without needing to
take derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix Taylor Code
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {d k n : ℕ} {j : Job} {s : Sample} {L : Weights j}

/-! ## Rows and blocks -/

/-- Pass an unrestricted row vector to `L`. -/
def score (L : Weights j) : (Row → ℝ) →ₗ[ℝ] ℝ :=
  L.comp (LinearMap.funLeft ℝ ℝ Subtype.val)

/-- This coordinate row has nonzero weight. -/
def Hit (L : Weights j) (r : Row) : Prop :=
  ∃ h : r ∈ j.rows, L (Pi.single ⟨r, h⟩ 1) ≠ 0

variable {r : Row} {P : ℕ → Prop}

lemma Hit.mem (h : Hit L r) : r ∈ j.rows := let ⟨h, _⟩ := h; h
lemma Hit.active (h : Hit L r) : r.active j.c j.d j.tier := mem_rows.mp h.mem

lemma Hit.grade (h : Hit L r) (hb : Blind j L P) : P (r.grade j.d) := by
  obtain ⟨hr, h⟩ := h
  by_contra hn
  exact h (hb _ fun a ha => Pi.single_eq_of_ne (by rintro rfl; exact hn ha) _)

lemma Hit.score_ne (h : Hit L r) : score L (Pi.single r 1) ≠ 0 := by
  obtain ⟨hr, h⟩ := h
  refine ne_of_eq_of_ne (congrArg L (funext fun a => ?_)) h
  simp [Pi.single_apply, Subtype.ext_iff]

lemma zero_of_hit {x} (h : ∀ a : j.rows, Hit L a.val → x a = 0) : L x = 0 := by
  rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases he : L (Pi.single a 1) = 0
  · rw [show x a = x a • 1 by simp, Pi.single_smul, map_smul, he, smul_zero]
  rw [h a ⟨_, he⟩, Pi.single_zero, map_zero]

lemma lower (hb : Blind j L (· ≤ k)) (h : ∀ r, Hit L r → r.grade j.d ≠ k) :
    Blind j L (· < k) :=
  fun _ hx => zero_of_hit fun a ha => hx a (lt_of_le_of_ne (ha.grade hb) (h _ ha))

lemma agree {x y} (h : ∀ r, Hit L r → x r = y r) :
    score L x = score L y := by
  rw [← sub_eq_zero, ← map_sub]
  exact zero_of_hit fun a ha => sub_eq_zero.mpr (h a.val ha)

lemma score_test (hz : s.ZeroRows j 0) (s' : Sample) {c : ℝ} {x}
    (he : ∀ r, Hit L r → s'.eval j.d 0 r - s.eval j.d 0 r = c * x r) :
    test j L s' = c * score L x := by
  rw [← smul_eq_mul, ← map_smul]
  refine agree (x := s'.eval j.d 0) fun r hr => ?_
  exact (sub_zero _).symm.trans ((hz r hr.mem) ▸ he r hr)

lemma knob (hz : s.ZeroRows j 0) {dz : Knob → ℝ}
    (hk : HasDerivAt (fun t : ℝ => test j L {s with z := s.z + t • dz}) 0 0)
    {x} (he : ∀ (t : ℝ) r, Hit L r →
      {s with z := s.z + t • dz}.eval j.d 0 r - s.eval j.d 0 r = t * x r) :
    score L x = 0 := by
  rw [funext fun t => score_test hz _ (he t)] at hk
  exact (hasDerivAt_mul_const (score L x)).unique hk

variable {α : Type} {S : Finset α} {row : α → Row} {x : S → ℝ}

/-- Embed a block of grade readings, by extension by zero. -/
def block (row : α → Row) : (S → ℝ) →ₗ[ℝ] Row → ℝ where
  toFun x := Function.extend (row ∘ Subtype.val) x 0
  map_add' x y := by rw [← Function.extend_add, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, ← Function.extend_smul, smul_zero]

def onBlock (L : Weights j) (row : α → Row) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (score L).comp (block row)

lemma block_off (h : ∀ a ∈ S, row a ≠ r) : block row x r = 0 :=
  Function.extend_apply' (f := row ∘ Subtype.val) x 0 r
    (by rintro ⟨a, ha⟩; exact h a a.property ha)

lemma block_on (hi : Function.Injective row) {a} (ha : a ∈ S) :
    block row x (row a) = x ⟨a, ha⟩ :=
  (hi.comp Subtype.val_injective).extend_apply x 0 ⟨a, ha⟩

/-- We can test a whole block to show that no row there has nonzero weight. -/
lemma miss (hi : Function.Injective row) {a} (ha : a ∈ S)
    (h : ∀ x : S → ℝ, onBlock L row x = 0) : ¬ Hit L (row a) := by
  intro he
  let y : Row → ℝ := Pi.single (row a) 1
  suffices y = block row (fun b : S => y (row b)) from
    he.score_ne ((congrArg (score L) this).trans (h _))
  funext r
  by_cases hm : ∃ b ∈ S, row b = r
  · obtain ⟨b, hb, rfl⟩ := hm
    rw [block_on hi hb]
  push Not at hm
  rw [block_off hm]
  exact Pi.single_eq_of_ne (hm a ha).symm _

/-! ## Leading terms -/

section

open scoped FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g u : V d → E} {q v : V d → ℝ}

lemma radial (y : E) : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) :=
  zero_smul ℝ y ▸ tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.smul tendsto_const_nhds)

/-- Starts with `u` in degree `k`; here `n` keeps track of smoothness. -/
structure Starts (n k : ℕ) (f u : V d → E) : Prop where
  cd : ContDiffAt ℝ n f 0
  lim (y : V d) : Tendsto (fun t : ℝ => (t^k)⁻¹ • f (t • y)) (𝓝[>] 0) (𝓝 (u y))

namespace Starts

lemma hom (h : IsHom k f) : Starts n k f f := by
  refine ⟨h.contDiffAt, fun y => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h.scale, inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt ht))]

lemma value (h : ContDiffAt ℝ n f 0) : Starts n 0 f (fun _ => f 0) :=
  ⟨h, fun y => by
    simp only [pow_zero, inv_one, one_smul]
    exact h.continuousAt.tendsto.comp (radial y)⟩

lemma smul {m : ℕ} (h : Starts n k q v) (hf : Starts n m f u) :
    Starts n (k+m) (fun y => q y • f y) (fun y => v y • u y) :=
  ⟨h.cd.smul hf.cd, fun y => by
    refine ((h.lim y).smul (hf.lim y)).congr fun t => ?_
    rw [pow_add, mul_inv, mul_smul, smul_comm _ (q _) _, smul_eq_mul, mul_smul]⟩

lemma power (h : Starts n 1 q v) (m : ℕ) :
    Starts n m (fun y => q y ^ m) (fun y => v y ^ m) := by
  refine ⟨h.cd.pow _, fun y => ?_⟩
  simpa only [pow_one, smul_eq_mul, mul_pow, inv_pow] using (h.lim y).pow m

lemma scale (h : Starts n k f u) (c : ℝ) :
    Starts n k (fun y => c • f y) (fun y => c • u y) :=
  zero_add k ▸ (hom (IsHom.const c)).smul h

lemma first (h : ContDiffAt ℝ n f 0) (h0 : f 0 = 0) (hd : DifferentiableAt ℝ f 0) :
    Starts n 1 f (fun y => fderiv ℝ f 0 y) := by
  refine ⟨h, fun y => ?_⟩
  simpa [Function.comp_def, h0] using (hd.hasFDerivAt.lim_real y).comp tendsto_inv_nhdsGT_zero

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma clm (h : Starts n k f u) (D : E →L[ℝ] F) :
    Starts n k (fun y => D (f y)) (fun y => D (u y)) := by
  refine ⟨D.contDiff.contDiffAt.comp _ h.cd, fun y => ?_⟩
  simpa only [Function.comp_def, map_smul] using (D.continuous.tendsto _).comp (h.lim y)

lemma pre {a : ℕ} (h : Starts n k f u) (D : V a →L[ℝ] V d) :
    Starts n k (fun y => f (D y)) (fun y => u (D y)) := by
  refine ⟨ContDiffAt.comp 0 (by rw [map_zero]; exact h.cd) D.contDiff.contDiffAt, fun y => ?_⟩
  simp only [map_smul]
  exact h.lim (D y)

lemma reading (h : Starts k k (fun y => f y - g y) u)
    (hg : ContDiffAt ℝ k g 0) {m : DKey d} (hm : m.card ≤ k) :
    coeff f m - coeff g m = if m.card = k then coeff u m else 0 := by
  have hf : ContDiffAt ℝ k f 0 := by
    simpa only [sub_add_cancel] using h.cd.add hg
  have hcut := funext fun y => cut_eq_of_tendsto_scale h.cd (h.lim y)
  have hpiece := funext fun y => piece_eq_of_tendsto_scale h.cd (h.lim y)
  have he : coeff (fun y => f y - g y) m = coeff u m := by
    rw [← hcut, coeff_cut, ite_eq_left hm]
  rw [← coeff_sub (hf.of_le (by exact_mod_cast hm)) (hg.of_le (by exact_mod_cast hm)), he]
  split
  · rfl
  · rw [← hpiece, coeff_piece, ite_eq_right ‹_›]

lemma to_block {f g u : V d → ℝ} {c : ℝ} {row : DKey d → Row}
    (h : Starts k k (fun y => f y - g y) (fun y => c • u y))
    (hg : ContDiffAt ℝ k g 0) (hi : Function.Injective row)
    {m : DKey d} (hm : m.card ≤ k) :
    coeff f m - coeff g m = c * block row (grade k u) (row m) := by
  rw [h.reading hg hm, coeff_const_smul]
  split
  · rw [block_on hi (mem_layer.mpr ‹_›)]
    rfl
  · rw [block_off, mul_zero]
    intro a ha he
    cases hi he
    exact absurd (mem_layer.mp ha) ‹_›

lemma chart [ReadingAPI] (s : Sample) (d : Design) (b) :
    Starts n 1 (fun y => s.chart d b y - s.gate b) (fun y => s.frame b *ᵥ y) := by
  have hc := (ReadingAPI.cd_chart s d b).contDiffAt (x := 0) |>.sub
    (contDiffAt_const (c := s.gate b))
  have h := first (n := n) (hc.of_le (WithTop.coe_le_coe.mpr le_top))
    (by rw [ReadingAPI.chart_zero, sub_self]) (hc.differentiableAt (by simp))
  simpa only [fderiv_sub_const, ← jacmat_mulVec, ReadingAPI.jac_chart] using h

lemma ray_power [ReadingAPI] (s : Sample) (d : Design) (b) {u w}
    (hw : (s.frame b)ᵀ *ᵥ u = w) :
    Starts k k (fun y => (u ⬝ᵥ (s.chart d b y - s.gate b))^k) (fun y => (w ⬝ᵥ y)^k) := by
  rw [← hw]
  simp only [transpose_mulVec_dot]
  exact ((chart ..).clm (dotProductB u)).power _

end Starts

lemma poly_step (S : Finset (DKey d)) (a : DKey d → E) (h : IsPolyOn S f)
    (t : ℝ) (y : V d) :
    poly S (fun m => a m + t • coeff f m) y = poly S a y + t • f y := by
  conv_rhs => rw [h.eq_sum y]
  simp only [poly, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm t]

end

/-! ## Phase grades -/

structure PTests (j : Job) (s : Sample) (L : Weights j) (k : ℕ) : Prop where
  good : j.Good
  reg : s.Regular j
  zero : s.ZeroRows j 0
  depth : k ≤ j.depth
  blind : Blind j L (· ≤ j.d.J + 1 + 2*k)
  socket : SocketTest j L s k
  knobs : KnobTest j L s (fun a => ∃ b m, a = .quotient b m)

open Sample
open Bichar (tang)

namespace PTests

/-- Add one socket test function. -/
def kick (s : Sample) (k : ℕ) (p : Socket) (r : V 4) : Sample :=
  {s with U := s.U + Pi.single p (fun y => (r ⬝ᵥ (y - s.event p.cord)) ^ k)}

/-- Which rows can depend on a socket phase? -/
inductive Reads : Socket → Row → Prop
  | root {e} : Reads (.link e .stable) (.root e)
  | link {e m side} : Reads (.link e side) (.link e m)
  | phase {a m} : Reads (.arm a) (.phase a m)
  | write {a m} : Reads (.arm a) (.write a.gate m)

variable {p : Socket} {e : Link} {a : Arm} {b : Gate}

lemma local_kick (h : ¬ Reads p r) (u : V 4) :
    (kick s k p u).eval j.d 0 r = s.eval j.d 0 r := by
  have hc (e side) (hne : (Socket.link e side) ≠ p) :
      (kick s k p u).cutPhase e side = s.cutPhase e side := by
    simp only [cutPhase, kick, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  have hp (a) (hne : Socket.arm a ≠ p) :
      (kick s k p u).phase j.d a = s.phase j.d a := by
    simp only [phase, kick, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    rfl
  cases r with
  | rate | metric => rfl
  | root => rw [eval, eval, hc]; rintro rfl; exact h .root
  | link e _ =>
    have he side := hc e side (by rintro rfl; exact h .link)
    rw [eval, eval]
    unfold linkError linkCoords
    simp only [he]
    rfl
  | phase a _ =>
    simp only [eval, phaseError, hp a (by rintro rfl; exact h .phase)]
    rfl
  | write b _ =>
    have he i := hp (.into ⟨b, i⟩) (by
      rintro rfl
      exact h (Reads.write (a := .into ⟨b, i⟩)))
    rw [eval, eval]
    unfold writeError
    simp only [he]
    rfl

def ray (s : Sample) (p : Socket) :=
  let y := s.event p.cord
  tang (s.g y) (sp (grad (s.U p) y))

variable (h : PTests j s L k)

include h in
/-- Apply socket test with a given through-grade effect, specified on the rows
which can depend on this socket. -/
lemma force {u : V 4} (hp : p ∈ j.c.sockets) (hk : ∀ e, p = .link e .stable → k = 0)
    (hu : u ⬝ᵥ ray s p = 0) {c : ℝ} (hc : c ≠ 0) {x : Row → ℝ}
    (off : ∀ r, ¬ Reads p r → x r = 0)
    (he : ∀ r, Reads p r → Hit L r → r.grade j.d ≤ j.d.J + 1 + 2*k →
      (kick s k p u).eval j.d 0 r - s.eval j.d 0 r = c * x r) : score L x = 0 := by
  refine (mul_eq_zero.mp (?_ : c * score L x = 0)).resolve_left hc
  rw [← score_test h.zero (kick s k p u)]
  · exact h.socket p hp hk u hu
  · intro r hr
    by_cases hs : Reads p r
    · exact he r hs hr (hr.grade h.blind)
    rw [off r hs, local_kick hs, sub_self, mul_zero]

lemma off (hr : ∀ a, Reads p (row a)) (r) (hn : ¬ Reads p r) : block row x r = 0 :=
  block_off fun a _ e => hn (e ▸ hr a)

/-- Any spatial part, extending to a covector which kills `v`. -/
lemma extend {v : V 4} (hv : v 0 ≠ 0) (w : V 3) :
    ∃ u, sp u = w ∧ u ⬝ᵥ v = 0 := by
  refine ⟨tx (-(sp v ⬝ᵥ w) / v 0) w, sp_tx .., ?_⟩
  rw [dotProduct_comm, Bichar.dot_tx, mul_div_cancel₀ _ hv, neg_add_cancel]

/-! ### Link -/

lemma inj_link : Function.Injective (Row.link e) := by rintro _ _ ⟨⟩; rfl

lemma kick_link (s : Sample) (d : Design) (e) (u) (T) (y) :
    (kick s k (.link e .unstable) u).linkError d e T y - s.linkError d e T y =
      (sp u ⬝ᵥ y)^k := by
  simp only [linkError, linkCoords, cutPhase, Function.comp_apply, kick,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne
      (show (Socket.link e .stable) ≠ .link e .unstable by simp),
    add_zero, linkCut, Socket.cord, event, add_sub_cancel_left, Bichar.dot_tx_zero]
  abel

section

variable [ReadingAPI]
include h

lemma cd_link (he : e ∈ j.c.links) :
    ContDiffAt ℝ k (s.linkError j.d e (targetLink j.d 0 e)) 0 := by
  refine ContDiffAt.of_le (n := j.depth) ?_ (by exact_mod_cast h.depth)
  have hc side : ContDiffAt ℝ j.depth (s.cutPhase e side) 0 := by
    refine ContDiffAt.comp 0 ?_ (contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id))
    rw [linkCut, tx_zero_zero, add_zero]
    exact h.reg.cd_U _ (j.c.link_mem_sockets.mpr he)
  exact ((hc _).sub (hc _)).sub
    (((ReadingAPI.cd_targetLink ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp _
      (((hc _).sub contDiffAt_const).tx
        ((ReadingAPI.cd_linkLat ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt))

lemma prevents_link {m : DKey 3} (hm : m.card = k) (hr : Hit L (.link e m)) : False := by
  have he := hr.active.1
  refine miss inj_link (mem_layer.mpr hm) ?_ hr
  refine power_span _ 0 (Eventually.of_forall fun w => ?_)
  obtain ⟨u, rfl, hu⟩ := extend (v := ray s (.link e .unstable)) one_ne_zero w
  apply h.force (j.c.link_mem_sockets.mpr he) (by simp) hu one_ne_zero (off fun _ => .link)
  rintro _ ⟨⟩ _ hg
  rw [Row.grade] at hg
  apply Starts.to_block _ (h.cd_link he) inj_link (by omega)
  simp only [kick_link, one_smul]
  exact Starts.hom (isHom_dot_pow _)

lemma prevents_root (hk : k = 0) (hr : Hit L (.root e)) : False := by
  subst k
  refine hr.score_ne (h.force (p := .link e .stable) (j.c.link_mem_sockets.mpr hr.active)
    (by simp) (zero_dotProduct _) one_ne_zero ?_ ?_)
  · exact fun r hn => Pi.single_eq_of_ne (by rintro rfl; exact hn .root) _
  intro r hs hr hg
  cases hs with
  | root => simp [eval, kick, cutPhase]
  | link =>
    rw [Row.grade] at hg
    exact (h.prevents_link (by omega) hr).elim

end

/-! ### Arm -/

include h in
lemma direction (ha : a ∈ j.c.arms) : (eta 4 *ᵥ j.d.normal a) 0 ≠ 0 := by
  obtain ⟨_, hd⟩ := h.good.2
  obtain ⟨hb, hi⟩ := j.c.mem_arms.mp ha
  rw [eta_mulVec_apply, ite_eq_left rfl]
  exact neg_ne_zero.mpr (hd.null _ hb _ hi).1.ne'

lemma orthogonal {G : Mat 4 4} {n u} (hg : Sliced G) (hn : Bichar.Wav G n)
    (he : bil G⁻¹ u n = 0) : u ⬝ᵥ tang G (sp n) = 0 := by
  have hp := hn.sp_ne hg
  rw [hn.eq hg, bil, Bichar.raise_wav hg hp, dotProduct_smul] at he
  exact (mul_eq_zero.mp he).resolve_left (Bichar.aff_neg hg hp).ne

include h in
/-- A covector killing the reference characteristic tangent in the gate frame
becomes an allowed test covector in spacetime. -/
lemma to_world [ReadingAPI] (ha : a ∈ j.c.arms) {w}
    (hw : w ⬝ᵥ eta 4 *ᵥ j.d.normal a = 0) :
    ∃ u, (s.frame a.gate)ᵀ *ᵥ u = w ∧ u ⬝ᵥ ray s (.arm a) = 0 := by
  have ht := h.reg.tetrad _ (j.c.mem_arms.mp ha).1
  let u := (s.frame a.gate)⁻¹ᵀ *ᵥ w
  have he : (s.frame a.gate)ᵀ *ᵥ u = w := by
    dsimp only [u]
    rw [mulVec_mulVec, ← transpose_mul, mat_inv_mul ht.orient.ne',
      transpose_one, one_mulVec]
  refine ⟨u, he, orthogonal (h.reg.metric _ (j.c.arm_mem_cords.mpr ha)).sliced ?_ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (h.reg.optical _ (j.c.arm_mem_sockets.mpr ha)).self_of_nhds
    exact ⟨h₁, h₂⟩
  · simp only [Socket.cord, event]
    rw [← bil_inv_pull _ ht.orient.ne', ht.pull, he,
      ReadingAPI.phase_grad h.good h.reg h.zero ha, mat_inv_real_smul, inv_eta,
      smul_bil, bil, hw, mul_zero]

lemma inj_phase : Function.Injective (Row.phase a) := by rintro _ _ ⟨⟩; rfl

lemma kick_phase (a a' : Arm) (d : Design) (u y) :
    (kick s k (.arm a) u).phase d a' y =
      s.phase d a' y + if a' = a then (u ⬝ᵥ (s.chart d a.gate y - s.gate a.gate))^k else 0 := by
  simp only [phase, Function.comp_apply, kick, Pi.add_apply]
  split
  · subst a'; rw [Pi.single_eq_same]; rfl
  · rw [Pi.single_eq_of_ne (by simpa)]; rfl

section

variable [ReadingAPI] {u w : V 4}

def slice : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (.inr ..)

include h in
lemma cd_phase (ha : a ∈ j.c.arms) :
    ContDiffAt ℝ k (fun x => s.phaseError j.d a (tx 0 x)) 0 := by
  refine ContDiffAt.comp (g := s.phaseError j.d a) 0 ?_ slice.contDiff.contDiffAt
  rw [tx_zero_zero]
  exact ((ReadingAPI.cd_phase h.reg ha).of_le (Nat.cast_le.mpr h.depth)).sub
    ((ReadingAPI.cd_targetPhase _ _ _).of_le (WithTop.coe_le_coe.mpr le_top))

lemma leads_phase (d : Design) (hw : (s.frame a.gate)ᵀ *ᵥ u = w) :
    Starts k k
      (fun x => (kick s k (.arm a) u).phaseError d a (tx 0 x) - s.phaseError d a (tx 0 x))
      (fun x => (1 : ℝ) • (sp w ⬝ᵥ x)^k) := by
  simp only [phaseError, kick_phase, ite_true, one_smul]
  have he : (kick s k (.arm a) u).z = s.z := rfl
  simp only [he, sub_sub_sub_cancel_right, add_sub_cancel_left, ← Bichar.dot_tx_zero]
  exact (Starts.ray_power _ _ _ hw).pre slice

include h in
lemma prevents_phase {m : DKey 3} (hm : m.card = k) (hr : Hit L (.phase a m)) : False := by
  obtain ⟨ha, hk⟩ := hr.active
  refine miss inj_phase (mem_layer.mpr hm) ?_ hr
  refine power_span _ 0 (Eventually.of_forall fun v => ?_)
  obtain ⟨w, rfl, hw⟩ := extend (h.direction ha) v
  obtain ⟨u, he, hu⟩ := h.to_world ha hw
  apply h.force (j.c.arm_mem_sockets.mpr ha) (by simp) hu one_ne_zero (off fun _ => .phase)
  intro r hs hr hg
  cases hs with
  | phase =>
    rw [Row.grade] at hg
    exact (leads_phase _ he).to_block (h.cd_phase ha) inj_phase (by omega)
  | write =>
    obtain ⟨-, hb, h2, -⟩ := hr.active
    rw [Row.grade] at hg
    rw [hm, phaseDepth, ite_eq_left (j.c.mem_writes.mp hb).2] at hk
    omega

end

/-! ### Write -/

lemma inj_write : Function.Injective (Row.write b) := by rintro _ _ ⟨⟩; rfl

def ink (b : Gate) (i : Fin 4) : Arm := .into ⟨b, i⟩

lemma ink_mem (hb : b ∈ j.c.writes) (i) : ink b i ∈ j.c.arms :=
  j.c.mem_arms.mpr ⟨(j.c.mem_writes.mp hb).1, b.uses_some i⟩

def raw (s : Sample) (d : Design) (b) (y) := s.v b (s.chart d b y)

def mult (i : Fin 4) (v : ℝ) := sign i - (if i = 0 then 1 else 0) * v

lemma kick_write (d : Design) (i u y) :
    (kick s k (.arm (ink b i)) u).writeError d b y - s.writeError d b y =
      mult i (raw s d b y) * (u ⬝ᵥ (s.chart d b y - s.gate b))^k := by
  have hr : raw (kick s k (.arm (ink b i)) u) d b = raw s d b := rfl
  have hz : (kick s k (.arm (ink b i)) u).z = s.z := rfl
  simp only [writeError, ← raw.eq_1, hr, hz, sub_sub_sub_cancel_right]
  simp only [kick_phase, ink, Arm.gate, Arm.into.injEq,
    Terminal.mk.injEq, true_and, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mult]
  by_cases hi : i = 0
  · subst i; simp only [ite_true]; ring
  simp only [ite_eq_right hi, ite_eq_right (Ne.symm hi)]
  ring

section
variable [ReadingAPI] (ht : j.tier = .top) (hb : b ∈ j.c.writes)
include h ht hb

lemma raw_zero : raw s j.d b 0 = 0 := by
  rw [raw, ReadingAPI.chart_zero, (h.reg.red ht b hb).2.1]

lemma raw_lead : Starts k 1 (raw s j.d b) (fun y => red ⬝ᵥ y) := by
  obtain ⟨hv, -, hg⟩ := h.reg.red ht b hb
  rw [← ReadingAPI.chart_zero s j.d b] at hv hg
  have hn : (j.depth : ℕ∞ω) ≠ 0 := by
    exact_mod_cast Nat.ne_zero_of_lt h.good.depth
  have hc := ((ReadingAPI.cd_chart s j.d b).of_le
    (show (j.depth : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := 0)
  have he := hv.comp _ hc
  rw [show (fun y => red ⬝ᵥ y) = fun y => fderiv ℝ (raw s j.d b) 0 y from ?_]
  · exact Starts.first (he.of_le (Nat.cast_le.mpr h.depth)) (h.raw_zero ht hb)
      (he.differentiableAt hn)
  · funext y
    unfold raw
    rw [fderiv_fun_comp _ (hv.differentiableAt hn) (hc.differentiableAt hn),
      ← hg, ← ReadingAPI.jac_chart s j.d b, transpose_mulVec_dot,
      jacmat_mulVec, grad_dot, ContinuousLinearMap.comp_apply]

lemma cd_write : ContDiffAt ℝ k (s.writeError j.d b) 0 := by
  have hp (i : Fin 4) := (ReadingAPI.cd_phase h.reg (ink_mem hb i)).of_le
    (Nat.cast_le.mpr h.depth)
  have hv := (h.raw_lead ht hb).cd
  exact ((ContDiffAt.sum fun i _ => contDiffAt_const.mul (hp i)).sub (hv.mul (hp 0))).sub
    ((hv.pow 2).mul
      ((ReadingAPI.cd_quotient ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

lemma powers (hk : 2 ≤ k) (i w) (hw : w ⬝ᵥ eta 4 *ᵥ j.d.phase b (some i) = 0) :
    onBlock L (Row.write b) (grade k (fun y => (w ⬝ᵥ y)^k)) = 0 := by
  have ha := ink_mem hb i
  obtain ⟨u, he, hu⟩ := h.to_world ha hw
  apply h.force (j.c.arm_mem_sockets.mpr ha) (by simp) hu
    (show sign i ≠ 0 by unfold sign; split <;> simp) (off fun _ => .write)
  intro r hs hr hg
  cases hs with
  | phase =>
    rw [block_off (by simp), mul_zero]
    have hm := hr.active.2
    change _ ≤ (if b.kind = _ then _ else _) at hm
    rw [ite_eq_left (j.c.mem_writes.mp hb).2] at hm
    rw [eval, eval, (leads_phase _ he).reading (h.cd_phase ha) (by omega), ite_eq_right (by omega)]
  | write =>
    rw [Row.grade] at hg
    apply Starts.to_block _ (h.cd_write ht hb) inj_write (by omega)
    have hm : ContDiffAt ℝ k (fun y => mult i (raw s j.d b y)) 0 :=
      contDiffAt_const.sub (contDiffAt_const.mul (h.raw_lead ht hb).cd)
    have hi := Starts.value hm
    rw [h.raw_zero ht hb, show mult i 0 = sign i by simp [mult]] at hi
    simp only [show (ink b i).gate = b from rfl, kick_write]
    have hp := hi.smul (Starts.ray_power (k := k) s j.d b he)
    rw [zero_add] at hp
    exact hp

end

/-! Quotient knob move. -/
section
variable (s : Sample) (b : Gate) (q : V 4 → ℝ) (t : ℝ)

def qstep : Knob → ℝ
  | .quotient a m => if a = b then -coeff q m else 0
  | _ => 0

def qmoved : Knob → ℝ
  | .quotient a m =>
      if a = b then s.z (.quotient a m) + (-t) • coeff q m else s.z (.quotient a m)
  | r => s.z r

def qsample : Sample := {s with z := qmoved s b q t}

lemma qmove : {s with z := s.z + t • qstep b q} = qsample s b q t := by
  have he : s.z + t • qstep b q = qmoved s b q t := by
    ext r
    rw [Pi.add_apply, Pi.smul_apply]
    unfold qstep qmoved
    split
    · split
      · rw [neg_smul, smul_neg]
      · rw [smul_zero, add_zero]
    rw [smul_zero, add_zero]
  rw [he]; rfl

lemma qwrite (d : Design) (a) (y) :
    (qsample s b q t).writeError d a y - s.writeError d a y =
      raw s d a y ^ 2 * (quotient d s.z a y - quotient d (qmoved s b q t) a y) := by
  rw [mul_sub]
  exact sub_sub_sub_cancel_left ..

lemma qoff (d : Design) (hn : ∀ m, r ≠ .write b m) :
    (qsample s b q t).eval d 0 r = s.eval d 0 r := by
  cases r with
  | write a m =>
    have hn : a ≠ b := by rintro rfl; exact hn m rfl
    have he : (qsample s b q t).writeError d a = s.writeError d a := by
      funext y
      rw [← sub_eq_zero, qwrite]
      simp only [quotient, qmoved, ite_eq_right hn, sub_self, mul_zero]
    rw [eval, eval, he]
  | _ => rfl

end

section

variable [ReadingAPI]
include h

lemma quotient_knob (ht : j.tier = .top) (hb : b ∈ j.c.writes)
    (hk : 2 < k) (q) (hq : IsHom (k-2) q) :
    onBlock L (Row.write b) (grade k (fun y => (red ⬝ᵥ y)^2 * q y)) = 0 := by
  have hd : IsPoly (j.d.J-2) q :=
    hq.isPoly.mono (Nat.sub_le_sub_right (h.depth.trans (Job.depth_of_top ht).le) _)
  apply knob h.zero (h.knobs (qstep b q) ?_)
  · intro t r hr
    rw [qmove]
    by_cases hr' : ∃ m, r = .write b m
    · obtain ⟨m, rfl⟩ := hr'
      have hg := hr.grade h.blind
      rw [Row.grade] at hg
      apply Starts.to_block _ (h.cd_write ht hb) inj_write (by omega)
      have diff (y) :
          (qsample s b q t).writeError j.d b y - s.writeError j.d b y =
            t * (raw s j.d b y ^ 2 * q y) := by
        rw [qwrite]
        simp only [quotient, qmoved, ite_true]
        rw [poly_step _ _ hd, neg_smul, ← sub_eq_add_neg, sub_sub_cancel, smul_eq_mul,
          mul_left_comm]
      rw [funext diff]
      have hv := (((h.raw_lead ht hb).power 2).smul (Starts.hom hq)).scale t
      rw [Nat.add_sub_of_le hk.le] at hv
      exact hv
    push Not at hr'
    rw [qoff _ _ _ _ _ hr', sub_self, block_off (fun m _ => (hr' m).symm), mul_zero]
  · intro a hs
    unfold qstep at hs
    split at hs
    · split at hs
      · subst_vars
        refine ⟨mem_knobs.mpr ⟨hb, le_of_not_gt fun hg => hs ?_⟩, ⟨_, _, rfl⟩⟩
        rw [hd.coeff_zero hg, neg_zero]
      · contradiction
    · contradiction

lemma prevents_write {m : DKey 4} (hm : m.card = k) (hr : Hit L (.write b m)) : False := by
  obtain ⟨ht, hb, hk, -⟩ := hr.active
  rw [hm] at hk
  obtain ⟨_, hd⟩ := h.good.2
  exact miss inj_write (mem_layer.mpr hm)
    (write_span hd hb hk _ (h.quotient_knob ht hb) (h.powers ht hb hk)) hr

lemma phase : Blind j L (· < j.d.J + 1 + 2*k) := by
  refine lower h.blind fun r hr hg => ?_
  cases r <;> rw [Row.grade] at hg
  case rate => omega
  case root => exact h.prevents_root (by omega) hr
  case link => exact h.prevents_link (by omega) hr
  case phase => exact h.prevents_phase (by omega) hr
  case write => exact h.prevents_write (by omega) hr
  case metric =>
    obtain ⟨-, -, -, hm, -⟩ := hr.active
    omega

end

end PTests

/-! ## Metric grades -/

structure MTests (j : Job) (s : Sample) (L : Weights j) (k : ℕ) : Prop where
  reg : s.Regular j
  zero : s.ZeroRows j 0
  top : j.tier = .top
  pos : 1 ≤ k
  order : k ≤ j.d.J
  blind : Blind j L (· ≤ k)
  waves : 2 ≤ k → PlaneTest j L s k
  knobs : KnobTest j L s (fun a => ∃ b i m, a = .chart b i m)

namespace MTests

variable {b : Gate}

def axis (b : Gate) (a : MKey) := Row.metric b a.1 a.2.1 a.2.2

lemma inj_row : Function.Injective (axis b) := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩; rfl

variable (h : MTests j s L k)

include h in
lemma depth : k ≤ j.depth := h.order.trans (Job.depth_of_top h.top).ge

include h in
/-- Effect of a metric perturbation at a single gate, starting in the given grade. -/
lemma formula [ReadingAPI] (s' : Sample) {u : V 4 → Mat 4 4} {c : ℝ}
    (hs : Starts k k
      (fun y => s'.metric j.d b y - s.metric j.d b y) (fun y => c • u y)) :
    metricTest j L b s' = c * onBlock L (axis b) (pick k (mjet u)) := by
  change _ = c • score L (block (axis b) _)
  rw [← map_smul]
  apply agree (x := metricPart b (s'.eval j.d 0))
  intro r hr
  rw [Pi.smul_apply]
  by_cases he : ∃ a, axis b a = r
  case neg =>
    rw [block_off (fun a _ e => he ⟨_, e⟩), smul_zero]
    cases r with
    | metric b' i a m =>
      rw [metricPart, ite_eq_right (by rintro rfl; exact he ⟨(i, a, m), rfl⟩)]
    | _ => rfl
  obtain ⟨⟨i, a, m⟩, rfl⟩ := he
  obtain ⟨-, hb, -, -, hm⟩ := hr.active
  have hk : m.card ≤ k := hr.grade h.blind
  have cd := (ReadingAPI.cd_metric h.reg (j.c.mem_emitters.mp hb).1).of_le
    (Nat.cast_le.mpr h.depth)
  have hz : coeff (fun y => s.metric j.d b y i a) m = 0 := h.zero _ hr.mem
  dsimp only at hm
  have hs := hs.clm (entryL i a)
  simp only [entryL_apply, Matrix.sub_apply, Matrix.smul_apply] at hs
  have he := hs.reading (cd.matrix_elem i a) hk
  rw [coeff_const_smul, hz, sub_zero] at he
  conv_lhs => rw [axis, metricPart, ite_eq_left rfl, eval]; dsimp only; rw [he]
  split
  next hmk =>
    rw [hmk] at hm
    rw [block_on inj_row hm]
    rfl
  next hmk =>
    rw [block_off, smul_zero]
    rintro ⟨i', a', m'⟩ hmem ⟨⟩
    exact hmk ((metricRows_spec k).1.1 _ _ _ hmem)

/-- Dress a metric by the chart variable `z` (spacetime point and Jacobian). -/
def dress (s : Sample) (b) (g : Bichar.Met) (z : V 4 × Mat 4 4) :=
  (Real.exp (-2 * s.gate b 0) * s.scale b ^ 2)⁻¹ •
    pull (physical g z.1) z.2

def chartVar (s : Sample) (d : Design) (b : Gate) (y : V 4) :=
  (s.chart d b y, jacmat (s.chart d b) y)

lemma cd_dress (s : Sample) (b) {g} (hg : ContDiffAt ℝ k g (s.gate b)) :
    ContDiffAt ℝ k (dress s b g) (s.gate b, s.frame b) :=
  ContDiffAt.const_smul _ ((ContDiffAt.comp (f := Prod.fst) (s.gate b, s.frame b)
    ((contDiffAt_const.mul (contDiff_apply ℝ ℝ _).contDiffAt).exp.fun_smul hg)
    contDiffAt_fst).pull contDiffAt_snd)

variable [ReadingAPI]

lemma var_zero (s : Sample) (d : Design) (b) : chartVar s d b 0 = (s.gate b, s.frame b) := by
  rw [chartVar, ReadingAPI.chart_zero, ReadingAPI.jac_chart]

lemma cd_var (s : Sample) (d : Design) (b) : ContDiffAt ℝ k (chartVar s d b) 0 := by
  have hc := (ReadingAPI.cd_chart s d b).contDiffAt (x := 0)
  exact (hc.of_le (WithTop.coe_le_coe.mpr le_top)).prodMk
    (hc.jacmat (by exact WithTop.coe_le_coe.mpr le_top))

/-! ### Wave -/

def unitFrame (s : Sample) (b : Gate) := (s.scale b)⁻¹ • s.frame b

include h in
lemma wave_lead (hb : b ∈ j.c.emitters) (w H) :
    let g' := s.g + plane w H (unitFrame s b) (s.gate b) k
    Starts k k (fun y => {s with g := g'}.metric j.d b y - s.metric j.d b y)
      (fun y => s.scale b ^ k • ((tx 1 (-w) ⬝ᵥ y)^k • H)) := by
  intro g'
  let A := (unitFrame s b)⁻¹
  let u := Aᵀ *ᵥ tx 1 (-w)
  let B := fun y => dress s b (fun _ => pull H A) (chartVar s j.d b y)
  have ht := h.reg.tetrad _ (j.c.mem_emitters.mp hb).1
  have hA : A * s.frame b = s.scale b • (1 : Mat 4 4) := by
    simp only [A, unitFrame, mat_inv_real_smul, inv_inv, smul_mul, mat_inv_mul ht.orient.ne']
  have hu : (s.frame b)ᵀ *ᵥ u = s.scale b • tx 1 (-w) := by
    dsimp only [u]
    rw [mulVec_mulVec, ← transpose_mul, hA, transpose_smul, transpose_one,
      smul_mulVec, one_mulVec]
  have hB : Starts k 0 B (fun _ => H) := by
    have hc : ContDiffAt ℝ k B 0 := by
      refine ContDiffAt.comp (g := dress s b (fun _ => pull H A)) 0 ?_ (cd_var s j.d b)
      rw [var_zero]
      exact cd_dress _ _ contDiffAt_const
    have he : B 0 = H := by
      dsimp only [B]
      rw [var_zero, dress, physical]
      dsimp only
      rw [smul_pull, ← pull_mul, hA, pull_smul, pull_one, ← mul_smul _ _ H, inv_smul_smul₀]
      exact mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ ht.scale.ne')
    simpa only [he] using Starts.value hc
  have he (y) : {s with g := g'}.metric j.d b y - s.metric j.d b y =
      (u ⬝ᵥ (s.chart j.d b y - s.gate b))^k • B y := by
    change dress s b g' (chartVar s j.d b y) - dress s b s.g (chartVar s j.d b y) = _
    dsimp only [B, dress, physical, g', Pi.add_apply, plane, u, A, chartVar]
    rw [transpose_mulVec_dot, smul_add, add_pull, smul_add, add_sub_cancel_left,
      smul_comm (Real.exp ..), smul_pull, smul_comm]
  rw [funext he]
  simpa only [add_zero, smul_dotProduct, smul_eq_mul, mul_pow, mul_smul] using
    (Starts.ray_power s j.d b hu).smul hB

/-! ### Gauge -/

omit [ReadingAPI] in
lemma dress_deriv (s : Sample) (b)
    (hd : DifferentiableAt ℝ (dress s b s.g) (s.gate b, s.frame b))
    (he : dress s b s.g (s.gate b, s.frame b) = eta 4) (A : Mat 4 4) :
    fderiv ℝ (dress s b s.g) (s.gate b, s.frame b) (0, s.frame b * A) =
      Aᵀ * eta 4 + eta 4 * A := by
  let path := fun t : ℝ => (s.gate b, s.frame b + t • (s.frame b * A))
  have hf (M N : Mat 4 4) : HasDerivAt (fun t : ℝ => M + t • N) N 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const N).const_add M)
  have hp : HasDerivAt path (0, s.frame b * A) 0 :=
    (hasDerivAt_const ..).prodMk (hf ..)
  have hpath : dress s b s.g ∘ path = fun t => pull (eta 4) (1 + t • A) := by
    funext t
    rw [← he]
    dsimp only [path, Function.comp_apply, dress]
    rw [smul_pull, ← pull_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have hz : path 0 = (s.gate b, s.frame b) := by simp [path]
  rw [← hz] at hd ⊢
  apply (hd.hasFDerivAt.comp_hasDerivAt 0 hp).unique
  rw [hpath]
  simp only [pull, transpose_add, transpose_one, transpose_smul]
  simpa using ((hf 1 Aᵀ).matrix_mul (hasDerivAt_const 0 (eta 4))).matrix_mul (hf 1 A)

omit [ReadingAPI] in
/-- The leading change of the chart variable under a gauge move. -/
lemma var_limit {C D : V 4 → V 4} (hc : Differentiable ℝ C) (hd : Differentiable ℝ D)
    {t : ℝ} {F : Mat 4 4} {X} (hX : IsHom (k+1) X)
    (he : D - C = t • (fun y => F *ᵥ X y)) (y : V 4) :
    Tendsto (fun r : ℝ =>
      (r^k)⁻¹ • ((D (r • y), jacmat D (r • y)) - (C (r • y), jacmat C (r • y))))
      (𝓝[>] 0) (𝓝 (t • (0, F * jacmat X y))) := by
  have hc' (r : ℝ) : D (r • y) - C (r • y) = r^k • t • r • (F *ᵥ X y) := by
    rw [← Pi.sub_apply, he, Pi.smul_apply, hX.scale, mulVec_smul,
      pow_succ, mul_smul, smul_comm t]
  have hj (r : ℝ) : jacmat D (r • y) - jacmat C (r • y) = r^k • t • (F * jacmat X y) := by
    ext i a
    rw [Matrix.sub_apply, jacmat_apply, jacmat_apply, ← Pi.sub_apply,
      ← pd_sub (hd _) (hc _), he, pd_const_smul]
    simp only [← matCL_apply, pd_clm_comp _ (hX.differentiable _)]
    rw [(hX.pd a).scale, map_smul, smul_comm t]
    rfl
  refine (((radial (F *ᵥ X y)).prodMk_nhds tendsto_const_nhds).const_smul t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Prod.mk_sub_mk, hc', hj, ← Prod.smul_mk, ← Prod.smul_mk,
    inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt hr))]

include h in
lemma gauge_lead (hb : b ∈ j.c.emitters) (z : Knob → ℝ) {t : ℝ} {X}
    (hX : IsHom (k+1) X)
    (he : {s with z}.chart j.d b - s.chart j.d b = t • (fun y => s.frame b *ᵥ X y)) :
    Starts k k (fun y => {s with z}.metric j.d b y - s.metric j.d b y)
      (fun y => t • lie X y) := by
  let M := dress s b s.g
  let C (w) := chartVar {s with z := w} j.d b
  let base := (s.gate b, s.frame b)
  have hc0 (w) : C w 0 = base := var_zero ..
  have hc (w) : ContDiffAt ℝ k (C w) 0 := cd_var _ _ _
  have hm0 : M base = eta 4 := by
    rw [← hc0 s.z]
    exact ReadingAPI.metric_zero h.reg (j.c.mem_emitters.mp hb).1
  have hm : ContDiffAt ℝ k M base := cd_dress s b
    ((h.reg.cd _ (j.c.arm_mem_cords.mpr (j.c.away_mem_arms.mpr hb))).of_le
      (Nat.cast_le.mpr h.depth))
  have hm1 : ContDiffAt ℝ 1 M base := hm.of_le (by exact_mod_cast h.pos)
  have hd w : ContDiffAt ℝ k (M ∘ C w) 0 := .comp _ (by rwa [hc0]) (hc w)
  change Starts _ _ (fun y => M (C z y) - M (C s.z y)) _
  refine ⟨(hd z).sub (hd s.z), fun y => ?_⟩
  have hlim w : Tendsto (fun r : ℝ => C w (r • y)) (𝓝[>] 0) (𝓝 base) := by
    rw [← hc0 w]
    exact (hc w).continuousAt.tendsto.comp (radial y)
  have hderiv : fderiv ℝ M base (0, s.frame b * jacmat X y) = lie X y :=
    dress_deriv _ _ (hm1.differentiableAt one_ne_zero) hm0 _
  rw [← hderiv, ← map_smul]
  exact hm1.tendsCAt.tendsto_smul_sub (hlim s.z) (hlim z)
    (var_limit ((ReadingAPI.cd_chart ..).differentiable (by simp))
      ((ReadingAPI.cd_chart ..).differentiable (by simp)) hX he y)

omit [ReadingAPI] in
include h in
lemma same_score (z : Knob → ℝ)
    (he : ∀ a, a ≠ b → {s with z}.chart j.d a = s.chart j.d a) :
    test j L {s with z} = metricTest j L b {s with z} := by
  refine agree (x := {s with z}.eval j.d 0)
    (y := metricPart b ({s with z}.eval j.d 0)) fun r hr => ?_
  have hg := (hr.grade h.blind).trans h.order
  cases r with
  | rate => exact h.zero _ hr.mem
  | metric a i i' m =>
    by_cases hab : a = b
    · rw [metricPart, ite_eq_left hab]
    have hm : {s with z}.metric j.d a = s.metric j.d a := by
      unfold metric
      rw [he a hab]
    rw [metricPart, ite_eq_right hab, eval, hm]
    exact h.zero _ hr.mem
  | _ => rw [Row.grade] at hg; omega

def step (b : Gate) (Y : V 4 → V 4) : Knob → ℝ
  | .chart a i m => if a = b then coeff Y m i else 0
  | _ => 0

omit [ReadingAPI] in
lemma away_chart {a} (hab : a ≠ b) (d : Design) (s : Sample) (t : ℝ) (Y) :
    {s with z := s.z + t • step b Y}.chart d a = s.chart d a := by
  funext y
  simp only [chart, nonlinear, Pi.add_apply, Pi.smul_apply, step, ite_eq_right hab,
    smul_zero, add_zero]

include h

/-- Using a chart knob move to see that gauge Lie derivatives read to zero. -/
lemma gauge (hb : b ∈ j.c.emitters) (X) (hX : IsHom (k+1) X) :
    onBlock L (axis b) (pick k (mjet (lie X))) = 0 := by
  let Y := fun y => s.frame b *ᵥ X y
  let S := (through (Fin 4) (j.d.J+1)).filter fun m => 2 ≤ m.card
  have hY : IsPolyOn S Y :=
    (hX.clm (matCL _ _ (s.frame b))).mono fun m hm =>
      Finset.mem_filter.mpr (by
        rw [mem_through, mem_layer.mp hm]; exact ⟨Nat.succ_le_succ h.order, Nat.succ_le_succ h.pos⟩)
  have he (t : ℝ) :
      {s with z := s.z + t • step b Y}.chart j.d b - s.chart j.d b = t • Y := by
    funext y
    have hb := (j.c.mem_emitters.mp hb).2
    simp only [Pi.sub_apply, chart, ite_eq_right hb, nonlinear, Pi.add_apply, Pi.smul_apply,
      step, ite_true, add_sub_add_left_eq_sub]
    exact sub_eq_iff_eq_add'.mpr (poly_step S _ hY t y)
  have hk := h.knobs (step b Y) (by
    intro a hs
    unfold step at hs
    split at hs
    · rename_i b' i m
      split at hs
      · subst_vars
        have hm : m ∈ S := by
          by_contra he
          rw [hY.coeff_zero he] at hs
          exact hs rfl
        obtain ⟨hm, h2⟩ := Finset.mem_filter.mp hm
        exact ⟨mem_knobs.mpr ⟨hb, h2, mem_through.mp hm⟩, ⟨_, _, _, rfl⟩⟩
      · contradiction
    · contradiction)
  have ht (t : ℝ) : test j L {s with z := s.z + t • step b Y} =
      t * onBlock L (axis b) (pick k (mjet (lie X))) :=
    (h.same_score (b := b) _ (fun a ha => away_chart ha _ _ _ _)).trans
      (h.formula _ (h.gauge_lead hb _ hX (he t)))
  rw [funext ht] at hk
  exact (hasDerivAt_mul_const (onBlock L (axis b) (pick k (mjet (lie X))))).unique hk

/-! ### Elimination -/

lemma miss_metric {i a m} (hr : Hit L (.metric b i a m)) (he : m.card = k) : False := by
  obtain ⟨-, hb, -, -, hm⟩ := hr.active
  rw [he] at hm
  refine miss (inj_row (b := b)) hm ?_ hr
  refine metric_span h.pos _ (h.gauge hb) fun hk => ?_
  obtain ⟨w₀, hw₀, hw⟩ := h.waves hk b hb
  refine ⟨w₀, hw₀, hw.mono fun w hw hu H ht => ?_⟩
  have hh := hw hu H ht.sym ht.time ht.transverse ht.trace
  have hs := (h.reg.tetrad _ (j.c.mem_emitters.mp hb).1).scale.ne'
  exact (mul_eq_zero.mp ((h.formula _ (h.wave_lead hb w H)).symm.trans hh)).resolve_left
    (pow_ne_zero _ hs)

lemma metric : Blind j L (· < k) := by
  refine lower h.blind fun r hr hg => ?_
  have := h.pos
  have := h.order
  cases r with
  | metric => exact h.miss_metric hr hg
  | _ => rw [Row.grade] at hg; omega

end MTests

/-! ## Provider -/

public theorem makeAPI [ReadingAPI] [CurvatureAPI] : API where
  phase hg hr hz hd hb hs hk :=
    PTests.phase ⟨hg, hr, hz, hd, hb, hs, hk⟩
  metric _ hr hz ht hp ho hb hw hk :=
    MTests.metric ⟨hr, hz, ht, hp, ho, hb, hw, hk⟩
  logic := logic

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Knot.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot
