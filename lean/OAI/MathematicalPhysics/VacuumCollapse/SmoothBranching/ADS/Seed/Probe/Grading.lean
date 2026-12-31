module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe.Shapes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Grading the probe

Saturation bridge from finite constructions to quasimodes (`grade`).
The finite constructions will be members of the shape calculus;
so we also record

* profile inputs from the calibration and how to start the iteration
  with them (`Engine.pulse`);
* extracting actual families: tracing shapes on the patch and
  extending them off it, getting continuity in smooth topology and
  jet estimates in the format used by `grade`. For envelopes use
  traces with the carrier shift cancelling the fast oscillation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Filter Set CEFE Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE.Wave
open scoped FastTopo

local notation "X" => V 4

open Years ADS.Wave Wave.WStable

/-! ## Scales -/

section

private lemma gap {x y : Hy ℝ} (hy : Huge 0 y⁻¹) (hx : Ev (0 < x))
    (sep : ∀ n : ℕ, Ev (x ≤ y ^ n)) :
    Huge 0 x⁻¹ ∧ x ≺[Budget.poly 0 y⁻¹] 1 ∧ y⁻¹ ≲[Budget.subpow 0 x⁻¹] 1 := by
  have large : Huge 0 x⁻¹ := hy.mono (by
    filter_upwards [sep 1, hx] with i hi p
    rw [pow_one] at hi
    exact inv_anti₀ p hi)
  have step : 1 ≺[Budget.poly 0 y⁻¹] x⁻¹ := by
    apply hy.strict_poly_iff.mpr
    intro q hq
    obtain ⟨v, e⟩ := std_zero_iff.mp hq
    obtain ⟨n, hn⟩ := exists_nat_gt v
    filter_upwards [hy 1 (.const _), e, sep n, hx] with i hi hv he p
    rw [hv, abs_one, mul_one, abs_of_pos (inv_pos.mpr p)]
    refine (Real.rpow_lt_rpow_of_exponent_lt hi hn).trans_le ?_
    rw [Real.rpow_natCast, inv_pow]
    exact inv_anti₀ p he
  exact ⟨large, by ugrow [hx, step], hy.same_poly.1.mono
    ((large.le_subpow_iff (Budget.poly_powers _ _)).mpr step)⟩

variable [Request] [Design] [Scene]

lemma huge : Huge 0 d⁻¹ := by
  intro t ht
  obtain ⟨v, e⟩ := std_zero_iff.mp ht
  ugrow [e, Bound.const v, d_small, show Ev (0 < d) from .of_forall d_pos]

abbrev costs := Budget.subpow 0 d⁻¹

lemma belt_scale : Huge 0 belt⁻¹ ∧ Budget.poly 0 belt⁻¹ = Budget.poly 0 d⁻¹ ∧
    Budget.subpow 0 belt⁻¹ = costs := by
  have hc : 1 < (c 20 : ℝ) := Nat.one_lt_cast.mpr <| lt_of_lt_of_le
    ((show 1 ≤ Request.k from Request.pos).trans_lt (Slot.lt_step _)) (c_start (by decide))
  have pos : 0 < 1 - a₀ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hc)).mpr hc)
  have e [UIdx] : belt⁻¹ = d⁻¹ ^ (1-a₀) := (Real.inv_rpow d_pos.le _).symm
  simp only [e]
  exact huge.scale_eq_rpow (.const _) (.of_forall pos)

lemma belt_tiny : belt ≺[costs] 1 := by
  rw [← belt_scale.2.2]
  ugrow [belt_scale.1.one_strict]

lemma belt_p : Ev (0 < belt) := .of_forall belt_pos

lemma belt_h [Sparse] (n : ℕ) : Ev (h ≤ belt ^ n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((1-a₀)*n)
  filter_upwards [Sparse.infinite (q := 400) (by decide) (by decide) k] with i hi
  rw [belt, ← Real.rpow_mul_natCast d_pos.le]
  exact Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    (hk.le.trans (Nat.cast_le.mpr hi))

section Grading
variable [Dial] [Paint]

def Packet.carrier (w : Packet) (o : Bool) : Bool → Family
  | false => w.cosine o
  | true => w.sine o

def faint : Raw →L[ℝ] Tcr × Frm TAlg :=
  (ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))

def Packet.blur (D : Deck) (b : Pattern) (A : ℝ → ℝ) [UIdx] (w : Packet)
    (p : Param) (θ : V 3) (u : ℝ) : ℝ :=
  w.signal D b p u θ - w.signal D b p u (-θ) -
    A u * Palette.mix palette p.val (θ 2 / belt)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slab size, charging `δ²` per derivative. -/
def Size (δ c : Hy ℝ) (y : Hy (Param → X → E)) : Prop :=
  ∀ (p : Hy Param) (x : Hy X), Ev (x ∈ slab) → ∀ k : ℕ, JetAt costs k (c*δ^(k + k)) (y p) x

structure Draft (D : Deck) (b : Pattern) (A : ℝ → ℝ) (l : Hy ℝ) (n : ℕ)
    (w : Hy Packet) : Prop where
  prepared : Ev (Packet.Prepared D b.U l w)
  wave (o : Bool) : Size l⁻¹ 1 (w.wave D l o)
  mixed : Size l⁻¹ l⁻¹ w.mixed
  linear (o : Bool) : Size l⁻¹ (belt^n) (fun p => ripple b.W (w.wave D l o p))
  residual : Size l⁻¹ (belt^n) (w.residual D b l)
  envelope (o t : Bool) : Size belt⁻¹ 1 (w.carrier o t)
  low (o t : Bool) : Size belt⁻¹ (l/belt^2) (fun p x => faint (w.carrier o t p x))
  blur (p : Hy Param) (θ : Hy (V 3)) (u : Hy ℝ) : Ev (rad θ = 1 ∧ u ∈ window b.U) →
    w.blur D b A p θ u ≲[costs] l/belt^2

private def limit (k : ℕ) (c : ℝ) (y : Param → X → E) :=
  ∀ p x, x ∈ slab → ContDiffAt ℝ k (y p) x ∧ jnorm k (y p) x ≤ |c|

private structure Ticket [UIdx] (D : Deck) (b : Pattern) (A : ℝ → ℝ)
    (k : ℕ) (l a : ℝ) (w : Packet) : Prop where
  pos : 0 < l ∧ 0 < a
  large : l ≤ belt ^ k
  weak : a ≤ l ^ k
  strong : h ≤ a ^ k
  prepared : Packet.Prepared D b.U l w
  wave (o : Bool) : limit k (l⁻¹ ^ (k + k + 2)) (w.wave D l o)
  mixed : limit k (l⁻¹ ^ (k + k + 2)) w.mixed
  linear (o : Bool) : limit k (a ^ 10) (fun p => ripple b.W (w.wave D l o p))
  residual : limit k (a ^ 10) (w.residual D b l)
  envelope (o t : Bool) : limit k (belt⁻¹ ^ (k + k + 1)) (w.carrier o t)
  low (o t : Bool) : limit k (√l) (fun p x => faint (w.carrier o t p x))
  blur (p : Param) (θ : V 3) (u : ℝ) : rad θ = 1 ∧ u ∈ window b.U →
    |w.blur D b A p θ u| ≤ |√l|

variable {δ c c' : Hy ℝ} {y : Hy (Param → X → E)} {k : ℕ}

omit [Paint] in
private lemma Size.limit (hy : Size δ c y) (s : c*δ^(k + k) ≺[costs] c') :
    Ev (limit k c' y) := by
  refine ev_forall.mpr fun p => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have h := hy p x hx k
  exact h.cd.and (by ugrow [h.bound, s])

omit [Request] [Design] [Scene] [Paint] in
private lemma claim {B : Budget} (s : c ≲[B] c')
    (hy : Ev (limit k c y)) {p : Hy Param} {x : Hy X} (hx : Ev (x ∈ slab)) :
    JetAt B k c' (y p) x :=
  .of_bound s.abs (filter_all _ => (¡hy) p x (¡hx))

variable {D : Deck} {b : Pattern} {A : ℝ → ℝ}

private lemma read {l a : Hy ℝ} {w : Hy Packet} (ct : Continuous A)
    (pos : 0 < ∫ u in 4.85 * b.U..5.8 * b.U, A u)
    (t : ∀ k : ℕ, Ev (Ticket D b A k l a w)) : Packet.Good D b l a A w := by
  have hp : Ev (0 < l ∧ 0 < a) := (t 0).mono fun h => h.pos
  obtain ⟨hl, short, en⟩ := gap belt_scale.1 hp.left (fun k => (t k).mono fun h => h.large)
  obtain ⟨ha, weak, _⟩ := gap hl hp.right (fun k => (t k).mono fun h => h.weak)
  have strong := (gap ha (.of_forall h_pos) (fun k => (t k).mono fun h => h.strong)).2.2
  have cover (o i : Bool) : Cover l (w.carrier o i) := by
    constructor
    · intro p x hx k
      have s := en.pow (k + k + 1); simp only [one_pow] at s
      exact claim s (filter_all _ => (¡(t k)).envelope o i) hx
    · intro p x hx k
      exact claim .rfl (filter_all _ => (¡(t k)).low o i) hx
  rw [belt_scale.2.1] at short
  have sw (k : ℕ) : l⁻¹ ^ (k + k + 2) ≲[Budget.poly 0 l⁻¹] 1 := by
    simpa only [one_pow] using hl.same_poly.1.pow (k + k + 2)
  exact {
    pos := hp
    short := short
    weak := weak
    strength := by ugrow [strong, hp]
    cont := ct
    integral_pos := pos
    prepared := filter_all _ => (¡(t 0)).prepared
    cosine := fun o => cover o false
    sine := fun o => cover o true
    mixed := fun _ _ hx k => claim (sw k) (filter_all _ => (¡(t k)).mixed) hx
    wave := fun o _ _ hx k => claim (sw k) (filter_all _ => (¡(t k)).wave o) hx
    linear := fun o _ _ hx k => claim .rfl (filter_all _ => (¡(t k)).linear o) hx
    residual := fun _ _ hx k => claim .rfl (filter_all _ => (¡(t k)).residual) hx
    signal := fun p θ u ht => .of_abs_le (filter_all _ => (¡(t 0)).blur p θ u (¡ht))
  }

private lemma issue {l a : Hy ℝ} {w : Hy Packet} {n : ℕ}
    (hw : Draft D b A l n w)
    (hp : Ev (0 < l ∧ 0 < a))
    (hl : l ≺[costs] 1)
    (large : Ev (l ≤ belt ^ k))
    (weak : Ev (a ≤ l ^ k))
    (strong : Ev (h ≤ a ^ k))
    (sm : l ≺[costs] (belt^2 * belt^(k + k))^2)
    (fine : belt^n ≺[costs] a^10 * l^(k + k)) :
    Ev (Ticket D b A k l a w) := by
  have pl : Ev (0 < l^(k + k)) := hp.mono fun e => pow_pos e.1 _
  have pb : Ev (0 < belt^(k + k)) := belt_p.mono fun e => pow_pos e _
  have mb : Ev (belt^(k + k) ≤ 1) := by
    filter_upwards [belt_p, show Ev (belt ≤ 1) by ugrow [belt_tiny]] with i e f
    exact pow_le_one₀ e.le f
  have s₁ : 1 * l⁻¹^(k + k) ≺[costs] l⁻¹^(k + k + 2) := by
    simp only [pow_add _ (k + k), inv_pow]
    ugrow [hl, hp, pl]
  have s₂ : l⁻¹ * l⁻¹^(k + k) ≺[costs] l⁻¹^(k + k + 2) := by
    simp only [pow_add _ (k + k), inv_pow]
    ugrow [hl, hp, pl]
  have s₃ : belt^n * l⁻¹^(k + k) ≺[costs] a^10 := by
    simp only [inv_pow]
    ugrow [fine, pl]
  have s₄ : 1 * belt⁻¹^(k + k) ≺[costs] belt⁻¹^(k + k + 1) := by
    simp only [pow_succ, inv_pow]
    ugrow [belt_tiny, belt_p, pb]
  have s₅ : l/belt^2 * belt⁻¹^(k + k) ≺[costs] √l := by
    simp only [inv_pow]
    ugrow [sm, hp]
  have s₆ : l/belt^2 ≺[costs] √l := by ugrow [sm, hp, pb, mb]
  have blur : Ev (∀ p θ u, rad θ = 1 ∧ u ∈ window b.U →
      |w.blur D b A p θ u| ≤ |√l|) := by
    refine ev_forall.mpr fun p => ev_forall.mpr fun θ =>
      ev_forall.mpr fun u => ev_imp.mpr fun ht => ?_
    ugrow [hw.blur p θ u ht, s₆]
  have wave : Ev (∀ o, limit k (l⁻¹^(k + k + 2)) (w.wave D l o)) :=
    eventually_all.mpr fun o => (hw.wave o).limit s₁
  have lin : Ev (∀ o, limit k (a^10) (fun p => ripple b.W (w.wave D l o p))) :=
    eventually_all.mpr fun o => (hw.linear o).limit s₃
  have env : Ev (∀ o t, limit k (belt⁻¹^(k + k + 1)) (w.carrier o t)) :=
    eventually_all.mpr fun o => eventually_all.mpr fun t => (hw.envelope o t).limit s₄
  have low : Ev (∀ o t, limit k (√l) (fun p x => faint (w.carrier o t p x))) :=
    eventually_all.mpr fun o => eventually_all.mpr fun t => (hw.low o t).limit s₅
  exact filter_all _ => ⟨¡hp,¡large,¡weak,¡strong,¡hw.prepared,¡wave,¡(hw.mixed.limit s₂),
    ¡lin,¡(hw.residual.limit s₃),¡env,¡low,¡blur⟩

omit [Dial] [Paint] in
lemma belt_pow {i j : ℕ} (hij : i < j) : belt^j ≺[costs] belt^i := by
  have he : Ev (belt^j ≤ belt^i * belt) := by
    filter_upwards [belt_p, show Ev (belt ≤ 1) by ugrow [belt_tiny]] with k p q
    rw [← pow_succ]
    exact pow_le_pow_of_le_one p.le q hij
  have pos (n : ℕ) : Ev (0 < belt ^ n) := .of_forall (pow_pos belt_pos _)
  ugrow [he, pos i, pos j, belt_tiny]

lemma grade [Sparse]
    (ct : Continuous A) (pos : 0 < ∫ u in 4.85*b.U..5.8*b.U, A u)
    (make : ∀ (l : Hy ℝ), Ev (0 < l) → l ≲ belt ^ 3 → ∀ n : ℕ,
      ∃ w : Hy Packet, Draft D b A l n w) :
    ∃ (l a : Hy ℝ) (w : Hy Packet), Packet.Good D b l a A w := by
  suffices ∃ z : Hy (ℝ × ℝ × Packet), ∀ k : ℕ, Ev (Ticket D b A k z.1 z.2.1 z.2.2) by
    obtain ⟨z, t⟩ := this
    exact ⟨z.1, z.2.1, z.2.2, read ct pos t⟩
  apply sat (fun k (z : ℝ × ℝ × Packet) => Ticket D b A k z.1 z.2.1 z.2.2)
  intro N
  let m := (2 + N + N)*2 + 1
  let n := m*(N*10+(N + N)) + 1
  let l : Hy ℝ := belt ^ m
  let a : Hy ℝ := l ^ N
  have hp : Ev (0 < l ∧ 0 < a) :=
    belt_p.mono fun p => ⟨pow_pos p _, pow_pos (pow_pos p _) _⟩
  have hl : l ≺[costs] 1 := by
    simpa only [l, pow_zero] using belt_pow (show 0 < m by unfold m; omega)
  have le (k : ℕ) (hk : k < m) : Ev (l ≤ belt^k) := by
    have q : l ≺[costs] belt^k := belt_pow hk
    ugrow [q, show Ev (0 < belt^k) from .of_forall (pow_pos belt_pos _)]
  obtain ⟨w, hw⟩ := make l hp.left (by ugrow [le 3 (by unfold m; omega), hp]) n
  suffices t : Ev (∀ k ≤ N, Ticket D b A k l a w) from t.mono fun u => ⟨(l, a, w), u⟩
  apply (eventually_all_finite (finite_Iic N)).mpr
  intro k hk
  change k ≤ N at hk
  apply issue hw hp hl (le k (by unfold m; omega))
  · filter_upwards [hp, show Ev (l ≤ 1) by ugrow [hl]] with i p q
    exact pow_le_pow_of_le_one p.1.le q hk
  · simpa only [a, l,← pow_mul] using belt_h (m*N*k)
  · simp only [l,← pow_add,← pow_mul]
    exact belt_pow (by unfold m; omega)
  · simp only [a, l,← pow_mul,← pow_add]
    apply belt_pow
    rw [mul_assoc, ← mul_add]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))

end Grading

/-! ## Profiles from the calibration -/

private lemma moderate {x : Hy ℝ}
    (h : ∀ q : ℝ, 0 < q → Ev (|x| ≤ d ^ (-q))) :
    x ≲[costs] 1 := by
  apply huge.bound_subpow_iff.mpr
  intro e he pe
  obtain ⟨q, eqn⟩ := std_zero_iff.mp he
  have pq : 0 < q := by
    obtain ⟨_, p, r⟩ := (pe.and eqn).exists
    rwa [r] at p
  filter_upwards [h q pq, eqn] with i v eq
  rwa [eq, Real.inv_rpow d_pos.le, ← Real.rpow_neg d_pos.le, abs_one, mul_one]

variable [Dial] [Paint] [PaintOK]

lemma reach :
    ∃ r : Hy ℝ, r ≲[costs] 1 ∧ Ev (∀ i, Short r (palette i)) := by
  let s : Hy (Set ℝ) := insert 0 {x | ∃ y i, x = |y| ∧ palette i y ≠ 0}
  have small (q : ℝ) (pq : 0 < q) : Ev (d ^ (-q) ∈ upperBounds s) := by
    filter_upwards [PaintOK.supp q pq] with _ h
    rintro _ (rfl | ⟨y, i, rfl, e⟩)
    · exact Real.rpow_nonneg d_pos.le _
    exact le_of_not_gt fun g => e (h _ _ g.le)
  have mild : sSup s ≲[costs] 1 := by
    apply moderate
    intro q pq
    filter_upwards [small q pq] with _ b
    have p : 0 ≤ sSup s := le_csSup ⟨_, b⟩ (.inl rfl)
    rw [abs_of_nonneg p]
    exact csSup_le ⟨0,.inl rfl⟩ b
  refine ⟨sSup s + 1, by ugrow [mild], ?_⟩
  filter_upwards [small 1 zero_lt_one] with _ b
  intro i
  refine ⟨add_pos_of_nonneg_of_pos (le_csSup ⟨_, b⟩ (.inl rfl)) zero_lt_one, fun t h => ?_⟩
  rw [add_sub_cancel_right] at h
  by_contra v
  exact h.not_ge (le_csSup ⟨_, b⟩ (.inr ⟨t, i, rfl, v⟩))

lemma profile (i : Fin Dial.size) : Profile costs true 1 (palette i) where
  smooth := filter_all _ => ((¡PaintOK.smooth) i).1
  bound n t := moderate fun q pq => filter_all _ => (¡(PaintOK.tame q pq n)) i t
  flat := by simp
  compact _ := by
    obtain ⟨r, p, e⟩ := reach
    refine ⟨r, p, filter_all _ => (¡e) i, fun n => ?_⟩
    filter_upwards [e, PaintOK.vanish n] with _ g v
    have h := g i
    have p := h.1
    rw [moment, intervalIntegral.integral_of_le (by linarith only [p]),
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero _, v i]
    intro x hx
    rw [h.2 _ ?_, mul_zero]
    by_contra! t
    obtain ⟨a, b⟩ := abs_le.mp t
    exact hx ⟨by linarith only [a], by linarith only [b]⟩

lemma odd_mix : Ev (∀ p : Dial.V, Function.Odd (Palette.mix palette p)) := by
  filter_upwards [PaintOK.smooth] with _ h
  intro p t
  unfold Palette.mix
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).2 _, mul_neg]

lemma mix_support {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ p : Dial.V, ∀ t : ℝ, ε < |t| → Palette.mix palette p (t / belt) = 0) := by
  obtain ⟨r, c, e⟩ := reach
  have h : Ev (r * belt ≤ ε) := by
    ugrow [c, belt_tiny, show Ev (0 < ε) from .of_forall hε, Bound.const ε⁻¹]
  filter_upwards [e, h] with _ g a
  intro p t ht
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((g i).2 _ ?_)
  rw [abs_div, abs_of_pos belt_pos]
  exact (sub_lt_self _ zero_lt_one).trans ((lt_div_iff₀ belt_pos).mpr (a.trans_lt ht))

end

variable [Dial]

/-! ## Paying for initial polarizations -/

namespace Engine
variable {P : Loom} (W : Engine P) {o : Bool} {q : X → Pol}

/-- Eligible initial carrier amplitude. -/
def Pulse (o : Bool) (j : Hy (Sheet Pol)) :=
  ∃ v : Hy (Sheet Pol), Shape P (first o) P.l v ∧
    Agree P (fun i => W.adv (v i)) 0 ∧ Spin P (first o) v (P.l • j)

private lemma pulse₀ (room : Room P q) (adv : ∀ x ∈ P.patch, W.adv q x = 0)
    {f : Hy (ℝ → ℝ)} (hf : Profile P.B o 1 f) {g : Param → ℝ} (hg : Continuous g) :
    W.Pulse o (fun c x =>
      (Real.cos (P.S c x) * (g c.p * f (P.T c x))) • q x) := by
  let t : Hy (ℝ → ℝ) := fun u => P.l * f u
  have ht : Profile P.B o P.l t := by simpa only [mul_one] using hf.mul P.l
  refine ⟨atom P (first o) t g (-(Real.pi/2)) q, .single _ ht hg room, ?_, ?_⟩
  · filter_upwards [ht.smooth] with _ h
    intro c x hx
    rw [adv_atom W hx h _ _ _ _ (room.smooth hx), atom, adv x hx, smul_zero]
    rfl
  · refine Spin.congr_right (spin_s _ _ _ _ one_ne_zero) (.of_forall ?_)
    intro i c x _
    simp only [atom, weight, first, t, one_mul, neg_add_cancel, add_zero, Pi.smul_apply, smul_smul]
    rw [mul_left_comm _ P.l, mul_assoc P.l, mul_assoc, mul_comm (f _)]

private lemma pulse_zero : W.Pulse o 0 := by
  refine ⟨0, .zero, .of_forall (fun _ _ _ => W.adv_zero), .of_forall ?_⟩
  intro i c x _ v
  change HasDerivAt (fun _ => (0 : Pol)) (P.l • 0) v
  rw [smul_zero]
  exact hasDerivAt_const v (0 : Pol)

private lemma pulse_add {j k : Hy (Sheet Pol)} (h : W.Pulse o j) (g : W.Pulse o k) :
    W.Pulse o (j + k) := by
  obtain ⟨v, y, a, b⟩ := h
  obtain ⟨u, z, d, e⟩ := g
  refine ⟨_, y.add z,?_, by simp only [smul_add]; exact b.add e⟩
  filter_upwards [a, d, y.smooth, z.smooth] with _ a d y z
  intro c x hx
  rw [Pi.add_apply, W.adv_add (y _ _ hx) (z _ _ hx), a c x hx, d c x hx]
  exact zero_add _

variable [Request] [Design] [Scene] [Paint] [PaintOK]

def color [UIdx] (o : Bool) (p : Param) (t : ℝ) : ℝ :=
  if o then Palette.mix palette p.val t else 1

lemma pulse (room : Room P q) (adv : ∀ x ∈ P.patch, W.adv q x = 0)
    (cost : P.B = costs) (o : Bool) :
    W.Pulse o (fun c x => (Real.cos (P.S c x) * color o c.p (P.T c x)) • q x) := by
  cases o
  · simpa only [color, Bool.false_eq_true, ↓reduceIte, mul_one] using
      W.pulse₀ room adv Profile.one (continuous_const (y := 1))
  simp only [color, ↓reduceIte, Palette.mix]
  generalize (Finset.univ : Finset (Fin Dial.size)) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, mul_zero, zero_smul]
    exact W.pulse_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, mul_add, add_smul]
    have a : Profile P.B true 1 (palette i) := by rw [cost]; exact profile i
    have b : Continuous (fun p : Param => p.val i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have h := W.pulse_add (W.pulse₀ room adv a b) ih
    exact h

end Engine

/-! ## Cost of tracing a shape -/

section
omit [Dial]
variable {B : Budget} {c d : Hy ℝ}

private lemma iterate_price {f : Hy (ℝ → ℝ)}
    (hf : Ev (ContDiff ℝ ∞ f)) (bh : ∀ k : ℕ, ∀ t : Hy ℝ, iteratedDeriv k f t ≲[B] c)
    (t : Hy ℝ) (k : ℕ) : JetAt B k c f t := by
  refine JetAt.of_iter (hf.mono fun h => (h.of_le (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt) fun i hi => ?_
  obtain ⟨j, _, hj⟩ := (finite_Iic k).isCompact.exists_near hi
  have e : Ev (i = j) := hj.ev (p := (· = j)) (by simp)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have eqn : Ev (iteratedDeriv i f t = iteratedDeriv j f t) := by
    filter_upwards [e] with _ eq
    rw [eq]
  ugrow [eqn, bh j t]

private lemma compose {u : Hy (X → ℝ)} {x : Hy X} {k : ℕ} {g : Hy (ℝ → ℝ)}
    (hu : JetAt B k d u x) (big : 1 ≲[B] d) (hg : JetAt B k c g (u x)) :
    JetAt B k (c*d^k) (fun y => g (u y)) x := by
  have hm : (max 1 (jnorm k u x))^k ≲[B] d^k :=
    Budget.Bound.pow (big.max hu.bound) k
  refine JetAt.of_bound (B := (↑k.factorial : ℝ) * jnorm k g (u x) *
    max 1 (jnorm k u x) ^ k) (by ugrow [hm, hg.bound]) ?_
  filter_upwards [hu.cd, hg.cd] with _ hu hg
  exact ⟨hg.comp _ hu, jnorm_comp hg hu⟩

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P : Loom) (τ : Option ℝ)

/-- Trace clock: `none` reads waves, `some` reads envelopes. -/
def Loom.shift [UIdx] (x : X) :=
  τ.elim 0 (fun r => r - P.u x/P.l)

def Loom.trace [UIdx] (y : Sheet E) (p : Param) (x : X) : E :=
  y ⟨p, P.shift τ x, 0⟩ x

def Loom.rate [UIdx] :=
  τ.elim P.l⁻¹ (fun _ => P.r⁻¹)

private def Loom.clock [UIdx] (x : X) := P.u x / P.l + P.shift τ x

omit [Dial] in
private lemma Loom.rates :
    1 ≲[P.B] P.rate τ ∧ P.r⁻¹ ≲[P.B] P.rate τ := by
  cases τ <;> simp only [rate, Option.elim] <;>
    constructor <;> ugrow [P.pos, P.short, P.narrow]

variable {P} {m : Mode} {y : Hy (Sheet E)} {b : Hy ℝ}
  {a : X} {x : Hy X}

omit [Dial] in
private lemma price_cos (c φ : ℝ)
    (hx : a ∈ P.patch) (xn : Near (𝓝 a) x) (k : ℕ) :
    JetAt P.B k (1 * P.rate τ ^ k)
      (fun t => Real.cos (c * P.clock τ t + φ)) x := by
  have big := (P.rates τ).1
  have h : JetAt P.B k (P.rate τ) (P.clock τ) x := by
    unfold Loom.clock
    cases τ with
    | some s =>
      simp only [Loom.shift, Option.elim, add_sub_cancel]
      exact JetAt.const ((Budget.Bound.const _).trans big)
    | none =>
      simp only [Loom.shift, Option.elim, add_zero, div_eq_inv_mul]
      have hu := (AllJetAt.of_near (b := P.B) (P.smooth_u hx) xn) k
      have v := hu.const_smul (show P.l⁻¹ ≲[P.B] P.l⁻¹ from .rfl)
      simp only [mul_one] at v
      exact v
  have g := h.const_smul (.const c)
  simp only [one_mul, smul_eq_mul] at g
  exact compose (g.add (JetAt.const ((Budget.Bound.const _).trans big))) big
    (iterate_price (.of_forall Real.contDiff_cos)
      (fun k t => .of_abs_le (.of_forall (by rw [abs_one]; exact Real.abs_iteratedDeriv_cos_le_one k t))) _ _)

lemma Shape.price (h : Shape P m b (@y))
    (p : Hy Param) (hx : a ∈ P.patch) (xn : Near (𝓝 a) x) (k : ℕ) :
    JetAt P.B k (b * P.rate τ ^ (k + k)) (P.trace τ y p) x := by
  induction h with
  | add _ _ a b => exact a.add b
  | congr _ he v =>
    apply v.congr
    filter_upwards [he, xn.open P.open_patch hx] with _ h hm
    filter_upwards [P.open_patch.eventually_mem hm] using fun _ ht => (h _ _ ht).symm
  | @single f g φ q hf hg hq =>
    have T : JetAt P.B k (P.rate τ) (fun x => P.z x / P.r + 0) x := by
      simp only [add_zero, div_eq_inv_mul]
      have u := (AllJetAt.of_near (b := P.B) (P.smooth_z hx) xn k).const_smul (P.rates τ).2
      simp only [mul_one] at u
      exact u
    have gp : ‖g p‖ ≲[P.B] 1 := by
      let := compact_param
      obtain ⟨w, n⟩ := exists_near_of_compactSpace p
      obtain ⟨C, _, e⟩ := (n.map_nhds hg.continuousAt).bounded
      ugrow [e, Bound.const C]
    have j := (price_cos τ m.m φ hx xn k).mul
      (compose T (P.rates τ).1 (iterate_price hf.smooth hf.bound _ k)) (.const _)
    have kq := AllJetAt.of_near (b := P.B) (hq.smooth hx) xn k
    exact ((j.mul (JetAt.const gp) (.const _)).smul kq (.const _)).mono
      (by simp only [pow_add]; ugrow [])

lemma Shape.on_patch (h : Shape P m b (@y)) :
    Ev (Runs (P.trace τ y) P.patch) := by
  have pp : ∀ᶠ x in 𝓝ˢ P.patch, x ∈ P.patch := P.open_patch.mem_nhdsSet.mpr le_rfl
  induction h with
  | add _ _ a b => exact filter_all _ => (¡a).add (¡b)
  | congr _ he ih =>
    exact filter_all _ => (¡ih).congr (pp.mono fun _ hx _ => (¡he) _ _ hx)
  | @single f g φ q hf hg hq =>
    filter_upwards [hf.smooth] with _ hf
    let u := fun x => Real.cos (m.m * P.clock τ x + φ) * f (P.z x/P.r + 0)
    have s : ∀ᶠ x in 𝓝ˢ P.patch, Smooth u x := by
      refine pp.mono fun x hx => ?_
      have h := (P.smooth_u hx).div_const P.l
      have hs : Smooth (P.shift τ) x := by
        cases τ
        · exact contDiffAt_const
        · exact contDiffAt_const.sub h
      exact (((contDiffAt_const.mul (h.add hs)).add contDiffAt_const).cos).mul
        (hf.contDiffAt.comp x (((P.smooth_z hx).div_const P.r).add contDiffAt_const))
    exact ((runs_const s).smul (runs_param hg)).smul
      (runs_const (pp.mono fun _ hx => hq.smooth hx))

omit [Dial] in
private lemma trig (a b : ℝ) :
    Real.cos (a + b) = Real.cos a * Real.cos b +
      Real.sin a * Real.cos (Real.pi/2 + b) := by
  rw [Real.cos_add, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_mul, one_mul, zero_sub, mul_neg, sub_eq_add_neg]

lemma Shape.split {o} (h : Shape P (first o) b (@y)) :
    Ev (∀ x ∈ P.patch, ∀ p,
      P.trace none y p x =
      Real.cos (P.u x/P.l) • P.trace (some 0) y p x +
      Real.sin (P.u x/P.l) • P.trace (some (Real.pi/2)) y p x) := by
  induction h with
  | add _ _ a b =>
    filter_upwards [a, b] with _ a b
    intro x hx p
    unfold Loom.trace at *
    simp only [Pi.add_apply, smul_add]
    rw [a _ hx, b _ hx]
    exact add_add_add_comm ..
  | congr _ he ih =>
    filter_upwards [he, ih] with _ he ih
    intro x hx p
    unfold Loom.trace
    rw [← he _ _ hx,← he _ _ hx,← he _ _ hx]
    exact ih x hx p
  | single =>
    refine .of_forall ?_
    intro i x _ p
    simp only [Loom.trace, Loom.shift, Option.elim, atom, weight, first, Loom.S, Loom.T,
      one_mul, add_zero, add_sub_cancel, zero_add, smul_smul]
    rw [trig]
    simp only [add_mul, add_smul, mul_assoc]

/-! ## Extending off patch -/

structure Traces (P : Loom) (b : Hy ℝ) (y : Hy (Sheet E)) : Prop where
  runs (τ : Option ℝ) : Ev (Runs (P.trace τ y) P.patch)
  silent : Ev (∀ c x, x ∈ P.off → y c x = 0)
  price (τ : Option ℝ) (p : Hy Param) {a : X} {x : Hy X} : a ∈ P.patch → Near (𝓝 a) x → ∀ k : ℕ,
    JetAt P.B k (b * P.rate τ ^ (k + k)) (P.trace τ y p) x

lemma Shape.traces (h : Shape P m b y) : Traces P b y :=
  ⟨fun τ => h.on_patch τ,
    filter_all _ => fun c _ hx => ((¡h.room) c).silent hx,
    fun τ p => h.price τ p⟩

lemma Traces.add {z : Hy (Sheet E)} (h : Traces P b y) (g : Traces P b z) :
    Traces P b (y + z) where
  runs τ := filter_all _ => (¡(h.runs τ)).add (¡(g.runs τ))
  silent := by
    filter_upwards [h.silent, g.silent] with _ h g
    intro c x hx
    rw [Pi.add_apply, Pi.add_apply, h _ _ hx, g _ _ hx, add_zero]
  price τ p _ _ ha xn k := (h.price τ p ha xn k).add (g.price τ p ha xn k)

/-- Exterior of packet support. -/
def Loom.free (P : Loom) := interior (P.patchᶜ ∪ P.off)

omit [Dial] in
lemma Loom.open_free (P : Loom) : IsOpen P.free := isOpen_interior

structure Through (D : Deck) (U : ℝ) (P : Loom) : Prop where
  slab : SmoothBranching.ADS.Seed.slab ⊆ P.patch ∪ P.free
  off : ∀ x ∈ P.patch, ¬gate D U x → x ∈ P.off

/-- Correspondence through the slab. -/
structure Writes (P : Loom) (τ : Option ℝ) (y : Hy (Sheet E)) (z : Hy (Param → X → E)) :
    Prop where
  patch : Ev (∀ x ∈ P.patch, ∀ p, z p x = P.trace τ y p x)
  free : Ev (∀ x ∈ P.free, ∀ p, z p x = 0)

open Classical in
def Loom.write (P : Loom) (τ : Option ℝ) [UIdx] (y : Sheet E) (p : Param) (x : X) :=
  if x ∈ P.patch then P.trace τ y p x else 0

lemma Traces.writes (h : Traces P b y) : Writes P τ y (P.write τ y) where
  patch := .of_forall fun _ hx _ => ite_eq_left hx
  free := by
    filter_upwards [h.silent] with _ h
    intro x hx p
    by_cases hp : x ∈ P.patch
    · rw [Loom.write, ite_eq_left hp]
      exact h _ _ ((interior_subset hx).resolve_left (fun v => v hp))
    exact ite_eq_right hp

variable {τ} {D : Deck} {U : ℝ}

omit [Dial] in
lemma Through.near (h : Through D U P) : ∀ᶠ x in 𝓝ˢ Seed.slab, x ∈ P.patch ∨ x ∈ P.free :=
  (P.open_patch.union P.open_free).mem_nhdsSet.mpr h.slab

lemma Writes.narrow (h : Through D U P) {y : Hy (Sheet Raw)} {z : Hy Family}
    (w : Writes P τ y z) (t : Traces P b y) : Ev (Narrow D U z) := by
  filter_upwards [t.runs τ, t.silent, w.patch, w.free] with _ run silent patch free
  have left : Runs z P.patch := run.congr
    ((show ∀ᶠ x in 𝓝ˢ P.patch, x ∈ P.patch from P.open_patch.mem_nhdsSet.mpr le_rfl).mono
      fun _ hx p => (patch _ hx p).symm)
  have right : Runs z P.free :=
    (runs_param (continuous_const (y := (0 : Raw)))).congr
      ((show ∀ᶠ x in 𝓝ˢ P.free, x ∈ P.free from P.open_free.mem_nhdsSet.mpr le_rfl).mono
        fun _ hx p => (free _ hx p).symm)
  refine ⟨Runs.mono (Eventually.union left right) h.slab, h.near.mono ?_⟩
  rintro x (hx|hx) hg p
  · rw [patch x hx p]
    exact silent _ _ (h.off x hx hg)
  exact free x hx p

variable [Request] [Design] [Scene]

lemma Writes.size [SlabAPI] {z : Hy (Param → X → E)} (h : Through D U P)
    (c : P.B = costs) (w : Writes P τ y z) (t : Traces P b y) :
    Size (P.rate τ) b z := by
  intro p x hx k
  rw [← c]
  obtain ⟨a, ha, near⟩ := SlabAPI.compact_slab.exists_near hx
  rcases h.slab ha with g|g
  · apply (t.price τ p g near k).congr
    filter_upwards [w.patch, near.open P.open_patch g] with _ e gx
    exact (P.open_patch.eventually_mem gx).mono fun _ v => e _ v p
  · apply JetAt.zero.congr
    filter_upwards [w.free, near.open P.open_free g] with _ e gx
    exact (P.open_free.eventually_mem gx).mono fun _ v => e _ v p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe
