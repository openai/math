module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Seed

/-!
# Two sign tests on point-trap states

After the spectral results, we need to know definite signs associated
with the particle states. This file gives:

1. Response to vertical forcing, and the sign of its stress.
2. Radial pulsations, and positivity of a quartic average built
   from origin traces (see `flash_positive` below). We include also
   a frequency estimate for the pulsations in an interaction.

# Response of the outer states

In the reflecting-strip proof, one arranges for a stress
cancellation by giving two kinds of outer members the right
weights. We show the limiting responses indeed have opposite
nonzero stress. Spectrum, gap and certificates are from
`Seed` and `Score`.

Sign test idea: the relevant signed pairing with `step` is
bounded, and applied between u and vertical·u has a definite
lower bound from regular test functions **without any step**
in their pairing with u (a weighted Cauchy–Schwarz). Thus we try
to make the stress approximate a multiple of this pairing on the
outer state. More precisely, we put the derivative contribution to
stress in commutator form, then exploit the freedom to add a spatial
multiplier to the oscillator number there; after this change we can
drop a small term, thanks to nearness of the state to a squeezed
oscillator mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage

variable {u v : Orbital} {o : Bool}

/-! ## Explicit Sobolev bounds for position and derivative -/

theorem push_y (u) : push false u = yOp 1 u := by
  funext y
  simp only [push, Pi.smul_apply, sign_false, one_smul, Pi.add_apply, Pi.sub_apply,
    create0, create1, annih0, annih1, conj_z, yOp, KC.smul_def]
  rw [z]
  push_cast
  karith

theorem push_X (u) : push true u = (-KC.I) • pOp 1 u := by
  funext y
  simp only [push, Pi.smul_apply, sign_true, neg_one_smul, Pi.add_apply, Pi.sub_apply,
    create0, create1, annih0, annih1, Pi.neg_apply, dz, dzb, Dy, pOp, KC.smul_def, smul_eq_mul]
  push_cast
  rw [← mul_assoc, neg_mul_neg, ←sq, KC.I_sq]
  karith

variable [Stage]

theorem W_W (h : SoftZ u) (j l) : sobOp j (sobOp l u) = sobOp (l+j) u :=
  cf_ext (soft_W _ (soft_W _ h)) (soft_W _ h) fun p q _ _ => by
    rw [cf_W _ (soft_W _ h), cf_W _ h, cf_W _ h, smul_smul, liftWeight, liftWeight, liftWeight,
      ← pow_add, Nat.add_comm]

theorem sob_W (h : SoftZ u) (j l) : sob j (sobOp l u) = sob (l+j) u := by
  rw [sob, W_W h, sob]

theorem ladder_diag (h : SoftZ u) (g : SoftZ v)
    (r : ∀ p q, Occ p → Occ q → ∃ a : K, a ≤ 1+(p+q) ∧ cf v p q = a • cf u p q) :
    (kip2 u v).re ≤ sob 1 u ^ 2 := by
  rw [sob, ← kip_re (soft_W 1 h)]
  refine form_le h g (soft_W 1 h) (soft_W 1 h) fun p q hp hq => ?_
  obtain ⟨a, l, e⟩ := r p q hp hq
  rw [e, conj_prod_smul, conj_prod, conj_prod, cf_W 1 h, abs_smul, mul_pow, sq_abs,
    liftWeight, pow_one, K.sq_sqrt (by karith [hp.nn, hq.nn])]
  exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

theorem norm_raise (h : SoftZ u) :
    knorm2 (kCreate U 0 u) ≤ sob 1 u := by
  have c := softZ_kCreate U 0 h
  apply le_of_sq_le_sq _ (sob_nonneg ..)
  rw [← kip_re c, kip2_kCreate U 0 h c]
  refine ladder_diag h (softZ_kAnnih U 0 c) fun p q hp hq =>
    ⟨p+1, by karith [hq.nn], ?_⟩
  rw [cf_annih0 c, cf_create0 h, add_sub_cancel_right, smul_smul, ←sq, K.sq_sqrt (by karith [hp.nn])]

theorem norm_lower (h : SoftZ u) :
    knorm2 (kAnnih U 0 u) ≤ sob 1 u := by
  have c := softZ_kAnnih U 0 h
  apply le_of_sq_le_sq _ (sob_nonneg ..)
  rw [← kip_re c, kip2_kAnnih U 0 h c]
  refine ladder_diag h (softZ_kCreate U 0 c) fun p q hp hq =>
    ⟨p, by karith [hq.nn], ?_⟩
  rw [cf_create0 c, cf_annih0 h, sub_add_cancel, smul_smul, ←sq, K.sq_sqrt hp.nn]

theorem sob_M (h : SoftZ u) (j) : sob j (M u) = sob j u := sob_orth h orth_mirror j

theorem sob_raise (h : SoftZ u) (j) (i) :
    sob j (kCreate U i u) ≤ 2^j * sob (j+1) u := by
  suffices r : ∀ {u : Orbital}, SoftZ u → sob j (kCreate U 0 u) ≤ 2^j * sob (j+1) u by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact r h
    · rw [← Score.M_raise h, sob_M (softZ_kCreate U 0 (soft_M h)), ←sob_M h]
      exact r (soft_M h)
  intro u s
  have w := soft_W j s
  rw [← sob_W s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_raise w) (by positivity))
  rw [← abs_of_pos (show (0:K) < 2^j by positivity), ← knorm2_smulK]
  refine cf_compare (soft_W _ (softZ_kCreate _ _ s)) (soft_real _ (softZ_kCreate _ _ w))
    fun p q hp hq => ?_
  rw [cf_W _ (softZ_kCreate _ _ s), cf_create0 s, cf_real, cf_create0 w, cf_W j s]
  rcases eq_or_ne (cf u (p-1) q) 0 with z|ne
  · simp [z]
  rw [smul_comm (K.sqrt p) (liftWeight ..), ← mul_smul (2^j:K), abs_smul, abs_smul (_*_),
    abs_of_nonneg (wt_nonneg ..), abs_of_nonneg (mul_nonneg (by positivity) (wt_nonneg ..))]
  have l := wt_succ j _ (add_nonneg (valid_cf ne).1.nn hq.nn)
  rw [add_zero] at l
  exact mul_le_mul_of_nonneg_right ((wt_mono j (by karith)).trans l) (KC.abs_nonneg _)

theorem sob_lower (h : SoftZ u) (j) (i) :
    sob j (kAnnih U i u) ≤ sob (j+1) u := by
  suffices r : ∀ {u : Orbital}, SoftZ u → sob j (kAnnih U 0 u) ≤ sob (j+1) u by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact r h
    · rw [← Score.M_lower h, sob_M (softZ_kAnnih U 0 (soft_M h)), ←sob_M h]
      exact r (soft_M h)
  intro u s
  have w := soft_W j s
  rw [← sob_W s]
  refine le_trans ?_ (norm_lower w)
  refine cf_compare (soft_W _ (softZ_kAnnih _ _ s)) (softZ_kAnnih _ _ w) fun p q _ _ => ?_
  rw [cf_W _ (softZ_kAnnih _ _ s), cf_annih0 s, cf_annih0 w, cf_W j s,
    smul_comm (K.sqrt _) (liftWeight ..), abs_smul, abs_smul _ (K.sqrt _ • _),
    abs_of_nonneg (wt_nonneg ..), abs_of_nonneg (wt_nonneg ..)]
  exact mul_le_mul_of_nonneg_right (wt_mono j (by karith)) (KC.abs_nonneg _)

theorem sob_push (s : SoftZ u) (d j) :
    sob j (push d u) ≤ (2^j + 1) * sob (j+1) u := by
  let c i := softZ_kCreate U i s
  let a i := softZ_kAnnih U i s
  have t := sob_add_le (soft_sub (c 0) (c 1)) (soft_real (sign d) (soft_sub (a 0) (a 1))) j
  rw [sob_smulK, show |sign d| = 1 by cases d <;> simp] at t
  rw [push, sob_smulK, abs_of_pos (by positivity)]
  karith [t, sob_sub (c 0) (c 1) j, sob_sub (a 0) (a 1) j,
    sob_raise s j 0, sob_raise s j 1, sob_lower s j 0, sob_lower s j 1]

theorem soft_Zop (s : SoftZ u) : SoftZ (Zop u) := by
  rw [Zop_eq]; exact soft_sub (softZ_kCreate _ _ s) (softZ_kAnnih _ _ s)

theorem soft_Zbar (s : SoftZ u) : SoftZ (Zbar u) := by
  rw [Zbar_eq]; exact soft_sub (softZ_kAnnih _ _ s) (softZ_kCreate _ _ s)

theorem soft_pen (s : SoftZ u) (a) : SoftZ (pen a u) :=
  soft_sub (soft_sub (soft_bulk s) (soft_real _ s)) (soft_real _ (soft_Zbar (soft_Zop s)))

theorem sob_Zop (s : SoftZ u) (j) :
    sob j (Zop u) ≤ (2^j + 1) * sob (j+1) u := by
  rw [Zop_eq]
  karith [sob_sub (softZ_kCreate U 0 s) (softZ_kAnnih U 1 s) j, sob_raise s j 0, sob_lower s j 1]

theorem sob_Zbar (s : SoftZ u) (j) :
    sob j (Zbar u) ≤ (2^j + 1) * sob (j+1) u := by
  rw [Zbar_eq]
  karith [sob_sub (softZ_kAnnih U 0 s) (softZ_kCreate U 1 s) j, sob_raise s j 1, sob_lower s j 0]

omit [Stage] in
theorem charge_le (o) : |(charge o : K)| ≤ 1 := by cases o <;> norm_num [charge]

theorem pen_bound (s : SoftZ u) (o) :
    knorm2 (pen (charge o) u) ≤ 5 * sob 2 u := by
  have w := soft_Zop s
  have t := sob_Zbar w 0
  rw [sob_zero (soft_Zbar w), zero_add] at t
  refine (triangle_sub (soft_sub (soft_bulk s) (soft_real _ s)) (soft_real _ (soft_Zbar w))).trans ?_
  have f := triangle_sub (soft_bulk s) (soft_real (charge o) s)
  rw [knorm2_smulK] at f
  rw [knorm2_smulK, abs_of_pos (by norm_num)]
  rw [show knorm2 (bulk u) = sob 2 u from rfl] at f
  have g : sob 1 (Zop u) ≤ (2^1+1) * sob 2 u := sob_Zop s 1
  karith [t, g, f, mul_le_mul_of_nonneg_right (charge_le o) (knorm2_nonneg u), norm_sob s 2, sob_nonneg 2 u]

theorem Regular.push (r : Regular u) (d) : Regular (push d u) :=
  ⟨soft_push _ r.soft, fun j =>
    have b : (2:K)^j + 1 ≲ₖ 1 := by
      simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) (2^j + 1)
    (KBound.of_le (sob_nonneg ..) (sob_push r.soft d j)).trans (b.mul_left (r.sob _))⟩

theorem bulk_eq (s : SoftZ u) : bulk u = u + kNumber u :=
  cf_ext (soft_bulk s) (soft_add s s.kNumber) fun p q hp hq => by
    rw [bulk, cf_W _ s, wt_two (add_nonneg hp.nn hq.nn), cf_add, cf_number s, add_smul, one_smul]

theorem bulk_sub (s : SoftZ u) (t : SoftZ v) : bulk (u-v) = bulk u - bulk v :=
  cf_ext (soft_bulk (soft_sub s t)) (soft_sub (soft_bulk s) (soft_bulk t)) fun p q _ _ => by
    rw [bulk, cf_W _ (soft_sub s t), cf_sub, cf_sub, cf_W _ s, cf_W _ t, smul_sub]

theorem bulk_smul (s : SoftZ u) (c : KC) : bulk (c • u) = c • bulk u :=
  cf_ext (soft_bulk (soft_smul _ s)) (soft_smul _ (soft_bulk s)) fun p q _ _ => by
    rw [bulk, cf_W _ (soft_smul _ s), cf_smul, cf_smul, cf_W _ s, KC.smul_def, KC.smul_def,
      mul_left_comm]

omit [Stage] in
theorem pen_apply (a u y) :
    pen a u y = bulk u y - (a + 0.42 * pairZ y y) • u y := by
  rw [pen, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, ← rings, rings_apply,
    smul_smul, add_smul, sub_add_eq_sub_sub]

theorem pen_sub (s : SoftZ u) (t : SoftZ v) (a) : pen a (u-v) = pen a u - pen a v := by
  funext y
  rw [pen_apply, bulk_sub s t, Pi.sub_apply, Pi.sub_apply, smul_sub, Pi.sub_apply,
    pen_apply, pen_apply, sub_sub_sub_comm]

theorem pen_smul (s : SoftZ u) (c : KC) (a) : pen a (c • u) = c • pen a u := by
  funext y
  rw [pen_apply, bulk_smul s, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    pen_apply, smul_sub, smul_comm _ c]

theorem push_sub (s : SoftZ u) (t : SoftZ v) (d) : push d (u-v) = push d u - push d v :=
  cf_ext (soft_push _ (soft_sub s t)) (soft_sub (soft_push _ s) (soft_push _ t))
    fun p q _ _ => by
      rw [cf_push (soft_sub s t), cf_sub (u := push d u), cf_push s, cf_push t]
      simp only [cf_sub, KC.smul_def]
      karith

theorem push_smul (s : SoftZ u) (c : KC) (d) : push d (c • u) = c • push d u :=
  cf_ext (soft_push _ (soft_smul _ s)) (soft_smul _ (soft_push _ s))
    fun p q _ _ => by
      rw [cf_smul, cf_push s, cf_push (soft_smul _ s)]
      simp only [cf_smul, KC.smul_def]
      karith

/-! ## The opposite-parity resolvent -/

/-- Off the resonance. -/
def Spare (o : Bool) (u : Orbital) := ∀ a : Spoke, a.e = (pick o).e → cue u a = 0

theorem near_seed (o) (a : Spoke) (l : |a.E - (pick o).E| < 0.003) :
    a.e = (pick o).e ∧ a.m = o.toNat := by
  rcases eq_or_ne a (pick o) with rfl|n
  · exact ⟨rfl, pick_m _⟩
  cases o
  · exfalso; karith [gap_g a n, (abs_lt.mp l).2]
  have k : a = twin := by_contra fun ne => (gap_cart a n ne).not_gt l
  subst a
  exact ⟨rfl, twin_m⟩

theorem at_seed (a : Spoke) (e : a.e = (pick o).e) : Sector o.toNat a.state := by
  rw [← (near_seed o a (by rw [Spoke.E, Spoke.E, e, sub_self, abs_zero]; positivity)).2]
  exact a.sector

theorem Avoid.spare (h : Avoid o.toNat u) (s : SoftZ u) : Spare o u :=
  fun a e => by_contra fun ne =>
    let ⟨p, q, f, g⟩ := overlap a.soft s ne
    h _ _ g (at_seed a e p q f)

theorem Mirror.spare (h : Mirror (!o) u) (s : SoftZ u) : Spare o u :=
  (h.reverse.avoid s).spare s

namespace Spare

theorem bound (h : Spare o u) (s : SoftZ u) :
    0.003 * knorm2 u ≤ knorm2 (residual (pick o).E u) :=
  resolvent s ((pick o).limited.add (finite_dec ..)) fun a ne =>
    le_of_not_gt fun l => ne (h a (near_seed o a l).1)

theorem sub (h : Spare o u) (k : Spare o v) : Spare o (u-v) :=
  fun a e => by rw [cue_sub, h a e, k a e, sub_self]

theorem smul (h : Spare o u) (c : KC) : Spare o (c • u) :=
  fun a e => by rw [cue, kip2_smul_right, ←cue, h a e, mul_zero]

theorem real (h : Spare o u) (c : K) : Spare o (c • u) :=
  fun a e => by rw [cue_real, h a e, smul_zero]

theorem ext (h : Spare o u) (k : Spare o v) (s : SoftZ u) (t : SoftZ v)
    (e : residual (pick o).E u = residual (pick o).E v) : u = v := by
  by_contra n
  have r := (h.sub k).bound (soft_sub s t)
  rw [(jac_residual _).map_sub s t, e, sub_self, knorm2_zero] at r
  exact r.not_gt (mul_pos (by positivity)
    ((soft_sub s t).integrableZ.knorm2_pos.mpr (sub_ne_zero.mpr n)))

theorem pull (h : Spare o u) (s : SoftZ u) {e} (he : KOrth e)
    (ha : ∀ a : Spoke, a.e = (pick o).e → ∃ b, oPull e a.state = sign b • a.state) :
    Spare o (oPull e u) := by
  intro a l
  obtain ⟨b, eq⟩ := ha a l
  have r := kip_pull he a.soft s
  rw [eq, kip2_real_left, ←cue, ←cue, h a l] at r
  cases b <;> simpa using r

theorem light (h : Spare o u) (s : SoftZ u) : Spare o (lightConj u) :=
  fun a e => by
    have r := kip_lightConj a.soft s
    rwa [(light_iff a.soft).mp a.light, ←cue, ←cue, h a e, map_zero] at r

end Spare

/-! ## Symmetries -/

theorem J_turn (s : SoftZ u) (θ) : J (oPull (turn θ) u) = oPull (turn θ) (J u) :=
  have h := orth_turn θ
  cf_ext (soft_J (soft_pull h s)) (soft_pull h (soft_J s)) fun p q _ _ => by
    rw [cf_J (soft_pull h s), cf_turn s, cf_turn s, cf_turn s,
      add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, cf_turn (soft_J s), cf_J s]
    simp only [KC.smul_def]
    karith

theorem J_light (s : SoftZ u) : J (lightConj u) = lightConj (J u) :=
  cf_ext (soft_J (soft_lightConj s)) (soft_lightConj (soft_J s)) fun p q _ _ => by
    simp only [cf_J (soft_lightConj s), cf_lightConj s, cf_lightConj (soft_J s), cf_J s,
      map_add, KC.smul_def, map_mul, KC.conj_ofK]

theorem Mirror.light (h : Mirror o u) (s : SoftZ u) : Light u :=
  (light_iff s).mpr (funext fun y =>
    calc
      _ = conj (u y) := congrArg _ (h.horiz y)
      _ = u y := KC.ext (KC.conj_re _) (by rw [KC.conj_im, h.real, neg_zero]))

theorem Light.push (h : Light u) (s : SoftZ u) (d) : Light (push d u) :=
  fun p q => by
    simp only [cf_push s, KC.smul_def, map_mul, map_add, map_sub, KC.conj_ofK, h _ _]

theorem Reverse.push (h : Reverse o u) (s : SoftZ u) (d) : Reverse (!o) (push d u) :=
  (reverse_iff (soft_push d s)).mpr fun p q ne => by
    by_contra t
    have zero (x y) (e : x-y = p-q+1 ∨ x-y = p-q-1) : cf u x y = 0 := by
      by_contra n
      have f := (reverse_iff s).mp h x y n
      apply t
      rw [sign_not, KC.ofK_neg, ← f]
      rcases e with e|e
      · rw [e, mul_add, mul_one, KC.phase_add, KC.phase_pi, mul_neg_one, neg_neg]
      · rw [e, mul_sub _ _ 1, mul_one, sub_eq_add_neg _ K.pi, KC.phase_add, ← KC.conj_phase, KC.phase_pi]
        simp
    exact ne (by
      rw [cf_push s, zero _ _ (Or.inr (by karith)), zero _ _ (Or.inl (by karith)),
        zero _ _ (Or.inl (by karith)), zero _ _ (Or.inr (by karith))]
      simp)

theorem Mirror.push (h : Mirror o u) (s : SoftZ u) (d) : Mirror (!o) (push d u) :=
  mirror_of_light (soft_push _ s) ((h.light s).push s _) (h.parity.force s _) (h.reverse.push s _)

theorem Spare.mirror (h : Spare o u) (s : SoftZ u)
    (m : Mirror (!o) (residual (pick o).E u)) : Mirror (!o) u := by
  have f := soft_residual (pick o).E s
  apply mirror_of_light s
  · refine (light_iff s).mpr ((h.light s).ext h (soft_lightConj s) s ?_)
    refine Eq.trans ?_ ((light_iff f).mp (m.light f))
    rw [residual, J_light s, residual]
    funext y
    simp only [lightConj, Pi.sub_apply, Pi.smul_apply, map_sub, KC.smul_def, map_mul, KC.conj_ofK]
  · have k : Spare o (M u) := h.pull s orth_mirror fun a _ => ⟨_, a.parity⟩
    refine k.ext (h.real _) (soft_M s) (soft_real _ s) ?_
    rw [(jac_residual _).map_real s, ← m.parity, residual, J_M s]
    rfl
  · refine (h.pull s (orth_turn K.pi)
      (fun a e => ⟨_, (at_seed a e).reverse a.soft⟩)).ext
      (h.real _) (soft_pull (orth_turn _) s) (soft_real _ s) ?_
    rw [(jac_residual _).map_real s, ← m.reverse, residual, J_turn s]
    rfl

/-! ## Exact responses -/

def answer (o d : Bool) := if d then T o else W o

theorem seed_res (o u) :
    H u - energy (seed o) • u = residual (pick o).E u := by
  rw [residual_center, (seed_tuned o).energy_eq, add_sub_cancel_right]

theorem answer_eq (o d) : answer o d =
    Classical.epsilon fun u => SoftZ u ∧ Mirror (!o) u ∧
      residual (pick o).E u = push d (seed o) := by
  simp only [← seed_res]
  cases d
  · rw [push_y]; rfl
  · rw [push_X]; rfl

structure Exact (o d : Bool) (u : Orbital) : Prop where
  regular : Regular u
  mirror : Mirror (!o) u
  eqn : residual (pick o).E u = push d (seed o)

theorem response (o d) : Exact o d (answer o d) := by
  have s := seed_tuned o
  have f := s.regular.push d
  have m := (seed_mirror o).push s.soft d
  obtain ⟨u, r, k, e⟩ := solve f (m.spare f.soft)
  change Spare o u at k
  have t : Mirror (!o) u := k.mirror r.soft (by rw [Spoke.E, e]; exact m)
  let P v := SoftZ v ∧ Mirror (!o) v ∧ residual (pick o).E v = push d (seed o)
  obtain ⟨a, b, c⟩ : P (answer o d) :=
    (answer_eq o d).symm ▸ Classical.epsilon_spec (p := P) ⟨u, r.soft, t, e⟩
  rw [←k.ext (b.spare a) r.soft a (e.trans c.symm)]
  exact ⟨r, t, e⟩

theorem answer_spare (o d) : Spare o (answer o d) :=
  (response o d).mirror.spare (response o d).regular.soft

theorem W_solve (o) : H (W o) - energy (seed o) • W o = yOp 1 (seed o) := by
  rw [seed_res, ←push_y]; exact (response o false).eqn

theorem T_solve (o) : H (T o) - energy (seed o) • T o = (-KC.I) • pOp 1 (seed o) := by
  rw [seed_res, ←push_X]; exact (response o true).eqn

/-! ## Perturbation of the score certificates

The exact solutions to which we transfer are scaled by a
complex number c (to match the phase/sign choice of the trial).
Their equations use the exact energy; the score equations may
use nearby energies.
-/

abbrev factorK (o : Bool) : K := gain o

omit [Stage] in
theorem factor_le (o) : |factorK o| ≤ 1 := by cases o <;> norm_num [factorK, gain]

def lead (o : Bool) (c : KC) := c • seed o

def reply (o : Bool) (c : KC) (d : Bool) :=
  factorK o • c • answer o d

theorem firm (o) : (pick o).E ≤ 0.39 := by cases o <;> karith [g_hi, c_hi]

theorem firm' (o) : (pick o).E ≤ 0.4 := by karith [firm o]

theorem lead_soft (o c) : SoftZ (lead o c) := soft_smul _ (seed_tuned o).soft

theorem lead_res (o c) : residual (pick o).E (lead o c) = 0 := by
  rw [lead, (jac_residual _).map_smul (seed_tuned o).soft,
    residual, (seed_tuned o).eigen, sub_self, smul_zero]

theorem lead_norm (o c) : knorm2 (lead o c) = c.abs := by
  rw [lead, knorm2_smul, (seed_tuned o).norm, mul_one]

theorem reply_soft (o c d) : SoftZ (reply o c d) :=
  soft_real _ (soft_smul _ (response o d).regular.soft)

theorem reply_spare (o c d) : Spare o (reply o c d) :=
  ((answer_spare o d).smul c).real _

theorem reply_res (o c d) :
    residual (pick o).E (reply o c d) = factorK o • push d (lead o c) := by
  have s := (response o d).regular.soft
  rw [reply, (jac_residual _).map_real (soft_smul _ s), (jac_residual _).map_smul s,
    (response o d).eqn, lead, push_smul (seed_tuned o).soft]

omit [Stage] in
theorem res_change (f e u) : residual f u = residual e u - (f-e) • u := by
  rw [← residual_add, add_sub_cancel]

section
variable {e : K}

theorem Sample.close (q : Sample o e u) (l : |(pick o).E - e| ≤ 2e-16) :
    ∃ c : KC, c.abs ≤ 1.001 ∧ sob 4 (u - lead o c) ≤ 2e-11 := by
  have s := seed_tuned o
  have r := q.soft
  let c := kip2 (seed o) u
  let v := u - lead o c
  have vs : SoftZ v := soft_sub r (lead_soft ..)
  have res : residual (pick o).E v = residual e u - ((pick o).E - e) • u := by
    rw [(jac_residual _).map_sub r (lead_soft ..), lead_res, sub_zero]
    exact res_change ..
  refine ⟨c, (kip_cs s.soft r).trans (by rw [s.norm, one_mul]; exact q.norm.2), ?_⟩
  have off : cue v (pick o) = 0 := by
    apply s.cue_zero.mp
    rw [kip2_sub_right, lead, kip2_smul_right, s.unit, mul_one, sub_eq_zero]
  have shape : Street o v := by
    have p : Parity o v := q.parity.sub ((seed_mirror o).parity.complex c)
    rintro rfl
    exact vertical_iff.mpr p
  have gp (a : Spoke) (k : cue v a ≠ 0) : 0.10 ≤ |a.E - (pick o).E| := by
    have t := street_gap vs shape a k (by rintro rfl; contradiction)
    have b : 0.10 ≤ depth o := by cases o <;> norm_num [depth]
    refine le_trans ?_ (le_abs_self _)
    karith [t, b]
  have nv := resolvent vs ((pick o).limited.add (finite_dec ..)) gp
  rw [res] at nv
  have w := soft_residual e r
  have z := soft_real ((pick o).E - e) r
  have a := nv.trans (triangle_sub w z)
  rw [knorm2_smulK] at a
  have b : knorm2 v ≤ 4e-15 := by
    karith [a, (norm_sob w 4).trans q.error, mul_le_mul l q.norm.2 (knorm2_nonneg _) (by positivity)]
  have high : e ≤ 0.4 := by karith [(abs_le.mp l).1, firm o]
  have ell : sob 4 u ≤ 3000 := by karith [elliptic4 r high, q.error, q.norm.2]
  refine (elliptic4 vs (firm' o)).trans ?_
  rw [res]
  have t := sob_sub w z 4
  rw [sob_smulK] at t
  karith [t, q.error, b, mul_le_mul l ell (sob_nonneg ..) (by positivity)]

theorem small_push (s : SoftZ v) (q : sob 4 v ≤ 2e-11) (d) :
    sob 2 (push d v) ≤ 2e-10 := by
  refine (sob_push s d 2).trans ?_
  karith [(sob_mono s (by decide : 2+1 ≤ 4)).trans q]

theorem Try.close {d w} {c : KC} (k : Try o d e u w)
    (l : |(pick o).E - e| ≤ 2e-16)
    (r : SoftZ u) (q : sob 4 (u - lead o c) ≤ 2e-11) :
    sob 2 (w - reply o c d) ≤ 3e-5 := by
  have s := lead_soft o c
  have us := soft_sub r s
  let v := w - reply o c d
  have vs : SoftZ v := soft_sub k.soft (reply_soft ..)
  have res : residual (pick o).E v =
      ((residual e w - factorK o • push d u) + factorK o • push d (u - lead o c)) -
        ((pick o).E - e) • w := by
    rw [(jac_residual _).map_sub k.soft (reply_soft ..), reply_res, res_change _ e,
      push_sub r s, smul_sub]
    abel
  have a : sob 2 (residual (pick o).E v) ≤ 4e-10 := by
    have x := soft_sub (soft_residual e k.soft) (soft_real (factorK o) (soft_push d r))
    have y := soft_real (factorK o) (soft_push d us)
    rw [res]
    refine (sob_sub (soft_add x y) (soft_real _ k.soft) 2).trans ?_
    have t := sob_add_le x y 2
    rw [sob_smulK] at t ⊢
    have z := k.error
    change sob 2 (_ - factorK o • _) ≤ _ at z
    karith [t, z, mul_le_mul (factor_le o) (small_push us q d) (sob_nonneg ..) zero_le_one,
      mul_le_mul l k.sob_le (sob_nonneg ..) (by positivity)]
  have sp : Spare o v := (k.avoid.spare k.soft).sub (reply_spare _ _ _)
  have b := (sp.bound vs).trans ((norm_sob (soft_residual _ vs) 2).trans a)
  refine (elliptic2 vs (firm' o)).trans ?_
  karith [a, b]
end

/-! ## Stress data at true solutions -/

structure Receipt (o : Bool) (u w t h : Orbital) : Prop where
  state : knorm2 u ≤ 1.001
  pen_le : knorm2 (pen (charge o) u) ≤ 0.121
  length : knorm2 t ≤ 0.491
  cost : knorm2 (w - pen (charge o) t - push false u) ≤ (loss o : K) + 0.001
  soft : SoftZ h
  key : (loss o : K) + 0.079 ≤
    2 * (kip2 (push false u) h).re - 1.001 * knorm2 h ^ 2 - 0.25 * knorm2 (push false h) ^ 2

theorem transfer (s : SoftZ u) (t : SoftZ v) :
    knorm2 v ≤ knorm2 u + knorm2 (u-v) := by
  simpa using triangle_sub s (soft_sub s t)

theorem receipt (o) :
    ∃ c h, Receipt o (lead o c) (reply o c false) (reply o c true) h := by
  obtain ⟨e, u, w, t, h, r, l⟩ := (crown o).near
  obtain ⟨c, g, a⟩ := r.sample.close l
  have s := r.sample.soft
  have x := lead_soft o c
  have y := reply_soft o c false
  have z := reply_soft o c true
  have dx := soft_sub s x
  have dy := soft_sub r.pos.soft y
  have dz := soft_sub r.der.soft z
  have b := (norm_sob dy 2).trans (r.pos.close l s a)
  have d := r.der.close l s a
  have k := soft_push false dx
  have p := (norm_sob k 2).trans (small_push dx a false)
  refine ⟨c, h, by rwa [lead_norm], ?_, ?_, ?_, r.witness, ?_⟩
  · refine (transfer (soft_pen s (charge o)) (soft_pen x _)).trans ?_
    rw [← pen_sub s x]
    karith [r.pen_le, pen_bound dx o, (sob_mono dx (by decide : 2 ≤ 4)).trans a]
  · karith [transfer r.der.soft z, r.length, (norm_sob dz 2).trans d]
  · refine (transfer (soft_sub (soft_sub r.pos.soft (soft_pen r.der.soft (charge o)))
      (soft_push false s)) (soft_sub (soft_sub y (soft_pen z _)) (soft_push _ x))).trans ?_
    refine add_le_add r.cost ?_
    rw [sub_sub_sub_comm, ← push_sub s x, sub_sub_sub_comm w, ← pen_sub r.der.soft z]
    have pw := soft_pen dz (charge o)
    refine (triangle_sub (soft_sub dy pw) k).trans ?_
    karith [p, triangle_sub dy pw, b, pen_bound dz o, d]
  · have i := (abs_le.mp (kip_abs k r.witness)).2.trans
      (mul_le_mul_of_nonneg_right p (knorm2_nonneg _))
    rw [push_sub s x, kip2_sub_left, KC.sub_re] at i
    karith [i, r.key, sq_nonneg (knorm2 h-1), sq_nonneg (knorm2 h)]

/-! ## The signed pairing -/

section
omit [Stage]

def root (x : K) := K.sqrt (x^2 + mu^2)

def signum (x) := x / root x

theorem root_pos (x) : 0 < root x :=
  K.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (inv_pos.mpr (K.sqrt_pos.mpr halo_pos))))

theorem root_sq (x) : root x ^ 2 = x^2 + mu^2 := K.sq_sqrt (by positivity)

theorem signum_bound (x) : |signum x| ≤ 1 := by
  rw [signum, abs_div, abs_of_pos (root_pos x), div_le_one (root_pos x)]
  exact le_of_sq_le_sq (by rw [sq_abs, root_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    (root_pos x).le

theorem signum_step (x) : signum x = 2 * step x := by
  rw [step, mul_comm 2 (K.sqrt _), ← div_div, mul_div_cancel₀ _ (by positivity)]
  rfl

theorem lifts_signum : Lifts (fun y : Y => signum (y 1)) :=
  have l : Lifts (fun y : Y => y 1) := LiftsOn.id.apply _
  l.div ((l.pow _).add (.const _)).sqrt (fun _ _ => (root_pos _).ne')

theorem root_bound (x) : root x ≤ 1.001 + 0.25*x^2 := by
  have s : mu ^ 2 ≤ 0.001 := by
    have l := halo_large 1000
    rw [map_ofNat] at l
    rw [mu, inv_pow, K.sq_sqrt halo_pos.le, inv_eq_one_div, div_le_iff₀ halo_pos]
    karith [l]
  karith [sq_nonneg (root x - 2), root_sq x, s]

def signed (u v : Orbital) :=
  ∫ᶻ y, signum (y 1) * (conj (u y) * v y).re

theorem signed_sub (u v w) : signed u (v-w) = signed u v - signed u w := by
  simp only [signed, Pi.sub_apply, mul_sub, KC.sub_re, integralZ_sub]

theorem signed_real (c : K) : signed u (c • v) = c * signed u v := by
  rw [signed, signed, ←integralZ_const_mul]
  exact integralZ_congr fun y _ => by rw [Pi.smul_apply, conj_prod_smul, mul_left_comm]

theorem signed_both (c : KC) : signed (c • u) (c • v) = c.abs^2 * signed u v := by
  rw [signed, signed, ←integralZ_const_mul]
  refine integralZ_congr fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, mul_comm (conj c), KC.mul_conj, ←KC.sq_abs,
    ← KC.smul_def, KC.smul_re, mul_left_comm]

theorem kip_interpret (u v : Orbital) :
    (kip2 u v).re = ∫ᶻ y, (conj (u y) * v y).re := by rw [kip2_kc, re_integralZ]

end

theorem signed_abs (s : SoftZ u) (t : SoftZ v) :
    |signed u v| ≤ knorm2 u * knorm2 v := by
  have eq : signed u v = (kip2 u (fun y => signum (y 1) • v y)).re := by
    simp only [signed, kip_interpret, conj_prod_smul]
  rw [eq]
  have w := t.integrableZ.smul_left lifts_signum
  refine (KC.abs_re_le_abs _).trans ((s.integrableZ.kip2_abs_le w).trans
    (mul_le_mul_of_nonneg_left (w.knorm2_mono t.integrableZ fun y => ?_) (knorm2_nonneg _)))
  rw [knorm_smulK]
  exact mul_le_of_le_one_left (knorm_nonneg _) (signum_bound _)

omit [Stage] in
theorem sponsor (x : K) (a b : KC) :
    2 * (conj (x • a) * b).re - 1.001 * (conj b * b).re -
      0.25 * (conj (x • b) * (x • b)).re ≤ signum x * (conj a * (x • a)).re := by
  rw [conj_prod b, conj_prod (x • b), abs_smul, mul_pow, sq_abs, conj_prod_smul, conj_prod]
  have i := (abs_le.mp (KC.abs_re_le_abs (conj (x • a) * b))).2
  rw [KC.abs_mul, KC.abs_conj, abs_smul] at i
  have j : 2 * (|x| * a.abs * b.abs) - root x * b.abs ^ 2 ≤ signum x * (x * a.abs^2) := by
    rw [signum, div_mul_eq_mul_div, le_div_iff₀ (root_pos x)]
    karith [sq_nonneg (|x| * a.abs - root x * b.abs),
      congrArg (· * a.abs^2) (sq_abs x)]
  karith [i, j, mul_le_mul_of_nonneg_right (root_bound x) (sq_nonneg b.abs)]

theorem signed_gain (s : SoftZ u) (t : SoftZ v) :
    2 * (kip2 (push false u) v).re - 1.001 * knorm2 v ^ 2 -
      0.25 * knorm2 (push false v) ^ 2 ≤ signed u (push false u) := by
  have a := soft_push false s
  have b := soft_push false t
  rw [←kip_re t, ←kip_re b]
  simp only [kip_interpret, ← integralZ_const_mul, ← integralZ_sub]
  exact integralZ_mono
    ((((soft_cross a t).re.integrableZ.mul_left (.const _)).sub
      ((soft_cross t t).re.integrableZ.mul_left (.const _))).sub
      ((soft_cross b b).re.integrableZ.mul_left (.const _)))
    ((soft_cross s a).re.integrableZ.mul_left lifts_signum)
    (fun y _ => by simp only [push_y]; exact sponsor (y 1) (u y) (v y))

/-- Stress combination with the oscillator in the commutator
modified by a quadratic multiplication operator. -/
def kick (o : Bool) (u w t : Orbital) :=
  signed u (w - pen (charge o) t) + signed (pen (charge o) u) t

theorem Receipt.into_kick {w t h} (r : Receipt o u w t h)
    (s : SoftZ u) (a : SoftZ w) (b : SoftZ t) :
    0.01 ≤ kick o u w t := by
  have g := r.key.trans (signed_gain s r.soft)
  have i := signed_abs s (soft_sub (soft_sub a (soft_pen b (charge o))) (soft_push false s))
  have j := signed_abs (soft_pen s (charge o)) b
  have ib := (abs_le.mp (i.trans (mul_le_mul r.state r.cost (knorm2_nonneg _) (by positivity)))).1
  rw [signed_sub] at ib
  have jb := (abs_le.mp (j.trans
    (mul_le_mul r.pen_le r.length (knorm2_nonneg _) (by positivity)))).1
  have l : (loss o : K) ≤ 2 := by cases o <;> norm_num [loss]
  rw [kick]
  karith [l, g, ib, jb]

omit [Stage] in
theorem pen_shift_term (u t y a) :
    (conj (pen a u y) * t y).re - (conj (u y) * pen a t y).re =
      (conj (bulk u y) * t y).re - (conj (u y) * bulk t y).re := by
  rw [pen_apply, pen_apply, map_sub, sub_mul, mul_sub,
    KC.sub_re, KC.sub_re, KC.smul_def, KC.smul_def, map_mul, KC.conj_ofK,
    mul_assoc, mul_left_comm (conj (u y))]
  karith

theorem W_regular (o) : Regular (W o) := (response o false).regular
theorem T_regular (o) : Regular (T o) := (response o true).regular

theorem kick_chi (o) : kick o (seed o) (W o) (T o) = 2 * chi o := by
  rw [kick, signed_sub, chi]
  simp only [signed, ← integralZ_const_mul, ← integralZ_sub, ← integralZ_add]
  refine integralZ_congr fun y _ => ?_
  have k := pen_shift_term (seed o) (T o) y (charge o)
  rw [bulk_eq (seed_tuned o).soft, bulk_eq (T_regular o).soft, Pi.add_apply, Pi.add_apply,
    map_add, add_mul, mul_add, KC.add_re, KC.add_re] at k
  rw [← mul_sub, ← mul_add, signum_step, mul_assoc, KC.sub_re, KC.add_re]
  refine congrArg (2 * ·) (congrArg (step (y 1) * ·) ?_)
  karith [k]

theorem pen_real (s : SoftZ u) (b : K) (a) : pen a (b • u) = b • pen a u := by
  rw [real_smul, pen_smul s, real_smul _ b]

theorem scaled (o c) :
    kick o (lead o c) (reply o c false) (reply o c true) =
      c.abs^2 * (factorK o * (2 * chi o)) := by
  rw [← kick_chi, kick, kick, lead, reply, reply]
  change signed _ (_ - pen _ (_ • c • T o)) + _ = _
  rw [pen_real (soft_smul _ (T_regular o).soft), pen_smul (T_regular o).soft,
    ←smul_sub, ←smul_sub, signed_real, signed_both, pen_smul (seed_tuned o).soft,
    signed_real, signed_both, ←mul_add, ←mul_add, mul_left_comm]
  rfl

theorem chi_gain (o) : 0.004 ≤ factorK o * chi o := by
  obtain ⟨c, h, r⟩ := receipt o
  have t := r.into_kick (lead_soft ..) (reply_soft ..) (reply_soft ..)
  rw [scaled, mul_left_comm (factorK _)] at t
  have l := r.state
  rw [lead_norm] at l
  by_contra! e
  have i := mul_le_mul_of_nonneg_left e.le (sq_nonneg c.abs)
  karith [t, i, pow_le_pow_left₀ (KC.abs_nonneg _) l 2]

theorem chi_pos : 0 < chi false := by
  have g := chi_gain false
  norm_num [factorK, gain] at g
  karith [g]

theorem chi_neg : chi true < 0 := by
  have g := chi_gain true
  norm_num [factorK, gain] at g
  karith [g]

theorem signed_bound (s : SoftZ u) (t : SoftZ v)
    (a : knorm2 u ≲ₖ 1) (b : knorm2 v ≲ₖ 1) : signed u v ≲ₖ 1 :=
  (KBound.of_abs_le ((signed_abs s t).trans (le_abs_self _))).trans (a.mul_left b)

theorem pen_limited (r : Regular u) (o) : knorm2 (pen (charge o) u) ≲ₖ 1 :=
  have b : (5:K) ≲ₖ 1 := by simpa only [map_ofNat] using KBound.real (b := Ultra.Budget.base) 5
  (KBound.of_le (knorm2_nonneg _) (pen_bound r.soft o)).trans (b.mul_left (r.sob 2))

theorem chi_bound (o) : chi o ≐ₖ 1 := by
  constructor
  · have s := (seed_tuned o).regular
    have w := W_regular o
    have t := T_regular o
    have b : 2 * chi o ≲ₖ 1 := by
      rw [← kick_chi, kick, signed_sub]
      exact ((signed_bound s.soft w.soft s.norm w.norm).sub
        (signed_bound s.soft (soft_pen t.soft _) s.norm (pen_limited t o))).add
        (signed_bound (soft_pen s.soft _) t.soft (pen_limited s o) t.norm)
    refine KBound.trans (KBound.of_abs_le ?_) b
    rw [abs_mul, abs_of_pos (show (0:K) < 2 by positivity)]
    karith [abs_nonneg (chi o)]
  · have b := (chi_gain o).trans (le_abs_self _)
    rw [abs_mul] at b
    have i := b.trans (mul_le_of_le_one_left (abs_nonneg _) (factor_le o))
    have t := KBound.real (b := Ultra.Budget.base) 250
    rw [map_ofNat] at t
    exact (KBound.of_le zero_le_one (show 1 ≤ 250 * |chi o| by karith [i])).trans
      (t.mul_left (KBound.abs (.refl _)))

end

/-!
# Radial pulsation of the origin trace

We use x twice the angle; `raylet u x` is the rotating value
at zero divided by vacuum amplitude. Fourier coefficients are
the radial Laguerre coefficients, indexed without gaps.

* A radial virial identity determines the first moment of the
  squared absolute value with the weight 1−cos.
* For the ground state we prove also a quartic-average inequality.
-/

open scoped OClear
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage

variable {u : Orbital} {k : K}

/-- Peak at half-angle. -/
def raylet (u x) := peak u (x/2)

variable [Stage]

theorem twice {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} (p : PeriodicAngle f) (l : Lifts f) :
    integralZ circleZ f = ∫ᶻ x, f (2*x) ∂circleZ := by
  have w : LiftsOn (Function.uncurry (fun x y => f (2*x+y))) (circleZ.set ×ˢ circleZ.set) :=
    (((LiftsOn.const _).mul (.fst .id)).add (.snd .id)).post l
  have i := integralZ_swap_finite w
  have r (y) : (∫ᶻ x, f (2*x+y) ∂circleZ) = ∫ᶻ x, f (2*x) ∂circleZ := by
    have two : IntK 2 := by simpa using IntK.natCast 2
    have c := circleZ_translate (y/2) (p.comp_mul two) (((LiftsOn.const 2).mul .id).post l)
    exact Eq.trans (integralZ_congr fun x _ => congrArg f (show 2*x+y = 2*(x+y/2) by karith)) c
  simpa only [circleZ_translate' _ p l, r, circleZ_const] using i

theorem raylet_lifts (s : SoftZ u) : Lifts (raylet u) :=
  (LiftsOn.id.div (.const _) (fun _ _ => by positivity)).post (lifts_peak s)

theorem raylet_row (s : SoftZ u) {B} (f : Fits B u) (x) :
    raylet u x = ∫ᶻ n, KC.phase (n*x) * cf u n n ∂row B :=
  (peak_row s f _).trans (integralZ_congr fun n _ => by rw [show 2*n*(x/2) = n*x by karith])

theorem raylet_period (s : SoftZ u) : PeriodicAngle (raylet u) := by
  obtain ⟨_, f⟩ := (eventually_fits s).exists
  intro x k hk
  rw [raylet_row s f, raylet_row s f]
  refine integralZ_congr fun n hn => ?_
  exact congrArg (· * cf u n n) (PeriodicAngle.phase_mul (mem_row.mp hn).1.int x hk)

theorem raylet_mode (s : SoftZ u) (h : IntK k) :
    modeZ (raylet u) k = cf u k k := by
  rw [modeZ, twice, ←peak_mode s (dbl h), modeZ]
  · exact integralZ_congr fun x _ => by rw [raylet, show 2*x/2 = x by karith,
      show k*(2*x) = 2*k*x by karith]
  · exact ((PeriodicAngle.phase.comp_neg).comp_mul h).smul (raylet_period s)
  · exact (((LiftsOn.const _).mul .id).neg.phase).smul (raylet_lifts s)

theorem raylet_pair (s : SoftZ u) {B} (f : Fits B u) {g : K → KC} (l : LiftsOn g circleZ.set) :
    (∫ᶻ x, conj (raylet u x) * g x ∂circleZ) =
      ∫ᶻ n, conj (cf u n n) * modeZ g n ∂row B := by
  simp_rw [raylet_row s f, conj_integralZ, ← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun n _ => ?_
    rw [modeZ, ← integralZ_const_mul_c]
    exact integralZ_congr fun x _ => by rw [map_mul, KC.conj_phase, mul_comm _ (conj (cf ..)),
      mul_assoc, smul_eq_mul]
  · unfold Function.uncurry
    oclear [lifts_diag s B]

omit [Stage] in
def glow (u x) := (raylet u x).abs^2

theorem glow_moment (s : SoftZ u) {B} (f : Fits B u) (h : IntK k) :
    (∫ᶻ x, glow u x • KC.phase (-(k*x)) ∂circleZ) =
      ∫ᶻ n, conj (cf u n n) * cf u (n+k) (n+k) ∂row B := by
  have l : Lifts (fun x => KC.phase (-k*x) • raylet u x) :=
    ((LiftsOn.const _).mul .id).phase.smul (raylet_lifts s)
  refine Eq.trans ?_ ((raylet_pair s f (l.restrict _)).trans ?_)
  · exact integralZ_congr fun x _ => by
      rw [glow, KC.smul_def, KC.sq_abs, ← KC.mul_conj, neg_mul, smul_eq_mul]; karith
  · exact integralZ_congr fun n hn => by
      rw [modeZ_shift, sub_neg_eq_add, raylet_mode s ((mem_row.mp hn).1.int.add h)]

theorem glow_spokes {a : Spoke} (p : a.m ≠ 0) (x) : raylet a.state x = 0 := by
  rw [raylet_row a.soft (fit_spire a.regular.band)]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro n _
  have z : cf a.state n n = 0 := by
    by_contra ne
    have h := a.sector n n ne
    simp [Ne.symm, p] at h
  beta_reduce; rw [z, mul_zero]

/-! ## Weighted focus

The real recurrence gives a virial identity by testing with the
raising shift times index; here we subtract two adjacent equations.
-/

section
omit [Zoom] [Stage]

theorem Decay.drop {v} (h : Decay v) (k) : Decay (fun n => v (n+k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa only [add_right_comm _ 1 k, Nat.add_assoc] using ih.shift

theorem Decay.mul_left {v w : ℕ → ℝ} (h : Decay v) (hw : ∃ c, ∀ n, |w n| ≤ c) :
    Decay (fun n => w n * v n) :=
  let ⟨b, l⟩ := h
  let ⟨c, m⟩ := hw
  ⟨c*b, fun n => by
    rw [mul_assoc, abs_mul]
    exact mul_le_mul (m n) (l n) (abs_nonneg _) ((abs_nonneg _).trans (m n))⟩

namespace Virial
variable {e : ℝ} {v : ℕ → ℝ}

def prev (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => v n

def charge (v : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ) * v n ^ 2 - (n+1:ℝ) * prev v n * v (n+1)

variable (h : Song 0 e v)
include h

theorem recur (n) : prev v n + 4*(rdiag n-e)*v n + v (n+1) = 0 := by
  cases n
  · rw [prev, rdiag_zero, zero_add, h.first]; karith
  · exact h.shape _

theorem virial (n) :
    charge v (n+1) - charge v n =
      2 * (v n * v (n+1)) + v n ^ 2 - v n * v (n+1+1) := by
  have d : (rdiag (n+1) - rdiag n)*(n+1) = 1/2 := by
    rw [rdiag_succ, add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  have a := recur h (n+1)
  rw [prev] at a
  rw [charge, charge, prev, Nat.cast_add, Nat.cast_one]
  karith [congrArg (· * v (n+1) * (n+1)) (recur h n),
    congrArg (· * v n * (n+1)) a,
    congrArg (· * v n * v (n+1)) d]

theorem summable : Summable (charge v) := by
  have d := h.decay
  have m : ∃ c, ∀ n : ℕ, |(n:ℝ) * v n| ≤ c := by simpa using d.moment 1
  have p : Summable (fun n : ℕ => (n+1:ℝ)*v (n+1) * prev v n) := by
    apply (summable_nat_add_iff 1).mp
    refine (d.mul_left ?_).summable
    obtain ⟨c, l⟩ := m
    exact ⟨c, fun n => by simpa using l (n+1+1)⟩
  exact ((d.mul_left m).summable.sub p).congr fun n => by rw [charge]; karith

theorem sum_eq :
    ∑' n, v n * v (n+2) = ∑' n, v n ^ 2 + 2 * ∑' n, v n * v (n+1) := by
  have s := summable h
  have d := h.decay
  have i := (d.mul d.shift).summable.mul_left 2
  have t := tsum_congr (L := .unconditional _) (virial h)
  rw [((summable_nat_add_iff 1).mpr s).tsum_sub s,
    s.tsum_eq_zero_add, show charge v 0 = 0 by simp [charge, prev], zero_add, sub_self,
    (i.add d.sq.summable).tsum_sub (d.mul d.shift.shift).summable,
    i.tsum_add d.sq.summable, tsum_mul_left] at t
  exact (sub_eq_zero.mp t.symm).symm.trans (add_comm ..)

end Virial
end

namespace Spoke

def echo (a : Spoke) (j : ℕ) := K.real (∑' n, a.v n * a.v (n+j))

variable {a : Spoke} (z : a.m = 0)

omit [Stage] in
theorem echo_zero (a) : echo a 0 = 1 := by
  simp only [echo, add_zero, ←sq, a.norm, map_one]

include z

omit [Stage] in
theorem echo_two : a.echo 2 = 1 + 2*a.echo 1 := by
  have h := a.song
  rw [z] at h
  rw [echo, Virial.sum_eq h, a.norm, map_add, map_one, map_mul, map_ofNat, echo]

theorem radial_note {n} (hn : Occ n) : cf a.state n n = axis a.v n := by
  have k := a.toPoem.notes hn
  rw [z, Nat.cast_zero, zero_add] at k
  rwa [state, ite_eq_left z]

theorem glow_echo (j : ℕ) :
    (∫ᶻ x, glow a.state x • KC.phase (-(j*x)) ∂circleZ) = a.echo j := by
  have d := a.song.decay
  rw [glow_moment a.soft (fit_spire a.regular.band) (.natCast _), echo,
    ←axis_sum (d.mul (d.drop j)), coe_integralZ]
  refine integralZ_congr fun n h => ?_
  have o := (mem_row.mp h).1
  obtain ⟨m, r⟩ := o.read
  rw [a.radial_note z o, a.radial_note z (o.add (.natCast _)), KC.conj_ofK, ←KC.ofK_mul]
  exact congrArg _ (((axis_read d.grows r).mul
    (axis_read d.grows (N := m+j) (by simpa using r.add (.natCast j)))).uniq
      (axis_read (d.mul (d.drop j)).grows r))

theorem glow_cos (j : ℕ) :
    (∫ᶻ x, glow a.state x * K.cos (j*x) ∂circleZ) = a.echo j := by
  simpa only [re_integralZ, KC.smul_re, KC.phase_re, K.cos_neg, KC.ofK_re] using
    congrArg KC.re (a.glow_echo z j)

theorem glow_sin (j : ℕ) :
    (∫ᶻ x, glow a.state x * K.sin (j*x) ∂circleZ) = 0 := by
  simpa only [im_integralZ, KC.smul_im, KC.phase_im, K.sin_neg, mul_neg,
    integralZ_neg, KC.ofK_im, neg_eq_zero] using congrArg KC.im (a.glow_echo z j)

theorem glow_total : (∫ᶻ x, glow a.state x ∂circleZ) = 1 := by
  simpa [echo_zero] using a.glow_cos z 0

end Spoke

theorem glow_lifts (h : SoftZ u) : Lifts (glow u) := (raylet_lifts h).norm.pow 2

omit [Stage] in
theorem glow_nonneg (u x) : 0 ≤ glow u x := sq_nonneg _

omit [Stage] in
theorem cos_high (x) : K.cos x ≤ 1 := by
  karith [K.sin_sq_add_cos_sq x, sq_nonneg (K.sin x), sq_nonneg (1-K.cos x)]

theorem Spoke.echo_nonpos {a : Spoke} (z : a.m = 0) : a.echo 1 ≤ 0 := by
  have l := (glow_lifts a.soft).restrict circleZ.set
  have r := integralZ_mono
    (l.mul (((LiftsOn.const ((2:ℕ):K)).mul .id).cos)).integrableZ
    l.integrableZ (fun _ _ => mul_le_of_le_one_right (glow_nonneg ..) (cos_high _))
  rw [a.glow_cos z, a.glow_total z, a.echo_two z] at r
  karith [r]

def beam (u x) := (1-K.cos x) * glow u x

theorem beam_lifts (h : SoftZ u) : Lifts (beam u) :=
  ((LiftsOn.const _).sub (.cos .id)).mul (glow_lifts h)

omit [Stage] in
theorem double_cos (x : K) : K.cos (2*x) = 2*K.cos x ^ 2 - 1 := by
  rw [two_mul, K.cos_add]
  karith [K.sin_sq_add_cos_sq x]

omit [Stage] in
theorem double_sin (x : K) : K.sin (2*x) = 2*K.sin x * K.cos x := by
  rw [two_mul, K.sin_add]; karith

namespace Spoke

variable {a : Spoke} (z : a.m = 0)
include z

theorem beam_total : (∫ᶻ x, beam a.state x ∂circleZ) = 1 - a.echo 1 := by
  rw [←a.glow_cos z, ←a.glow_total z, ←integralZ_sub]
  exact integralZ_congr fun _ _ => by rw [beam, Nat.cast_one, one_mul]; karith

theorem beam_cos : (∫ᶻ x, beam a.state x * K.cos x ∂circleZ) = -1 := calc
  _ = a.echo 1 - (2:K)⁻¹ * (1 + a.echo 2) := by
    rw [←a.glow_cos z, ←a.glow_cos z, ←a.glow_total z,
      ←integralZ_add, ←integralZ_const_mul, ←integralZ_sub]
    exact integralZ_congr fun _ _ => by rw [beam, Nat.cast_one, one_mul, Nat.cast_ofNat, double_cos]; karith
  _ = _ := by rw [a.echo_two z]; karith

theorem beam_sin : (∫ᶻ x, beam a.state x * K.sin x ∂circleZ) = 0 := by
  have r := congrArg₂ (fun x y : K => x - (2:K)⁻¹*y) (a.glow_sin z 1) (a.glow_sin z 2)
  simp only [mul_zero, sub_zero, ←integralZ_const_mul, ←integralZ_sub] at r
  refine (integralZ_congr ?_).trans r
  intro x _
  beta_reduce
  rw [beam, Nat.cast_one, one_mul, Nat.cast_ofNat, double_sin]
  karith

end Spoke

theorem g_spin : (pick false).m = 0 := pick_m false

theorem beam_mass : (∫ᶻ x, beam ground x ∂circleZ) = 1 - K.real edge :=
  ground_eq ▸ (pick false).beam_total g_spin

theorem beam_cos : (∫ᶻ x, beam ground x * K.cos x ∂circleZ) = -1 :=
  ground_eq ▸ (pick false).beam_cos g_spin

theorem beam_sin : (∫ᶻ x, beam ground x * K.sin x ∂circleZ) = 0 :=
  ground_eq ▸ (pick false).beam_sin g_spin

omit [Stage] in
theorem glow_origin (u x) : K.pi * (qRot (-(x/2)) u 0).abs ^ 2 = glow u x := by
  rw [origin_peak, KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs, amp_sq, mul_inv_cancel_left₀ K.pi_pos.ne']
  rfl

omit [Stage] in
theorem focus_half (x) : focus (x/2) = glow ground x := glow_origin ground x

theorem Regular.value (h : Regular u) (θ y) : (qRot θ u y).abs ≲ₖ 1 :=
  (abs_sob (soft_qRot h.soft _) _).trans ((sob_qRot h.soft 2 θ).symm ▸ h.sob 2)

omit [Stage] in
theorem real_floor {a : ℝ} (p : 0 < a) {x : K} (l : K.real a ≤ x) :
    0 < x ∧ 1 ≲ₖ x := by
  have q : 0 < K.real a := by simpa using K.real_strictMono p
  refine ⟨q.trans_le l, (show 1 ≲ₖ K.real a from ?_).trans (.of_le q.le l)⟩
  rw [←inv_mul_cancel₀ q.ne', ←map_inv₀]
  exact (KBound.real _).mul_left (.refl _)

omit [Stage] in
theorem amp_real : amp = K.real ((Real.sqrt Real.pi)⁻¹) := by
  rw [amp, K.pi, K.sqrt_real, map_inv₀]

theorem origin_size (θ) : (qRot θ ground 0).abs ≐ₖ 1 := by
  rw [ground_eq]
  have t := (origin_lower θ).trans (abs_le.mp (KC.abs_re_le_abs _)).2
  rw [amp_real, ← map_ofScientific, ←map_mul, ←map_mul] at t
  have p := (pick false).pos
  exact ⟨(pick false).regular.value θ 0, (real_floor (by positivity) t).2⟩

/-! ## Positivity trick

The quartic Taylor coefficient involves the signed trace product
of the rotating ground and its oscillator energy (operator
N+1). A useful positivity trick: multiply the trace by
`(1 − z)(1+t cos x)` with z the Fourier coordinate. The
quadratic form of 2 z∂z on this product is the desired quantity
(up to a positive factor): taking real part, the derivative kills
the cosine factor and the differentiation of 1−z supplies the +1.
Now the form is manifestly positive except at Fourier index −1,
which we pay for with the +1 mode.

We implement a formal frequency derivative below; all modes in
the application have bounded support in K.
-/

def fleck (u : Orbital) (x) :=
  (conj (raylet u x) * raylet (bulk u) x).re

def flash (t : K) :=
  ∫ᶻ x, (1-K.cos x) * (1+t*K.cos x)^2 * fleck ground x ∂circleZ

namespace Watt

abbrev Wire := K → KC

structure SetUp (a b : K) (f d : Wire) : Prop where
  lift : Lifts f
  period : PeriodicAngle f
  liftD : Lifts d
  periodD : PeriodicAngle d
  freq (k : K) : IntK k → modeZ d k = (2*k) • modeZ f k
  reach (k : K) : IntK k → modeZ f k ≠ 0 → k ∈ Set.Icc a b

variable {f d g e : Wire} {a b : K}

section
omit [Stage]

def raise (i : K) (f : Wire) : Wire := fun x => KC.phase (i*x) • f x

theorem mode_raise (i k f) : modeZ (raise i f) k = modeZ f (k-i) :=
  modeZ_shift ..

theorem mode_real (t : K) (f : Wire) (k) : modeZ (t • f) k = t • modeZ f k :=
  (modeZLinear k).map_smul_of_tower _ _

theorem SetUp.mono (h : SetUp a b f d) {w z} (l : w ≤ a) (r : b ≤ z) :
    SetUp w z f d :=
  { h with reach := fun k hk ne => Set.Icc_subset_Icc l r (h.reach k hk ne) }

theorem SetUp.add (h : SetUp a b f d) (r : SetUp a b g e) :
    SetUp a b (f+g) (d+e) :=
  ⟨h.lift.add r.lift, h.period.add r.period, h.liftD.add r.liftD, h.periodD.add r.periodD,
    fun k hk => by rw [modeZ_add, modeZ_add, h.freq _ hk, r.freq _ hk, smul_add],
    fun k hk ne => by
      by_cases x : modeZ f k = 0
      · rw [modeZ_add, x, zero_add] at ne
        exact r.reach k hk ne
      exact h.reach k hk x⟩

theorem SetUp.real (h : SetUp a b f d) (t : K) :
    SetUp a b (t • f) (t • d) :=
  ⟨(LiftsOn.const t).smul h.lift, (PeriodicAngle.const t).smul h.period,
    (LiftsOn.const t).smul h.liftD, (PeriodicAngle.const t).smul h.periodD,
    fun k hk => by rw [mode_real, mode_real, h.freq _ hk, smul_comm],
    fun k hk ne => h.reach k hk (fun z => ne (by rw [mode_real, z, smul_zero]))⟩

theorem SetUp.sub (h : SetUp a b f d) (r : SetUp a b g e) :
    SetUp a b (f-g) (d-e) := by simpa [sub_eq_add_neg] using h.add (r.real (-1))

def rise (i : K) (f d : Wire) := raise i (d + (2*i) • f)

theorem SetUp.shift (h : SetUp a b f d) {i} (l : IntK i) :
    SetUp (a+i) (b+i) (raise i f) (rise i f d) := by
  have w : Lifts (fun x => KC.phase (i*x)) := ((LiftsOn.const _).mul .id).phase
  have p := PeriodicAngle.phase_mul l
  refine ⟨w.smul h.lift, p.smul h.period,
    w.smul (h.liftD.add ((LiftsOn.const _).smul h.lift)),
    p.smul (h.periodD.add ((PeriodicAngle.const _).smul h.period)),
    fun k hk => ?_, fun k hk ne => ?_⟩
  · rw [rise, mode_raise, mode_raise, modeZ_add, mode_real, h.freq _ (hk.sub l), ←add_smul,
      mul_sub, sub_add_cancel]
  · rw [mode_raise] at ne
    obtain ⟨x, y⟩ := h.reach _ (hk.sub l) ne
    exact ⟨le_sub_iff_add_le.mp x, sub_le_iff_le_add.mp y⟩

/-- Watt density. -/
def cost (f d : Wire) (x) := (conj (f x) * d x).re

def chop (f : Wire) := f - raise 1 f

def chopped (f d : Wire) := d - rise 1 f d

theorem SetUp.chop (h : SetUp a b f d) :
    SetUp a (b+1) (chop f) (chopped f d) :=
  (h.mono le_rfl (by karith)).sub ((h.shift .one).mono (by karith) le_rfl)

theorem chop_cost (f g x) :
    cost (chop f) (chopped f (g-f)) x =
      2*(1-K.cos x) * cost f g x := by
  have h := K.sin_sq_add_cos_sq x
  have i := congrArg (· * (cost f g x + cost f f x)) h
  simp only [cost, chop, chopped, rise, raise, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    one_mul, mul_one, smul_eq_mul, KC.mul_re, KC.mul_im, KC.conj_re, KC.conj_im,
    KC.add_re, KC.add_im, KC.sub_re, KC.sub_im, KC.phase_re, KC.phase_im, KC.smul_re, KC.smul_im] at i ⊢
  karith [i]

def tint (t : K) (f : Wire) := f + (t/2) • (raise 1 f + raise (-1) f)

def tinted (t : K) (f d : Wire) := d + (t/2) • (rise 1 f d + rise (-1) f d)

theorem SetUp.tint (h : SetUp a b f d) (t) :
    SetUp (a-1) (b+1) (tint t f) (tinted t f d) :=
  (h.mono (by karith) (by karith)).add ((((h.shift .one).mono (by karith) le_rfl).add
    ((h.shift (.neg .one)).mono (by karith) (by karith))).real _)

theorem tint_cost (f d t x) :
    cost (tint t f) (tinted t f d) x = (1+t*K.cos x)^2 * cost f d x := by
  simp only [cost, tint, tinted, rise, raise, Pi.add_apply, Pi.smul_apply,
    one_mul, mul_one, neg_one_mul, smul_eq_mul, KC.mul_re, KC.mul_im, KC.conj_re, KC.conj_im,
    KC.add_re, KC.add_im, KC.phase_re, KC.phase_im, KC.smul_re, KC.smul_im, K.cos_neg, K.sin_neg]
  karith

def bump (x) := max (0:K) (1-|x+1|)

theorem bump_one : bump (-1) = 1 := by simp [bump]

theorem bump_zero {x} (h : IntK x) (ne : x ≠ -1) : bump x = 0 := by
  refine max_eq_left ?_
  rcases ne.lt_or_gt with l|l
  · karith [h.add_one_le (.neg .one) l, neg_le_abs (x+1)]
  · karith [IntK.add_one_le (.neg .one) h l, le_abs_self (x+1)]

end

theorem watt_min [FourierTheory] (h : SetUp (-1) b f d) (l : 1 ≤ b) :
    2 * ((modeZ f 1).abs ^ 2 - (modeZ f (-1)).abs ^ 2) ≤
      ∫ᶻ x, cost f d x ∂circleZ := by
  have gs : GridSupportZ (modeZ f) :=
    let ⟨t, p⟩ := exists_price b
    ⟨t, fun _ hk ne =>
      let ⟨left, right⟩ := h.reach _ (cartInt_k.mp hk) ne
      price_abs_iff.mp (p.of_le (abs_nonneg _) (abs_le.mpr ⟨by karith [left, l], right⟩))⟩
  let q k := (conj (modeZ f k) * modeZ d k).re
  have r : Lifts q := ((lifts_modeZ h.lift).conj.mul (lifts_modeZ h.liftD)).re
  have e : (∫ᶻ x, cost f d x ∂circleZ) = ∫ᶻ k, q k ∂gridBoxZ (-1) b :=
    (parseval_modeZ_re h.lift h.period h.liftD h.periodD gs).trans
      (gridZ_eq_gridBoxZ (r.restrict _) fun k hk ne =>
        let i := cartInt_k.mp hk
        mem_gridBoxZ_set_k.mpr ⟨i, h.reach k i (fun z => ne (by simp [z]))⟩)
  have a (k) (i : IntK k) : q k = 2*k*(modeZ f k).abs^2 := by
    unfold q; rw [h.freq k i, conj_prod_smul, conj_prod]
  have j : Lifts (fun k => q k - bump k * q (-1)) :=
    r.sub (LiftsOn.mul ((LiftsOn.const _).max ((LiftsOn.const _).sub ((LiftsOn.id.add (.const _)).abs)))
      (.const _))
  have p : 1 ∈ (gridBoxZ (-1) b).set := mem_gridBoxZ_set_k.mpr ⟨.one, by karith, l⟩
  have t : integralZ (gridBoxZ (-1) b) bump = 1 :=
    (gridBoxZ_eq_single (mem_gridBoxZ_set_k.mpr ⟨.neg .one, le_rfl, by karith [l]⟩)
      (fun k m => bump_zero (mem_gridBoxZ_set_k.mp m).1)).trans bump_one
  have w := le_gridBoxZ (j.restrict _) (fun k m => by
    obtain ⟨i, left, -⟩ := mem_gridBoxZ_set_k.mp m
    rcases left.eq_or_lt with w|w
    · rw [←w, bump_one, one_mul, sub_self]
    have n : 0 ≤ k := by simpa using IntK.add_one_le (.neg .one) i w
    rw [bump_zero i w.ne', zero_mul, sub_zero, a k i]
    positivity) p
  rw [integralZ_sub, integralZ_mul_const, t, a _ .one, a _ (.neg .one), bump_zero .one (by karith)] at w
  rw [e]
  karith [w]

def light : Wire := raylet ground
def dif := raylet (bulk ground) - light
def rich (t : K) := tint t (chop light)
def amp0 (n : ℕ) := K.real ((pick false).v n)

theorem exactLamp : SetUp 0 spire light dif := by
  have s := ground_tuned.soft
  have b := soft_bulk s
  refine ⟨raylet_lifts s, raylet_period s, (raylet_lifts b).sub (raylet_lifts s),
    (raylet_period b).sub (raylet_period s), fun k i => ?_, fun k i ne => ?_⟩
  · rw [dif, light, modeZ_sub, raylet_mode s i, raylet_mode b i, bulk, cf_W _ s]
    rcases eq_or_ne (cf ground k k) 0 with z|ne
    · simp [z]
    have l := (valid_cf ne).1.nn
    rw [wt_two (add_nonneg l l), add_smul, one_smul, add_sub_cancel_left, two_mul]
  · rw [light, raylet_mode s i] at ne
    exact ⟨(valid_cf ne).1.nn, (fit_spire ground_tuned.regular.band k k ne).1⟩

theorem rich_bound [FourierTheory] (t) :
    (modeZ (rich t) 1).abs ^ 2 - (modeZ (rich t) (-1)).abs ^ 2 ≤ flash t := by
  have w := exactLamp.chop.tint t
  rw [zero_sub] at w
  have h := watt_min w (by karith [occ_spire.nn])
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  refine h.trans (le_of_eq ?_)
  rw [flash, ←integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  rw [tint_cost, dif, chop_cost, cost, light, fleck]
  karith

theorem low (n : ℕ) : modeZ light n = amp0 n := by
  rw [light, raylet_mode ground_tuned.soft (.natCast n), ground_note (.natCast n),
    axis_nat song_root.decay.grows, amp0]

theorem absent {k} (i : IntK k) (n : k < 0) : modeZ (chop light) k = 0 :=
  by_contra fun ne => n.not_ge (exactLamp.chop.reach k i ne).1

theorem chop_zero : modeZ (chop light) 0 = amp0 0 := by
  have z : modeZ light (-1) = 0 := by
    by_contra ne; karith [(exactLamp.reach _ (.neg .one) ne).1]
  rw [chop, modeZ_sub, mode_raise, zero_sub, z, sub_zero]
  simpa using low 0

theorem chop_succ (n : ℕ) : modeZ (chop light) (n+1) = ↑(amp0 (n+1) - amp0 n) := by
  rw [chop, modeZ_sub, mode_raise, add_sub_cancel_right, low, ←Nat.cast_succ, low, KC.ofK_sub]

theorem rich_one (t) :
    modeZ (rich t) 1 = ↑((amp0 1 - amp0 0) + (t/2) * (amp0 0 + (amp0 2 - amp0 1))) := by
  have a := chop_succ 0
  have b := chop_succ 1
  rw [Nat.cast_zero, zero_add] at a
  rw [Nat.cast_one] at b
  rw [rich, tint, modeZ_add, mode_real, modeZ_add, mode_raise, mode_raise,
    sub_self, sub_neg_eq_add, a, chop_zero, b, KC.smul_def, ←KC.ofK_add, ←KC.ofK_mul, ←KC.ofK_add]

theorem rich_neg (t) : modeZ (rich t) (-1) = ↑((t/2) * amp0 0) := by
  rw [rich, tint, modeZ_add, mode_real, modeZ_add, mode_raise, mode_raise,
    sub_self, chop_zero, absent (.neg .one) (by karith),
    absent (.sub (.neg .one) .one) (by karith), zero_add, zero_add, KC.smul_def, ←KC.ofK_mul]

theorem range :
    0 < amp0 0 ∧ -0.47 * amp0 0 ≤ amp0 1 ∧ amp0 1 ≤ -0.46 * amp0 0 ∧
    amp0 2 ≤ 0.23 * amp0 0 := by
  have p := (pick false).pos
  have l : -0.47 * (pick false).v 0 ≤ (pick false).v 1 := by
    karith [song_root.first, mul_le_mul_of_nonneg_right root_lower p.le, p]
  have u : (pick false).v 1 ≤ -0.46 * (pick false).v 0 := by
    karith [song_root.first, mul_le_mul_of_nonneg_right root_upper p.le, p]
  have i := song_root.decline root_lower root_upper 1
  rw [abs_of_neg (show (pick false).v 1 < 0 by karith [u, p])] at i
  have w : (pick false).v (1+1) ≤ 0.23 * (pick false).v 0 := by
    karith [(abs_le.mp i).2, l, p]
  unfold amp0
  refine ⟨by simpa using K.real_strictMono p, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_neg, map_ofScientific] using K.real_strictMono.monotone l
  · simpa only [map_mul, map_neg, map_ofScientific] using K.real_strictMono.monotone u
  · simpa only [map_mul, map_ofScientific] using K.real_strictMono.monotone w

theorem lower [FourierTheory] {t} (l : 0 ≤ t) (u : t ≤ 1) :
    0.1*(amp0 0)^2 ≤ flash t := by
  obtain ⟨p, a, b, c⟩ := range
  have x : 0.6 * amp0 0 ≤ (modeZ (rich t) 1).abs := by
    rw [rich_one, KC.abs_ofK]
    refine le_trans ?_ (neg_le_abs _)
    have h : amp0 0 + (amp0 2 - amp0 1) ≤ 1.7 * amp0 0 := by karith [a, c]
    karith [b, p, mul_le_mul_of_nonneg_left h l, mul_le_mul_of_nonneg_right u p.le]
  have y : (modeZ (rich t) (-1)).abs ≤ 0.5*amp0 0 := by
    rw [rich_neg, KC.abs_ofK, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by karith [u]) p.le
  karith [pow_le_pow_left₀ (by positivity) x 2, pow_le_pow_left₀ (KC.abs_nonneg _) y 2,
    rich_bound t, sq_nonneg (amp0 0)]

end Watt

theorem flash_positive [FourierTheory] {t} (l : 0 ≤ t) (u : t ≤ 1) :
    0 < flash t ∧ 1 ≲ₖ flash t := by
  have h := Watt.lower l u
  rw [Watt.amp0, ←map_ofScientific, ←map_pow, ←map_mul] at h
  have p := (pick false).pos
  exact real_floor (by positivity) h

/-! ## A row estimate with the angle weight

For a lifted g on the circle with positive modes, its weighted
modes divided by √(n+1) are controlled with a small constant by
its weighted L² norm. We need only the vanishing of two modes.
This is the frequency-side Schur test used in the dipole calculation.
-/

namespace Schur

def out (g : K → KC) (n : K) :=
  (1 / (2*K.sqrt (n+1))) • modeZ (fun x => (1-K.cos x) • g x) n

def cut (g : K → KC) := g - Watt.raise (-1) g

def pool (n : K) := max 0.46 (0.8 - (n-1))

variable {g : K → KC} {B : K}

section
omit [Stage]

theorem pool_one : pool 1 = 0.8 := by norm_num [pool]

theorem pool_pos (n) : 0 < pool n := lt_of_lt_of_le (by norm_num) (le_max_left ..)

theorem pool_frozen {n} (h : 2 ≤ n) : pool n = 0.46 := max_eq_left (by karith [h])

theorem local_bound {n : K} (p : Occ n) (x y : KC) (v : n = 0 → y = 0) :
    (x-y).abs ^ 2 / (n+1) ≤ (1.8-pool (n+1))*x.abs^2 + pool n * y.abs^2 := by
  rcases p.nn.eq_or_lt with e|pos
  · subst n; rw [v rfl, sub_zero, KC.abs_zero, zero_add, pool_one]; karith
  have i : 1 ≤ n := by simpa using IntK.zero.add_one_le p.int pos
  rw [pool_frozen (by karith [i] : 2 ≤ n+1)]
  have h : (x-y).abs ^ 2 ≤ (x.abs + y.abs)^2 :=
    pow_le_pow_left₀ (KC.abs_nonneg _)
      (by simpa only [sub_eq_add_neg, KC.abs_neg] using KC.abs_add_le x (-y)) _
  rcases i.eq_or_lt with e|j
  · rw [←e, pool_one]
    karith [h, sq_nonneg (5*x.abs-3*y.abs), sq_nonneg x.abs]
  · have l : 2 ≤ n := by karith [IntK.one.add_one_le p.int j]
    rw [pool_frozen l]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (show (0:K) < 3 by positivity)
      (by karith [l])).trans ?_
    karith [h, sq_nonneg (3*x.abs-y.abs), sq_nonneg y.abs, sq_nonneg x.abs]

theorem watt (g n) :
    modeZ (fun x => (1-K.cos x) • g x) n =
      (2:K)⁻¹ • (modeZ (cut g) n - modeZ (cut g) (n-1)) := by
  have e : (fun x => (1-K.cos x) • g x) = (2:K)⁻¹ • (cut g - Watt.raise 1 (cut g)) := by
    funext x
    simp only [cut, Watt.raise, Pi.sub_apply, Pi.smul_apply, one_mul, neg_one_mul, smul_eq_mul]
    apply KC.ext
    all_goals
      simp only [KC.sub_re, KC.sub_im, KC.mul_re, KC.mul_im, KC.phase_re, KC.phase_im,
        KC.smul_re, KC.smul_im, K.cos_neg, K.sin_neg]
    · karith [congrArg (· * (g x).re) (K.sin_sq_add_cos_sq x)]
    · karith [congrArg (· * (g x).im) (K.sin_sq_add_cos_sq x)]
  rw [e, Watt.mode_real, modeZ_sub, Watt.mode_raise]

theorem cut_sq (g x) : (cut g x).abs^2 = 2*((1-K.cos x)*(g x).abs^2) := by
  rw [cut, Pi.sub_apply, Watt.raise, neg_one_mul, smul_eq_mul,
    show g x - _ = (1-KC.phase (-x)) * g x by rw [sub_mul, one_mul], KC.abs_mul, mul_pow, ←mul_assoc]
  refine congrArg (· * (g x).abs^2) ?_
  rw [KC.sq_abs, KC.normSq_apply, KC.sub_re, KC.sub_im, KC.phase_re, KC.phase_im,
    KC.one_re, KC.one_im, K.cos_neg, K.sin_neg]
  karith [K.sin_sq_add_cos_sq x]

theorem cut_lifts (l : Lifts g) : Lifts (cut g) :=
  l.sub (((LiftsOn.const _).mul .id).phase.smul l)

theorem out_sq {n} (r : Occ n) :
    16 * (out g n).abs^2 = (modeZ (cut g) n - modeZ (cut g) (n-1)).abs^2 / (n+1) := by
  rw [out, watt, smul_smul, abs_smul, mul_pow, sq_abs, mul_pow, div_pow, mul_pow, K.sq_sqrt (by karith [r.nn])]
  rw [← div_div]
  karith

def stash (g : K → KC) (n) := pool n * (modeZ (cut g) (n-1)).abs ^ 2

theorem local_cost (z : modeZ (cut g) (-1) = 0) {n} (r : Occ n) :
    16 * (out g n).abs^2 ≤
      1.8 * (modeZ (cut g) n).abs^2 - (stash g (n+1) - stash g n) := by
  rw [out_sq r, stash, stash, add_sub_cancel_right]
  exact (local_bound r _ _ (by rintro rfl; rwa [zero_sub])).trans (by karith)

end

variable [FourierTheory]

theorem out_lifts (l : Lifts g) (B) : LiftsOn (out g) (row B).set :=
  (LiftsOn.div (.const _) ((LiftsOn.const _).mul (LiftsOn.id.add (.const _)).sqrt)
    (fun _ h => mul_ne_zero two_ne_zero (mem_row.mp h).1.sqrt_up.ne')).smul
      ((lifts_modeZ (((LiftsOn.const _).sub (.cos .id)).smul l)).restrict _)

theorem row_bound (l : Lifts g) (p : PeriodicAngle g)
    (h : modeZ g (-1) = 0) (i : modeZ g 0 = 0) (hb : Occ B) :
    (∫ᶻ n, (out g n).abs^2 ∂row B) ≤ 0.225 * ∫ᶻ x, (1-K.cos x)*(g x).abs^2 ∂circleZ := by
  have z : modeZ (cut g) (-1) = 0 := by
    rw [cut, modeZ_sub, h, Watt.mode_raise, sub_self, i, sub_self]
  have a := cut_lifts l
  have m := lifts_modeZ a
  have s : Lifts (stash g) :=
    ((LiftsOn.const _).max ((LiftsOn.const _).sub (.sub .id (.const _)))).mul
      (((LiftsOn.id.sub (.const _)).post m).norm.pow _)
  have e := integralZ_mono (((LiftsOn.const _).mul ((out_lifts l B).norm.pow _)).integrableZ)
    ((((LiftsOn.const _).mul ((m.restrict _).norm.pow _)).sub
      (((LiftsOn.id.add (.const _)).post s).sub (s.restrict _))).integrableZ)
    (fun _ h => local_cost z (mem_row.mp h).1)
  have t := gridBoxZ_telescope IntK.zero hb.up.int hb.up.nn (s.restrict _)
  rw [add_sub_cancel_right,
    show stash g 0 = 0 by simp [stash, z], sub_zero] at t
  rw [integralZ_sub, row, t, integralZ_const_mul, integralZ_const_mul] at e
  have cp : PeriodicAngle (cut g) := p.sub ((PeriodicAngle.phase_mul (.neg .one)).smul p)
  have b := bessel_modeZ a cp 0 B
  simp only [← KC.sq_abs, cut_sq, integralZ_const_mul] at b
  have k : 0 ≤ stash g (B+1) := mul_nonneg (pool_pos _).le (sq_nonneg _)
  rw [row]
  karith [b, e, k]

end Schur

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
