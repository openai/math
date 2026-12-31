module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static.Clear
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Entire
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Analytic interpolation for live packets

We will have to interpolate a prefix of a packet computation as we vary
the underlying digital data. Here we assume that varying the data only
translates the current placement at the start of the relevant scene; then
the rest of the prefix acts as a fixed exact holomorphic lift. If all
reduced coordinates are bounded at the relevant cuts, uniformly for the
complex interpolation, we get an analytic bound on variation, even for
the contact.

A minor convenience is that for analytic estimates on real maps we can
use any complex interpolation and then take real part; see
`CModel.aBound_re`.
Finally we recall the size convention for analog commands and prove
that their action stays well within a buffer. The tight case is the
cubic: after the step the offset power is -0.955*2+1 = -0.91, and
we allow -0.909.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace CModel
open Cplx

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

section

private local instance : StarAddMonoid (Cplx E) where
  star := Cplx.conj
  star_involutive := conj_conj
  star_add := map_add Cplx.conj

private local instance : ContinuousStar (Cplx E) := ⟨Cplx.conj.continuous⟩

private local instance : StarModule ℂ (Cplx E) := ⟨conj_smul⟩

private theorem conj {f : Cplx E → Cplx F} (hd : Differentiable ℂ f) :
    Differentiable ℂ (fun z => Cplx.conj (f (Cplx.conj z))) := by
  intro z
  rw [← conj_conj z]
  exact (hd _).star_star

end

private theorem half_conj (z : Cplx F) :
    (2 : ℂ)⁻¹ • (z + Cplx.conj z) = ofReal z.re := by
  rw [inv_smul_eq_iff₀ two_ne_zero, two_smul ℂ]
  ext <;> simp

variable {r M : ℝ}

private theorem aBound_re_aux [CompleteSpace F] {f : Cplx E → Cplx F}
    (hd : Differentiable ℂ f) (hb : ∀ z, ‖z‖ < r → ‖f z‖ ≤ M) :
    ABound r (fun x => (f (ofReal x)).re) 0 M := by
  have h : Entire (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (fun x => (f (ofReal x)).re) (fun z => (2 : ℂ)⁻¹ • (f z + Cplx.conj (f (Cplx.conj z)))) :=
    ⟨(hd.add (conj hd)).const_smul (2 : ℂ)⁻¹, fun x => by
      change (2 : ℂ)⁻¹ • (f (ofReal x) + Cplx.conj (f (Cplx.conj (ofReal x)))) = ofReal _
      rw [conj_ofReal, half_conj]⟩
  apply h.aBound
  intro z hz
  rw [map_zero, Metric.mem_ball, dist_zero_right] at hz
  have h' := norm_add_le (f z) (Cplx.conj (f (Cplx.conj z)))
  rw [Cplx.conj.norm_map] at h'
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  est [h', hb z hz, hb (Cplx.conj z) ((Cplx.conj.norm_map _).trans_lt hz)]

/-- Real part. -/
def re (a : CModel E X) : X →+ E where
  toFun x := (a.symm x).re
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

variable (a : CModel E X) (b : CModel F Y)

theorem re_inc (x : E) : a.re (a.inc x) = x :=
  congrArg Cplx.re (a.symm_apply_apply (ofReal x))

theorem aBound_re [CompleteSpace F] {f : X → Y}
    (hd : Differentiable ℂ f) (hb : ∀ z, ‖z‖ < r → ‖f z‖ ≤ M) :
    ABound r (fun x => b.re (f (a.inc x))) 0 M :=
  aBound_re_aux (b.symm.differentiable.comp (hd.comp a.differentiable)) fun _ hz =>
    (b.symm.norm_map _).trans_le (hb _ ((a.norm_map _).trans_lt hz))

theorem variation_re [CompleteSpace F] {f : X → Y}
    (hd : Differentiable ℂ f) (hb : ∀ z, ‖z‖ < r → ‖f z - f 0‖ ≤ M) :
    ABound r (fun x => b.re (f (a.inc x)) - b.re (f (a.inc 0))) 0 M := by
  simp only [map_zero, ← map_sub]
  exact aBound_re a b (hd.sub_const _) hb

end CModel

namespace CC.Live

open Lift Pairs

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private structure Var (f : X → Y) (M : ℝ) : Prop where
  diff : Differentiable ℂ f
  bound (x) : ‖x‖ < 1 → ‖f x - f 0‖ ≤ M

variable {M M' : ℝ}

private theorem Var.add {f g : X → Y} (hf : Var f M) (hg : Var g M') :
    Var (fun x => f x + g x) (M + M') where
  diff := hf.diff.add hg.diff
  bound x hx := by
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add (hf.bound x hx) (hg.bound x hx))

private theorem of_bound {f : X → Y} (hd : Differentiable ℂ f)
    (hb : ∀ x, ‖x‖ < 2 → ‖f x‖ ≤ M) :
    Var f (M + M) :=
  ⟨hd, fun x hx => (norm_sub_le ..).trans
    (add_le_add (hb x (hx.trans one_lt_two)) (hb _ (by rw [norm_zero]; exact zero_lt_two)))⟩

variable {d : ℕ} {q v : X → Pairs d ℂ} {A : Lift d ℂ}

private theorem var_cot (h : A.Good) (hd : Differentiable ℂ q)
    (hin : ∀ x, ‖x‖ < 2 → ‖q x‖ ≤ M) (hout : ∀ x, ‖x‖ < 2 → ‖A.f (q x)‖ ≤ M) :
    Var (fun x => A.cot (q x)) (4 * d * M ^ 2) where
  diff := h.toExact.cot.comp hd
  bound x hx := by
    have hr (t : ℂ) (ht : ‖t‖ < 2) : ‖t • x‖ < 2 := by est [ht, hx]
    have hh : Differentiable ℂ (fun t : ℂ => q (t • x)) :=
      hd.comp (differentiable_id.smul_const x)
    simpa only [one_smul, zero_smul] using h.toExact.cot_variation hh
      (fun t ht => hin _ (hr t ht)) (fun t ht => hout _ (hr t ht))

private theorem var_translate (dv : Differentiable ℂ v) (dq : Differentiable ℂ q)
    (hv : ∀ x, ‖x‖ < 2 → ‖v x‖ ≤ 1) (hq : ∀ x, ‖x‖ < 2 → ‖q x‖ ≤ 1) :
    Var (fun x => (translate (v x)).cot (q x)) (2 * d + 2 * d) := by
  simp only [cot_translate, Rat.smul_def]
  apply of_bound
  · have dp := (pqCLM d ℂ).differentiable.comp dv
    exact (dp.clm_apply dq).neg.sub ((dp.clm_apply dv).const_mul _)
  · intro x hx
    apply (norm_sub_le ..).trans
    rw [norm_neg, norm_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one,
      Complex.norm_ofNat]
    est [hv x hx, hq x hx, norm_pq_le (v x) (q x), norm_pq_le (v x) (v x)]

/-- Readout variation limit for reduced size `M` (input, translated, output). -/
def budget (d : ℕ) (M : ℝ) :=
  max (M + M) (4 * d * M ^ 2 + (2 * d + 2 * d) + 4 * d * M ^ 2)

variable {F : Lift d ℂ}

private theorem var_readout
    (hA : A.Good) (hF : F.Good) (dv : Differentiable ℂ v) (dq : Differentiable ℂ q)
    (hM : 2 ≤ M)
    (hq : ∀ x, ‖x‖ < 2 → ‖q x‖ ≤ 2)
    (hf : ∀ x, ‖x‖ < 2 → ‖F.f (q x)‖ ≤ 1)
    (hv : ∀ x, ‖x‖ < 2 → ‖v x‖ ≤ 1)
    (hb : ∀ x, ‖x‖ < 2 → ‖(A * (translate (v x) * F)).f (q x)‖ ≤ M) :
    Var (fun x =>
      ((A * (translate (v x) * F)).f (q x),
       (A * (translate (v x) * F)).cot (q x))) (budget d M) := by
  have hf' := var_cot hF dq (fun x hx => (hq x hx).trans hM)
    (fun x hx => (hf x hx).trans (one_le_two.trans hM))
  have df := hF.f.comp dq
  have both := hf'.add (var_translate dv df hv hf)
  have join : Differentiable ℂ (fun x => (translate (v x) * F).f (q x)) := df.add dv
  have ok (x) (hx : ‖x‖ < 2) : ‖(translate (v x) * F).f (q x)‖ ≤ M := by
    change ‖F.f (q x) + v x‖ ≤ M
    est [hf x hx, hv x hx, hM]
  have h₁ := of_bound (hA.f.comp join) hb
  have h₂ := both.add (var_cot hA join ok hb)
  simp only [cot_mul]
  exact ⟨h₁.diff.prodMk h₂.diff, fun x hx => max_le_max (h₁.bound x hx) (h₂.bound x hx)⟩

end

variable {d : ℕ} {k : Knobs} {n : ℕ}

/-- Complex interpolation argument for erasing s. -/
def mask (k : Knobs) (n : ℕ) (s : Finset (Seg k)) : Seg k → ℂ :=
  fun i => (Mask.mute (δ k n ^ 2) s i : ℂ)

theorem reach_pos (k n) : 0 < Packet.reach k n :=
  Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _

theorem reach_le_one (k n) : Packet.reach k n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (k.lo_pos _).le)

/-- Enlarged reach. -/
def buffer (k : Knobs) (n : ℕ) := 2 * Packet.reach k n

open CModel

/-- Interpolate continuations varying by a translation. -/
theorem continuation {A F : Lift d ℂ} {v : (Seg k → ℂ) → Pairs d ℂ} {M : ℝ}
    (hA : A.Good) (hF : F.Good) (dv : Differentiable ℂ v)
    (hM : 2 ≤ M)
    (hf : ∀ z, ‖z‖ ≤ buffer k n → ‖F.f z‖ ≤ 1)
    (hv : ∀ x, ‖x‖ ≤ 2 → ‖v x‖ ≤ 1)
    (hb : ∀ x, ‖x‖ ≤ 2 → ∀ z, ‖z‖ ≤ buffer k n →
      ‖(A * (translate (v x) * F)).f z‖ ≤ M) :
    ∃ g : (Seg k → ℝ) × Pairs d ℝ → Pairs d ℝ × ℝ,
      ABound 1 (fun x => g x - g 0) 0 (budget d M) ∧
      ∀ s (G : Lift d ℂ), G.Real → G = A * (translate (v (mask k n s)) * F) →
        ∀ z, (G.realPart.f (Packet.reach k n • z), G.realPart.cot (Packet.reach k n • z)) =
          g (Mask.mute (δ k n ^ 2) s, z) := by
  let X := (Seg k → ℂ) × Pairs d ℂ
  let a : CModel ((Seg k → ℝ) × Pairs d ℝ) X :=
    (CModel.pi fun _ => scalar).prod model
  let b := CModel.prod (model (d := d)) scalar
  let q : X → Pairs d ℂ := fun x => (Packet.reach k n : ℂ) • x.2
  have ds : Differentiable ℂ (fun x : X => x.2) := differentiable_snd
  have dq : Differentiable ℂ q := ds.const_smul (Packet.reach k n : ℂ)
  have h₁ (x : X) (hx : ‖x‖ < 2) := (norm_fst_le x).trans hx.le
  have h₂ (x : X) (hx : ‖x‖ < 2) : ‖q x‖ ≤ buffer k n := by
    unfold buffer q
    rw [norm_smul, Complex.norm_real]
    est [hx, norm_snd_le x, reach_pos k n]
  have hb₂ : buffer k n ≤ 2 := by unfold buffer; est [reach_le_one k n]
  have h := var_readout hA hF (dv.comp differentiable_fst) dq hM
    (fun x hx => (h₂ x hx).trans hb₂) (fun x hx => hf _ (h₂ x hx))
    (fun x hx => hv _ (h₁ x hx)) (fun x hx => hb _ (h₁ x hx) _ (h₂ x hx))
  refine ⟨_, variation_re a b h.diff h.bound, fun s G hG e z => ?_⟩
  let z' := Complex.ofRealHom (Packet.reach k n) • castVec Complex.ofRealHom z
  change _ = b.re
    ((A * (translate (v (mask k n s)) * F)).f z',
     (A * (translate (v (mask k n s)) * F)).cot z')
  unfold z'
  rw [← e, ← castVec_smul, hG.rel.f, hG.rel.cot]
  exact (b.re_inc _).symm

end CC.Live
end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live

open Filter NC Two

/-- Size limit for offsets after the analog action. -/
def tip (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-0.909 * k.A)

/-- Static-frame size while carrying the packet and raw offsets. -/
def load (k : Knobs) (n : ℕ) := tip k n + k.live n

theorem tip_pos (k n) : 0 < tip k n := by unfold tip scaleL; positivity

theorem load_pos (k n) : 0 < load k n := add_pos (tip_pos k n) (grain_pos ..)

variable {d : ℕ} [NeZero d] (k : Knobs) (n : ℕ)

private def maxCoeff (m : ℕ) : ℝ :=
  k.h n ^ 2 * (k.h n)⁻¹ ^ m * 3

private theorem scales [k.Strong] (m : ℕ) (hm : m ≤ 3) :
    ∀ᶠ n in atTop, maxCoeff k n m ≤ Static.limit k n m ∧
      load k n + maxCoeff k n m * load k n ^ (m - 1) ≤ radius k n ∧
      buffer k n + maxCoeff k n m * buffer k n ^ (m - 1) ≤ tip k n := by
  have hm' : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  have h : (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast show m ≤ m - 1 + 1 from by omega
  apply Eventually.and
  · rates scaleL.tendsto [hm']
  apply Eventually.and
  · rates scaleL.tendsto [hm', h]
  · rates scaleL.tendsto [hm', h]

/-- Strength in section units. -/
def force (a : Cmd d) : ℝ :=
  k.h n ^ 2 * (k.h n)⁻¹ ^ a.shape.degree * a.time (k.eta n)

theorem action (a : Cmd d) :
    Packet.action k n a = a.shape.lift (force k n a : ℂ) := by
  unfold Packet.action force
  rw [Cmd.elem]
  change Lift.rescale _ (a.shape.lift _) = _
  rw [Shape.rescale_lift, Shape.weight, Units.val_inv_eq_inv_val, Units.val_mk0,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_inv]
  congr 2
  exact (Cmd.map_time Complex.ofRealHom ..).symm

section
omit [NeZero d]

private def Digit (n : ℕ) (t : ℝ) := |t| ≤ 3 ∧ DyadAt n t

private theorem Digit.neg {n t} (h : Digit n t) : Digit n (-t) :=
  ⟨(abs_neg t).trans_le h.1, h.2.neg⟩

private theorem signed (b : Bool) {x : ℚ} (h : Digit n (algebraMap ℚ ℝ x)) :
    Digit n (algebraMap ℚ ℝ (if b then -x else x)) := by
  split
  · rw [map_neg]
    exact h.neg
  · exact h

private theorem time (a : Cmd d) {j : ℕ} (hj : 1 ≤ j) (hn : n ≤ j) :
    Digit j (a.time (k.eta n)) := by
  have he : Digit j (k.eta n) := by
    constructor
    · rw [abs_of_pos (grain_pos _ _)]
      exact (grain_le_one ..).trans (by est)
    · rw [k.eta_def]
      refine (DyadAt.inv_two_pow _).mono ((Nat.ceil_le.mpr ?_).trans hn)
      exact mul_le_of_le_one_left (Nat.cast_nonneg _)
        ((mul_le_of_le_one_left (k.lo_pos _).le (k.lo_le_one _)).trans (k.lo_le_one _))
  have hz : Digit j 0 := ⟨by est, DyadAt.zero⟩
  cases a with
  | hatch => exact hz
  | negSmall => exact he.neg
  | letter b =>
    rw [Cmd.time, Letter.time]
    split
    · exact he
    cases b with
    | blank | small => rw [Letter.nominal, map_zero]; exact hz
    | trans => apply signed; rw [map_one]; exact ⟨by est, DyadAt.one⟩
    | cube => apply signed; rw [map_ofNat]; exact ⟨by est, DyadAt.ofNat _⟩
    | linear =>
      apply signed
      rw [one_div, map_inv₀, map_ofNat, ← pow_one (2 : ℝ)]
      exact ⟨by rw [pow_one]; est, (DyadAt.inv_two_pow _).mono hj⟩

theorem abs_time (a : Cmd d) : |a.time (k.eta n)| ≤ 3 :=
  (time k n a (Nat.le_max_left ..) (Nat.le_max_right ..)).1

end

private theorem force_facts (a : Cmd d) (hn : 1 ≤ n) :
    |force k n a| ≤ maxCoeff k n a.shape.degree ∧ DyadAt (10 * n) (force k n a) := by
  obtain ⟨ht, hd⟩ := time k n a hn le_rfl
  constructor
  · have hp : 0 ≤ k.h n ^ 2 * (k.h n)⁻¹ ^ a.shape.degree := by positivity
    rw [force, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left ht hp
  · have hh : DyadAt n (k.h n) :=
      (DyadAt.inv_two_pow _).mono (Nat.ceil_le.mpr
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (k.lo_le_one _)))
    have hi : DyadAt 0 (k.h n)⁻¹ := by
      rw [k.h_def, inv_inv]
      simpa only [Nat.mul_zero] using (DyadAt.ofNat (k := 0) 2).pow (k.yawBits n)
    exact (((hh.pow _).mul (hi.pow _)).mul hd).mono (by rw [Nat.mul_zero]; omega)

omit [NeZero d] in
private theorem bound_step {t r M : ℝ} (s : Shape d) (hb : |t| ≤ M)
    {z : Pairs d ℂ} (hz : ‖z‖ ≤ r) :
    ‖s.step (t : ℂ) z‖ ≤ r + M * r ^ (s.degree - 1) := by
  refine (Shape.norm_step_le ..).trans (add_le_add hz ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (pow_nonneg (norm_nonneg _) _) ((abs_nonneg _).trans hb)

/-- Static shear request for use in packets. -/
structure Request (s : Shape d) (t : ℝ) : Prop where
  demand : Static.Demand k n 10 s t
  room (z : Pairs d ℂ) : ‖z‖ ≤ load k n → z ∈ domain k n s t

structure Bounds (d : ℕ) [NeZero d] (k : Knobs) (n : ℕ) : Prop where
  le_one : tip k n ≤ 1
  depth : buffer k n ≤ tip k n
  load : Live.load k n ≤ radius k n
  action (a : Cmd d) : Request k n a.shape (force k n a)
  size (a : Cmd d) (z) : ‖z‖ ≤ buffer k n → ‖(Packet.action k n a).f z‖ ≤ tip k n
  nudge (x : Axis d) (t) : |t| ≤ 2 * k.live n → DyadAt (10 * n) t → Request k n (.lin x) t

theorem Bounds.zero {k n} (h : Bounds d k n) (s : Shape d) : Request k n s 0 := by
  refine ⟨⟨?_, DyadAt.zero⟩, fun z hz => ⟨hz.trans h.load, ?_⟩⟩
  · rw [abs_zero]; unfold Static.limit scaleL; positivity
  · rw [Complex.ofReal_zero, Shape.step, zero_smul, add_zero]
    exact hz.trans h.load

theorem eventually_bounds (d : ℕ) [NeZero d] (k : Knobs) [k.Strong] :
    ∀ᶠ n in atTop, Bounds d k n := by
  filter_upwards [eventually_ge_atTop 1,
    show ∀ᶠ n in atTop, tip k n ≤ 1 from by rates scaleL.tendsto,
    show ∀ᶠ n in atTop, buffer k n ≤ tip k n from by rates scaleL.tendsto,
    show ∀ᶠ n in atTop, 2 * k.live n ≤ Static.limit k n 1 from by rates scaleL.tendsto,
    show ∀ᶠ n in atTop, load k n + 2 * k.live n ≤ radius k n from by rates scaleL.tendsto,
    eventually_all.mpr fun a : Cmd d => scales k _ (Static.degree_bound a.shape)]
    with n hn h₁ h₂ ht hr h
  have hl : load k n ≤ radius k n := (le_add_of_nonneg_right (by positivity)).trans hr
  refine ⟨h₁, h₂, hl, fun a => ?_, fun a z hz => ?_, fun x t hb hd => ?_⟩
  · obtain ⟨hb, hd⟩ := force_facts k n a hn
    exact ⟨⟨hb.trans (h a).1, hd⟩, fun z hz =>
      ⟨hz.trans hl, (bound_step _ hb hz).trans (h a).2.1⟩⟩
  · rw [action, Shape.f_lift]
    exact (bound_step _ (force_facts k n a hn).1 hz).trans (h a).2.2
  · refine ⟨⟨hb.trans ht, hd⟩, fun z hz => ⟨hz.trans hl, (bound_step _ hb hz).trans ?_⟩⟩
    rw [Shape.degree, Nat.sub_self, pow_zero, mul_one]
    exact hr

theorem good_action (a : Cmd d) : (Packet.action k n a).Good := by
  rw [action]
  exact Lift.Good.shape ..

variable {α : Type} {m : NC.Mode} {C : Ctx α} {n : α → ℕ} {a : α → Cmd d}

omit [NeZero d] in
private theorem by_letter (ha : Runs m C a) {f : α → Cmd d → ℝ}
    (h : ∀ b, RunsQ m C (fun i => f i b)) :
    RunsQ m C (fun i => f i (a i)) := by
  choose q hq e using h
  exact ⟨fun i => q (a i) i, ha.finite_bind (g := fun i b => q b i) hq,
    (eventually_all.mpr e).mono fun i hi => hi _⟩

@[nc] theorem runs_force (hn : Runs m C n) (pn : C.Poly n) (ha : Runs m C a) :
    RunsQ m C (fun i => force k (n i) (a i)) := by
  have he : RunsQ m C (fun i => k.eta (n i)) := by
    unfold Knobs.eta grain
    nc
  have hh : RunsQ m C (fun i => k.h (n i)) := by
    unfold Knobs.h grain
    nc
  refine by_letter ha (f := fun i => force k (n i)) fun b => ?_
  unfold force
  apply RunsQ.mul (by nc)
  cases b with
  | hatch => exact RunsQ.zero
  | negSmall => exact he.neg
  | letter c =>
    unfold Cmd.time Letter.time
    exact RunsQ.ite (Runs.const _) he (RunsQ.ratCast _)

@[nc] theorem runs_action (hn : Runs m C n) (pn : C.Poly n) (ha : Runs m C a) :
    RunsLift m C (fun i => Packet.action k (n i) (a i)) := by
  have ht := (runs_force k hn pn ha).runsR
  simp only [action]
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {d : ℕ} [NeZero d]

theorem Cmd.lift_complex (a : Cmd d) (η : ℝ) :
    (a.elem (η : ℂ)).lift = a.shape.lift ((a.time η : ℝ) : ℂ) :=
  congrArg a.shape.lift (a.map_time Complex.ofRealHom _).symm

theorem Cmd.good (a : Cmd d) (η : ℝ) : (a.elem (η : ℂ)).lift.Good := by
  rw [lift_complex]
  exact Lift.Good.shape ..

namespace CC.Packet

theorem trans_eq_qtrans (t : ℝ) :
    trans (d := d) t = CB.qtrans (Pi.single 0 t) :=
  (CB.qtrans_single ..).symm

theorem trans_good (t : ℝ) : (trans (d := d) t).Good :=
  Lift.Good.shape _ _

theorem trans_f (t : ℝ) (z : Pairs d ℂ) :
    (trans t).f z = z + Pi.single (.inl 0) (t : ℂ) := by
  rw [trans, Shape.lift_lin, Lift.f_translate, Axis.vec, ← Pi.single_smul', Axis.sign,
    smul_eq_mul, mul_one]
  rfl

theorem trans_cot (t : ℝ) (z : Pairs d ℂ) : (trans t).cot z = 0 := by
  rw [trans_eq_qtrans, CB.cot_qtrans]

theorem action_norm_zero (k : Knobs) (n : ℕ) (a : Cmd d) :
    ‖(action k n a).f 0‖ ≤ 3 * k.h n := by
  rw [action, Lift.f_rescale, smul_zero, Units.smul_def, norm_smul, Units.val_mk0,
    Complex.norm_real, Real.norm_of_nonneg (grain_pos _ _).le, mul_comm 3,
    Cmd.lift_complex, Shape.f_lift]
  refine mul_le_mul_of_nonneg_left ((Shape.norm_step_le ..).trans ?_) (grain_pos ..).le
  rw [norm_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ le_rfl zero_le_one)).trans
    (Live.abs_time ..)

end CC.Packet
end OAI.MathematicalPhysics.NewtonianGravity.Three
