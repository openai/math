module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Tests
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Evaluation of the gate expansion

Pass from symbolic estimation to the actual quartic computation.
See Cn4.2 and Cs3.

* `Setup.ansatz`: reconstructed physical waves for the various
  proper slots. Equations compared in scaled normalization
  (with carrier phases factored out). At the end we return to
  physical units; `Setup.expansion` gives the predicted right
  hand side, also applicable at the root.
* `Point`: evaluation assumptions (including costed symbolic setup
  and leaves, tag differentiation law, etc.). Show the connection
  really computes physical jets; show the necessary symbol-type
  estimates (slow modulation).
* `Witness`: accurate match of settings here to the physical
  coefficients. Show off-shell margin (same cancellation as in
  symbolic validity; here there is no mismatch of V to regularize
  away). And show small residuals via comparison of scaled equations
  and the gain of the solves.
* Given such witnesses on a microscopic patch we apply the quartet
  comparison theorem to our ansatz. `physical`: scaled output of
  the driver agrees, to the desired precision, with the actual
  quartic source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

section

open Cc WJ EAlg Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## More paired estimates -/

variable {b : Budget} {g r : Hy ℝ}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy (E × F)}

theorem b_prod (hx : ‖x.1‖ ≲[b] r) (hy : ‖x.2‖ ≲[b] r) : ‖x‖ ≲[b] r :=
  b_le (hx.add hy) (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))))

theorem b_fst (h : ‖x‖ ≲[b] r) : ‖x.1‖ ≲[b] r :=
  b_le h (.of_forall (le_max_left _ _))

theorem b_snd (h : ‖x‖ ≲[b] r) : ‖x.2‖ ≲[b] r :=
  b_le h (.of_forall (le_max_right _ _))

theorem PairBound.fst (h : PairBound b g r x y) : PairBound b g r x.1 y.1 :=
  ⟨b_fst h.left, b_fst h.right, b_fst h.diff⟩

theorem PairBound.snd (h : PairBound b g r x y) : PairBound b g r x.2 y.2 :=
  ⟨b_snd h.left, b_snd h.right, b_snd h.diff⟩
end

namespace PairBound

theorem pow_unit {E : Type*} [NormedRing E] {x y : Hy E} (hx : PairBound b g 1 x y)
    (n : ℕ) : PairBound b g 1 (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.unit_mul hx

protected theorem bil {n : ℕ} {l l' : Hy (Mat n n)} {x x' y y' : Hy (V n)}
    (hl : PairBound b g 1 l l') (hx : PairBound b g 1 x x') (hy : PairBound b g 1 y y') :
    PairBound b g 1 (bil l x y) (bil l' x' y') := by
  unfold SmoothBranching.bil Matrix.mulVec dotProduct
  exact sum fun i => (hx.apply i).unit_mul (sum fun j =>
    ((hl.apply i).apply j).unit_mul (hy.apply j))

theorem resid {I : Type} [Fintype I] {l l' : Hy (LC I ℝ)} {h : Hy ℝ}
    {u v : Hy (Jet2 (I → ℂ))}
    (hl : PairBound b g 1 l l') (hh : ‖h‖ ≲[b] 1)
    (hu : ∀ i, PairBound b g r (coords u i) (coords v i)) :
    PairBound b g r ((hLC h l).resid u) ((hLC h l').resid v) := by
  have hp : PairBound b g 1 h h := self hh
  refine pi fun k => ?_
  simp only [LC.resid, boxJet, LC.lower, LC.a, LC.b, LC.c, hLC, LC.toComplex, Pi.neg_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.map_apply, Complex.real_smul]
  apply neg
  apply add
  · exact sum fun i => sum fun j =>
      ((hl.fst.apply i).apply j).complex.unit_mul (hu ⟨.dd i j, k⟩)
  apply add
  · exact sum fun i => sum fun j =>
      (hp.complex.unit_mul (((hl.snd.fst.apply i).apply k).apply j).complex).unit_mul (hu ⟨.d i, j⟩)
  · exact sum fun j =>
      ((hp.pow_unit 2).complex.unit_mul ((hl.snd.snd.apply k).apply j).complex).unit_mul
        (hu ⟨.val, j⟩)

end PairBound
end

namespace WKB
open scoped Ultra.UPar
open Cc WJ EAlg Ultra Filter Topology
open Param (A q0)
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Differentiating tagged evaluations -/

namespace Setup
variable [UIdx] {s : Setup} {ℓ : V 2} {X : V 4} {t : V 4 → Tagged.Tags}
  {d : ℕ} {S : Slots} {p : P}

structure Low (s : Setup) (t : V 4 → Tagged.Tags) (X : V 4) (i : Fin 4) (j : ℕ) : Prop where
  cd : ContDiffAt ℝ ∞ (fun y => t y i j) X
  chain : ∀ᶠ y in 𝓝 X, ∀ b, pd b (fun y => t y i j) y =
    (pd b (s.w.arg i) y / s.h ^ s.w.tagPower i) • t y i (j + 1)

theorem tracks_of_low (hx : s.Here X) (hp : Tagged.Shape d S p)
    (ht : ∀ i, ∀ j < d, s.Low t X i j) : s.Tracks ℓ t X S p where
  cd := hp.contDiffAt (hx.args_cd ℓ) (fun i _ j hj => (ht i j hj).cd)
  rule b := by
    filter_upwards [hx.near, eventually_all.mpr fun i =>
      eventually_all.mpr fun j : Fin d =>
        (diff_near (ht i j j.isLt).cd).and (ht i j j.isLt).chain]
      with y hy h
    have hd := (hy.args_cd ℓ).differentiableAt (by simp)
    rw [hp.pd_shift hd (fun i _ j hj => (h i ⟨j, hj⟩).1)
      (b := fun i => Complex.ofReal (pd b (s.w.arg i) y / s.h ^ s.w.tagPower i))
      (fun i _ j hj => ((h i ⟨j, hj⟩).2 b).trans Complex.real_smul)]
    simp only [chain, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, R, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [← mul_assoc, ← Complex.ofReal_mul, ← pd_apply hd, hy.args_pd, diff_eq i hp]
    · rw [← mul_assoc, ← Complex.ofReal_mul, shiftRate, hy.x_args, ← mul_div_assoc,
        div_mul_eq_mul_div]

end Setup

theorem ev_of_all {I : Type*} [Finite I] {p : Hy (I → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) := eventually_all.mpr h

theorem finite_constant {I : Type*} [Finite I] (i : Hy I) :
    ∃ j : I, Ev (i = j) := by
  by_contra! h
  exact (ev_not.mp (ev_of_all (fun j => ev_not.mpr (h j)) |>.all i)) (.of_forall rfl)

/-! ## Parameters and losses -/

variable {w : Bool} {s : Hy Setup} {z : Hy (Fin 4 → Cell)} {ℓ : Hy (V 2)}
  {t : Hy (V 4 → Tagged.Tags)} {f : Hy Terms} {x : Hy (V 4)}
  {S : Slots} {r : Hy ℝ}

def Proper (S : Slots) : Prop := S.Nonempty ∧ S.card < 4

theorem Plays.proper {S : Slots} (h : Plays S) : Proper S :=
  ⟨Finset.card_pos.mp (by have := h.1; omega), h.2⟩

theorem proper_singleton (i : Fin 4) : Proper {i} :=
  ⟨Finset.singleton_nonempty _, by simp⟩

theorem proper_child {C : Slots} (he : C.Nonempty) (hs : C ⊂ S) : Proper C :=
  ⟨he, (Finset.card_lt_card hs).trans_le (card_le _)⟩

/-- Allowance for the tags, per slot. -/
def loss : V 4 := fun _ => -100

theorem loss_bound (S : Slots) : Ev (-400 ≤ charge S loss) := by
  refine ev_const.mpr ?_
  simp only [charge, loss, Finset.sum_const, nsmul_eq_mul]
  have : (S.card : ℝ) ≤ 4 := by exact_mod_cast card_le S
  linarith

def blur (w : Bool) : Hy ℝ := if w then 0.97 else 1 - Param.e / 8

section
variable (w : Bool)

theorem blur_std : Std Param.YY (blur w) := by unfold blur; upar

theorem toll_std : Std Param.YY (toll w) := by unfold toll; upar

theorem blur_toll :
    Ev (0.7 ≤ blur w ∧ 0 ≤ toll w ∧ toll w ≤ 0.02 ∧ blur w + toll w < 1) := by
  cases w <;> simp only [blur, toll, Bool.false_eq_true, ↓reduceIte] <;> upar

theorem blur_nn : Ev (0 ≤ blur w) := by upar [blur_toll w]
theorem blur_le : Ev (blur w ≤ 1) := by upar [blur_toll w]

theorem spread_le : Ev (exponent w .spread ≤ blur w) := by
  cases w <;> simp only [exponent, blur, Bool.false_eq_true, ↓reduceIte] <;> upar
end

theorem rent_std (S : Slots) : Std Param.YY (rent w S) := by unfold rent toll; upar

/-! ## Reconstructed fields -/

def shift {E : Type} (a : V 4) (u : V 4 → E) : V 4 → E := fun y => u (-a + y)

section

variable {E : Type}

theorem shift_eval (a x : V 4) (u : V 4 → E) : shift a u (a + x) = u x :=
  congrArg u (neg_add_cancel_left _ _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_shift (i : Fin 4) (a : V 4) (u : V 4 → E) :
    pd i (shift a u) = shift a (pd i u) := by
  funext y
  unfold pd shift
  rw [fderiv_comp_add_left]

theorem grad_shift (a x : V 4) (u : V 4 → E) : grad (shift a u) (a + x) = grad u x := by
  unfold grad
  simp only [pd_shift, shift_eval]

theorem j2_shift (a x : V 4) (u : V 4 → E) : j2 (shift a u) (a + x) = j2 u x := by
  unfold j2 j1 hess
  simp only [grad_shift, shift_eval, pd_shift]

theorem shift_cd (a : V 4) {x : V 4} {u : V 4 → E} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (shift a u) (a + x) :=
  ContDiffAt.comp _ (by simpa) (contDiffAt_const.add contDiffAt_id)
end

def Setup.envelope [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2)
    (t : V 4 → Tagged.Tags) (S : Slots) : CFld :=
  fun y => (s.w.T y ^ tPower S) • (s.waves z S).eval (s.args ℓ y) (t y)

theorem Setup.absolute_phase [UIdx] {s : Setup} (hp : 0 < s.h) (z : Fin 4 → Cell) (ℓ : V 2)
    (t : V 4 → Tagged.Tags) (S : Slots) :
    s.field ℓ t S (s.waves z S) =
      fun y => Micro.cis (s.phase ℓ S y / s.h) • s.envelope z ℓ t S y := by
  funext y
  rw [field, envelope, pre_eq hp, smul_assoc, smul_comm (_ ^ _)]

namespace Setup

variable [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2) (t : V 4 → Tagged.Tags)
  (x : V 4) (S : Slots)

def probe : Jet2 (Ten ℂ) := s.jet S (s.waves z S) (s.args ℓ x) (t x)

def rhsVal : Ten ℂ := (s.rhs z S).eval (s.args ℓ x) (t x)

end Setup

def Setup.ansatz [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2)
    (t : V 4 → Tagged.Tags) (S : Slots) : CFld :=
  shift s.w.mark (s.field ℓ t S (s.waves z S))

/-- Physical expansion corresponding to a scaled right hand side. -/
def Setup.expansion [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2)
    (t : V 4 → Tagged.Tags) (x : V 4) (S : Slots) : Ten ℂ :=
  (s.h ^ 2)⁻¹ • s.pre ℓ S x • pole S (s.w.T x) • s.rhsVal z ℓ t x S

theorem Setup.expansion_root [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2)
    (t : V 4 → Tagged.Tags) (x : V 4) :
    s.expansion z ℓ t x Finset.univ = (s.emit z).source s.w s.h s.s ℓ x (t x) := by
  rw [decode, expansion, pole, ite_eq_right (by simp), one_smul]
  rfl

/-! ## Symbol-type estimates -/

theorem cis_norm (x : ℝ) : ‖Micro.cis x‖ = 1 := by
  rw [Micro.cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

variable [Scale] [Fact Scale.Ok]

omit [Fact Scale.Ok] in
theorem shift_all {a : Hy (V 4)} {p : Hy ℝ} {P : Hy (V 4) → Prop}
    (h : ∀ y : Hy (V 4), Mic p x y → P (a + y)) :
    ∀ y : Hy (V 4), Mic p (a + x) y → P @y := by
  intro y hy
  simpa using h (-a + y) (hy.of_closer (.of_forall (le_of_eq (congrArg _ (by abel)))))

theorem shift_typed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Hy (V 4))
    {p b : Hy ℝ} {u : Hy (V 4 → E)} (hu : Typed p b u x) :
    Typed p b (shift a u) (a + x) :=
  Typed.shift (by simpa)

section
variable {p a : Hy ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem typed_unit {c : Hy E} (hc : ‖c‖ ≲[sub] 1) : Typed p 0 (fun _ => c) x :=
  Typed.const (by simpa)

theorem typed_boost {g : Hy (V 4 → E)} (hg : Typed 0 a g x) (hc : ‖g x‖ ≲[sub] 1)
    (hn : Ev (0 ≤ p)) (hp : Ev (-p ≤ a)) :
    Typed p 0 g x := by
  intro k hk
  refine ⟨(hg k hk).cd, fun j hj => ?_⟩
  rcases ev_or.mp (.of_forall (Nat.eq_zero_or_pos j)) with h | h
  · refine .trans (.of_ev_eq (h.mono fun h => ?_)) (hc.trans (.of_ev_eq (h.mono fun h => ?_)))
    · rw [h, norm_iteratedFDeriv_zero]
    · simp [h]
  · exact ((hg k hk).iter hj).trans (scaleOk.rpow_le (by
      filter_upwards [h, hp, hn] with i hj ha hp
      rw [mul_zero, sub_zero, zero_sub]
      exact le_trans (neg_le_neg (le_mul_of_one_le_left hp (by exact_mod_cast hj))) ha))

theorem typed_unit_scaled {g : Hy (V 4 → ℝ)} (hg : Typed 0 0 g x)
    {c : Hy ℝ} (hc : ‖c‖ ≲[sub] hh ^ (-a)) (hu : ‖g x * c‖ ≲[sub] 1)
    (hn : Ev (0 ≤ p)) (hp : Ev (a ≤ p)) :
    Typed p 0 (fun y => g y * c) x :=
  typed_boost (hg.mul (.const hc)) hu hn (hp.mono fun h => by simpa)

omit [Fact Scale.Ok] in
theorem warm_at {g : ℝ → E} {x : ℝ} (hg : ContDiffAt ℝ ∞ g x) :
    Typed 0 0 g x :=
  (Warm.of_std (P := (· = x)) (.const x) (.of_forall rfl)).typed
    (.const g) (.of_forall (by rintro _ _ rfl; exact hg))

theorem typed_inv {g : Hy (V 4 → ℝ)} (hg : Typed 0 0 g x) (hz : Ev (g x ≠ 0))
    (hc : ‖(g x)⁻¹‖ ≲[sub] hh ^ (-a)) (hn : Ev (0 ≤ p)) (hp : Ev (a ≤ p)) :
    Typed p (-a) (fun y => (g y)⁻¹) x := by
  have e := hz.mono fun h => (mul_inv_cancel₀ h).symm
  have h1 := typed_unit_scaled hg hc (b_congr (by simp; exact .rfl) e) hn hp
  have h2 := ((warm_at (contDiffAt_inv (𝕜 := ℝ) one_ne_zero)).congr_point e).comp
    (f := fun y => g y * (g x)⁻¹) h1
  refine ((h2.mul (.const hc)).congr_cost (.of_forall (zero_add _))).congr ?_
  exact hz.mono fun h => .of_forall fun _ => by
    dsimp only
    rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem typed_carrier {g : Hy (V 4 → ℝ)} (hg : Typed 0 0 g x)
    {c : Hy ℝ} (hc : ‖c⁻¹‖ ≲[sub] hh ^ (-1 : ℝ)) :
    Typed 1 0 (fun y => Micro.cis (g y / c)) x := by
  have h := typed_unit_scaled hg.center hc (by simpa using (b_zero (E := ℝ)))
    (.of_forall zero_le_one) (.of_forall le_rfl)
  have h1 := Typed.comp (g := Micro.cis) (a := 0) (by
    simp only [sub_self, zero_mul]
    exact warm_at (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).cexp) h
  have h2 := h1.mul (typed_unit (c := Micro.cis (g x / c))
    (by simp only [cis_norm]; exact .rfl))
  refine (h2.congr_cost (.of_forall (zero_add _))).congr (.of_forall (.of_forall fun _ => ?_))
  simp only [Micro.cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, div_eq_mul_inv,
    sub_mul, sub_add_cancel]

end

theorem lower_of_inv {x y : Hy ℝ} (h : Cost (-r) y) (he : Ev (x * y = 1)) :
    hh ^ r ≲[sub] x := by
  have hu := ((h.mul (ExactCost.base r).cost).mono
    (.of_forall (neg_add_cancel _).symm.le)).real_one
  exact .trans (.of_ev_eq (he.mono fun he => by rw [← mul_assoc, he, one_mul]))
    (.mul_right .rfl hu)

theorem lower_perturb {x y : Hy ℝ} (hx : hh ^ r ≲[sub] x) (he : Cost (fee + r) (y - x))
    (hr : Std Param.YY r) : hh ^ r ≲[sub] y := by
  have aux {z : Hy ℝ} (hy : y ≲[sub] z) (hd : y - x ≲[sub] z) : hh ^ r ≲[sub] z :=
    hx.trans (by simpa using hy.sub hd)
  rcases sub.total (y - x) y with hd | hd
  · exact aux .rfl hd
  · have := (scaleOk.rpow_lt_rpow (Std.map₂ (show Std Param.YY fee by upar) hr (· + ·)) hr).mpr
      (show Ev (r < fee + r) by upar)
    exact (this ((aux hd .rfl).trans he.real)).elim

/-! ## Pointwise estimates -/

structure Costs (w : Bool) (s : Hy Setup) : Prop where
  valid : Valid costs w s
  shape : Ev s.w.Shape
  pos : Ev (0 < s.h)
  wave : s.h ≐[sub] hh
  den {S : Slots} : Plays S → Ev (s.den S ≠ 0)

theorem Costs.write (h : Costs w s) : Ev (s.w.write = w) :=
  Ev.mono h.valid.write (fun hw => @hw ⟨0, 0⟩ trivial)

theorem Costs.inv_h (h : Costs w s) : ‖s.h⁻¹‖ ≲[sub] hh ^ (-1 : ℝ) := by
  have := (h.wave.rpow sub_powers (.const (-1 : ℝ)) h.pos scaleOk.pos).1.abs
  simpa [Real.rpow_neg_one] using this

structure Point (w : Bool) (s : Hy Setup) (z : Hy (Fin 4 → Cell)) (ℓ : Hy (V 2))
    (t : Hy (V 4 → Tagged.Tags)) (f : Hy Terms) (x : Hy (V 4)) : Prop
    extends Costs w s where
  seed (i : Fin 4) : GoodCell costs {i} 0 (z i)
  eval : EvalAt s.w s.h s.s ℓ x t z f

namespace Point

variable (h : Point w s z ℓ t f x)
include h

theorem here : Ev (s.Here x) := by
  filter_upwards [h.pos, h.shape, h.eval.safe] with i hp hs hn using ⟨hp, hs, hn⟩

theorem tracks {p : Hy P} (hp : Tagged.Good costs S r p) :
    Ev (s.Tracks ℓ t x S p) := by
  obtain ⟨d, hd, hs⟩ := hp.quality.1
  have hl : Ev (∀ i, ∀ j < d, s.Low t x i j) := by
    refine ev_of_all fun i => ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    have hj' := hd.of_le (hj.mono fun h => h.le)
    filter_upwards [(h.eval.typed i j hj').1, h.eval.chain i j hj'] with k hc he using ⟨hc, he⟩
  filter_upwards [h.here, hs, hl] with i hx hs hl using Setup.tracks_of_low hx hs hl

theorem good (hS : Proper S) : GoodCell costs S 0 (s.waves z S) := by
  simpa [charge] using h.valid.waves (d := 0) h.seed hS.1 hS.2

theorem reg (hS : Proper S) :
    Ev (ContDiffAt ℝ ∞ (s.field ℓ t S (s.waves z S)) x) := by
  filter_upwards [h.here, ev_of_all fun k => h.tracks (h.good hS k)] with i hx hv
    using hx.field_cd hv

theorem jet (hS : Proper S) :
    Ev (hJet s.h (j2 (s.field ℓ t S (s.waves z S)) x) =
      s.pre ℓ S x • s.jet S (s.waves z S) (s.args ℓ x) (t x)) := by
  filter_upwards [h.here, ev_of_all fun k => h.tracks (h.good hS k),
    ev_of_all fun j => ev_of_all fun k => h.tracks (h.valid.cov (h.good hS k) j)]
    with i hx hv hv' using hx.field_jet hv hv'

theorem x_gain : ‖x‖ ≲[sub] hh ^ exponent w .spread :=
  b_congr (b_pi fun i => good_real_eval (h.valid.x_gain i) h.eval.vars)
    (h.here.mono fun hx => hx.x_args ℓ)

theorem patch : ‖x‖ ≲[sub] hh ^ q0 :=
  h.x_gain.trans (scaleOk.rpow_le (by
    cases w <;> simp only [exponent, Bool.false_eq_true, ↓reduceIte] <;> upar))

theorem unit : ‖x‖ ≲[sub] 1 :=
  b_congr (b_pi fun i => good_real_unit (h.valid.x i) h.eval.vars)
    (h.here.mono fun hx => hx.x_args ℓ)

theorem time : ‖s.w.T x‖ ≲[sub] 1 := good_real_unit h.valid.time h.unit

theorem ti : ‖(s.w.T x)⁻¹‖ ≲[sub] hh ^ (-toll w) :=
  b_congr (good_real_eval h.valid.ti h.eval.vars)
    (h.here.mono fun hx => hx.ti_args ℓ)

theorem k (S : Slots) : ‖s.k S (s.args ℓ x)‖ ≲[sub] 1 :=
  b_pi fun i => good_real_unit (h.valid.k S i) h.eval.vars

theorem regular {g : Hy (V 4 → ℝ)} (hg : Tagged.GoodReal costs 0 g) :
    Typed 0 0 g x := by
  exact (hg.quality.typed_empty (by decide) (Typed.id (by simpa using h.unit))).map
    Complex.reCLM

theorem time_typed : Typed 0 0 s.w.T x := h.regular h.valid.time

theorem ti_typed :
    Typed (blur w) (-toll w) (fun y => (s.w.T y)⁻¹) x :=
  typed_inv h.time_typed h.eval.safe h.ti (blur_nn w) (by upar [blur_toll w])

theorem args_typed :
    Typed (blur w) 0 (s.args ℓ) x := by
  apply Typed.pi
  intro i
  have hu := b_apply h.eval.vars i
  simp only [Setup.args, Canvas.vars, div_eq_mul_inv] at hu ⊢
  cases i with
  | x j =>
    exact typed_unit_scaled ((Typed.id (by simpa using h.unit)).apply j)
      (b_congr (real_cost.mp (h.valid.pow_inv .spread))
        (h.write.mono fun hw => by rw [Canvas.spread, exponent, hw]))
      hu (blur_nn w) (spread_le w)
  | v =>
    exact typed_unit_scaled (h.regular h.valid.V) (real_cost.mp (h.valid.pow_inv .v))
      hu (blur_nn w) (by unfold exponent; upar [blur_toll w])
  | recip =>
    cases w with
    | false =>
      refine Typed.zero.congr (h.write.mono fun hw => ?_)
      simp [hw]
    | true =>
      have hp : ‖s.h ^ toll true‖ ≲[sub] hh ^ toll true :=
        real_cost.mp (h.valid.pow .recip)
      refine (((Typed.const hp).mul h.ti_typed).congr_cost
        (.of_forall (add_neg_cancel _))).congr (h.write.mono fun hw => ?_)
      simp [hw, toll]
  | angle => exact typed_unit hu

theorem factor_typed (S : Slots) :
    Typed (blur w) (-toll w) (fun y => s.w.T y ^ tPower S) x := by
  have hp : Ev (-toll w ≤ 0) := by upar [toll_nn w]
  have h' := h.time_typed.mono_p (blur_nn w)
  unfold tPower
  split <;> split
  · simp only [show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
    exact h'.mono_cost hp
  · simp only [sub_zero, zpow_ofNat, sq]
    exact ((h'.mul h').congr_cost (.of_forall (zero_add _))).mono_cost hp
  · simpa using h.ti_typed
  · simp only [sub_zero, zpow_zero]
    exact (typed_unit (by simp; exact .rfl)).mono_cost hp

theorem phase_typed (S : Slots) :
    Typed 0 0 (s.phase ℓ S) x := by
  unfold Setup.phase
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Typed.zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hc := good_real_unit (h.valid.freqAmp i) h.eval.vars
    change ‖s.freqAmp ℓ i‖ ≲[sub] 1 at hc
    exact (((typed_unit hc).mul (h.regular (h.valid.U i))).congr_cost (.of_forall (zero_add _))).add ih

theorem carrier_typed (S : Slots) :
    Typed 1 0 (fun y => Micro.cis (s.phase ℓ S y / s.h)) x :=
  typed_carrier (h.phase_typed S) h.inv_h

theorem pre_typed (S : Slots) : Typed 1 (-toll w) (s.pre ℓ S) x :=
  ((((h.factor_typed S).mono_p (blur_le w)).smul (h.carrier_typed S)).congr_cost
    (.of_forall (add_zero _))).congr (h.pos.mono fun hp => .of_eq (Setup.pre_eq hp ℓ S))

theorem eval_typed {p : Hy P} (hp : Tagged.Good costs S r p) :
    Typed (blur w) (r + charge S loss) (fun y => p (s.args ℓ y) (t y)) x := by
  refine hp.quality.typed (by decide) h.args_typed loss fun i _ j hj => ?_
  obtain ⟨k, he⟩ := finite_constant i
  refine ((h.eval.typed k j hj).2.congr ?_).congr_p ?_
  · exact he.mono fun hi => by rw [hi]
  · exact h.write.mono fun hw => by rw [Canvas.blur, hw, blur]

theorem envelope (hS : Proper S) :
    Typed (blur w) (-1000) (s.envelope z ℓ t S) x :=
  ((h.factor_typed S).smul (.pi fun k => h.eval_typed (h.good hS k))).mono_cost
    (by upar [blur_toll w, loss_bound S])

theorem field (hS : Proper S) :
    Typed 1 (-1000) (s.field ℓ t S (s.waves z S)) x := by
  refine Typed.congr ?_ (h.pos.mono fun hp => .of_eq (Setup.absolute_phase hp z ℓ t S))
  refine Typed.pi fun k => ?_
  exact ((h.carrier_typed S).mul (((h.envelope hS).apply k).mono_p (blur_le w))).congr_cost
    (.of_forall (zero_add _))

end Point

/-! ## Compare wave operators and Taylor tables -/

@[upar_def] def precision : Hy ℝ := 1.995 * (A : ℝ)
@[upar_def] def reserve : Hy ℝ := 1.994 * (A : ℝ)
@[upar_def] def threshold : Hy ℝ := 1.993 * (A : ℝ)

theorem precision_unit : hh ^ precision ≲[sub] 1 := by
  simpa using scaleOk.rpow_le (show Ev (0 ≤ precision) by upar)

abbrev Close {E : Type*} [NormedAddCommGroup E] :=
  PairBound (E := E) sub (hh ^ precision)

abbrev SizedClose {E : Type*} [NormedAddCommGroup E] (S : Slots) :=
  Close (E := E) (hh ^ charge S loss)

theorem cost_of_close {E : Type*} [NormedAddCommGroup E] {u v : Hy E}
    (h : SizedClose S u v) : Cost reserve (u - v) :=
  h.diff.trans (.trans
    (.of_ev_eq (scaleOk.pos.mono fun hp => (Real.rpow_add hp _ _).symm))
    (scaleOk.rpow_le (by upar [loss_bound S])))

variable [Clock] [Drum] {n : Hy Fld}

def book : Hy (Fld → V 4 → Table4 ℝ) :=
  fun n X => taylor Reduced.form (state (Z n) X)

/-- Precision hypotheses at the point. -/
structure Accurate (s : Hy Setup) (n : Hy Fld) (x : Hy (V 4)) : Prop where
  chamber : InCh (s.w.mark + x)
  lc : Cost precision (lc n (s.w.mark + x) - s.lin x)
  table (k : ℕ) (i : Fin k → JetIx4) (j : SymIx) :
    Cost precision (book n (s.w.mark + x) k i j - s.tab x k i j)
  high : Ev (∀ k i, 2 < jetDegree i → book n (s.w.mark + x) k i = 0)

structure Witness (w : Bool) (s : Hy Setup) (z : Hy (Fin 4 → Cell)) (ℓ : Hy (V 2))
    (t : Hy (V 4 → Tagged.Tags)) (f : Hy Terms) (n : Hy Fld) (x : Hy (V 4)) : Prop
    extends Point w s z ℓ t f x where
  accurate : Accurate s n x

namespace Setup

variable [UIdx] (s : Setup) (z : Fin 4 → Cell) (ℓ : V 2) (t : V 4 → Tagged.Tags)
  (x : V 4) (S : Slots)

/-- Actual mixed source in scaled normalization. -/
def mixed (n : Fld) : Ten ℂ :=
  mix (hTable s.h (WKB.book n (s.w.mark + x)))
    (fun C => coords (s.probe z ℓ t x C)) S (weight S (s.w.T x : ℂ))

/-- Actual linearized residual in scaled normalization. -/
def resid (n : Fld) : Ten ℂ :=
  (hLC s.h (lc n (s.w.mark + x))).resid (s.probe z ℓ t x S)

end Setup

namespace Witness

variable (h : Witness w s z ℓ t f n x)
include h

theorem h_unit : ‖s.h‖ ≲[sub] 1 :=
  h.wave.1.abs.trans scaleOk.strict.bound

theorem lin : Close 1 (lc n (s.w.mark + x)) (s.lin x) := by
  refine .symm (.from_left_unit precision_unit (b_prod ?_ (b_prod ?_ ?_))
    h.accurate.lc.symm)
  · exact b_pi fun i => b_pi fun j => good_real_unit (h.valid.linA i j) h.unit
  · exact b_pi fun i => b_pi fun k => b_pi fun l => good_real_unit (h.valid.linB i k l) h.unit
  · exact b_pi fun k => b_pi fun l => good_real_unit (h.valid.linC k l) h.unit

theorem table (k : ℕ) (i : Fin k → JetIx4) (j : SymIx) :
    Close 1 (hTable s.h (book n (s.w.mark + x)) k i j) (hTable s.h (s.tab x) k i j) := by
  simp only [hTable]
  split
  · exact (((PairBound.self h.h_unit).complex).pow_unit _).unit_mul
      (.complex (.symm (.from_left_unit precision_unit
        (good_real_unit (h.valid.tab k i j) h.unit) (h.accurate.table k i j).symm)))
  · exact .zero

/-! ## Nonvanishing and symbol lower bound -/

theorem model_lower (hS : Plays S) : hh ^ rent w S ≲[sub] s.model S (s.args ℓ x) := by
  have hd := Cost.of_one (real_unit.mp (h.valid.den_inv hS))
  refine lower_of_inv (hd.mul_left (.of_bound
    (good_real_eval (h.valid.pole_inv S) h.eval.vars))) ?_
  filter_upwards [h.here, h.den hS] with i hx hd
  rw [hx.ti_args, hx.model_args, mul_mul_mul_comm, mul_inv_cancel₀ hd, one_mul]
  unfold pole
  split
  · exact mul_inv_cancel₀ hx.nz
  · exact one_mul _

theorem symbol_lower (hS : Plays S) :
    hh ^ toll w ≲[sub] bil (lc n (s.w.mark + x)).a (s.k S (s.args ℓ x)) (s.k S (s.args ℓ x)) := by
  refine (scaleOk.rpow_le (rent_le w S)).trans (lower_perturb (h.model_lower hS) ?_ (rent_std S))
  have h1 := h.lin.fst.bil (.self (h.k S)) (.self (h.k S))
  refine ((Cost.of_bound h1.diff_unit).mono (by upar [blur_toll w, rent_le w S])).tri ?_
  refine (Cost.of_bound (good_real_eval (h.valid.gap_gain hS) h.eval.vars)).congr ?_
  exact h.here.mono fun hx => by rw [Setup.gap, Setup.symbol, hx.x_args]

/-! ## Residuals in scaled normalization -/

theorem probe (hS : Proper S) (i : JetIx4) :
    ‖coords (s.probe z ℓ t x S) i‖ ≲[sub] hh ^ charge S loss := by
  simpa only [Setup.probe, Setup.coords_jet, zero_add] using
    (h.eval_typed (h.valid.column (h.good hS) i)).val

theorem mixed (S : Slots) :
    Cost reserve (s.mixed z ℓ t x S n - s.rhsVal z ℓ t x S) := by
  refine cost_of_close (S := S) (.congr (y := mix (hTable s.h (s.tab x))
    (fun C => coords (s.probe z ℓ t x C)) S (weight S (s.w.T x : ℂ))) ?_ (.of_forall rfl) ?_)
  · unfold Setup.mixed
    refine .pi (PairBound.mix (rate_law loss) h.table
      (fun _ he hs i => .self (h.probe (proper_child he hs) i)) ?_)
    intro k p
    unfold weight
    split
    · exact (PairBound.self h.time).complex
    · exact .const _
  · exact h.here.mono fun hx => by
      rw [Setup.rhsVal, Setup.rhs_eval, Setup.bookAt, hx.x_args, hx.T_args]
      rfl

theorem tail (hS : Plays S) :
    Cost reserve ((s.tail z S).eval (s.args ℓ x) (t x)) := by
  have ht : GoodCell costs S (fee * depth) (s.tail z S) := by
    simpa [charge] using h.valid.tail (d := 0) h.seed hS
  exact (Cost.of_bound (b_pi fun k => (h.eval_typed (ht k)).val)).mono
    (by upar [loss_bound S])

theorem pole_unit (S : Slots) : Cost 0 (pole S (s.w.T x)) := by
  unfold pole
  split
  · exact Cost.of_one h.time
  · exact Cost.const 1

theorem resid (hS : Plays S) :
    Cost reserve (s.resid z ℓ t x S n - pole S (s.w.T x) • s.rhsVal z ℓ t x S) := by
  unfold Setup.resid
  refine (cost_of_close (S := S) (h.lin.resid h.h_unit
    (fun i => .self (h.probe hS.proper i)))).tri ?_
  refine ((h.pole_unit S).smul_left (h.tail hS)).neg.congr ?_
  filter_upwards [h.here, h.den hS] with i hx hd
  rw [Setup.probe, hx.solved ℓ z hS.1 hd, smul_sub, Setup.rhsVal, sub_right_comm, sub_self,
    zero_sub]

/-! ## Return to physical units, absolute coordinates -/

theorem expand {v u : Hy (Ten ℂ)}
    (hv : Ev (s.h ^ 2 • v = s.pre ℓ S x • u))
    (hu : Cost reserve (u - pole S (s.w.T x) • s.rhsVal z ℓ t x S)) :
    Cost threshold (v - s.expansion z ℓ t x S) := by
  have hc := (Cost.of_bound h.inv_h).pow (.const 2)
  have hp := Cost.of_bound (h.pre_typed S).val
  refine ((hc.smul (hp.smul hu)).mono (by upar [blur_toll w])).congr ?_
  filter_upwards [hv, h.pos] with i he hh
  rw [inv_pow, smul_sub, smul_sub, ← he, inv_smul_smul₀ (pow_ne_zero _ hh.ne')]
  rfl

theorem ansatz_jet (hS : Proper S) :
    Ev (hJet s.h (j2 (s.ansatz z ℓ t S) (s.w.mark + x)) =
      s.pre ℓ S x • s.probe z ℓ t x S) := by
  simp only [Setup.ansatz, j2_shift]
  exact h.jet hS

theorem linear_eqn (hS : Plays S) :
    Cost threshold ((lc n (s.w.mark + x)).toComplex.resid
      (j2 (s.ansatz z ℓ t S) (s.w.mark + x)) - s.expansion z ℓ t x S) := by
  refine h.expand ?_ (h.resid hS)
  refine (h.ansatz_jet hS.proper).mono fun e => ?_
  rw [← resid_hJet, e, LC.resid_smul, Setup.resid]

theorem source (S : Slots) :
    Cost threshold (rootMixed n (s.ansatz z ℓ t) S (s.w.mark + x) -
      s.expansion z ℓ t x S) := by
  have he := (h.pole_unit S).smul_left (h.mixed S)
  simp only [smul_sub] at he
  refine h.expand ?_ he
  have all : Ev (∀ C, Proper C →
      hJet s.h (j2 (s.ansatz z ℓ t C) (s.w.mark + x)) = s.pre ℓ C x • s.probe z ℓ t x C) :=
    ev_of_all fun C => ev_imp.mpr fun hc => h.ansatz_jet (ev_const.mp hc)
  filter_upwards [all, h.accurate.high, h.eval.safe] with i hj hh hn
  have hm := mix_transform s.h hn (s.phasor ℓ x) hh S
    (fun C he hs => hj C (proper_child he hs))
  rw [mul_smul, Complex.coe_smul] at hm
  exact hm

end Witness

/-! ## The comparison -/

theorem model (hw : ∀ y : Hy (V 4), Mic 0.1 x y → Witness w s z ℓ t f n y) :
    RootModel n f (s.ansatz z ℓ t) (s.w.mark + x) where
  reg _ he hl := shift_all fun y hy =>
    ((hw y hy).reg ⟨he, hl⟩).mono (shift_cd _)
  leaf i := by
    refine shift_all fun y hy => ?_
    have h := hw y hy
    refine ⟨shift_typed _ (h.field (proper_singleton i)), ?_⟩
    simp only [Setup.ansatz, shift_eval, Setup.waves_singleton, Setup.field_singleton]
    exact (h.eval.leaf i).trans (scaleOk.rpow_le (by upar))
  equation _ hs hl := shift_all fun y hy =>
    let h := hw y hy
    (h.linear_eqn ⟨hs, hl⟩).tri (h.source _).symm
  oscillation S hs hl := by
    have hx := hw x (.refl _)
    refine ⟨_, _, _, shift s.w.mark (s.phase ℓ S),
      shift s.w.mark (s.envelope z ℓ t S), hx.pos, hx.wave,
      blur_std w, toll_std w, blur_toll w, shift_all fun y hy => ?_⟩
    have h := hw y hy
    have hS : Plays S := ⟨hs, hl⟩
    refine ⟨shift_typed _ (h.phase_typed S), shift_typed _ (h.envelope hS.proper), ?_, ?_⟩
    · simp only [Setup.ansatz, shift_eval]
      exact h.pos.mono fun hp => congrFun (Setup.absolute_phase hp z ℓ t S) y
    · simp only [grad_shift]
      exact (h.symbol_lower hS).trans (.of_ev_eq (h.here.mono fun hx => by rw [hx.grad_phase]))

theorem physical [Quartic] [RootOK] {d : Hy ℝ} (h : Costs w s)
    (hn : ValidN n) (hz : ∀ i : Fin 4, Cell.Quality {i} 0 (z i))
    (hd : Std Param.YY d) (hf : SignalBall d f)
    (he : ∀ y : Hy (V 4), Mic 0.1 x y → EvalAt s.w s.h s.s ℓ y t z f)
    (ha : ∀ y : Hy (V 4), ‖y‖ ≲[sub] hh ^ q0 → Accurate s n y) :
    Cost (1.99 * (A : ℝ)) (qRoot n f (s.w.mark + x) -
      (s.emit z).source s.w s.h s.s ℓ x (t x)) := by
  have hw (y : Hy (V 4)) (hy : Mic 0.1 x y) : Witness w s z ℓ t f n y :=
    let p : Point w s z ℓ t f y := ⟨h, fun i => cell_cost.mpr (hz i), he y hy⟩
    ⟨p, ha y p.patch⟩
  have hx := hw x (.refl _)
  have hq := RootOK.approx _ hx.accurate.chamber hn hd hf (model hw)
  simp only [← Setup.expansion_root]
  exact ((Cost.of_bound hq).mono (by upar)).tri ((hx.source _).mono (by upar))

end WKB

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
