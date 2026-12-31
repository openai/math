module

public import OAI.MathematicalPhysics.NewtonianGravity.Read
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Synthesis
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
public import OAI.MathematicalPhysics.NewtonianGravity.Jet
import OAI.MathematicalPhysics.NewtonianGravity.Two.Power

noncomputable section

/-!
## Translation lemma for the cocycle calculation

A polynomial-valued cocycle on the dyadic translations, under the action by
translating the variable, is always a difference of one polynomial. Degree
is controlled by the degrees at unit translations, or (as here) fixed quarter
translations. This is the discrete substitute for integrating a closed one-form
over translations.

Strategy:

* Finite difference `delta` lowers polynomial degree; it admits primitives
  by summation by parts with rising factorials.
* Thus in any axis direction the cocycle coincides with differences of a
  polynomial, for all dyadic steps: agreement propagates from a unit step
  since the cocycle equation doubles a step with no ambiguity (no polynomial
  is antiperiodic except zero).
* On dyadic points a primitive for the whole cocycle is just `Y x = c(x)(0)`.
  The previous step lets us extend this polynomially by adding axes one at
  a time. Finish by continuity.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
namespace Translation

open scoped ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {f : E → F}

/-! ### Difference lowers degree -/

def delta (v : E) (f : E → F) (x : E) : F := f (x + v) - f x

lemma top_const (hf : IsPoly k f) (x y : E) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y :=
  is_const_of_fderiv_eq_zero (hf.smooth.differentiable_iteratedFDeriv
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (fun _ =>
    norm_eq_zero.mp (by rw [norm_fderiv_iteratedFDeriv, hf.vanishes, norm_zero])) x y

lemma shift (hf : IsPoly k f) (v : E) : IsPoly k (fun x => f (x + v)) := by
  simp_rw [add_comm _ v]
  exact hf.translate v

lemma lower (hf : IsPoly (k + 1) f) (v : E) : IsPoly k (delta v f) where
  smooth := (shift hf v).smooth.sub hf.smooth
  vanishes _ :=
    (iteratedFDeriv_sub_apply (shift hf v).contDiff.contDiffAt
      hf.contDiff.contDiffAt).trans <| sub_eq_zero.mpr <|
      (iteratedFDeriv_comp_add_right ..).trans (top_const hf _ _)

lemma no_antiperiod (hf : IsPoly k f) {v : E} (h : ∀ x, f x + f (x + v) = 0)
    (x : E) : f x = 0 := by
  induction k generalizing f
  all_goals
    suffices hd : f (x + v) = f x by
      exact (smul_eq_zero.mp (show (2 : ℝ) • f x = 0 by
        rw [two_smul]; exact hd ▸ h x)).resolve_left two_ne_zero
  · exact hf.eq_const _ _
  case succ k ih =>
    apply sub_eq_zero.mp
    exact ih (lower hf v) (fun _ => by
      rw [delta, delta, sub_add_sub_comm, h, h, sub_self])

/-! ### Primitive by summation by parts -/

/-- Rising factorial normalized by factorial. -/
def rise : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => (n + 1 : ℝ)⁻¹ * t * rise n (t + 1)

lemma rise_diff (n : ℕ) (t : ℝ) :
    rise (n + 1) (t + 1) = rise (n + 1) t + rise n (t + 1) := by
  induction n generalizing t with
  | zero => simp only [rise, Nat.cast_zero, zero_add, inv_one, one_mul, mul_one]
  | succ n ih =>
    rw [rise, rise.eq_2 t (n + 1), ih (t + 1), rise, Nat.cast_succ]
    field_simp
    ring

lemma rise_poly {g : E → ℝ} (hg : IsPoly 1 g) (n : ℕ) :
    IsPoly n (fun x => rise n (g x)) := by
  induction n generalizing g with
  | zero => exact IsPoly.const _
  | succ n ih =>
    exact ((hg.const_smul ((n : ℝ) + 1)⁻¹).mul (ih (hg.add (IsPoly.const 1)))).mono (by omega)

lemma primitive_aux (hf : IsPoly k f) (v : E)
    (L : E →L[ℝ] ℝ) (hv : L v = 1) (n : ℕ) :
    ∃ Y, IsPoly (n + 1 + k) Y ∧ ∀ x, delta v Y x = rise n (L x + 1) • f x := by
  induction k generalizing f n
  all_goals
    let Z (x : E) := rise (n + 1) (L x) • f x
    have pZ := (rise_poly (IsPoly.linear L) (n + 1)).smul hf
    have dZ (x : E) : delta v Z x =
        rise n (L x + 1) • f x + rise (n + 1) (L x + 1) • delta v f x := by
      simp only [delta, Z, map_add, hv, smul_sub]
      rw [← add_sub_assoc, add_comm (_ • f x), ← sub_sub_eq_add_sub, ← sub_smul,
        rise_diff, add_sub_cancel_right]
  case zero =>
    exact ⟨Z, pZ, fun x => by
      rw [dZ, delta, hf.eq_const (x + v) x, sub_self, smul_zero, add_zero]⟩
  case succ k ih =>
    obtain ⟨Y, pY, dY⟩ := ih (lower hf v) (n + 1)
    exact ⟨fun x => Z x - Y x, pZ.sub (pY.mono (by omega)), fun x => by
      rw [delta, sub_sub_sub_comm]
      change delta v Z x - delta v Y x = _
      rw [dZ, dY, add_sub_cancel_right]⟩

lemma has_primitive (hf : IsPoly k f) (v : E) (L : E →L[ℝ] ℝ) (hv : L v = 1) :
    ∃ Y, IsPoly (k + 1) Y ∧ ∀ x, delta v Y x = f x := by
  rw [Nat.add_comm k 1]
  simpa only [rise, one_smul] using primitive_aux hf v L hv 0

/-! ### Dyadic translations along one direction -/

lemma propagate (hf : IsPoly k f) (v : E) (c : ℝ → E → F)
    (hpoly : ∀ {a}, IsDyad a → ∃ n, IsPoly n (c a))
    (hadd : ∀ {a b}, IsDyad a → IsDyad b → ∀ x, c (a + b) x = c a x + c b (x + a • v))
    (h : ∀ x, delta v f x = c 1 x) :
    ∀ {a}, IsDyad a → ∀ x, delta (a • v) f x = c a x := by
  let r a x := delta (a • v) f x - c a x
  have hr {a b} (ha : IsDyad a) (hb : IsDyad b) x :
      r (a + b) x = r a x + r b (x + a • v) := by
    dsimp only [r, delta]
    rw [hadd ha hb, add_smul, ← add_assoc, sub_add_sub_comm,
      add_comm (_ - f x), sub_add_sub_cancel]
  have h1 x : r 1 x = 0 := by simp only [r, one_smul, h, sub_self]
  have step (a : ℤ) x : r (↑(a + 1)) x = r a x := by
    rw [Int.cast_add, Int.cast_one, hr (IsDyad.intCast _) IsDyad.one, h1, add_zero]
  have hi (z : ℤ) x : r z x = 0 := by
    induction z using Int.induction_on with
    | zero => rw [← step, zero_add, Int.cast_one, h1]
    | succ _ ih => rw [step, ih]
    | pred _ ih => rw [← step, sub_add_cancel, ih]
  rintro a ⟨n, z, he⟩ x
  apply sub_eq_zero.mp
  change r a x = 0
  induction n generalizing a x with
  | zero =>
    rw [pow_zero, mul_one] at he
    rw [he, hi]
  | succ n ih =>
    have hd : IsDyad a := ⟨_, _, he⟩
    obtain ⟨m, hm⟩ := hpoly hd
    have hp : IsPoly (max k m) (r a) :=
      (((shift hf _).sub hf).mono (le_max_left ..)).sub (hm.mono (le_max_right ..))
    exact no_antiperiod hp (fun _ =>
      (hr hd hd _).symm.trans (ih (by rwa [← mul_two, mul_assoc, ← pow_succ']) _)) x

theorem fderiv_of_const_difference (hf : IsPoly k f) {v : E} {w : F}
    (h : ∀ y, f (y + v) - f y = w) (x : E) :
    fderiv ℝ f x v = w := by
  let line (a : ℝ) := x + a • v
  have he : (fun a => f (line a) - f x) = (fun a => a • w) :=
    Continuous.ext_on IsDyad.dense
      ((hf.smooth.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).sub continuous_const)
      (continuous_id.smul continuous_const) fun _ ha =>
        propagate hf v (fun a _ => a • w) (fun _ => ⟨0, IsPoly.const _⟩)
          (fun _ _ _ => add_smul ..) (fun _ => by rw [delta, h, one_smul]) ha x
  have d : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hd := (hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ d
  rw [show line 0 = x by simp only [line, zero_smul, add_zero]] at hd
  apply (hd.sub_const (f x)).unique
  rw [Function.comp_def, he]
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w

/-! ### Assembly -/

variable {d : ℕ} {c : PC d → PC d → F}

def Covered (k : ℕ) (c : PC d → PC d → F) (A : PC d → PC d) : Prop :=
  IsPoly 1 A ∧ ∃ Y, IsPoly (k + 1) Y ∧
    ∀ z, DyadPoint z → DyadPoint (A z) ∧ c (A z) 0 = Y z

variable (hp : ∀ v, DyadPoint v → ∃ n, IsPoly n (c v))
  (ha : ∀ v w, DyadPoint v → DyadPoint w →
      ∀ x, c (v + w) x = c v x + c w (x + v))

include hp ha in
lemma Covered.step {A} (hA : Covered k c A)
    (e : PC d) (he : DyadPoint e) (h : IsPoly k (c ((1 / 4 : ℝ) • e)))
    (L : PC d →L[ℝ] ℝ) (hl : L e = 1) (hd : ∀ z, DyadPoint z → IsDyad (L z)) :
    Covered k c (fun z => L z • e + A z) := by
  obtain ⟨pA, Y, pY, hY⟩ := hA
  let v := (1 / 4 : ℝ) • e
  have hv : DyadPoint v := he.smul (by
    rw [show (1 / 4 : ℝ) = 1 / 2 / 2 by norm_num]
    exact IsDyad.one.div_two.div_two)
  obtain ⟨Z, pZ, dZ⟩ := has_primitive h v ((4 : ℝ) • L) (by
    simp only [smul_apply, v, map_smul, hl, smul_eq_mul]; norm_num)
  simp_rw [add_comm (_ • e)]
  have pB := pA.add ((IsPoly.linear L).smul_const e)
  refine ⟨pB, fun z => Y z + (Z (A z + L z • e) - Z (A z)),
    pY.add (((pZ.comp pB).sub (pZ.comp pA)).mono (mul_one _).le), fun z hz => ?_⟩
  obtain ⟨hAz, hy⟩ := hY z hz
  have hw := he.smul (hd z hz)
  refine ⟨hAz.add hw, ?_⟩
  have ht := propagate pZ v (fun t => c (t • v)) (fun ht => hp _ (hv.smul ht))
    (fun ht hs x => by rw [add_smul]; exact ha _ _ (hv.smul ht) (hv.smul hs) x)
    (fun x => by rw [one_smul]; exact dZ x)
    ((IsDyad.ofNat 4).mul (hd z hz)) (A z)
  rw [show (4 * L z) • v = L z • e by
    rw [show v = (1 / 4 : ℝ) • e from rfl, smul_smul, mul_comm 4, mul_assoc]; norm_num] at ht
  rw [ha _ _ hAz hw, zero_add, hy, ← ht]; rfl

lemma expand (z : PC d) :
    ∑ i, (z.1 i • eQ i + z.2 i • eP i) = z := by
  simp only [eQ, eP, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_zero,
    ← Pi.single_smul, smul_eq_mul, mul_one]
  exact Prod.ext (Prod.fst_sum.trans (Finset.univ_sum_single z.1))
    (Prod.snd_sum.trans (Finset.univ_sum_single z.2))

open ContinuousLinearMap in
include hp ha in
lemma cover (hq : ∀ i, IsPoly k (c ((1 / 4 : ℝ) • eQ i)))
    (hr : ∀ i, IsPoly k (c ((1 / 4 : ℝ) • eP i))) :
    Covered k c (fun z => z) := by
  suffices aux : ∀ s : Finset (Fin d), Covered k c
      (fun z => ∑ i ∈ s, (z.1 i • eQ i + z.2 i • eP i)) by
    simpa only [expand] using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact ⟨IsPoly.zero, fun _ => c 0 0, IsPoly.const _, fun _ _ => ⟨.zero, rfl⟩⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, add_assoc]
    let P := proj (R := ℝ) (φ := fun _ => ℝ) i
    have one : (Pi.single i 1 : Rn d) i = 1 := Pi.single_eq_same ..
    exact (ih.step hp ha _ (.eP i) (hr i) (P ∘L snd ℝ _ _)
      one (fun _ hz => hz.2 i)).step hp ha _ (.eQ i) (hq i)
      (P ∘L fst ℝ _ _) one (fun _ hz => hz.1 i)

include hp ha in
/-- The translation cocycle is a coboundary. -/
theorem coboundary (hq : ∀ i, IsPoly k (c ((1 / 4 : ℝ) • eQ i)))
    (hr : ∀ i, IsPoly k (c ((1 / 4 : ℝ) • eP i))) :
    ∃ Y, IsPoly (k + 1) Y ∧ ∀ v, DyadPoint v → ∀ x, c v x = Y (x + v) - Y x := by
  obtain ⟨-, Y, pY, hY⟩ := cover hp ha hq hr
  refine ⟨Y, pY, fun v hv => ?_⟩
  obtain ⟨n, h⟩ := hp v hv
  refine congrFun (Continuous.ext_on DyadPoint.dense h.smooth.continuous
    ((shift pY v).smooth.continuous.sub pY.smooth.continuous) fun x hx => ?_)
  rw [← (hY _ (DyadPoint.add hx hv)).2, ← (hY _ hx).2, ha _ _ hx hv,
    zero_add, add_sub_cancel_left]

end Translation
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-! ## Relations and rigidity -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Symp Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

local notation "T" => Equiv.addRight
local infixr:65 " ⋆ " => Equiv.trans

variable {d k : ℕ} {f g : PC d ≃ PC d}

/-! ### Reachability -/

@[expose] public def Reachable (f : PC d ≃ PC d) : Prop :=
  ∃ l, run Tick.equiv l = f

public lemma Reachable.ratio (hf : Reachable f) : Ratio f 1 := by
  obtain ⟨_, rfl⟩ := hf
  exact Tick.run_ratio _

lemma Reachable.trans (hf : Reachable f) (hg : Reachable g) : Reachable (f ⋆ g) := by
  obtain ⟨_, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  exact ⟨_, run_append ..⟩

lemma Tick.dyad_time (t : Tick d) : IsDyad t.time := by
  have h : IsDyad (1 / 4) := ⟨2, 1, by norm_num⟩
  rw [time]
  split
  · exact h
  · exact h.neg

lemma Reachable.act (hf : Reachable f) {x : PC d} (hx : DyadPoint x) : DyadPoint (f x) := by
  obtain ⟨l, rfl⟩ := hf
  induction l generalizing x with
  | nil => exact hx
  | cons t _ ih => exact ih (DyadPoint.step t.gen t.dyad_time hx)

public lemma Reachable.symm (hf : Reachable f) : Reachable f.symm := by
  obtain ⟨l, rfl⟩ := hf
  rw [symm_run]
  refine ⟨l.reverse.map (fun t => ⟨t.gen, !t.sign⟩), ?_⟩
  rw [run_map]
  apply run_congr
  rintro ⟨g, _|_⟩ -
  · exact Equiv.ext fun _ => by
      change g.step (1 / 4) _ = g.step (- -(1 / 4)) _
      rw [neg_neg]
  · exact Equiv.ext fun _ => rfl

section

variable (hd : 2 ≤ d)
include hd

lemma reach_step (g : Gen d) {t : ℝ} (ht : IsDyad t) : Reachable (g.equiv t) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |t| one_lt_two
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at hn
    obtain ⟨_, _, h⟩ := Synth.raw_step hd 0 0
    obtain ⟨_, h'⟩ := isDyad_iff.mp ht
    obtain ⟨_, e, -⟩ := h h' hn.le g
    exact ⟨_, e⟩
  | succ n ih =>
    rw [pow_succ] at hn
    have h := ih ht.div_two (by
      rwa [abs_div, abs_of_pos (zero_lt_two (α := ℝ)), div_lt_iff₀ zero_lt_two])
    rw [← add_halves t, Gen.equiv_add]
    exact h.trans h

lemma reach_word {w : Word d} (hw : w.Dyadic) : Reachable w.equiv := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := Word.dyadic_cons.mp hw
    rw [← List.singleton_append, Word.equiv_append]
    exact (reach_step hd a.1 ha).trans (ih hw)

lemma reach_addRight {x : PC d} (hx : DyadPoint x) : Reachable (T x) := by
  rw [show T x = (Word.translate x).equiv from Equiv.ext fun y => (Word.act_translate x y).symm]
  exact reach_word hd (Word.dyadic_translate hx)

/-- Even real words are approximated smoothly by tick words. -/
public theorem dense_ticks (w : Word d) :
    ∃ A : ℕ → PC d ≃ PC d, (∀ n, Reachable (A n)) ∧
      ∀ x, CConv ∞ atTop x (fun n => ⇑(A n)) w.act := by
  induction w with
  | nil => exact ⟨fun _ => .refl _, fun _ => ⟨[], rfl⟩, fun _ => cConv_id⟩
  | cons a w ih =>
    obtain ⟨A, hA, hc⟩ := ih
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff_seq_limit.mp (IsDyad.dense a.2)
    refine ⟨fun n => a.1.equiv (t n) ⋆ A n,
      fun n => (reach_step hd _ (ht n)).trans (hA n), fun x => ?_⟩
    have h : CConv ∞ atTop x (fun n => a.1.step (t n)) (a.1.step a.2) :=
      cConv_id.add ((cConv_const ht').smul (cConv_fixed (Eventually.of_forall fun _ =>
        a.1.isPoly_X.smooth.contDiffAt)))
    exact (hc _).comp h

end

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.IsPoly.readField {m} {X : PC d → PC d} {a}
    (hX : IsPoly k X) (hf : Ratio f a) (hp : IsPoly m f) :
    IsPoly ((m - 1) + k * m) (readField f X) := by
  rw [readField_eq hf]
  exact ((hp.fderiv.clm _).clm_apply (hX.comp hp)).const_smul _

/-! ### Rigidity after normalization -/

def diag (a : ℝ) : PC d ≃ PC d :=
  (Word.squeezeAll (fun _ => a)).equiv

lemma diag_apply {a : ℝ} (ha : a ≠ 0) (x : PC d) :
    diag a x = (a • x.1, a⁻¹ • x.2) :=
  Word.act_squeezeAll (a := fun _ => a) (fun _ => ha) x

lemma reach_diag (hd : 2 ≤ d) {a : ℝ} (ha : IsDyad a) (hb : IsDyad a⁻¹) :
    Reachable (d := d) (diag a) :=
  reach_word hd (Word.dyadic_squeezeAll (fun _ => ha) (fun _ => hb))

local notation "J" => (Equiv.neg (PC d) : PC d ≃ PC d)

lemma reach_J (hd : 2 ≤ d) : Reachable J := by
  rw [show J = diag (-1) from Equiv.ext fun x => by
    rw [diag_apply (neg_ne_zero.mpr one_ne_zero), inv_neg, inv_one, neg_one_smul, neg_one_smul]
    rfl]
  exact reach_diag hd IsDyad.one.neg (by rw [inv_neg, inv_one]; exact IsDyad.one.neg)

lemma read_J (X : PC d → PC d) :
    readField J X 0 = -X 0 := by
  change fderiv ℝ (-id) (-0) (X (-0)) = _
  rw [neg_zero, fderiv_neg, fderiv_id]
  rfl

/-- A cocycle normalized on translations and also at the origin for `J`.
The second condition eliminates coboundaries of constant fields. -/
structure Reduced (c : (PC d ≃ PC d) → PC d → PC d) : Prop where
  two : 2 ≤ d
  cont {f : PC d ≃ PC d} : Reachable f → Continuous (c f)
  rule {f g : PC d ≃ PC d} : Reachable f → Reachable g → c (f ⋆ g) = c f + readField f (c g)
  trans_zero {x : PC d} : DyadPoint x → c (T x) = 0
  at_neg : c J 0 = 0

namespace Reduced

variable {c : (PC d ≃ PC d) → PC d → PC d} (h : Reduced c)
include h

lemma zero_comp (hf : Reachable f) (hg : Reachable g) (hf' : c f = 0) (hg' : c g = 0) :
    c (f ⋆ g) = 0 := by
  rw [h.rule hf hg, hf', hg', map_zero, zero_add]

-- If conjugation moves translations into the zero part of c,
-- the error cannot depend on position.
lemma constant (hf : Reachable f)
    (hs : ∀ x, DyadPoint x → ∃ g, Reachable g ∧ c g = 0 ∧ T x ⋆ f = f ⋆ g) :
    c f = fun _ => c f 0 := by
  refine Continuous.ext_on DyadPoint.dense (h.cont hf) continuous_const fun x hx => ?_
  obtain ⟨g, hg, hg', he⟩ := hs x hx
  have he' := congrArg c he
  rw [h.rule (reach_addRight h.two hx) hf, h.rule hf hg,
    h.trans_zero hx, hg', map_zero, add_zero, zero_add, readField_addRight] at he'
  simpa only [zero_add] using congrFun he' 0

lemma constant_additive (hf : Reachable f) (ha : ∀ x y, f (x + y) = f x + f y) :
    c f = fun _ => c f 0 :=
  h.constant hf fun _ hx =>
    ⟨_, reach_addRight h.two (hf.act hx), h.trans_zero (hf.act hx), Equiv.ext fun _ => ha _ _⟩

lemma zero_neg : c J = 0 := by
  rw [h.constant_additive (reach_J h.two) (fun _ _ => neg_add ..), h.at_neg]
  rfl

lemma conj {s} (hs : Reachable s) (hs' : c s = 0)
    (hf : Reachable f) (hg : Reachable g) (he : s ⋆ f = g ⋆ s) :
    readField s (c f) = c g := by
  have h' := congrArg c he
  rwa [h.rule hs hf, h.rule hg hs, hs', zero_add, map_zero, add_zero] at h'

-- Additive placements conjugate translations to translations
-- and commute with J, so their constant error is zero.
lemma additive (hf : Reachable f) (ha : ∀ x y, f (x + y) = f x + f y) :
    c f = 0 := by
  have hc := h.conj (reach_J h.two) h.zero_neg hf hf
    (Equiv.ext fun x => map_neg (AddMonoidHom.mk' _ ha) x)
  have hv := neg_eq_self.mp ((read_J _).symm.trans (congrFun hc 0))
  rw [h.constant_additive hf ha, hv]; rfl

/-! ### Cubic shears -/

open Synth (C L R)
variable (i : Fin d) {t : ℝ}

omit h in
lemma C_apply (t : ℝ) (x : PC d) : C i t x = x + (-t * x.1 i ^ 2) • eP i := by
  rw [mul_smul, neg_smul, ← smul_neg]
  rfl

omit h in
lemma L_apply (t : ℝ) (x : PC d) : L i t x = x + (-t * x.1 i) • eP i := by
  rw [mul_smul, neg_smul, ← smul_neg]
  rfl

lemma zero_L (ht : IsDyad t) : c (L i t) = 0 := by
  refine h.additive (reach_step h.two _ ht) fun x y => ?_
  rw [L_apply, L_apply, L_apply, Prod.fst_add, Pi.add_apply, mul_add, add_smul]
  exact add_add_add_comm ..

-- Quadratic shear (cubic Hamiltonian): the shifted formula
-- involves just an extra linear shear and translation.
lemma constant_C (ht : IsDyad t) : c (C i t) = fun _ => c (C i t) 0 := by
  have hr : Reachable (C i t) := reach_step h.two _ ht
  refine h.constant hr fun x hx => ?_
  have hs := ((IsDyad.ofNat 2).mul ht).mul (hx.1 i)
  have hl : Reachable (L i (2 * t * x.1 i)) := reach_step h.two _ hs
  have hv := reach_addRight h.two (hr.act hx)
  refine ⟨_, hl.trans hv, h.zero_comp hl hv (h.zero_L i hs) (h.trans_zero (hr.act hx)),
    Equiv.ext fun y => ?_⟩
  have hy : (C i t y).1 = y.1 := by
    rw [C_apply, Prod.fst_add, Prod.smul_fst, eP, smul_zero, add_zero]
  change C i t (y + x) = L i _ (C i t y) + C i t x
  rw [C_apply, L_apply, hy, C_apply, C_apply, Prod.fst_add, Pi.add_apply,
    add_assoc y (_ • _), add_add_add_comm y (_ + _) x, ← add_smul, ← add_smul]
  exact congrArg (fun a : ℝ => _ + a • _) (by ring)

-- The error is constant; J conjugates C(t) into C(-t), so those
-- constants are negatives of each other. This implies doubling
-- without having to write any derivatives here.
lemma double_C (ht : IsDyad t) :
    c (C i (2 * t)) = (2 : ℝ) • c (C i t) := by
  have hp : Reachable (C i t) := reach_step h.two _ ht
  have hn : Reachable (C i (-t)) := reach_step h.two _ ht.neg
  have neg : c (C i (-t)) = -c (C i t) := by
    have he : J ⋆ C i t = C i (-t) ⋆ J := Equiv.ext fun x => by
      change C i t (-x) = -C i (-t) x
      rw [C_apply, C_apply, Prod.fst_neg, Pi.neg_apply, neg_sq, neg_neg, neg_add,
        neg_mul, neg_smul]
    have hc := h.conj (reach_J h.two) h.zero_neg hp hn he
    rw [h.constant_C i ht.neg, h.constant_C i ht, ← congrFun hc 0, read_J]
    rfl
  have hinv := h.rule hp hn
  have id : C i t ⋆ C i (-t) = Equiv.refl _ := by
    rw [← Gen.equiv_add, add_neg_cancel, Gen.equiv_zero]
  rw [id, neg, map_neg, ← sub_eq_add_neg] at hinv
  have hid := h.additive (show Reachable (Equiv.refl _) from ⟨[], rfl⟩) (fun _ _ => rfl)
  rw [two_mul, show C i (t + t) = C i t ⋆ C i t from Gen.equiv_add .., h.rule hp hp,
    ← sub_eq_zero.mp (hinv.symm.trans hid), two_smul]

open ContinuousLinearMap in
def squeeze : PC d →L[ℝ] PC d :=
  ((2 : ℝ) • fst ℝ _ _).prod ((2 : ℝ)⁻¹ • snd ℝ _ _)

omit h in
lemma diag_eq : (diag 2 : PC d → PC d) = squeeze :=
  funext (diag_apply two_ne_zero)

omit h in
lemma squeeze_fixed (x : PC d) (hx : squeeze ((8 : ℝ) • x) = x) : x = 0 := by
  have aux (a : ℝ) (y : Rn d) (h : a • (8 : ℝ) • y = y) (ha : a * 8 ≠ 1) : y = 0 := by
    by_contra hn
    rw [smul_smul] at h
    exact ha (smul_left_injective ℝ hn (h.trans (one_smul ℝ y).symm))
  exact Prod.ext (aux 2 _ (congrArg Prod.fst hx) (by norm_num))
    (aux 2⁻¹ _ (congrArg Prod.snd hx) (by norm_num))

omit h in
lemma squeeze_conj (t : ℝ) : diag 2 ⋆ C i t = C i (8 * t) ⋆ diag 2 := by
  have hp : squeeze (eP i) = (2 : ℝ)⁻¹ • eP i := by
    refine Prod.ext ?_ rfl
    change (2 : ℝ) • (0 : Rn d) = (2 : ℝ)⁻¹ • 0
    rw [smul_zero, smul_zero]
  refine Equiv.ext fun y => ?_
  have hy : (squeeze y).1 i = 2 * y.1 i := rfl
  rw [Equiv.trans_apply, Equiv.trans_apply, diag_eq, C_apply, C_apply, hy,
    map_add, map_smul, hp, smul_smul]
  exact congrArg (fun a : ℝ => _ + a • _) (by ring)

-- Conjugating by a squeeze takes C(t) to C(8t), but no
-- nonzero constant error can have this weight.
lemma zero_C (ht : IsDyad t) : c (C i t) = 0 := by
  have h2 := IsDyad.ofNat 2
  have hp : Reachable (C i t) := reach_step h.two _ ht
  have hm : Reachable (C i (8 * t)) := reach_step h.two _ ((IsDyad.ofNat 8).mul ht)
  have mul : c (C i (8 * t)) = (8 : ℝ) • c (C i t) := by
    rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_assoc, mul_assoc,
      h.double_C i (h2.mul (h2.mul ht)), h.double_C i (h2.mul ht), h.double_C i ht,
      mul_smul, mul_smul]
  have hd := reach_diag h.two h2 IsDyad.inv_two
  have hc := h.conj hd (h.additive hd (fun _ _ => by rw [diag_eq, map_add]))
    hp hm (squeeze_conj ..)
  funext x
  apply squeeze_fixed
  change squeeze (((8 : ℝ) • c (C i t)) x) = _
  have hD : fderiv ℝ (diag 2) x = squeeze := by rw [diag_eq]; exact squeeze.hasFDerivAt.fderiv
  rw [← mul, ← hc, readField_apply, ← hD, fderiv_rightInverse hd.ratio x,
    h.constant_C i ht]

lemma zero_ps (ht : IsDyad t) : c ((Gen.ps i).equiv t) = 0 := by
  refine h.additive (reach_step h.two _ ht) fun x y => ?_
  simp only [Gen.coe_equiv, Gen.step, Gen.X, Prod.snd_add, Pi.add_apply,
    add_smul, smul_add]
  exact add_add_add_comm ..

lemma zero_pc (ht : IsDyad t) : c ((Gen.pc i).equiv t) = 0 := by
  have aux {s : ℝ} (hs : IsDyad s) (hs' : IsDyad s⁻¹) : Reachable (R i s) ∧ c (R i s) = 0 := by
    rw [Synth.R_eq]
    have hp := reach_step h.two (.ps i) hs
    have hl := reach_step h.two (.qs i) hs'
    exact ⟨hp.trans (hl.trans hp), h.zero_comp hp (hl.trans hp) (h.zero_ps i hs)
      (h.zero_comp hl hp (h.zero_L i hs') (h.zero_ps i hs))⟩
  rw [Synth.pc_eq]
  obtain ⟨hp, hp'⟩ := aux IsDyad.one (by rw [inv_one]; exact IsDyad.one)
  obtain ⟨hn, hn'⟩ := aux IsDyad.one.neg (by rw [inv_neg, inv_one]; exact IsDyad.one.neg)
  have hc := reach_step h.two (.qc i) ht
  exact h.zero_comp hp (hc.trans hn) hp' (h.zero_comp hc hn (h.zero_C i ht) hn')

lemma zero_step (g : Gen d) (ht : IsDyad t) : c (g.equiv t) = 0 := by
  cases g with
  | ct =>
    rw [show (Gen.ct (d := d)).equiv t = T (t • 0) from Equiv.ext fun _ => rfl]
    exact h.trans_zero (.smul ht .zero)
  | p i =>
    rw [show (Gen.p i).equiv t = T (t • eQ i) from Equiv.ext fun _ => rfl]
    exact h.trans_zero (.smul ht (.eQ i))
  | q i =>
    rw [show (Gen.q i).equiv t = T (t • -eP i) from Equiv.ext fun _ => rfl]
    exact h.trans_zero (.smul ht (.neg (.eP i)))
  | ps i => exact h.zero_ps i ht
  | qs i => exact h.zero_L i ht
  | qc i => exact h.zero_C i ht
  | pc i => exact h.zero_pc i ht
  | mix i j =>
    refine h.additive (reach_step h.two _ ht) fun x y => ?_
    have hX : (Gen.mix i j).X (x + y) = (Gen.mix i j).X x + (Gen.mix i j).X y := by
      simp only [Gen.X, Prod.fst_add, Pi.add_apply, add_smul]
      rw [add_add_add_comm, neg_add]
    simp only [Gen.coe_equiv, Gen.step, hX, smul_add]
    exact add_add_add_comm ..

end Reduced

/-! ### From relation tests to coboundary -/

open Tick (variation)

variable {F : Tick d → PC d → PC d}

lemma Tick.isPoly_variation (hp : ∀ t, IsPoly k (F t)) (l : List (Tick d)) :
    ∃ n, IsPoly n (variation l F) := by
  induction l with
  | nil => exact ⟨0, IsPoly.zero⟩
  | cons t l ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, ((hp t).mono (le_max_left ..)).add
      ((h.readField t.ratio (t.gen.isPoly t.time)).mono (le_max_right ..))⟩

lemma factor
    (h : ∀ l, run Tick.equiv l = .refl _ → variation l F = 0) :
    ∃ c : (PC d ≃ PC d) → PC d → PC d, ∀ l, c (run Tick.equiv l) = variation l F := by
  classical
  refine ⟨fun f => if hf : Reachable f then variation hf.choose F else 0, fun l => ?_⟩
  have hf : Reachable (run Tick.equiv l) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hf.symm
  have aux {l'} (hl : run Tick.equiv l' = run Tick.equiv l) :
      variation l' F + readField (run Tick.equiv l) (variation r F) = 0 := by
    rw [← hl, ← Tick.variation_append]
    exact h _ (by rw [run_append, hr, hl, Equiv.self_trans_symm])
  beta_reduce
  rw [dite_eq_left hf]
  exact add_right_cancel ((aux hf.choose_spec).trans (aux rfl).symm)

lemma solve (hd : 2 ≤ d) (hp : ∀ t, IsPoly k (F t))
    (h : ∀ l, run Tick.equiv l = .refl _ → variation l F = 0) :
    ∃ Y, IsPoly (k + 1) Y ∧ ∀ t, F t = readField t.equiv Y - Y := by
  obtain ⟨c, hc⟩ := factor h
  have ht (t : Tick d) : c t.equiv = F t := by
    simpa only [Tick.variation_cons, Tick.variation_nil, map_zero, add_zero,
      run_cons, run_nil, Equiv.trans_refl]
      using hc [t]
  have hr {f g} (hf : Reachable f) (hg : Reachable g) : c (f ⋆ g) = c f + readField f (c g) := by
    obtain ⟨_, rfl⟩ := hf
    obtain ⟨_, rfl⟩ := hg
    rw [← run_append, hc, hc, hc, Tick.variation_append]
  have cp {f} (hf : Reachable f) : ∃ n, IsPoly n (c f) := by
    obtain ⟨_, rfl⟩ := hf
    rw [hc]
    exact Tick.isPoly_variation hp _
  have htr {x y : PC d} (hx : DyadPoint x) (hy : DyadPoint y) (z : PC d) :
      c (T (x + y)) z = c (T x) z + c (T y) (z + x) := by
    rw [show T (x + y) = T x ⋆ T y from Equiv.ext fun _ => (add_assoc ..).symm,
      hr (reach_addRight hd hx) (reach_addRight hd hy), readField_addRight]
    rfl
  have hb (t : Tick d) (v : PC d) (hv : ∀ z, t.equiv z = z + v) :
      IsPoly k (c (T v)) := by
    rw [show T v = t.equiv from (Equiv.ext hv).symm, ht]
    exact hp _
  obtain ⟨Z, pZ, dZ⟩ := Translation.coboundary (c := fun v => c (T v))
    (fun _ hv => cp (reach_addRight hd hv)) (fun _ _ => htr)
    (fun i => hb _ _ (Tick.Q_apply i)) (fun i => hb _ _ (Tick.P_apply i))
  let Y (x : PC d) := Z x - (Z 0 + (1 / 2 : ℝ) • c J 0)
  have pY : IsPoly (k + 1) Y := pZ.sub (IsPoly.const _)
  have red : Reduced (fun f => c f - (readField f Y - Y)) := by
    refine ⟨hd, fun hf => ?_, fun hf hg => ?_, fun hx => ?_, ?_⟩
    · obtain ⟨_, hcf⟩ := cp hf
      exact (hcf.smooth.sub ((ContDiff.readField pY.smooth hf.ratio).sub pY.smooth)).continuous
    · rw [hr hf hg, readField_trans hf.ratio hg.ratio, map_sub, map_sub,
        sub_add_sub_comm, add_comm (_ - Y), sub_add_sub_cancel]
    · rw [readField_addRight]
      exact sub_eq_zero.mpr (funext fun z =>
        (dZ _ hx z).trans (sub_sub_sub_cancel_right ..).symm)
    · rw [Pi.sub_apply, Pi.sub_apply, read_J]
      dsimp only [Y]
      rw [← sub_sub, sub_self, zero_sub, neg_neg, sub_neg_eq_add, ← add_smul,
        show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul, sub_self]
  refine ⟨Y, pY, fun t => ?_⟩
  rw [← ht]
  exact sub_eq_zero.mp (red.zero_step t.gen t.dyad_time)

/-! ### Conformality -/

set_option maxSynthPendingDepth 3

variable {Y : PC d → PC d}

lemma invariant (hd : 2 ≤ d) (hy : ContDiff ℝ ∞ Y)
    (hh : ∀ t, IsHam (std d) (F t)) (he : ∀ t, F t = readField t.equiv Y - Y)
    (w : Word d) :
    Preserves (defect Y 0) (defect Y (w.act 0)) (fderiv ℝ w.act 0) := by
  -- First reachable placements, using the Hamiltonian property.
  have step {f} (hf : Reachable f) :
      Preserves (defect Y 0) (defect Y (f 0)) (fderiv ℝ f 0) := by
    have hv : IsHam (std d) (readField f Y - Y) := by
      obtain ⟨_, rfl⟩ := hf
      rw [← Tick.variation_coboundary F _ he]
      exact Tick.isHam_variation F hh _
    have he' : defect (readField f Y - Y) 0 = 0 := hv.d1 (isSymp_std _).skew _
    have ha := defect_add hv.smooth hy 0
    rw [sub_add_cancel, he', zero_add, defect_readField hf.ratio hy, inv_one,
      one_smul] at ha
    exact preserves_iff.mpr ha
  -- Pass to limit.
  obtain ⟨A, hr, hc⟩ := dense_ticks hd w
  have hu : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hD : Continuous (defect Y) := continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_d1 ((std d).contDiff.comp hy).contDiffAt hu).continuousAt
  exact preserves_of_tendsto tendsto_const_nhds
    (hD.continuousAt.tendsto.comp (hc 0).tendsto_center)
    ((hc 0).fderiv hu).tendsto_center (Eventually.of_forall fun n => step (hr n))

lemma invariant_scalar (hd : 2 ≤ d) {B : Bil (PC d)} (hs : IsSkew B)
    (hi : ∀ (w : Word d) (A : PC d →L[ℝ] PC d), w.act = ⇑A → Preserves B B A) :
    ∃ χ : ℝ, B = χ • std d := by
  -- One row from transvection invariance.
  let i : Fin d := ⟨0, by omega⟩
  let v := eQ i
  let u := eP i
  have hvu : std d v u = 1 := by
    rw [std_eQ]
    change (Pi.single i 1 : Rn d) i = 1
    exact Pi.single_eq_same ..
  let χ := - B u v
  have row (y : PC d) : B v y = χ * std d v y := by
    obtain ⟨w, hw⟩ := Word.exists_power hd v 1 1
    have h := hi w (ContinuousLinearMap.id ℝ _ + (std d v).smulRight v)
      (funext fun z => by rw [hw, pow_one, one_mul]; rfl) u y
    change B (u + std d v u • v) (y + std d v y • v) = _ at h
    rw [hvu, one_smul, map_add B, add_apply, map_add, map_add,
      map_smul, map_smul, hs.self, smul_zero, add_zero, smul_eq_mul, add_assoc] at h
    rw [show χ = - B u v from rfl, mul_comm, mul_neg]
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans (add_eq_left.mp h))
  -- Transport to all nonzero vectors.
  refine ⟨χ, bil_ext fun x y => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  have hv : v ≠ 0 := by
    intro h
    rw [h, map_zero, zero_apply] at hvu
    exact zero_ne_one hvu
  obtain ⟨w, hw, A, ha⟩ := Word.exists_linear_word hx hv
  rw [ha] at hw
  have hp := w.preserves 0
  rw [ha, A.hasFDerivAt.fderiv] at hp
  rw [← hi w A ha x y, hw, row, ← hw, hp]
  rfl

/-- Vanishing on relations identifies the tick tuple with the coboundary of
a conformal polynomial field. -/
theorem kernel_coboundary (hd : 2 ≤ d)
    (hp : ∀ t, IsPoly k (F t)) (hh : ∀ t, IsHam (std d) (F t))
    (h : ∀ l, run Tick.equiv l = .refl _ → variation l F = 0) :
    ∃ Y χ, IsPoly (k + 1) Y ∧ HasRate Y χ ∧ ∀ t, F t = readField t.equiv Y - Y := by
  obtain ⟨Y, hy, he⟩ := solve hd hp h
  have hi := invariant hd hy.smooth hh he
  obtain ⟨χ, hb⟩ := invariant_scalar hd (show IsSkew (defect Y 0) from isSkew_d1 _ _)
    (fun w A ha => by
      have hw := hi w
      rwa [ha, map_zero, A.hasFDerivAt.fderiv] at hw)
  refine ⟨Y, χ, hy, ⟨hy.smooth, fun x => ?_⟩, he⟩
  have hx := hi (Word.translate x)
  rw [Word.act_translate, zero_add,
    show (Word.translate x).act = fun y => id y + x from funext (Word.act_translate x),
    fderiv_add_const, fderiv_id] at hx
  exact (show defect Y x = defect Y 0 from bil_ext (fun u v => hx u v)).trans hb

lemma unit_derivative (hy : IsPoly k Y) (f : PC d ≃ PC d) (v w : PC d)
    (hf : ∀ x, f x = x + (1 / 4 : ℝ) • v)
    (hw : readField f Y - Y = fun _ => w) :
    fderiv ℝ Y 0 v = (4 : ℝ) • w := by
  rw [show f = T _ from Equiv.ext hf, readField_addRight] at hw
  rw [← Translation.fderiv_of_const_difference hy (fun x => congrFun hw x) 0, map_smul,
    smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]

/-- Calibration on special translations whose errors are constant. -/
public theorem calibrate (i : Fin d) (hy : IsPoly k Y) {χ} (hr : HasRate Y χ)
    {u v : PC d}
    (hu : readField (Tick.Q i).equiv Y - Y = fun _ => u)
    (hv : readField (Tick.P i).equiv Y - Y = fun _ => v) :
    χ = 4 * (u.1 i + v.2 i) := by
  have he := defect_apply hr.smooth 0 (eQ i) (eP i)
  rw [hr.eqn, unit_derivative hy _ _ _ (Tick.Q_apply i) hu,
    unit_derivative hy _ _ _ (Tick.P_apply i) hv] at he
  have h1 : (eP i).2 i = 1 := by simp only [eP, Pi.single_eq_same]
  rw [smul_apply, smul_apply, std_eQ, h1, smul_eq_mul, mul_one,
    map_smul, smul_apply, map_smul, (isSymp_std _).skew u, std_eP,
    neg_neg, std_eQ, ← smul_add] at he
  exact he

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Symp Module
open Tick (variation)
open scoped ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d k : ℕ}

set_option maxSynthPendingDepth 3

namespace Splitting

lemma adapted {L : Type*} [Lattice L] [IsModularLattice L]
    [BoundedOrder L] [ComplementedLattice L] (K S : L) :
    ∃ D, IsCompl D K ∧ (K ⊔ S) ⊓ D ≤ S := by
  obtain ⟨V, hV⟩ := exists_isCompl (K ⊓ S)
  have h : Disjoint K (V ⊓ S) :=
    fun _ hk hv => hV.disjoint (le_inf hk (le_inf_iff.mp hv).2) (le_inf_iff.mp hv).1
  obtain ⟨D, hd, hD⟩ := h.symm.exists_isCompl
  have hs : K ⊔ S = K ⊔ (V ⊓ S) := by
    have e : (K ⊓ S) ⊔ (V ⊓ S) = S := by
      rw [← sup_inf_assoc_of_le _ inf_le_right, hV.sup_eq_top, top_inf_eq]
    calc K ⊔ S
      _ = K ⊔ ((K ⊓ S) ⊔ (V ⊓ S)) := by rw [e]
      _ = _ := by rw [← sup_assoc, sup_inf_self]
  refine ⟨D, hD, ?_⟩
  rw [hs, sup_comm, sup_inf_assoc_of_le _ hd, hD.symm.inf_eq_bot, sup_bot_eq]
  exact inf_le_right

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma select (K : Submodule ℝ E) (R : Submodule ℝ (E × F))
    (h : ∀ x ∈ K, ∃ y, (x, y) ∈ R) :
    ∃ L : K →ₗ[ℝ] F, ∀ x, (x.val, L x) ∈ R := by
  let b := finBasis ℝ K
  choose Y hY using fun i => h _ (b i).property
  let L := b.constr ℝ Y
  let f := K.subtype.prod L
  refine ⟨L, fun x => ?_⟩
  change f x ∈ R
  rw [← b.sum_repr x, map_sum]
  refine R.sum_mem fun i _ => ?_
  rw [map_smul]
  refine R.smul_mem _ ?_
  change ((b i).val, b.constr ℝ Y (b i)) ∈ R
  rw [b.constr_basis]
  exact hY i

lemma coordinates (K S : Submodule ℝ E) (R : Submodule ℝ (E × F))
    (h : ∀ x ∈ K, ∃ y, (x, y) ∈ R) :
    ∃ (n : ℕ) (b : Fin n → E),
      (∀ c : Fin n → ℝ, ∑ i, c i • b i ∈ K → c = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∃ (y : F) (c : Fin n → ℝ) (v : E),
        ‖c‖ ≤ C * ‖x‖ ∧ ‖y‖ ≤ C * ‖x‖ ∧ ∑ i, c i • b i = v ∧
        (x - v, y) ∈ R ∧ (x ∈ K ⊔ S → v ∈ S) := by
  obtain ⟨D, hD, hs⟩ := adapted K S
  let b := finBasis ℝ D
  refine ⟨_, fun i => b i, ?_, ?_⟩
  · intro c hc
    let v := ∑ i, c i • b i
    have h1 : D.subtype v ∈ K := by
      simp only [v, map_sum, map_smul]
      exact hc
    have h2 : v = 0 := Subtype.ext (Submodule.disjoint_def.mp hD.disjoint _ v.property h1)
    rw [← b.repr_sum_self c]
    change ⇑(b.repr v) = _
    rw [h2, map_zero]
    rfl
  obtain ⟨L, hL⟩ := select K R h
  let p := D.projectionOnto K hD
  let q := K.projectionOnto D hD.symm
  let A := ((b.equivFun.toLinearMap ∘ₗ p).prod (L ∘ₗ q)).toContinuousLinearMap
  refine ⟨‖A‖, norm_nonneg _, fun x => ?_⟩
  have hn := A.le_opNorm x
  have he : (p x).val + (q x).val = x := Submodule.projection_add_projection_eq_self hD x
  refine ⟨L (q x), b.equivFun (p x), (p x).val,
    (norm_fst_le (A x)).trans hn, (norm_snd_le (A x)).trans hn, ?_, ?_, fun hx => ?_⟩
  · have hsum := congrArg D.subtype (b.sum_equivFun (p x))
    simp only [map_sum, map_smul] at hsum
    exact hsum
  · rw [show x - (p x).val = (q x).val from sub_eq_iff_eq_add'.mpr he.symm]
    exact hL _
  · refine hs ⟨?_, (p x).property⟩
    rw [show (p x).val = x - (q x).val from eq_sub_iff_add_eq.mpr he]
    exact Submodule.sub_mem _ hx (Submodule.mem_sup_left (q x).property)

end Splitting

local notation "VF" => PC d → PC d

@[expose] public def hamJets (d k : ℕ) : Submodule ℝ (Jet k (PC d) (PC d)) where
  carrier := {p | IsHam (std d) p}
  add_mem' {p q} hp hq := @IsHam.add _ _ _ _ p q hp hq
  zero_mem' := isHam_const _ 0
  smul_mem' c p hp := @IsHam.smul _ _ _ _ p hp c

/-- Pairs (conformal jet, rate), for polynomial conformal fields. -/
@[expose] public def rateJets (d k : ℕ) : Submodule ℝ (Jet k (PC d) (PC d) × ℝ) where
  carrier := {p | HasRate (⇑p.1) p.2}
  add_mem' {p q} hp hq := @HasRate.add _ p.1 q.1 p.2 q.2 hp hq
  zero_mem' := hasRate_zero.mpr (isHam_const _ 0)
  smul_mem' c p hp := @HasRate.smul _ p.1 p.2 hp c

@[expose] public def cob : (VF) →ₗ[ℝ] Tick d → VF :=
  LinearMap.pi fun t => readField t.equiv - LinearMap.id

@[expose] public def fields {ι : Type} : (ι → hamJets d k) →ₗ[ℝ] ι → VF where
  toFun p t := (p t).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] public def fieldPart : rateJets d k →ₗ[ℝ] VF where
  toFun p := p.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Splitting

abbrev Source (d k : ℕ) := Tick d → hamJets d k

local notation "Target" => rateJets d (k+1)

def kernel : Submodule ℝ (Source d k) where
  carrier := {p | ∀ l, run Tick.equiv l = .refl _ → variation l (fields p) = 0}
  add_mem' hp hq l hl := by rw [map_add, map_add, hp l hl, hq l hl, add_zero]
  zero_mem' _ _ := by rw [map_zero, map_zero]
  smul_mem' c p hp l hl := by rw [map_smul, map_smul, hp l hl, smul_zero]

def solved : Submodule ℝ (Source d k × Target) :=
  (fields ∘ₗ LinearMap.fst ..).eqLocus (cob ∘ₗ (fieldPart (k := k+1)) ∘ₗ LinearMap.snd ..)

lemma solvable (hd : 2 ≤ d) (p : Source d k) (hp : p ∈ kernel) :
    ∃ y, (p, y) ∈ solved := by
  obtain ⟨Y, χ, hY, hr, h⟩ := kernel_coboundary (F := fields p) hd
    (fun t => (p t).val.poly) (fun t => (p t).property) hp
  exact ⟨⟨(⟨Y, hY⟩, χ), hr⟩, LinearMap.mem_eqLocus.mpr (funext h)⟩

variable (i : Fin d)

def specialAt (t : Tick d) : Submodule ℝ (Source d k) where
  carrier := {p | ∀ x, fields p t x = fields p t 0}
  add_mem' hp hq x := congrArg₂ (· + ·) (hp x) (hq x)
  zero_mem' _ := rfl
  smul_mem' c _ hp x := congrArg (c • ·) (hp x)

def special : Submodule ℝ (Source d k) :=
  specialAt (.Q i) ⊓ specialAt (.P i)

def weight : Source d k →ₗ[ℝ] ℝ where
  toFun p := 4 * ((fields p (.Q i) 0).1 i + (fields p (.P i) 0).2 i)
  map_add' _ _ := by rw [← mul_add, add_add_add_comm]; rfl
  map_smul' c _ := by
    rw [RingHom.id_apply, smul_eq_mul, mul_left_comm c, mul_add c]
    rfl

def silent : Submodule ℝ (Source d k) := special i ⊓ (weight i).ker

lemma rate_eq {Y : VF} {j χ} (hy : IsPoly j Y) (hr : HasRate Y χ)
    {p : Source d k} (h : fields p = cob Y) (hp : p ∈ special i) :
    χ = weight i p := by
  apply calibrate i hy hr
  · exact (congrFun h.symm _).trans (funext hp.1)
  · exact (congrFun h.symm _).trans (funext hp.2)

lemma const_euler {t : Tick d} {v : PC d} (h : ∀ x, t.equiv x = x + v) (x : PC d) :
    cob euler t x = cob euler t 0 := by
  change (readField t.equiv euler x - euler x) = readField t.equiv euler 0 - euler 0
  rw [show t.equiv = Equiv.addRight v from Equiv.ext h, readField_addRight]
  simp only [euler]
  rw [smul_add, smul_add, add_sub_cancel_left, add_sub_cancel_left]

lemma special_le (hk : 3 ≤ k) : special (k := k) i ≤ kernel ⊔ silent i := by
  have he : IsPoly 1 (euler : VF) := IsPoly.id.const_smul _
  let p : Source d k := fun t =>
    ⟨⟨cob euler t, ((he.readField t.ratio (t.gen.isPoly t.time)).mono hk).sub
      (he.mono ((by decide : 1 ≤ 3).trans hk))⟩, (hasRate_euler d).ham_coboundary t.ratio⟩
  have hp : p ∈ special i :=
    ⟨const_euler (Tick.Q_apply i), const_euler (Tick.P_apply i)⟩
  have h1 : weight i p = 1 := (rate_eq i he (hasRate_euler d) rfl hp).symm
  have hp' : p ∈ kernel := by
    intro l hl
    rw [Tick.variation_coboundary (fields p) _ (X := euler) (fun _ => rfl),
      hl, readField_refl, sub_self]
  intro q hq
  refine Submodule.mem_sup.mpr ⟨weight i q • p, kernel.smul_mem _ hp',
    q - _, ⟨(special i).sub_mem hq ((special i).smul_mem _ hp), ?_⟩, add_sub_cancel ..⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]

end Splitting

variable {ι : Type} [Fintype ι]

/-- A family of tick errors for which the variations along relations have
no common linear dependence. -/
public structure Separated (U : ι → Tick d → VF) : Prop where
  ham : ∀ i t, IsHam (std d) (U i t)
  sep (c : ι → ℝ) :
    (∀ l, run Tick.equiv l = .refl _ → ∑ i, c i • variation l (U i) = 0) → c = 0

@[expose] public def Calibrated (i : Fin d) (F : Tick d → VF) (χ : ℝ) : Prop :=
  ∀ u v, F (Tick.Q i) = (fun _ => u) → F (Tick.P i) = (fun _ => v) →
    χ = 4 * (u.1 i + v.2 i)

/-- Every admissible tuple can be paid for by a combination on this fixed family,
up to a conformal coboundary satisfying the calibration requirement. -/
@[expose] public def Splits (k : ℕ) (i : Fin d) (U : ι → Tick d → VF) (C : ℝ) : Prop :=
  ∀ {F : Tick d → VF} {M : ℝ}, (∀ t, IsPoly k (F t)) → (∀ t, IsHam (std d) (F t)) →
  0 ≤ M → (∀ t, jNorm k (F t) 0 ≤ M) →
  ∃ (Y : VF) (χ : ℝ) (c : ι → ℝ), F = cob Y + ∑ j, c j • U j ∧
    IsPoly (k+1) Y ∧ HasRate Y χ ∧ Calibrated i F χ ∧
    jNorm (k+1) Y 0 ≤ C * M ∧ |χ| ≤ C * M ∧ ‖c‖ ≤ C * M

open Splitting

lemma calibrated (hk : 3 ≤ k) (i : Fin d) (p w : Source d k)
    (hs : p ∈ kernel ⊔ silent i → w ∈ silent i)
    {j} {Y : VF} {χ} (hy : IsPoly j Y) (hr : HasRate Y χ)
    (h : fields (p - w) = cob Y) : Calibrated i (fields p) χ := by
  intro u v hu hv
  have hp : p ∈ special i :=
    ⟨fun _ => by rw [hu], fun _ => by rw [hv]⟩
  have hw := hs (special_le i hk hp)
  rw [rate_eq i hy hr h ((special i).sub_mem hp hw.1),
    map_sub, LinearMap.mem_ker.mp hw.2, sub_zero]
  rw [← show fields p (.Q i) 0 = u from congrFun hu _,
    ← show fields p (.P i) 0 = v from congrFun hv _]
  rfl

public theorem exists_split (hd : 2 ≤ d) (hk : 3 ≤ k) (i : Fin d) :
    ∃ (n : ℕ) (U : Fin n → Tick d → VF), Separated U ∧
      ∃ C, 0 ≤ C ∧ Splits k i U C := by
  obtain ⟨n, b, hsep, C, hC, hb⟩ :=
    coordinates kernel (silent (k := k) i) solved (solvable hd)
  refine ⟨n, fun j => fields (b j), ⟨fun j t => (b j t).property, ?_⟩, C, hC, ?_⟩
  · intro c hc
    refine hsep c (fun l hl => ?_)
    simpa only [map_sum, map_smul] using hc l hl
  intro F M hF hh hM hFm
  let p : Source d k := fun t => ⟨⟨F t, hF t⟩, hh t⟩
  have hp : ‖p‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr (fun t =>
    le_trans (p t).val.norm_eq.le (hFm t))
  obtain ⟨y, c, w, hc, hy, he, hs, hw⟩ := hb p
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hp hC)
  have hs' : fields (p - w) = cob (fieldPart y) := LinearMap.mem_eqLocus.mp hs
  refine ⟨fieldPart y, y.val.2, c, ?_, y.val.1.poly, y.property,
    calibrated hk i p w hw y.val.1.poly y.property hs',
    le_trans y.val.1.norm_eq.ge ((norm_fst_le _).trans hy'),
    (norm_snd_le _).trans hy', hc.trans (mul_le_mul_of_nonneg_left hp hC)⟩
  rw [← hs', map_sub, ← he]
  simp only [map_sum, map_smul, sub_add_cancel]
  exact rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
