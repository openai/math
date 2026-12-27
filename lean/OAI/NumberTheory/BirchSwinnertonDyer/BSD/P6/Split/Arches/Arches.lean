module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Numbers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Counterpoise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Truss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Tate and Rose split samples: volume exponent and L-value

This file computes at every odd prime in the appropriate parities,
with the exact valuation used in the relative sample result.
In `odd_exact`, dividing the absolute incomplete L-value by the period
of the split loop gives a positive rational number. At each odd prime
its valuation equals the arithmetic exponent of that loop.
-/

/-!
Glue for explicit reciprocity and volume cancellation.
We descend the Tate dual of a rank-one coefficient itself, and
spell out its scalar action, perfect pairing, and comparison of local
integral and rational cup/invariant.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P6.Split.Arches
open Common _root_.CategoryTheory CategoryTheory CRep P4
open scoped BSD.ModuleTop
variable {p : Nat.Primes} {d : Bool} {M : Coeff} (hs : M.Small (S p d) p)
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "ρ" => Ref.canon ℚ
local notation "v" => Place.finite (ratPlace p)

private lemma tate_char (g : GalAbs ℚ) :
    tateChar ℚ p R 1 g = (cyc ℚ p g).val := by
  rw [tateChar_one]
  rfl

private lemma unram_char (q : FPlace ℚ) (hne : q.p ∉ S p d) {g} (hg : g ∈ q.inertia) :
    tateChar ℚ p R 1 g = 1 := by
  have : q.p ≠ p := fun e => hne (by rw [e]; exact mem_S ..)
  rw [tate_char, cyc_inertia q this hg, Units.val_one]

abbrev twist (p : Nat.Primes) (d : Bool) : CRep ℤ_[p] (GalS ℚ (S p d)) :=
  (tateZ ℚ p 1).descend (by
    intro q hne g hg
    refine LinearMap.ext fun x => ?_
    rw [tateZ_ρ, unram_char q hne hg, one_mul]
    rfl)

lemma cycl : (twist p d).absGal.IsCyclP := by
  refine ⟨Module.finrank_self _, fun g x => ?_⟩
  change tateChar ℚ p R 1 g * x = _
  rw [tate_char]
  rfl

abbrev dual : CRep R (GalS ℚ (S p d)) :=
  haveI := FGP.t2Space p ((M.rep p).tateDual p)
  ((M.rep p).tateDual p).descend (by
    intro q hne g hg
    refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
    have h : (M.rep p).ρ g⁻¹ = 1 := hs q hne (q.inertia.inv_mem hg)
    rw [tateDual_ρ, unram_char q hne hg, h]
    rw [one_mul]
    rfl)

def evaluate : Pair (M.repS hs) (dual hs) (twist p d) where
  map := ((M.rep p).tateEval p).map
  comm g := by
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective ℚ _ g
    exact ((M.rep p).tateEval p).comm g
  cont := ((M.rep p).tateEval p).cont

lemma bijective : Function.Bijective (evaluate hs).map :=
  (M.rep p).bijective_tateEval p

section
variable [Unique M.ι]

/-- Scalar coordinate on the dual: evaluation at the basis vector. -/
def coord : dual hs ≃ₗ[R] R :=
  (LinearEquiv.piUnique R (fun _ : M.ι => R)).symm.dualMap.trans
    (LinearMap.ringLmapEquivSelf ..)

lemma rank : Module.finrank R (dual hs) = 1 :=
  (coord hs).finrank_eq.trans (Module.finrank_self _)

lemma action (t : ℕ)
    (entry : ∀ g i j, M.act p g i j = (cyc ℚ p g).val ^ t * (χ d g : R))
    (g : GalAbs ℚ) (x : dual hs) :
    coord hs ((dual hs).ρ (GalRam.proj ℚ _ g) x) =
      (cyc ℚ p g ^ (1-(t:ℤ))).val * (χ d g : R) * coord hs x := by
  let e : M.rep p := fun _ => 1
  have h : (M.rep p).ρ g⁻¹ e = (((cyc ℚ p g)⁻¹).val ^ t * (χ d g : R)) • e := by
    funext i
    change ∑ j, M.act p g⁻¹ i j * 1 = _ * 1
    rw [Fintype.sum_unique, entry, map_inv, χ_inv]
  change ((M.rep p).tateDual p).ρ g x e = _ * x e
  rw [tateDual_ρ, tate_char, h, map_smul, smul_eq_mul, sub_eq_add_neg, zpow_add, zpow_one,
      zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  ring
end

/-! ## Integral local cup and passage to rational coefficients -/

local notation "T" => CRep.loc (twist p d) ρ v
local notation "D" => CRep.loc (dual hs) ρ v
local notation "X" => M.localRep p
local notation "L" => MatRep.zLattice (M.localRep p)
abbrev et (p : Nat.Primes) : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[p] :=
  (ratPlace p).prolong.toRingHom

abbrev compareT : T ≅ tateZ K p 1 :=
  tateZ.restrict p (ratPlace p).prolong 1

/-- Integral invariant map at the localization. -/
def orient : (T).H 2 ≃ₗ[R] R :=
  ((HFunctor _ _ _).mapIso compareT).toLinearEquiv.trans (tateZ.inv p (et p))

/-- The tautological map from localization of the dual to dual of localization. -/
def compareD : D ⟶ (X).toCRep.tateDual p where
  hom := LinearMap.id
  comm g y := LinearMap.ext fun x => by
    let i := (ratPlace p).prolong
    change ((M.rep p).tateDual p).ρ (GalAbs.restrict i g) y x =
      ((X).toCRep.tateDual p).ρ g y x
    rw [tateDual_ρ, tateDual_ρ, tateChar_galRestrict, ← map_inv]
    rfl
  cont := continuous_id

private lemma same_left {A B C B' C' : CRep R (GalAbs K)}
    (P : Pair A B C) (P' : Pair A B' C')
    (f : B ⟶ B') (t : C ⟶ C')
    (h : ∀ a b, P'.map a (f b) = t (P.map a b)) (x : A.H1) (y : B.H1) :
    P'.cup x (f.H1 y) = t.H 2 (P.cup x y) := by
  simpa only [Hom.H1_id, LinearMap.id_apply] using P.cup_map P' (𝟙 _) f t h x y

private lemma orient_apply (x : (T).H 2) :
    orient x = tateZ.inv p (et p) (compareT.hom.H 2 x) := by
  erw [orient,LinearEquiv.trans_apply]

private lemma compare_cup (x : (X).toCRep.H1) (y : (D).H1) :
    tateZ.inv p (et p) (((X).toCRep.tateEval p).cup x ((compareD hs).H1 y)) =
      orient (((evaluate hs).loc ρ v).cup x y) := by
  have h := same_left ((evaluate hs).loc ρ v) ((X).toCRep.tateEval p)
    (compareD hs) compareT.hom (fun _ _ => rfl) x y
  rw [orient_apply]
  exact congrArg (tateZ.inv p (et p)) h

lemma rational_cup (x : (L).T.H1) (y : (D).H1) :
    tateQ.inv p (et p) (((X).V.tateEval p).cup ((L).inc.H1 x)
        ((L).tateDual.inc.H1 ((compareD hs).H1 y))) =
      (orient (((evaluate hs).loc ρ v).cup x y) : K) := by
  rw [ZLattice.tateDual_cup, tateQ.inv_inc]
  exact congrArg _ (compare_cup hs x y)

/-- Rational cocycle for explicit reciprocity, from a cocycle in the dual. -/
def strike (z : (dual hs).Z1) : ((X).V.tateDual p).Z1 :=
  (L).tateDual.inc.Z1 ((compareD hs).Z1 ((dual hs).restZ1 (GalRam.loc _ ρ v) z))

lemma strike_eval [Unique M.ι] (z : (dual hs).Z1) (g : GalAbs K) :
    ((X).V.tateEval p).map (fun _ => 1) (strike hs z g) =
      (coord hs (z (GalRam.proj ℚ _ ((ratPlace p).loc g))) : K) := by
  have one : (fun _ => (1:K)) = (L).inc (fun _ => 1) :=
    funext fun _ => (map_one (algebraMap R K)).symm
  rw [one]
  exact (L).tateDual_apply (z (GalRam.loc _ ρ v g)) _

lemma strike_cup (z : (dual hs).Z1) (a : K) (x : (X).toCRep.H1) (u : (X).V.H1)
    (h : u = a • (X).zInc.H1 x) :
    tateQ.inv p (et p) (((X).V.tateEval p).cup u (.mk (strike hs z))) =
      a * orient (((evaluate hs).loc ρ v).cup x ((dual hs).locH1 ρ v (.mk z))) := by
  rw [h, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  exact congrArg (a * ·) (rational_cup hs x ((dual hs).locH1 ρ v (.mk z)))

/-! ## Action hypotheses at split samples -/

variable [Unique M.ι] {t : ℕ}
  (entry : ∀ g i j, M.act p g i j = (cyc ℚ p g).val ^ t * (χ d g : ℤ_[p]))

include entry

lemma small : M.Small (S p d) p := by
  intro q hq g hg
  have : q.p ≠ p := fun e => hq (by rw [e]; exact mem_S ..)
  have mat : M.act p g = 1 := by
    ext i j
    rw [entry, cyc_inertia q this hg, χ_quiet p d q.p hq g hg]
    rw [Units.val_one, Int.cast_one, one_pow, one_mul, Subsingleton.elim i j, Matrix.one_apply_eq]
  refine LinearMap.ext fun x => ?_
  change Matrix.mulVec (M.act p g) x = x
  rw [mat, Matrix.one_mulVec]

lemma conj_one (h : decide (Odd t) = d) : M.conj = 1 := by
  apply Matrix.castInt_injective R
  rw [← M.act_conj,Matrix.castInt_one]
  ext i j
  rw [entry, cyc_qbarConj, χ_conj, Units.val_neg, Units.val_one, ← h, Subsingleton.elim i j,
      Matrix.one_apply_eq]
  rcases Nat.even_or_odd t with h' | h'
  · simp [h'.neg_one_pow, Nat.not_odd_iff_even.mpr h']
  · simp [h'.neg_one_pow, h']

open Hodge Module

/-! ## The local/global matching -/

omit entry

variable (b : Basis M.ι ℚ_[p] (DR (base p) (M.localRep p).V))
  (hb : ((M.localRep p).columns .dr (base p) b).det * (BDR.t p)^t = ramp p d)

include hb

private lemma period_column :
    (b default).val = (ramp p d * BDR.t p ^ (-(t:ℤ))) • Periods.pure p (X).V (fun _ => 1) := by
  apply Periods.col_injective p M.ι
  rw [map_smul, Periods.col_pure]
  funext i
  rw [Pi.smul_apply, Function.comp_apply, map_one, smul_eq_mul, mul_one,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv, Subsingleton.elim i default]
  rw [eq_div_iff (pow_ne_zero _ (BDR.t_ne_zero p))]
  rw [Matrix.det_unique] at hb
  exact hb

private lemma truss_cup (ht : 2 ≤ t) (z : (dual hs).Z1)
    (hz : ∀ g, coord hs (z (GalRam.proj ℚ _ g)) = w p d t g)
    (a : K) (x : (X).toCRep.H1)
    (hx : M.dropExp p (b default) = a • (X).zInc.H1 x) :
    (pValue p d t : K) =
      a * orient (((evaluate hs).loc ρ v).cup x ((dual hs).locH1 ρ v (.mk z))) := by
  rw [← strike_cup hs z a x _ hx]
  refine (truss p d t ht ((X).V.tateEval p) (b default) (strike hs z) _
    (period_column b hb) ?_).symm
  intro g
  rw [strike_eval, hz]

include entry

/-- Drop/exponential match at the Tate or Rose action. -/
lemma crown (hp : p.val ≠ 2) (clean : M.Clean)
    (ht : 2 ≤ t) (hd : decide (Odd t) = d) (hne : pValue p d t ≠ 0)
    (δ : Nat.Primes → ℚ) :
    M.Full p ∧ LinearIndependent K (fun _ : M.ι => (Symbol.loop M (fun _ => 1)).z p) ∧
    M.drop δ (S p d) p (fun (_ : M.ι) => (Symbol.loop M (fun _ => 1)).z p) b =
      (pValue p d t : K).valuation := by
  have hs := small entry
  obtain ⟨z,hz,hw⟩ := sane hp d t ((tint_neg p t).trans hd)
    (dual hs) (coord hs) (action hs t entry)
  exact M.counterpoise (mem_S ..) hp clean (conj_one entry hd)
    hs (evaluate hs) cycl (bijective hs) (rank hs)
    z hw orient b _ (Rat.cast_ne_zero.mpr hne)
    (truss_cup hs b hb ht ⟨_, z.property.1⟩ hz) δ

end BSD.P6.Split.Arches
end

/-! ## Specialization to the two families -/

public noncomputable section

namespace BSD.P6.Split.Arches

open Common P4 Interpolation

variable (d : Bool) (n : ℕ)

private lemma height : (Y d).w n = n + 1 := by cases d <;> rfl

attribute [local instance] column
private local instance : Unique ((Y d).obj n).ι := inferInstanceAs (Unique (Y d).coeff.ι)

variable (hn : tested d n) (p : Nat.Primes)

private lemma entry (g : GalAbs ℚ) (i j) :
    ((Y d).obj n).act p g i j = (cyc ℚ p g).val ^ (n+1) * (χ d g : ℤ_[p]) := by
  rw [Coeff.shift_act]
  rw [Matrix.smul_apply, smul_eq_mul, pow_succ]
  cases d
  · rw [χ_false, Int.cast_one, mul_one]
    change _ * Coeff.tate.act p g i j = _
    rw [Coeff.tate_act_apply]
  · change _ * Coeff.tate.gauss.act p g i j = _
    rw [χ_true, Coeff.gauss_act,
      Matrix.smul_apply, smul_eq_mul, Coeff.tate_act_apply]
    ring

include hn

private lemma ht : 2 ≤ n+1 := Nat.add_le_add_right hn.1 1

private lemma parity : decide (Odd (n+1)) = d := by
  have h := hn.2
  cases d
  · simp at h
    simp [Nat.odd_add_one, h]
  · simp; exact h

lemma period_split :
    (∀ i, (splitLoop d n i).Backed) ∧
    (Y d).period n (splitLoop d n) = (2 * Real.pi)^(n+1) := by
  constructor
  · intro i
    apply Symbol.backed_loop
    rw [conj_one (entry d n two) (parity d n hn), Matrix.castInt_one, Matrix.one_mulVec]
  rw [SampleSeed.period, Matrix.det_unique, height, SampleSeed.archMatrix, Matrix.of_apply,
      splitLoop, Symbol.arch_loop]
  simp

lemma period_ne : (Y d).period n (splitLoop d n) ≠ 0 := by
  rw [(period_split d n hn).2]
  positivity

/-! ## Euler comparison -/

private lemma domain : (Y d).exponent + 1 < (n : ℂ).re := by
  rw [Complex.natCast_re, show (Y d).exponent = -1 by cases d <;> rfl, neg_add_cancel]
  exact_mod_cast hn.1

private lemma arch_value :
    ‖(archValue d (n+1) : ℝ)‖ = 2 * ‖(Y d).euler.L n‖ / (2*Real.pi)^(n+1) := by
  have hz : 0 < (n : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hn.1
  have hd := parity d n hn
  cases d
  · change ‖_‖ = 2 * ‖SampleSeed.tate.euler.L n‖ / _
    rw [eval_archValue_false _ (ht _ _ hn)
      (Nat.not_odd_iff_even.mp (decide_eq_false_iff_not.mp hd)),
      DirichletCharacter.LFunction_modOne_eq, tate_L hz, Nat.cast_add, Nat.cast_one, add_comm 1]
  · change ‖_‖ = 2 * ‖gaussian.L n‖ / _
    rw [eval_archValue_true _ (ht _ _ hn) (of_decide_eq_true hd),
      gaussian_L gaussian_reverse hz, Nat.cast_add, Nat.cast_one, add_comm 1]
    rfl

omit hn

open Polynomial in
private lemma reverse_poly :
    ((Y d).euler p).reverse =
      1 - C (((if d then ZMod.χ₄ p.val else 1 : ℤ) : ℂ) / p.val) * X := by
  cases d
  · change ((GS.Gm ℚ).euler (ratPlace p)).reverse = 1 - _ * _
    simp [GS.euler_Gm, Euler.reverse_X_sub_C]
    rfl
  · exact gaussian_reverse p

open Polynomial in
private lemma d_eq :
    (Y d).euler.D p n =
      1 - ((if d then ZMod.χ₄ p.val else 1 : ℤ) : ℂ) * ((p.val : ℂ)^(n+1))⁻¹ := by
  rw [Euler.D, Euler.q_natPrime, reverse_poly, Complex.cpow_neg, Complex.cpow_natCast,
    eval_sub, eval_one, eval_mul, eval_C, eval_X, pow_succ,
    mul_inv_rev, ← mul_assoc, div_eq_mul_inv]

private def bell (U : Finset Nat.Primes) : ℚ :=
  (∏ q ∈ U, (Y d).δ n q) * archValue d (n+1)

private lemma bell_cast (U : Finset Nat.Primes) :
    (bell d n U : ℂ) = (Y d).euler.DS U n * archValue d (n+1) := by
  simp [bell, SampleSeed.cast_δ, Euler.DS]

variable (hp : p.val ≠ 2)
include hp

private lemma puncture : pValue p d (n+1) = bell d n (S p d) := by
  have h : (Y d).euler.DS (S p d) n = (Y d).euler.D p n := by
    cases d
    · simp [Euler.DS, S]
    · have ne : two ≠ p := fun e => hp (by rw [← e]; rfl)
      have f : ZMod.χ₄ two.val = 0 := by decide
      have h2 : (Y true).euler.D two n = 1 := by
        rw [d_eq, ite_eq_left rfl, f, Int.cast_zero, zero_mul, sub_zero]
      simp [Euler.DS, S, ne, h2]
  apply Rat.cast_injective (α := ℂ)
  rw [bell_cast, h, d_eq, pValue]
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_intCast, Rat.cast_inv,
    Rat.cast_pow, Rat.cast_natCast]

include hn
omit hp

private lemma ratio (U : Finset Nat.Primes) :
    |(bell d n U : ℝ)| =
      2 * ‖((Y d).euler.without U).L n‖ / (2*Real.pi)^(n+1) := by
  rw [← Complex.norm_ratCast, bell_cast, norm_mul, Complex.norm_ratCast,
    ← Real.norm_eq_abs, arch_value d n hn,
    (Y d).good.L_without (domain d n hn), norm_mul]
  ring

private lemma nonzero (U : Finset Nat.Primes) : bell d n U ≠ 0 := by
  have h := ((Y d).good.without U).L_ne_zero (domain d n hn)
  have : 0 < |(bell d n U : ℝ)| := by rw [ratio d n hn U]; positivity
  intro he
  simp [he] at this

/-! ## Exponent at the punctured prime -/

include hp
private lemma exact_at :
    ((Y d).obj n).Full p ∧
    LinearIndependent ℚ_[p] (fun i => (splitLoop d n i).z p) ∧
    (Y d).valuation n (splitLoop d n) (S p d) p = padicValRat p (bell d n (S p d)) := by
  rw [← puncture d n p hp, ← Padic.valuation_ratCast]
  refine crown (entry d n p) ((Y d).bp n p) ?_ hp ((Y d).clean n hn.major)
    (ht d n hn) (parity d n hn) (by rw [puncture d n p hp]; exact nonzero d n hn _)
    ((Y d).δ n)
  rw [← height d n]
  refine ((SampleSeed.frames.atSeed (Y d) n).bp_norm p).trans ?_
  cases d <;> rfl

omit hp

lemma exists_full : ∃ q, ((Y d).obj n).Full q :=
  ⟨_,(exact_at d n hn ⟨3,Nat.prime_three⟩ (by decide)).1⟩

/-! ## Odd valuations for general allowed punctures -/

private def right (U : Finset Nat.Primes) : Prop :=
  padicValRat p (bell d n U) = (Y d).valuation n (splitLoop d n) U p

include hp

private lemma insert_right {U : Finset Nat.Primes} (hU : (Y d).Supports U) (q : Nat.Primes) :
    right d n p (insert q U) ↔ right d n p U := by
  by_cases hq : q ∈ U
  · rw [Finset.insert_eq_of_mem hq]
  have bell_insert : bell d n (insert q U) = bell d n U * (Y d).δ n q := by
    rw [bell, Finset.prod_insert hq, mul_assoc, mul_comm]
    rfl
  have hb := (period_split d n hn).1
  obtain ⟨hf,hi,-⟩ := exact_at d n hn p hp
  rw [right, right, bell_insert, padicValRat.mul (nonzero d n hn U) ((Y d).δ_pos n q).ne',
    (Y d).valuation_insert n _ hn.major hb hU hf hi hq, add_left_inj]

private lemma union_right {U : Finset Nat.Primes} (hU : (Y d).Supports U)
    (S' : Finset Nat.Primes) :
    right d n p (S' ∪ U) ↔ right d n p U := by
  induction S' using Finset.induction with
  | empty => rw [Finset.empty_union]
  | @insert q Δ _ ih =>
    rw [Finset.insert_union,
      insert_right d n hn p hp (hU.mono Finset.subset_union_right)]
    exact ih

omit hp hn

private lemma val_two (p : Nat.Primes) (hp : p.val ≠ 2) :
    padicValRat p 2 = 0 := by
  rw [show (2:ℚ) = (↑(2:ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    padicValNat_primes hp, Int.ofNat_zero]

private lemma supports (p : Nat.Primes) : (Y d).Supports (S p d) := by
  cases d
  · trivial
  · intro q h e
    exact h (by rw [show q = two from Subtype.ext e]; simp [S])

private lemma val_abs (p : Nat.Primes) (x : ℚ) :
    padicValRat p |x| = padicValRat p x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, padicValRat.neg]
  · rw [abs_of_nonneg h]

include hn

theorem odd_exact {U : Finset Nat.Primes} (hU : (Y d).Supports U) :
    ∃ r : ℚ, 0 < r ∧
      ‖((Y d).euler.without U).L n‖ = (Y d).period n (splitLoop d n) * r ∧
      ∀ p : Nat.Primes, p.val ≠ 2 →
        padicValRat p r = (Y d).valuation n (splitLoop d n) U p := by
  have h := abs_pos.mpr (nonzero d n hn U)
  refine ⟨|bell d n U| / 2, div_pos h (by decide), ?_, ?_⟩
  · rw [(period_split d n hn).2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_abs, ratio d n hn U]
    have : (2 * Real.pi)^(n+1) ≠ 0 := by positivity
    field_simp
  · intro p hp
    rw [padicValRat.div h.ne' (by decide), val_abs, val_two p hp, sub_zero]
    change right d n p U
    rw [← union_right d n hn p hp hU (S p d), Finset.union_comm,
      union_right d n hn p hp (supports d p)]
    exact (exact_at d n hn p hp).2.2.symm

/-- The discreteness input of the calibration. Given the
(displaced) sample volume comparison at this supported puncture set,
the sample ratio must be a power of two. -/
lemma binary_of {U : Finset Nat.Primes} (hU : (Y d).Supports U) (c : ℝ)
    (hc : Computes c ‖((Y d).euler.without U).L n‖ ((Y d).period n (splitLoop d n))
        ((Y d).valuation n (splitLoop d n) U)) :
    ∃ k : ℤ, c = (2:ℝ)^k := by
  obtain ⟨r,-,he,v⟩ := odd_exact d n hn hU
  have pos := hc.c_pos
  obtain ⟨x,rfl,hx⟩ := hc.rational he
  use padicValRat 2 x
  have : x = 2^padicValRat 2 x := by
    apply eq_of_val (by exact_mod_cast pos) (by positivity)
    intro p
    rw [padicValRat.zpow]
    by_cases hp : p.val = 2
    · have : padicValRat 2 2 = 1 := by simpa using padicValRat.self (show 1 < 2 by decide)
      rw [hp, this, mul_one]
    rw [val_two p hp, mul_zero, hx p, v p hp, sub_self]
  simpa using congrArg (fun t : ℚ => (t : ℝ)) this

end BSD.P6.Split.Arches

end
end OAI.NumberTheory.BirchSwinnertonDyer
