module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast.MastSpar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# Tate uniformization: coordinates

Express X, Y in terms of theta values via the abscissa-difference identity,
its derivative and a chord. Apply the transfer engine.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast

set_option autoImplicit false

open BSD.Modular.GF Ell.Tate
open Filter Topology UpperHalfPlane
open scoped LocalNorm

variable {p : Nat.Primes}

local notation "Ω" => AlgebraicClosure ℚ_[p]

open WeierstrassCurve

def Chord {K : Type} [Field K] (a b c d e f : K) : Prop :=
  let l := (b-d)/(a-c)
  e = l^2-a-c ∧ f = -(l*(e-a)+b)

lemma chord {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
    [W.IsShortNF] {a b c d e f}
    {h : W.toAffine.Nonsingular a b} {i : W.toAffine.Nonsingular c d}
    {j : W.toAffine.Nonsingular e f} (n : a ≠ c) :
    Affine.Point.some e f j =
      Affine.Point.some a b h + Affine.Point.some c d i ↔ Chord a b c d e f := by
  rw [Affine.Point.add_of_X_ne n, Affine.Point.some.injEq, Affine.slope_of_X_ne n]
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Chord, Affine.addX]
  simp
  intro e; rw [e]

open Ell

lemma arch_chord {τ : ℍ} {z w : ℂ}
    (hz : z ∉ lattice τ) (hw : w ∉ lattice τ) (ht : z+w ∉ lattice τ)
    (n : x τ z ≠ x τ w) :
    Chord (x τ z) (y τ z) (x τ w) (y τ w) (x τ (z+w)) (y τ (z+w)) := by
  have h := map_add (Ell.point τ) z w
  rw [point_eq ht, point_eq hz, point_eq hw] at h
  exact (chord n).mp h

open Tinsel in
private lemma arch_y {τ : ℍ} {z : ℂ} (hz : z ∉ lattice τ) :
    y τ z =
      v z * veil (q τ) (q τ)^6 * silk τ (z+z) / (2 * silk τ z ^ 4) := by
  let V := veil (q τ) (q τ)
  let c := -v z * V^4 / silk τ z^2
  have ns := silk_ne τ hz
  have d : HasDerivAt (fun w => silk τ (w-z)) (-rho * V^2) z := by
    have t : HasDerivAt (silk τ) (-rho * V^2) (z-z) := by
      rw [sub_self]; exact silk_deriv_zero τ
    simpa [Function.comp_def] using t.comp z (h := (· - z)) ((hasDerivAt_id' z).sub_const z)
  have d₂ := (a_silk τ (z+z)).differentiableAt.hasDerivAt.comp z
    (h := (· + z)) ((hasDerivAt_id' z).add_const z)
  have d₃ := (a_silk τ z).differentiableAt.hasDerivAt.pow 2
  have t := (((d.mul d₂).div d₃ (pow_ne_zero _ ns)).const_mul c).congr_of_eventuallyEq
    (f₁ := fun w => x τ w - x τ z) (by
      filter_upwards [(Ell.pair τ).isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact clasp τ hz hw)
  have e := ((deriv_x hz).sub_const (x τ z)).unique t
  simp only [sub_self, silk_zero, zero_mul, add_zero, sub_zero, Function.comp_apply,
    Pi.mul_apply, Pi.pow_apply, c, V] at e
  apply mul_left_cancel₀ (mul_ne_zero rho_ne (by norm_num : (2 : ℂ) ≠ 0))
  rw [e]
  field_simp

namespace Bridge

variable (b : Bridge p)

def Good (u : Ω) := u ≠ 0 ∧ b.F u ≠ 0

def Y (u : Ω) := u * b.V^6 * b.F (u*u) / (2 * b.F u ^ 4)

def c (u : Ω) := -u * b.V^4 / b.F u ^ 2

def D (u a : Ω) := b.c a * (b.F (u/a) * b.F (u*a) / b.F u ^ 2)

lemma gal_Y (g : GalAbs ℚ_[p]) (u : Ω) : g (b.Y u) = b.Y (g u) := by
  simp [Y, gal_V, gal_F, map_ofNat]

lemma gal_D (g : GalAbs ℚ_[p]) (u a : Ω) : g (b.D u a) = b.D (g u) (g a) := by
  simp [D, c, gal_V, gal_F]

lemma good_gal (g : GalAbs ℚ_[p]) (u : Ω) : b.Good (g u) ↔ b.Good u := by
  simp [Good, ← gal_F]

variable {b} {u a : AlgebraicClosure ℚ_[p]} {z w : ℂ}

lemma Good.c_ne (h : b.Good u) : b.c u ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.1) (pow_ne_zero _ b.V_ne)) (pow_ne_zero _ h.2)

lemma Good.log (h : b.Good u) : ∃ z, v z = b.ψ u :=
  ⟨Complex.log (b.ψ u) / rho, by
    rw [v, mul_div_cancel₀ _ rho_ne, Complex.exp_log]
    exact (map_ne_zero _).mpr h.1⟩

lemma Good.high (h : b.Good u) (ez : v z = b.ψ u) :
    ∀ᶠ τ in atImInfty, z ∉ lattice τ := by
  have t : Tendsto im atImInfty atTop := tendsto_comap
  filter_upwards [t.eventually (eventually_gt_atTop |z.im|)] with τ ht k
  obtain ⟨m, n, e⟩ := mem_lattice.mp k
  have a : z.im = (m : ℝ) * τ.im := by rw [← e]; simp
  have am : m = 0 := by
    by_contra ne
    rw [a, abs_mul, abs_of_pos τ.im_pos] at ht
    exact ht.not_ge (le_mul_of_one_le_left τ.im_pos.le (by
      exact_mod_cast (show (1 : ℤ) ≤ |m| by exact Int.add_one_le_of_lt (abs_pos.mpr ne))))
  subst m
  simp only [Int.cast_zero, zero_mul, zero_add] at e
  have vz : v z = 1 := by
    rw [v, ← e, mul_comm, Complex.exp_int_mul]
    simp [rho]
  exact h.2 ((b.F_zero h.1).mpr ⟨0, b.ψ.injective (by rw [zpow_zero, map_one, ← ez, vz])⟩)

lemma Good.pair_Y (h : b.Good u) (ez : v z = b.ψ u) :
    b.Pair (fun τ => y τ z) (b.Y u) := by
  refine ((((Pair.const b u).mul (b.pair_V.pow 6)).mul (b.pair_F _)).div
    ((Pair.num b 2).mul ((b.pair_F _).pow 4))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ h.2))).congr ?_
  filter_upwards [h.high ez] with τ hz
  rw [arch_y hz]
  simp [Tinsel.silk, v_add, ez]

lemma Good.pair_D (h : b.Good u) (k : b.Good a)
    (ez : v z = b.ψ u) (ew : v w = b.ψ a) :
    b.Pair (fun τ => x τ z - x τ w) (b.D u a) := by
  have l := (((Pair.const b a).neg.mul (b.pair_V.pow 4)).div
    ((b.pair_F a).pow 2) (pow_ne_zero _ k.2))
  refine (l.mul (((b.pair_F _).mul (b.pair_F _)).div ((b.pair_F _).pow 2)
    (pow_ne_zero _ h.2))).congr ?_
  filter_upwards [h.high ez, k.high ew] with τ hz hw
  rw [Tinsel.clasp τ hw hz]
  simp [Tinsel.silk, sub_eq_add_neg, v_add, v_neg, ez, ew, div_eq_mul_inv]

structure General (b : Bridge p) (u a : Ω) : Prop where
  left : b.Good u
  right : b.Good a
  mul : b.Good (u*a)
  div : b.Good (u/a)

lemma General.gal (h : b.General u a) (g : GalAbs ℚ_[p]) :
    b.General (g u) (g a) := by
  constructor
  · rw [good_gal]; exact h.left
  · rw [good_gal]; exact h.right
  · rw [← map_mul, good_gal]; exact h.mul
  · rw [← map_div₀, good_gal]; exact h.div

lemma General.ne (h : b.General u a) : b.D u a ≠ 0 :=
  mul_ne_zero h.right.c_ne (div_ne_zero (mul_ne_zero h.div.2 h.mul.2)
    (pow_ne_zero _ h.left.2))

lemma vz_add (ez : v z = b.ψ u) (ew : v w = b.ψ a) :
    v (z+w) = b.ψ (u*a) := by rw [v_add, ez, ew, map_mul]

lemma General.chord (h : b.General u a) (ez : v z = b.ψ u) (ew : v w = b.ψ a) :
    ∀ᶠ τ in atImInfty,
      Chord (x τ z) (y τ z) (x τ w) (y τ w) (x τ (z+w)) (y τ (z+w)) := by
  filter_upwards [h.left.high ez, h.right.high ew, h.mul.high (vz_add ez ew),
    (h.left.pair_D h.right ez ew).ne h.ne] with τ hz hw ht ne
  exact arch_chord hz hw ht (sub_ne_zero.mp ne)

/-- The formula for X(u), with auxiliary input a, from the chord. -/
def aux (b : Bridge p) (u a : Ω) :=
  (((b.Y u - b.Y a) / b.D u a)^2 + b.D u a + b.D u (u*a))/3

lemma General.aux (h : b.General u a) (ez : v z = b.ψ u) :
    b.Pair (fun τ => x τ z) (b.aux u a) := by
  obtain ⟨w, ew⟩ := h.right.log
  have d := h.left.pair_D h.right ez ew
  have l := ((h.left.pair_Y ez).sub (h.right.pair_Y ew)).div d h.ne
  have d' := h.left.pair_D h.mul ez (vz_add ez ew)
  refine ((((l.pow 2).add d).add d').div (Pair.num b 3) (by norm_num)).congr ?_
  filter_upwards [h.chord ez ew] with τ ht
  rw [ht.1]
  ring

def generic (_b : Bridge p) : Filter Ω where
  sets := {s | sᶜ.Countable}
  univ_sets := by simp
  sets_of_superset h e := h.mono (Set.compl_subset_compl.mpr e)
  inter_sets {s t} h k := by
    change (s ∩ t)ᶜ.Countable
    rw [Set.compl_inter]
    exact Set.Countable.union h k

instance (b : Bridge p) : b.generic.NeBot := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Uncountable Ω := (exists_equivComplex ℚ_[p]).some.symm.injective.uncountable
  refine ⟨fun e => ?_⟩
  have t : (∅ : Set Ω) ∈ b.generic := by simp [e]
  change (∅ : Set Ω)ᶜ.Countable at t
  rw [Set.compl_empty] at t
  exact Set.not_countable_univ t

lemma generic_inj (b : Bridge p) {f : Ω → Ω} (h : Function.Injective f) :
    Tendsto f b.generic b.generic :=
  fun _ k => Set.Countable.preimage k h

lemma generic_mul (b : Bridge p) (h : u ≠ 0) :
    Tendsto (u * ·) b.generic b.generic :=
  b.generic_inj (fun _ _ => mul_left_cancel₀ h)

lemma generic_good (b : Bridge p) : ∀ᶠ u in b.generic, b.Good u := by
  change {u | b.Good u}ᶜ.Countable
  refine ((Set.countable_range (fun n : ℤ => b.Q ^ n)).insert 0).mono ?_
  intro u hu
  by_cases h : u = 0
  · exact Or.inl h
  · obtain ⟨n, e⟩ := (b.F_zero h).mp (by_contra fun ne => hu ⟨h, ne⟩)
    exact Or.inr ⟨n, e.symm⟩

lemma Good.generic (h : b.Good u) : ∀ᶠ a in b.generic, b.General u a := by
  have d := b.generic_inj (f := (u / ·)) (fun i j e => by
    dsimp only at e
    rw [div_eq_mul_inv, div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ h.1 e))
  filter_upwards [b.generic_good, (b.generic_mul h.1).eventually b.generic_good,
    d.eventually b.generic_good] with a ha hm hd
  exact ⟨h, ha, hm, hd⟩

open Classical in
def X (b : Bridge p) (u : Ω) :=
  if h : b.Good u then b.aux u h.generic.exists.choose else 0

lemma Good.pair_X (h : b.Good u) (ez : v z = b.ψ u) :
    b.Pair (fun τ => x τ z) (b.X u) := by
  rw [X, _root_.dite_eq_left h]
  exact h.generic.exists.choose_spec.aux ez

lemma General.X_eq (h : b.General u a) : b.X u = b.aux u a :=
  let ⟨_, e⟩ := h.left.log
  (h.left.pair_X e).eq (h.aux e) .rfl

lemma Good.gal_X (h : b.Good u) (g : GalAbs ℚ_[p]) :
    g (b.X u) = b.X (g u) := by
  obtain ⟨_, k⟩ := h.generic.exists
  rw [k.X_eq, (k.gal g).X_eq]
  simp [aux, gal_D, gal_Y, map_ofNat]

lemma Good.diff (h : b.Good u) (k : b.Good a) :
    b.X u - b.X a = b.D u a :=
  let ⟨_, e⟩ := h.log
  let ⟨_, f⟩ := k.log
  ((h.pair_X e).sub (k.pair_X f)).eq (h.pair_D k e f) .rfl

end Bridge

/-! ## The Tate map for the short model -/

namespace Spar

open Classical Bridge
variable (s : Spar p) {u a : AlgebraicClosure ℚ_[p]}

lemma nonsingular (h : s.b.Good u) :
    s.W.toAffine.Nonsingular (s.b.X u) (s.b.Y u) := by
  obtain ⟨_, e⟩ := h.log
  have k := h.pair_X e
  have c := ((h.pair_Y e).pow 2).eq (((k.pow 3).add (s.A.mul k)).add s.B)
    ((h.high e).mono fun _ hz => Ell.cubic hz)
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simpa using c

def t (u : Ω) : s.W.toAffine.Point :=
  if h : s.b.Good u then .some _ _ (s.nonsingular h) else 0

lemma t_eq (h : s.b.Good u) : s.t u = .some _ _ (s.nonsingular h) :=
  _root_.dite_eq_left h

lemma t_bad (h : ¬s.b.Good u) : s.t u = 0 :=
  _root_.dite_eq_right h

lemma ker (hu : u ≠ 0) : s.t u = 0 ↔ ∃ n : ℤ, u = s.b.Q^n := by
  rw [← s.b.F_zero hu]
  by_cases h : s.b.F u = 0
  · exact iff_of_true (s.t_bad (fun g => g.2 h)) h
  · rw [s.t_eq ⟨hu, h⟩]
    exact iff_of_false (Affine.Point.some_ne_zero _) h

private lemma chord_mul (h : s.b.General u a) : s.t (u*a) = s.t u + s.t a := by
  have d : s.b.X u - s.b.X a ≠ 0 := by rw [h.left.diff h.right]; exact h.ne
  rw [s.t_eq h.mul, s.t_eq h.left, s.t_eq h.right, chord (sub_ne_zero.mp d)]
  obtain ⟨_, e⟩ := h.left.log
  obtain ⟨_, f⟩ := h.right.log
  have ef := vz_add e f
  have r := h.left.pair_X e
  have u' := h.right.pair_X f
  have k := h.mul.pair_X ef
  have y' := h.left.pair_Y e
  have l := (y'.sub (h.right.pair_Y f)).div (r.sub u') d
  exact ⟨k.eq (((l.pow 2).sub r).sub u') ((h.chord e f).mono fun _ h => h.1),
    (h.mul.pair_Y ef).eq ((l.mul (k.sub r)).add y').neg
      ((h.chord e f).mono fun _ h => h.2)⟩

-- The images of minus lattice elements are constant by the diff and Y formulas.
-- Thus the addition law (second argument generic) also holds for lattice elements.

private lemma neg_good (n : ℤ) : s.b.Good (-(s.b.Q^n)) := by
  have q := zpow_ne_zero n s.b.ne
  refine ⟨neg_ne_zero.mpr q, fun h => ?_⟩
  obtain ⟨m, e⟩ := (s.b.F_zero (neg_ne_zero.mpr q)).mp h
  have l : ‖s.b.Q‖ ^ n = ‖s.b.Q‖ ^ m := by simpa using congrArg norm e
  have nm := (zpow_right_strictAnti₀ (norm_pos_iff.mpr s.b.ne) s.b.small).injective l
  subst m
  have t : (2 : Ω) * s.b.Q ^ n = 0 := by linear_combination -e
  exact mul_ne_zero (by norm_num : (2 : Ω) ≠ 0) q t

private lemma neg_y (n : ℤ) : s.b.Y (-(s.b.Q^n)) = 0 := by
  have t := (s.b.F_zero (zpow_ne_zero (n+n) s.b.ne)).mpr ⟨_, rfl⟩
  rw [Y, neg_mul_neg, ← zpow_add₀ s.b.ne, t, mul_zero, zero_div]

private lemma neg_t (n m : ℤ) :
    s.t (-(s.b.Q^n)) = s.t (-(s.b.Q^m)) := by
  rw [s.t_eq (s.neg_good n), s.t_eq (s.neg_good m), Affine.Point.some.injEq,
    neg_y, neg_y]
  refine ⟨sub_eq_zero.mp ?_, rfl⟩
  rw [(s.neg_good n).diff (s.neg_good m), D, neg_mul_neg,
    ← zpow_add₀ s.b.ne, (s.b.F_zero (zpow_ne_zero _ s.b.ne)).mpr ⟨_, rfl⟩,
    mul_zero, zero_div, mul_zero]

private lemma generic_mul (hu : u ≠ 0) :
    ∀ᶠ a in s.b.generic, s.t (u*a) = s.t u + s.t a := by
  by_cases h : s.b.F u = 0
  · obtain ⟨n, rfl⟩ := (s.b.F_zero hu).mp h
    filter_upwards [(s.neg_good n).generic, (s.b.generic_mul hu).eventually
      (s.neg_good 0).generic] with a ha hk
    rw [(s.ker hu).mpr ⟨_, rfl⟩, zero_add]
    apply add_left_cancel (a := s.t (-(s.b.Q^(0 : ℤ))))
    rw [← s.chord_mul hk, s.neg_t 0 n, ← s.chord_mul ha]
    simp
  · exact (show s.b.Good u from ⟨hu, h⟩).generic.mono fun _ k => s.chord_mul k

lemma mul (hu : u ≠ 0) (ha : a ≠ 0) : s.t (u*a) = s.t u + s.t a := by
  obtain ⟨z, f, g, h⟩ := ((s.generic_mul (mul_ne_zero hu ha)).and ((s.generic_mul ha).and
    ((s.b.generic_mul ha).eventually (s.generic_mul hu)))).exists
  apply add_right_cancel (b := s.t z)
  rw [← f, mul_assoc, h, g, add_assoc]

end Spar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast
