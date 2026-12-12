module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanInduction
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.RootLimits

/-!
# Negative cycles from phase limits

For each cluster of e sheets, suppose a sign-valued section has
2e-th power asymptotic to q times a nonzero constant (possibly
different on each sheet). The section / q^(1/2e) tends to a nonzero
limit L. Monodromy rotates these limits up to signs. L² rotates
by a primitive e-th root; this forces all e sheets to occur, giving
negative cycles.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

open Filter
open scoped _root_.Topology
open FlagGeneration.CurveDetection.CocycleAction

def cycleLength (r : D.I → ℂ) (i : D.I) := Set.ncard {j | r j = r i}

lemma cycleLength_pos (r : D.I → ℂ) (i) : 0 < D.cycleLength r i :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,rfl⟩

lemma cycleLength_eq (r : D.I → ℂ) {i j} (h : r j = r i) :
    D.cycleLength r j = D.cycleLength r i := by rw [cycleLength, h]; rfl

variable (M : GL D.n ℂ)

structure Negative (r : D.I → ℂ) : Prop where
  power (i : D.I) : proj Unit ℂ i * M.val ^ D.cycleLength r i = -(proj Unit ℂ i)
  moves (i : D.I) (h : 1 < D.cycleLength r i) :
    ∃ j, r j = r i ∧ j ≠ i ∧ ∃ s : ℂ, proj Unit ℂ i * M.val = s • proj Unit ℂ j

section

variable (r L : D.I → ℂ)

def rotation (i : D.I) (k : ℕ) :=
  ∃ j, r j = r i ∧ ∃ s : ℂ, s^2 = 1 ∧
    proj Unit ℂ i * M.val^k = s • proj Unit ℂ j ∧
    phase (2 * D.cycleLength r i) 1 ^ k * L i = s * L j

lemma rotation_pow (h : ∀ i, D.rotation M r L i 1) (i k) : D.rotation M r L i k := by
  induction k with
  | zero => exact ⟨i,rfl,1,by simp⟩
  | succ k ih =>
    obtain ⟨j,e,s,d,u,v⟩ := ih
    obtain ⟨l,e',t,d',u',v'⟩ := h j
    rw [pow_one] at u'
    rw [pow_one, D.cycleLength_eq _ e] at v'
    refine ⟨l,e'.trans e,s*t,by rw [mul_pow,d,d',one_mul], ?_, ?_⟩
    · rw [pow_succ, ← Matrix.mul_assoc, u, Matrix.smul_mul, u', smul_smul]
    · rw [pow_succ', mul_assoc, v, mul_left_comm, v', mul_assoc]

lemma negative_of_rotation (nz : ∀ i, L i ≠ 0) (h : ∀ i, D.rotation M r L i 1) :
    D.Negative M r := by
  suffices all : ∀ i, proj Unit ℂ i * M.val ^ D.cycleLength r i = -(proj Unit ℂ i) ∧
      (1 < D.cycleLength r i → ∃ j, r j = r i ∧ j ≠ i ∧
        ∃ s : ℂ, proj Unit ℂ i * M.val = s • proj Unit ℂ j) from
    ⟨fun i => (all i).1,fun i => (all i).2⟩
  intro i
  let e := D.cycleLength r i
  let z := phase (2*e) 1
  have p : 0 < 2*e := mul_pos (by decide) (D.cycleLength_pos r i)
  have prim : IsPrimitiveRoot z (2*e) := phase_primitive p
  have sq : IsPrimitiveRoot (z^2) e := prim.pow p rfl
  have neg : z^e = -1 := (prim.pow p (mul_comm 2 e)).eq_neg_one_of_two_right
  have inj : Function.Injective (fun k : Fin e => (z^2)^k.val * L i ^2) :=
    fun k l g => Fin.ext (sq.pow_inj k.isLt l.isLt (mul_right_cancel₀ (pow_ne_zero _ (nz i)) g))
  choose j rj s d u v using D.rotation_pow M r L h i
  have rot (k) : (z^2)^k * L i ^2 = L (j k) ^2 := by
    rw [pow_right_comm, ← mul_pow, show z^k * L i = _ from v k, mul_pow, d, one_mul]
  have distinct (a b) (ha : r a = r i) (hb : r b = r i) (g : L a ^2 = L b ^2) : a = b := by
    let S := {l | r l = r i}
    let f : Fin e → S := fun k => ⟨j k,rj k⟩
    have onto : Function.Surjective f := by
      have card : Nat.card (Fin e) = Nat.card S := by rw [Nat.card_fin, Nat.card_coe_set_eq]; rfl
      refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp card).some).mp ?_
      intro k l q
      exact inj ((rot k).trans ((congrArg (fun t : S => L t.val ^2) q).trans (rot l).symm))
    obtain ⟨k,ka⟩ := onto ⟨a,ha⟩
    obtain ⟨l,lb⟩ := onto ⟨b,hb⟩
    have ma : j k = a := congrArg Subtype.val ka
    have mb : j l = b := congrArg Subtype.val lb
    subst a b
    have : k = l := inj ((rot k).trans (g.trans (rot l).symm))
    rw [this]
  constructor
  · have same := distinct (j e) i (rj e) rfl (by rw [← rot, sq.pow_eq_one, one_mul])
    have t : s e = -1 := mul_right_cancel₀ (nz i) (by
      have a : z^e * L i = _ := v e
      rw [same,neg] at a
      exact a.symm)
    exact (u e).trans (by rw [same,t,neg_one_smul])
  · intro gt
    refine ⟨j 1,rj 1, fun q => ?_, s 1, by simpa using u 1⟩
    have k : (⟨1,gt⟩ : Fin e) = ⟨0,by omega⟩ := inj ((rot 1).trans (by rw [q]; simp))
    exact one_ne_zero (congrArg Fin.val k)

end

lemma step (s t) (e : D.H.loc s = D.H.loc t) (i : D.I) :
    ∃ j, ∃ u : ℤˣ,
      proj Unit ℂ i * EtaleBasis.mc D.U.toArithmeticSystem e = (u.val : ℂ) • proj Unit ℂ j ∧
      D.T (D.g.sheetLift i t) = D.T (D.g.sheetLift j s) ∧
      D.w (D.g.sheetLift i t) = u.val * D.w (D.g.sheetLift j s) := by
  obtain ⟨j,d⟩ := D.g.sheetLift_surj s _ ((D.g.sheetLift_over i t).trans e.symm)
  refine ⟨j, Sign.epsUnit D.rad _ _ (D.J.dock d),
    (D.g.row _ e d).trans ?_, DFunLike.congr_fun d.symm D.t, Sign.root_dock _ _ _ d⟩
  rw [EtaleBasis.mc, W, Coeff.twist_shift, Coeff.plain_shift,
    Matrix.map_smul _ _ (map_zsmul _ _), Matrix.smul_mul,
    Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
    Int.cast_smul_eq_zsmul]
  rfl

def wave (b : ℕ) (m : D.J.Mark) := D.w m / D.T m ^ b

lemma wave_cont (b) : Continuous (D.wave b) :=
  D.w_cont.div (D.cont_T.pow _) (fun _ => pow_ne_zero _ (D.T_ne _))

lemma negative (a) (ha : Meridian D.U.toArithmeticSystem a M) (P : ℂ → ℂ) (b : ℕ)
    (r : D.I → ℂ)
    (label : ∀ i, Tendsto (fun z => P (D.T (D.g.sheetLift i (a z)))) high (𝓝 (r i)))
    (steady : ∀ i, Steady (fun z => D.wave b (D.g.sheetLift i (a z)) ^ (2 * D.cycleLength r i) / q z)) :
    D.Negative M r := by
  let w i z := D.wave b (D.g.sheetLift i (a z))
  have st (i) : Steady (fun z => w i z / phase (2 * D.cycleLength r i) z) :=
    phase_limit (mul_pos (by decide) (D.cycleLength_pos r i)) _
      (ha.cont.mono fun z hz =>
        ((D.wave_cont b).comp (D.g.sheetLift i).continuous).continuousAt.comp hz)
      (steady i)
  choose L ne t using st
  apply D.negative_of_rotation M r L ne
  intro i
  have ev : ∃ᶠ z in high, ∃ j, ∃ u : ℤˣ,
      proj Unit ℂ i * M.val = (u.val : ℂ) • proj Unit ℂ j ∧
      D.T (D.g.sheetLift i (a (z+1))) = D.T (D.g.sheetLift j (a z)) ∧
      D.w (D.g.sheetLift i (a (z+1))) = u.val * D.w (D.g.sheetLift j (a z)) :=
    ha.period.frequently.mono (by rintro z ⟨e,rfl⟩; exact D.step _ _ e i)
  obtain ⟨j,h⟩ := frequently_exists.mp ev
  obtain ⟨u,freq⟩ := frequently_exists.mp h
  have e : r j = r i := tendsto_nhds_unique_of_frequently_eq (label j) ((label i).comp high_step)
    (freq.mono fun _ g => congrArg P g.2.1.symm)
  refine ⟨j,e,(u.val : ℂ), ?_, by rw [pow_one]; exact freq.exists.choose_spec.1, ?_⟩
  · rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num
  · rw [pow_one]
    refine tendsto_nhds_unique_of_frequently_eq (((t i).comp high_step).const_mul _)
      ((t j).const_mul _) (freq.mono fun z g => ?_)
    have k : w i (z+1) = u.val * w j z := by
      unfold w wave
      rw [g.2.2, g.2.1, mul_div_assoc]
    rw [Function.comp_apply, k, phase_step, D.cycleLength_eq r e]
    field_simp [phase_ne]

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
