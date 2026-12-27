module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Radical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Eisenstein's theorem for algebraic power series; application to pencils

At any algebraic curve point, radical local parameters ensure that
the section expansions have a common field of definition and controlled
arithmetic growth. Here only the pencil table is needed.

For the growth estimate, truncate an algebraic series far enough past
the order of the Jacobian, obtaining a tail variable B in (X), satisfying
a polynomial fixed-point equation B = X P(X,B). There is then a very
simple recurrence for coefficients of all monomials simultaneously:
each positive-index coefficient depends linearly on boundedly many
at the previous index, with scalars in a finite list.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
namespace Eisenstein
open PowerSeries Pole Filter

abbrev A := Qbar⟦X⟧
def poly := Algebra.adjoin Qbar ({X} : Set A)
def ring (b : A) := Algebra.adjoin Qbar ({X,b} : Set A)

variable {b f g : A} {F : Level} {n : ℕ} {p q : Pole}

/-- Bound the coefficient of index n uniformly over all shifts and powers. -/
def Bound (b : A) (F : Level) (n : ℕ) (p : Pole) (f : A) : Prop :=
  ∀ i j : ℕ,
    let a := coeff n (X^i * b^j * f)
    a ∈ F.toIntermediateField ∧ p.Fits a


theorem cost (hf : f ∈ ring b) : ∀ᶠ F : Level in atTop,
    ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧ ∀ n q g, Bound b F n q g →
      Bound b F n (p+q) (f*g) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    refine Eventually.of_forall fun F => ⟨0, ?_, le_rfl, ?_⟩
    · intro; simp
    intro n q g hg i j
    rw [zero_add]
    rcases hf with rfl|rfl
    · simpa only [pow_succ, mul_assoc, mul_left_comm (b^j) X] using hg (i+1) j
    · simpa only [pow_succ, mul_assoc] using hg i (j+1)
  | algebraMap c =>
    obtain ⟨F,hF⟩ := Level.exists_mem c
    filter_upwards [eventually_ge_atTop F] with F' h
    refine ⟨(growth c)⁺, fun z => by simp, posPart_nonneg _, ?_⟩
    intro n q g hg i j
    rw [mul_left_comm, show algebraMap Qbar A c = C c from rfl, coeff_C_mul]
    exact ⟨mul_mem (h hF) (hg i j).1, (fits_posPart_growth c).mul (hg i j).2⟩
  | add f f' _ _ ih ih' =>
    filter_upwards [ih,ih'] with F ⟨p,hp,hp0,hf⟩ ⟨r,hr,hr0,hf'⟩
    refine ⟨p+r + Real.log 2 • H,(hp.add hr).add (isPin_H.smul _),
      add_nonneg (add_nonneg hp0 hr0) (smul_nonneg (Real.log_nonneg (by norm_num)) H_nonneg), ?_⟩
    intro n q g hg i j
    rw [add_right_comm, add_mul, mul_add, map_add]
    obtain ⟨a,c⟩ := hf _ _ _ hg i j
    obtain ⟨a',c'⟩ := hf' _ _ _ hg i j
    exact ⟨add_mem a a', (c.mono (by gcongr; exact le_add_of_nonneg_right hr0)).add
      (c'.mono (by gcongr; exact le_add_of_nonneg_left hp0))⟩
  | mul f f' _ _ ih ih' =>
    filter_upwards [ih,ih'] with F ⟨p,hp,hp0,hf⟩ ⟨r,hr,hr0,hf'⟩
    refine ⟨p+r,hp.add hr,add_nonneg hp0 hr0,?_⟩
    intro n q g hg
    rw [add_assoc, mul_assoc]
    exact hf _ _ _ (hf' _ _ _ hg)

def Tame (f : A) : Prop :=
  SeriesGrowth f ∧ ∀ᶠ F in atTop, SeriesAtLevel f F

theorem of_fixed_point (hb : b = X*g) (hg : g ∈ ring b)
    (hf : f ∈ ring b) : Tame f := by
  suffices hh : ∀ᶠ F in atTop, SeriesGrowth f ∧ SeriesAtLevel f F from
    ⟨hh.exists.choose_spec.1, hh.mono fun _ => And.right⟩
  filter_upwards [cost hg,cost hf] with F ⟨p,hp,hp0,hg⟩ ⟨q,hq,hq0,hf⟩
  have H (n : ℕ) : Bound b F n (n • p) 1 := by
    induction n with
    | zero =>
      intro i j
      rw [hb, zero_smul]
      cases i <;> cases j <;> simp [pow_succ,Fits.one]
    | succ n ih =>
      intro i j
      rw [succ_nsmul', mul_one]
      cases j with
      | zero =>
        rw [pow_zero,mul_one,coeff_X_pow]
        have hp' := add_nonneg hp0 (nsmul_nonneg hp0 n)
        split
        · exact ⟨one_mem _, Fits.one.mono hp'⟩
        · exact ⟨zero_mem _, Fits.zero _⟩
      | succ j =>
        rw [show X^i * b^(j+1) = X * (X^i * b^j * (g*1)) by rw [hb]; ring, coeff_succ_X_mul]
        exact hg _ _ _ ih i j
  have HH (n : ℕ) : coeff n f ∈ F.toIntermediateField ∧ (q + n • p).Fits (coeff n f) := by
    simpa using hf _ _ _ (H n) 0 0
  refine ⟨⟨p+q,hp.add hq,add_nonneg hp0 hq0,?_⟩,fun n => (HH n).1⟩
  intro v n
  apply ((HH n).2 v).trans
  rw [Real.exp_le_exp, add_apply, add_apply, Pole.nsmul_apply, nsmul_eq_mul]
  have : 0 ≤ p (.inl v) := hp0 _
  have : 0 ≤ q (.inl v) := hq0 _
  nlinarith

theorem X_mem : X ∈ poly := Algebra.subset_adjoin rfl
theorem C_mem (c : Qbar) : C c ∈ poly := poly.algebraMap_mem _
theorem poly_le (b) : poly ≤ ring b := Algebra.adjoin_mono (by simp)

theorem of_poly (hf : f ∈ poly) : Tame f :=
  of_fixed_point (mul_zero X).symm (zero_mem _) (poly_le _ hf)

private theorem shift (hf : f ∈ poly) :
    ∃ t ∈ poly, f = C f.constantCoeff + X * t := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain rfl : f = X := hf
    exact ⟨1,one_mem _,by simp⟩
  | algebraMap c =>
    exact ⟨0,zero_mem _,by simp⟩
  | add f g _ _ ih ik =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hd⟩ := ik
    exact ⟨_, add_mem hu hv, by rw [map_add,map_add]; linear_combination he+hd⟩
  | mul f g _ hg ih ik =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hd⟩ := ik
    exact ⟨_, add_mem (mul_mem hu hg) (mul_mem (C_mem f.constantCoeff) hv),
      by rw [map_mul,map_mul]; linear_combination g*he + C f.constantCoeff * hd⟩


private theorem strip (n : ℕ) (hf : X^n * f ∈ poly) : f ∈ poly := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_assoc] at hf
    obtain ⟨t,ht,e⟩ := shift hf
    simp only [map_mul, constantCoeff_X, zero_mul, map_zero, zero_add] at e
    rwa [mul_left_cancel₀ X_ne_zero e]

private theorem cut (n : ℕ) (f : A) :
    ∃ s ∈ poly, ∃ b, constantCoeff b = 0 ∧ f = s + X^n * b := by
  induction n generalizing f with
  | zero => exact ⟨_,C_mem f.constantCoeff, f-C f.constantCoeff,by simp,by ring⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ : X ∣ f-C f.constantCoeff := X_dvd_iff.mpr (by simp)
    obtain ⟨s,hs,b,hb,rfl⟩ := ih u
    refine ⟨_,add_mem (C_mem f.constantCoeff) (mul_mem X_mem hs), b,hb, ?_⟩
    linear_combination hu

private theorem eval_mem (hf : f ∈ poly) (P : Polynomial poly) :
    Polynomial.aeval f P ∈ poly := by
  induction P using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add]; exact add_mem i j
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    exact mul_mem c.2 (pow_mem hf n)

open Polynomial (aeval)

private theorem tay {s z : A} (hs : s ∈ poly) (hz : z ∈ ring b)
    (P : Polynomial poly) :
    ∃ w ∈ ring b, aeval (s+z) P = aeval s P + z * (aeval s P.derivative + z*w) := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨0, zero_mem _, by simp⟩
  | add P Q i j =>
    obtain ⟨u,hu,e⟩ := i
    obtain ⟨v,hv,d⟩ := j
    exact ⟨_,add_mem hu hv,by simp only [map_add,e,d]; ring⟩
  | monomial n c ih =>
    obtain ⟨w,hw,e⟩ := ih
    rw [pow_succ,← mul_assoc]
    generalize Polynomial.C c * Polynomial.X^n = P at e ⊢
    refine ⟨_,add_mem (poly_le b (eval_mem hs P.derivative))
      (mul_mem hw (add_mem (poly_le b hs) hz)), ?_⟩
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
      map_mul, map_add, Polynomial.aeval_X,e]
    ring

private theorem of_deriv (P : Polynomial poly) (hf : aeval f P = 0)
    (hd : aeval f P.derivative ≠ 0) : Tame f := by
  obtain ⟨d,u,hu,he⟩ : ∃ (d : ℕ) (u : A), u.constantCoeff ≠ 0 ∧ aeval f P.derivative = X^d*u :=
    ⟨_,_, mt constantCoeff_divXPowOrder_eq_zero_iff.mp hd,
      X_pow_order_mul_divXPowOrder.symm⟩
  obtain ⟨s,hs,b,hb,rfl⟩ := cut (d+1) f
  have bm : b ∈ ring b := Algebra.subset_adjoin (by simp)
  have hz : X^(d+1) * b ∈ ring b := mul_mem (pow_mem (poly_le b X_mem) _) bm
  obtain ⟨v,hv,hv0,ev⟩ : ∃ v ∈ poly, constantCoeff v ≠ 0 ∧ aeval s P.derivative = X^d*v := by
    obtain ⟨t,_,et⟩ := tay hs hz P.derivative
    let v := u-X*b*(aeval s P.derivative.derivative + X^(d+1)*b*t)
    have e : aeval s P.derivative = X^d*v := by
      unfold v
      linear_combination he - et
    exact ⟨_, strip d (e ▸ eval_mem hs P.derivative),by simp [v,hu],e⟩
  obtain ⟨r,hr,er⟩ := tay hs hz P
  rw [ev] at er
  let w := b*(v+X*b*r)
  have hw : w ∈ poly := by
    apply strip (d+1+d)
    have e : X^(d+1+d)*w = -aeval s P := by
      unfold w
      linear_combination hf - er
    rw [e]
    exact neg_mem (eval_mem hs P)
  obtain ⟨k,hk,ek⟩ := shift hv
  obtain ⟨t,ht,et⟩ := shift hw
  rw [show constantCoeff w = 0 by simp [w,hb], map_zero, zero_add] at et
  unfold w at et
  have e : b * C v.constantCoeff = X * (t - b*(k+b*r)) := by
    linear_combination et - b*ek
  have ee : b = X * ((t - b*(k+b*r)) * C v.constantCoeff⁻¹) := by
    rw [← mul_assoc, ← e, mul_assoc, ← map_mul, mul_inv_cancel₀ hv0, map_one, mul_one]
  exact of_fixed_point ee (mul_mem (sub_mem (poly_le _ ht)
    (mul_mem bm (add_mem (poly_le _ hk) (mul_mem bm hr)))) (poly_le _ (C_mem _)))
    (add_mem (poly_le _ hs) hz)

private theorem of_eqn (P : Polynomial poly) (hne : P ≠ 0)
    (hf : aeval f P = 0) : Tame f := by
  have hd : P.natDegree ≠ 0 := by
    intro he
    rw [Polynomial.eq_C_of_natDegree_eq_zero he] at hf hne
    rw [Polynomial.aeval_C] at hf
    exact hne (by rw [show P.coeff 0 = 0 from Subtype.ext hf, map_zero])
  have : CharZero A := ⟨fun _ _ e => by simpa using congrArg constantCoeff e⟩
  have : CharZero poly := CharZero.of_module A
  by_cases h : aeval f P.derivative = 0
  · exact of_eqn P.derivative (mt Polynomial.derivative_eq_zero.mp hd) h
  · exact of_deriv P hf h
termination_by P.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt hd

theorem of_algebraic (hf : IsAlgebraic poly f) : Tame f := by
  obtain ⟨P,hne,hf⟩ := hf
  exact of_eqn P hne hf

end Eisenstein

namespace Pencil
open Eisenstein PowerSeries Filter

variable {P : Pencil}

private theorem tame (h : P.Radical) (p : P.Point) :
    Tame (P.tX p) ∧ Tame (P.tY p) ∧ ∀ g, Tame (P.tGen p g) := by
  have hx : P.tX p ∈ poly ∧ P.tY p ∈ poly := by
    obtain ⟨e,_,⟨hy,a,hx⟩|⟨hx,hy⟩⟩ := h p
    · rw [hy,hx]; exact ⟨add_mem (C_mem _) (pow_mem X_mem _),one_mem _⟩
    · rw [hx,hy]; exact ⟨one_mem _,pow_mem X_mem _⟩
  refine ⟨of_poly hx.1,of_poly hx.2,fun g => of_algebraic (IsIntegral.isAlgebraic ?_)⟩
  let S := Submodule.span (↥poly) (Set.range (P.tGen p))
  have gen j : P.tGen p j ∈ S := Submodule.subset_span ⟨_,rfl⟩
  have hS : S ≠ ⊥ := by
    intro e
    have := gen P.unit
    rw [P.good.gen_unit, e, Submodule.mem_bot] at this
    exact one_ne_zero this
  apply isIntegral_of_smul_mem_submodule S hS (Submodule.fg_span (Set.finite_range _))
  intro u hu
  induction hu using Submodule.span_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ i j => rw [smul_add]; exact add_mem i j
  | smul c _ _ i => rw [smul_comm]; exact S.smul_mem c i
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    rw [smul_eq_mul, ← P.good.expansion_table, PencilData.expansion, Finsupp.linearCombination_apply]
    have mul {a b : A} (ha : a ∈ poly) (hb : b ∈ S) : a*b ∈ S :=
      S.smul_mem (⟨a,ha⟩ : poly) hb
    refine sum_mem fun m _ => ?_
    dsimp only
    rw [Algebra.smul_def, PencilData.term, mul_assoc (P.tGen _ _), mul_comm (P.tGen _ _)]
    exact mul (C_mem _) (mul (mul_mem (pow_mem hx.1 _) (pow_mem hx.2 _)) (gen _))

theorem Radical.isArith_impl {P : Pencil} (h : P.Radical) : P.IsArith where
  growth_tX p := (tame h p).1.1
  growth_tY p := (tame h p).2.1.1
  growth_tGen p g := ((tame h p).2.2 g).1
  goodPoint p := by
    obtain ⟨hx,hy,hg⟩ := tame h p
    have hh := eventually_all.mpr (fun g => (hg g).2)
    obtain ⟨F,⟨a,b⟩,c⟩ := ((hx.2.and hy.2).and hh).exists
    exact ⟨F,a,b,c⟩

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
