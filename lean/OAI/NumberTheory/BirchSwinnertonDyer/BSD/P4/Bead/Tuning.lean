module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TurnJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TidyDial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ArchRefund

/-!
# Interpolation lifts

On the band of the given bead, use the ruler with m=2
and cell parameter half the lower actual frequency.
To interpolate, clear the denominator, with an extra power of two
to offset the fee above 2 via negative shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 P3 P3.Odd
open Common.BoundedArray Common.Hodge
variable {C : Context} (B : Bead C)

def Spec.rule (s : Spec) : Ruler where
  m := 2
  s := Real.exp s.lo
  e := Real.exp s.lo / 2
  m_pos := by decide
  e_pos := by positivity
  e_le := le_rfl

lemma Spec.span_window (s : Spec) : s.window ≤ s.rule.band := by
  rw [s.rule.le_band]
  have h := Real.exp_le_exp.mpr s.short
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h
  refine ⟨le_rfl, h.trans ?_⟩
  simp only [rule, Nat.cast_ofNat]
  linarith [Real.exp_pos s.lo]

open Classical in
def tune (z : Qbar) : B.Move :=
  if z = 0 then 0 else B.rule.dial (C.R.ops B.axis) B.window z

lemma tune_plays (z) {p} (hz : PGood p z) : B.Plays p (B.tune z) z := by
  rw [tune]
  split
  · subst z; exact .zero
  · exact B.rule.plays (C.R.costs _).laws (C.R.costs _).full _ B.span_window _ ‹_› hz

abbrev Spec.price (s : Spec) := s.rule.tariff s.window

lemma Spec.price_pin (s : Spec) (z) : (s.price z).IsPin :=
  s.rule.tariff_inr _ _

lemma tune_admits (z) : (B.tune z).Admits (B.price z) := by
  rw [tune]
  split
  · exact .zero
  · exact B.rule.dial_admits (C.R.costs _) B.span_window ‹_›

lemma tune_fit (z) : B.Fit (B.tune z) :=
  Fit.of_pin (B.price_pin _) (B.tune_admits _)

lemma tune_simple {p} (z) (hz : PGood p z) :
    (B.enact (B.tune z) 1).toFinite p =
      (B.jet p 1 (GJet.embed p 1 z)).coeHom :=
  B.play_jet p (B.tune_fit z) (B.tune_plays z hz)

namespace Scale

lemma constant {I : Type} {z : I → Qbar} (h : IsBounded z) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, IsIntegral ℤ ((d : Qbar) * z i) := by
  obtain ⟨d,hd,p⟩ := h.2
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, fun i => ?_⟩
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  cases le_total 0 d with
  | inl h => rw [abs_of_nonneg h]; exact p i
  | inr h => rw [abs_of_nonpos h, Int.cast_neg, neg_mul]; exact (p i).neg

lemma possible (z : Qbar) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : Qbar) * z) :=
  let ⟨d,h,k⟩ := constant (I := Unit) (IsBounded.const z)
  ⟨d,h,k ()⟩

open Classical

-- Named exponent for reduction control.
def exponent : ℕ := (show ∃ e : ℕ, e = 6000 from ⟨_,rfl⟩).choose

lemma exponent_eq : exponent = 6000 :=
  (show ∃ e : ℕ, e = 6000 from ⟨_,rfl⟩).choose_spec

/-- Power of two offsetting the ruler toll above 2. -/
def dyadic : ℕ := 2 ^ exponent

lemma dyadic_pos : 0 < dyadic := pow_pos (by decide : 0 < (2:ℕ)) _

def least (z) := Nat.find (possible z)
def factor (z) := dyadic * least z
def num (z : Qbar) : Qbar := (factor z : Qbar) * z

lemma least_pos (z) : 0 < least z := (Nat.find_spec (possible z)).1
lemma least_spec (z) : IsIntegral ℤ ((least z : Qbar) * z) :=
  (Nat.find_spec (possible z)).2

lemma minimal {z} {d : ℕ} (h : 0 < d) (hz : IsIntegral ℤ ((d : Qbar) * z)) :
    least z ≤ d :=
  Nat.find_min' _ ⟨h,hz⟩

lemma least_dvd {z} {d : ℕ} (hz : IsIntegral ℤ ((d : Qbar) * z)) : least z ∣ d := by
  by_contra h
  have hr : 0 < d % least z := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  refine (Nat.mod_lt d (least_pos z)).not_ge (minimal hr ?_)
  rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le ..), sub_mul, Nat.cast_mul,
    mul_comm (least z : Qbar), mul_assoc]
  exact hz.sub ((isIntegral_natCast (R := ℤ) ..).mul (least_spec z))

lemma factor_dyadic {z : Qbar} (hz : IsIntegral ℤ z) : factor z = dyadic := by
  have e : least z = 1 :=
    le_antisymm (minimal Nat.one_pos (by simpa using hz)) (least_pos z)
  rw [factor, e, mul_one]

lemma pos (z) : 0 < factor z := mul_pos dyadic_pos (least_pos z)

lemma num_eq (z) : num z = dyadic * ((least z : Qbar) * z) := by
  rw [num, factor, Nat.cast_mul, mul_assoc]

lemma integral (z) : IsIntegral ℤ (num z) :=
  num_eq z ▸ (isIntegral_natCast (R := ℤ) ..).mul (least_spec z)

variable {I : Type} {z : I → Qbar}

lemma bounded_factor (h : IsBounded z) : ∃ d, ∀ i, factor (z i) ≤ d :=
  let ⟨_,p,k⟩ := constant h
  ⟨_,fun i => Nat.mul_le_mul_left dyadic (minimal p (k i))⟩

open Pole in
lemma bounded_growth (h : IsBounded z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, (c • Pole.H).Fits (num (z i)) := by
  obtain ⟨d,k⟩ := bounded_factor h
  obtain ⟨a,p,ha⟩ := h.1
  refine ⟨d*a, by positivity, fun i x => ?_⟩
  rw [Pole.smul_apply, H_inl]
  split
  · rename_i hx
    rw [num, map_mul, hx.abs_natCast, mul_one]
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    apply mul_le_mul (by exact_mod_cast k i) _ (x.abs.nonneg _) (by positivity)
    exact (ArchSector.symm_norm_emb ⟨x,hx⟩ _).symm.trans_le (ha i _)
  · rw [mul_zero, Real.exp_zero]
    exact AbsPlace.abs_le_one ‹_› (integral _)

end Scale

/-- Lifted interpolation scalar, using the least integral denominator times a fixed power of two. -/
def lifted (z : Qbar) (τ : ℕ) : (B.S τ).rational ⟶ (B.S τ).rational :=
  (Scale.factor z : ℚ)⁻¹ • B.enact (B.tune (Scale.num z)) τ

lemma lifted_eq {z} (hz : IsIntegral ℤ z) (τ) :
    B.lifted z τ = (Scale.dyadic : ℚ)⁻¹ • B.enact (B.tune (Scale.dyadic * z)) τ := by
  rw [lifted, Scale.num, Scale.factor_dyadic hz]

lemma factor_lifted (z τ) :
    Scale.factor z • B.lifted z τ = B.enact (B.tune (Scale.num z)) τ := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, lifted, smul_inv_smul₀]
  exact_mod_cast (Scale.pos z).ne'

lemma lifted_simple (p : Nat.Primes) (z) :
    (B.lifted z 1).toFinite p = (B.jet p 1 (GJet.embed p 1 z)).coeHom := by
  apply Realization.ncancel (Scale.pos z)
  rw [← Proj.Hom.toFinite_nsmul, factor_lifted,
    B.tune_simple _ (pgood_of_integral (Scale.integral z)),
    ← jet_nsmul, Scale.num, ← nsmul_eq_mul, map_nsmul]

lemma lifted_short (z) :
    B.lifted z 2 ≫ B.shortS.rational = B.shortS.rational ≫ B.lifted z 1 := by
  rw [lifted, lifted, Linear.smul_comp, Linear.comp_smul, B.act_short (B.tune_fit _)]

lemma lifted_jet (p : Nat.Primes) {τ} (ht : Small τ) (z) (x : GJet p τ) :
    (B.lifted z τ).toFinite p ≫ (B.jet p τ x).coeHom =
      (B.jet p τ x).coeHom ≫ (B.lifted z τ).toFinite p := by
  apply Realization.ncancel (Scale.pos z)
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, ← Proj.Hom.toFinite_nsmul,
    factor_lifted, B.act_jet p ht (B.tune_fit _)]

/-- Same interpolation lift on a word band. -/
def liftedW (w : Wrd Unit) (z : Qbar) (τ : ℕ) :
    (B.word w τ).rational ⟶ (B.word w τ).rational :=
  (Scale.factor z : ℚ)⁻¹ • B.enactW w (B.tune (Scale.num z)) τ

lemma factor_liftedW (w z τ) :
    Scale.factor z • B.liftedW w z τ = B.enactW w (B.tune (Scale.num z)) τ := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, liftedW, smul_inv_smul₀]
  exact_mod_cast (Scale.pos z).ne'

lemma liftedW_unit {τ} (ht : Small τ) (z) : B.liftedW 1 z τ = B.lifted z τ := by
  rw [liftedW, lifted, B.enactW_unit ht (B.tune_fit _)]

variable (C) {I : Type} (s : Spec)
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma tidy_tune (x : I → C.model.axes) {b : Budget I} {z : I → Qbar}
    (h : WidthOK (b.comp (Subtype.val (p := fun i => z i ≠ 0)))
      (fun i => (s.price (z i))⁺)) :
    TidyMotion C.R.plot b (fun i => (s.on C (x i)).tune (z i)) := by
  refine TidyMotion.cases (C.R.tidy_sWire ..) (C.R.tidy_sWire ..) (fun i => z i = 0) ?_ ?_
  · refine (TidyMotion.zero (C.R.tidy_sWire ..) (C.R.tidy_sWire ..)).congr fun i => ?_
    rw [tune, ite_eq_left i.prop]
  · exact (C.R.tidy_dial' _ (fun _ => s.span_window) (fun i => i.prop)
      (.const ..) (.const ..) (.const ..) h).congr (fun i => (ite_eq_right i.prop).symm)

open Pole

namespace Scale

lemma offset {z} (nz : num z ≠ 0) {x : AbsPlace} (hx : ¬ x.IsArch) :
    growth (num z) (.inl x) ≤ 6000 * growth (↑(2:ℕ)) (.inl x) := by
  rw [num_eq] at *
  rw [growth_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz), Pole.add_apply]
  have k : growth ((dyadic:ℕ):Qbar) = (6000:ℝ) • growth (↑(2:ℕ)) := by
    rw [dyadic, Nat.cast_pow, growth_pow, ← Nat.cast_smul_eq_nsmul ℝ, exponent_eq, Nat.cast_ofNat]
  rw [k, Pole.smul_apply, add_le_iff_nonpos_right, growth_inl]
  exact Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_le_one hx (least_spec z))

end Scale

/-- Interpolation offset at finite places. -/
lemma price_offset {z} (nz : Scale.num z ≠ 0) {x : AbsPlace} (hx : ¬ x.IsArch) :
    s.price (Scale.num z) (.inl x) ≤ 0 := by
  rw [Spec.price, Ruler.tariff_apply, toll_nonarch _ hx]
  have hs := s.rule.s_pos
  have h : growth (Scale.num z) (.inl x) ≤ 0 := by
    rw [growth_inl]
    exact Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_le_one hx (Scale.integral z))
  have k := (s.rule.charge_save s.span_window h).trans
    (mul_le_mul_of_nonneg_left (Scale.offset nz hx) (by positivity))
  rw [show s.rule.m = 2 from rfl, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat]
  apply (add_le_add_right k _).trans
  ring_nf
  exact le_rfl

lemma price_bound {z : I → Qbar} (h : IsBounded z) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ i, Scale.num (z i) ≠ 0 → s.price (Scale.num (z i)) ≤ d • Pole.H := by
  obtain ⟨c,p,k⟩ := Scale.bounded_growth h
  have hs := s.rule.s_pos
  refine ⟨s.rule.s * (1000 * (s.rule.m+1:ℝ)^2) + ((s.rule.m+1:ℝ)*s.rule.s) * c,
    by positivity, fun i nz x => ?_⟩
  cases x with
  | inr v => simp [Spec.price, Pole.isPin_H _]
  | inl x =>
    by_cases hx : x.IsArch
    · have hp : 0 ≤ c • Pole.H := smul_nonneg p Pole.H_nonneg
      apply (s.rule.tariff_bound s.span_window hp ((k i).growth_le hp) (.inl x)).trans
      simp [toll_arch _ hx, H_inl, hx]
    · rw [Pole.smul_apply, H_inl, ite_eq_right hx, mul_zero]
      exact price_offset s nz hx

end BSD.P4.Bead

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 P3
open Common.BoundedArray
namespace Spec

variable {C : Context} {I : Type} (s : Spec) (x : I → C.model.axes) (w : Wrd Unit) {τ : ℕ}

lemma shows_tune_num (ht : Small τ) {z : I → Qbar} (h : IsBounded z) :
    ∃ f : ∀ i, (s.on C (x i)).word w τ ⟶ (s.on C (x i)).word w τ,
      showsW x f ∧ ∀ i, (f i).rational =
        (s.on C (x i)).enactW w ((s.on C (x i)).tune (Scale.num (z i))) τ := by
  obtain ⟨d,p,k⟩ := price_bound s h
  refine shows_act_integral s x w ht (tidy_tune C s x ?_)
    p (fun i => ?_)
  · have hd : 0 ≤ d • Pole.H := smul_nonneg p Pole.H_nonneg
    exact (WidthOK.const _ _).of_le fun i => sup_le (k _ i.prop) hd
  · by_cases e : Scale.num (z i) = 0
    · rw [tune, ite_eq_left e]
      exact .zero
    · exact ((s.on C _).tune_admits _).mono (k _ e)

/-- Integral plot clearing the lift on bounded families. -/
theorem shows_lifted_integral (ht : Small τ) {z : I → Qbar} (h : IsBounded z) {d : ℕ}
    (hd : ∀ i, IsIntegral ℤ ((d : Qbar) * z i)) :
    ∃ f : ∀ i, (s.on C (x i)).word w τ ⟶ (s.on C (x i)).word w τ,
      showsW x f ∧ ∀ i, (f i).rational =
        (Scale.dyadic * d) • (s.on C (x i)).liftedW w (z i) τ := by
  obtain ⟨g,a,e⟩ := shows_tune_num s x w ht h
  let k i := d / Scale.least (z i)
  refine ⟨fun i => k i • g i, ?_, fun i => ?_⟩
  · refine Plot.Shows.cover (fun j : Fin (d+1) => {i | k i = j})
      (fun i => ⟨⟨_,Nat.lt_succ_of_le (Nat.div_le_self ..)⟩, rfl⟩) (fun j => ?_)
    have v (n : ℕ) : showsW x (fun i => n • g i) := by
      induction n with
      | zero => exact (Plot.Shows.add a (Plot.Shows.neg a)).congr fun i => by simp
      | succ n ih => exact (Plot.Shows.add ih a).congr fun _ => (succ_nsmul ..).symm
    refine (Plot.Shows.reindex (v j.val) Subtype.val).congr (fun i => ?_)
    rw [show k (i.val) = j.val from i.prop]
  · have eq : k i * Scale.factor (z i) = Scale.dyadic * d := by
      rw [Scale.factor, mul_left_comm, Nat.div_mul_cancel (Scale.least_dvd (hd i))]
    rw [Proj.Hom.rational_nsmul, e, ← factor_liftedW, ← mul_smul, eq]

lemma shows_lifted (ht : Small τ) {z : I → Qbar} (h : IsBounded z) :
    viewed x (fun i => (s.on C (x i)).lifted (z i) τ) := by
  obtain ⟨d,p,k⟩ := Scale.constant h
  obtain ⟨f,a,e⟩ := shows_lifted_integral s x 1 ht h k
  refine (Plot.Shows.qsmul (Plot.Shows.rational a) (↑(Scale.dyadic * d) : ℚ)⁻¹).congr (fun i => ?_)
  rw [e, liftedW_unit _ ht, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact_mod_cast (mul_pos Scale.dyadic_pos p).ne'

end Spec

variable {C : Context} (B : Bead C) {τ : ℕ}

/-- Clearing an interpolation lift. Here d clears z as algebraic integer;
the extra factor is 2 ^ 6000. Independent also of axis and support. -/
theorem lifted_integral (ht : Small τ) {z : Qbar} {d : ℕ}
    (hz : IsIntegral ℤ ((d : Qbar) * z)) :
    ∃ f : B.S τ ⟶ B.S τ, f.over (C.R.palette.live B.support) ∧
      f.rational = (Scale.dyadic * d) • B.lifted z τ := by
  obtain ⟨f,a,e⟩ := B.toSpec.shows_lifted_integral (fun _ : Unit => B.x) 1 ht
    (IsBounded.const z) (fun _ => hz)
  refine ⟨_,a.1 (), (e ()).trans ?_⟩
  erw [B.liftedW_unit ht]

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
