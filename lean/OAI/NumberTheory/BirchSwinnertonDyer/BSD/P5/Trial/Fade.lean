module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.EvalRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Real
open BSD.SharedCat BSD.Log BSD.Bound BSD.P2

variable {R : Realization} {I : Type} {u : I → ℝ} {X Y : I → Raw R.A}

open scoped ENNReal

/-- Decay, eventual at every exponential rate. -/
def Fades (u : I → ℝ) (f : I → ℝ≥0∞) : Prop :=
  ∀ M : ℝ, ∀ᶠ i in large u, f i ≤ ENNReal.ofReal (exp (-M * pace (u i)))

namespace Fades

variable {f g : I → ℝ≥0∞}

lemma zero : Fades u (fun _ => 0) := fun _ => .of_forall fun _ => zero_le

lemma mono (h : Fades u f) (le : ∀ i, g i ≤ f i) : Fades u g :=
  fun M => (h M).mono fun i hi => (le i).trans hi

lemma mul (h : Fades u f) {k : I → ℝ} (b : ExpLin u k) :
    Fades u (fun i => f i * ENNReal.ofReal (k i)) := by
  obtain ⟨a,_,ha⟩ := b.bound
  intro M
  filter_upwards [h (M+a)] with i hi
  refine le_trans (mul_le_mul' hi (ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (ha i)))) ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact le_of_eq (by congr 2; unfold pace; ring)

end Fades

def Dust (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  Fades u (fun i => ENNReal.ofReal (R.rankA.raw (f i)))

lemma shrink_raw {X Y : Raw R.A} (f : X ⟶ Y) : CanShrink f (R.rankA.raw f) :=
  P3.Vol.Ban.canShrink_evalRaw R.W.finite R.W.actArchA f

variable {f : ∀ i, X i ⟶ Y i}

lemma Dust.post (h : Dust u f) {Z : I → Raw R.A} (g : ∀ i, Y i ⟶ Z i) :
    Dust u (fun i => f i ≫ g i) :=
  Fades.mono h fun _ => ENNReal.ofReal_le_ofReal (R.rankA.raw_comp_le_left ..)

lemma Dust.reindex (h : Dust u f) {J : Type} (r : J → I) :
    Dust (fun j => u (r j)) (fun j => f (r j)) :=
  fun M => (large_comp _ _).eventually (h M)

/-- Tiny rank lets us shrink to zero price radius. -/
lemma clear (o : Ordinary u f) (M : ℝ) :
    ∀ᶠ i in large u,
      ENNReal.ofReal (R.rankA.raw (f i)) ≤ ENNReal.ofReal (exp (-(M+2) * pace (u i))) →
      price (f i) 0 (exp (-M * pace (u i))) := by
  obtain ⟨b,hb,h⟩ := o.mild (.refl _) (M+1)
  filter_upwards [(hb.poly.abs.add (Poly.const _ 1)).eventually_le_exp zero_lt_one]
    with i hb' tiny
  have t := (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp tiny
  refine price_mono ((shrink_raw _).mono t (h i)) le_rfl ?_
  set v := pace (u i)
  have s : 2 ≤ exp v := by
    have : 1 ≤ v := one_le_pace _
    linarith [add_one_le_exp v]
  have p : |b i| + 1 ≤ exp v := by rw [one_mul] at hb'; exact (le_abs_self _).trans hb'
  calc
    _ ≤ exp (-(M+1) * v) + exp (-(M+2) * v) * exp v := by gcongr
    _ = 2 * exp (-(M+1) * v) := by rw [← exp_add]; ring_nf
    _ ≤ exp v * _ := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

lemma Dust.clears (h : Dust u f) (o : Ordinary u f) (M) :
    ∀ᶠ i in large u, price (f i) 0 (exp (-M * pace (u i))) := by
  filter_upwards [clear o M, h (M+2)] with i c t
  exact c t

lemma Dust.fades_eye (h : Dust u f) (p : Nat.Primes) {n : I → ℕ}
    (b : ExpLin u (fun i => n i)) :
    Fades u (fun i => erk ((R.eye p (n i)).map (f i))) := by
  refine (Fades.mul h (b.mul (.const _ (log p.val)))).mono fun i => ?_
  let : NeZero (p.val ^ n i) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  let : Finite (P3.CoeffMod.cyc (p.val ^ n i)) :=
    Finite.of_fintype (ZMod (p.val ^ n i))
  refine le_trans (R.erk_eval_le (P3.CoeffMod.cyc _) _) ?_
  rw [show Nat.card _ = _ from Nat.card_zmod (p.val ^ n i), Nat.cast_pow, log_pow,
    ENNReal.ofReal_mul (R.rankA.raw_nonneg _)]

/-- The exponent of our prime power at parameter `v`. -/
def flare (v : ℝ) : ℕ := ⌈exp (pace v)⌉₊

lemma flare_pos (v) : 0 < flare v := Nat.ceil_pos.mpr (exp_pos _)

lemma le_flare (v) : exp (pace v) ≤ flare v := Nat.le_ceil _

lemma flare_lt (v) : (flare v : ℝ) < exp (pace v) + 1 := Nat.ceil_lt_add_one (exp_pos _).le

lemma expLin_flare (u : I → ℝ) : ExpLin u (fun i => flare (u i)) :=
  ((lin_pace u).exp.add (.const _ 1)).of_le' fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (flare_lt _).le

private lemma absorb {K M t : ℝ} (hK : M + 3 ≤ K) (ht : 1 ≤ t) :
    exp (-K * t) + 3 * exp (-(K * t)) ≤ exp (-M * t) := by
  rw [neg_mul, ← one_add_mul]
  have : (1 : ℝ) + 3 ≤ exp 3 := by linarith [add_one_le_exp 3]
  refine le_trans (mul_le_mul_of_nonneg_right this (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  nlinarith

variable (hx : R.plot.Good (.basic u) (fun i => (X i).proj))
         (hy : R.plot.Good (.basic u) (fun i => (Y i).proj))
         (hf : Ordinary u f)
         (p : Nat.Primes)

private lemma eye_denom {X Y : Raw R.A} (f : X ⟶ Y) (n : ℕ) :
    erk ((R.eye p n).map f) = (((p.val ^ n : ℕ) : ℚ)⁻¹ • R.evalLat.map f).denom := by
  let : NeZero (p.val ^ n) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  exact R.erk_eval_denom (p.val ^ n) f

lemma eye_transfer {X Y : Raw R.A} (f : X ⟶ Y) (m n : ℕ) :
    erk (p.val ^ m • (R.eye p (m + n)).map f) = erk ((R.eye p n).map f) := by
  have : ((p.val ^ m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  rw [← Functor.map_nsmul, eye_denom, eye_denom, pow_add, Nat.cast_mul, mul_inv_rev,
      Functor.map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_assoc, inv_mul_cancel₀ this,
      mul_one]

include hx hy hf in
/-- A tiny reading at the flare sensor implies tiny rank. -/
lemma rank_of_tiny (M : ℝ) :
    ∀ᶠ i in large u, erk ((R.eye p (flare (u i))).map (f i)) ≤
      ENNReal.ofReal (exp (-(max (M+3) 1) * pace (u i))) →
      ENNReal.ofReal (R.rankA.raw (f i)) ≤ ENNReal.ofReal (exp (-M * pace (u i))) := by
  have hp : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  let K := max (M+3) 1
  have hK : 1 ≤ K := le_max_right _ _
  have Kp : 0 < K := zero_lt_one.trans_le hK
  have loss := R.W.eventually_plotA_loss R.W_dim R.W_isControlled hx hy
    (R.W.ordinary_plotA hx hy.row hf) hp (inv_pos.mpr Kp)
  filter_upwards [((tendsto_pace u).const_mul_atTop Kp).eventually loss]
    with i hi hn
  rw [eye_denom] at hn
  have hiu : |u i| ≤ K * pace (u i) :=
    le_trans (show |u i| ≤ pace (u i) from le_add_of_nonneg_left zero_le_one)
      (le_mul_of_one_le_left (pace_pos _).le hK)
  have him : log p.val * exp (K⁻¹ * (K * pace (u i))) ≤ log (p.val ^ flare (u i) : ℕ) := by
    rw [inv_mul_cancel_left₀ Kp.ne', Nat.cast_pow, log_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_flare _) hp.le
  exact ENNReal.ofReal_le_ofReal <| (hi i hiu _ (pow_pos p.prop.pos _) him).1.trans <|
    (add_le_add (ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hn) le_rfl).trans
      (absorb (le_max_left _ _) (one_le_pace _))

include hx hy hf in
lemma cheap_of_tiny {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ i in large u, erk ((R.eye p (flare (u i))).map (f i)) ≤
      ENNReal.ofReal (exp (-(M+5) * pace (u i))) →
      price (f i) 0 (exp (-M * pace (u i))) := by
  filter_upwards [clear hf M, rank_of_tiny hx hy hf p (M+2)] with i c r
  rw [show max (M+2+3) 1 = M+5 by rw [max_eq_left (by linarith)]; ring] at r
  exact fun h => c (r h)

include hx hy hf in
lemma dust_of_eye (h : Fades u (fun i => erk ((R.eye p (flare (u i))).map (f i)))) :
    Dust u f := by
  intro M
  filter_upwards [rank_of_tiny hx hy hf p M, h (max (M+3) 1)] with i r hi
  exact r hi

/-! ## Two-prime correction -/

open Limits Preadditive

private lemma erk_anti {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    {X Y : C} {f g : X ⟶ Y} (h : kernelSubobject g ≤ kernelSubobject f) :
    erk f ≤ erk g := by
  let L := LengthInf.std C
  change L.rk f ≤ L.rk g
  rw [← Category.id_comp f, ← Category.id_comp g,
    L.rk_comp_eq_defect, L.rk_comp_eq_defect]
  exact L.defect_antitone_right _ h

/--
Two-prime certificate for cheaply postcomposing `f` with `r`; `s` is
an auxiliary projection. At q reduction we already land in s.
At p reduction we land (after multiplication) in r provided we also
land in s, so the defect w.r.t. r has rank bounded by that w.r.t. s.
-/
structure Joint (p q : Nat.Primes) (n : ℕ) {X Y : Raw R.A}
    (f : X ⟶ Y) (r s : Y ⟶ Y) : Prop where
  anchor : (R.eye q n).map (f ≫ (𝟙 _ - s)) = 0
  transfer : erk ((R.eye p n).map (f ≫ (𝟙 _ - r))) ≤
               erk ((R.eye p (n+n)).map (f ≫ (𝟙 _ - s)))

open Subobject in
lemma Joint.of_intersection {p q : Nat.Primes} {n : ℕ} {X Y : Raw R.A} {f : X ⟶ Y}
    {r s : Y ⟶ Y} {A : Subobject ((R.eye q n).obj Y)}
    {B C D : Subobject ((R.eye p (n+n)).obj Y)}
    (land_q : push ((R.eye q n).map f) ⊤ ≤ A)
    (kill_s : A.push ((R.eye q n).map (𝟙 _ - s)) ≤ ⊥)
    (land_p : push ((R.eye p (n+n)).map f) ⊤ ≤ C)
    (sent_s : push ((R.eye p (n+n)).map s) ⊤ ≤ D)
    (kill_r : B.push ((R.eye p (n+n)).map (𝟙 _ - r)) ≤ ⊥)
    (cross : (C ⊓ D).push (p.val^n • 𝟙 _) ≤ B) :
    Joint p q n f r s := by
  constructor
  · rw [push_top] at land_q
    rw [Functor.map_comp]
    exact image_le_kernel_iff.mp
      (land_q.trans (push_eq_bot_iff.mp (le_bot_iff.mp kill_s)))
  rw [← eye_transfer _ _ n]
  apply erk_anti
  let E := R.eye p (n+n)
  let S := kernelSubobject (E.map (f ≫ (𝟙 _ - s)))
  have si : (S.push (E.map f)).push (𝟙 _ - E.map s) = ⊥ := by
    rw [← E.map_id, ← E.map_sub, ← push_comp, ← E.map_comp]
    exact push_eq_bot_iff.mpr le_rfl

  have both : S.push (E.map f) ≤ C ⊓ D := by
    refine le_inf ((push_mono _ le_top).trans land_p) ?_
    have le := push_add_le (𝟙 _ - E.map s) (E.map s) (S.push (E.map f))
    rw [sub_add_cancel, push_id, si, bot_sup_eq] at le
    exact le.trans ((push_mono _ le_top).trans sent_s)
  have fin := (push_mono _ ((push_mono _ both).trans cross)).trans kill_r
  rw [← push_comp, ← push_comp, nsmul_comp, Category.id_comp,
      comp_nsmul, ← Functor.map_comp] at fin
  exact push_eq_bot_iff.mp (le_bot_iff.mp fin)

lemma ordinary_sub {g : ∀ i, X i ⟶ Y i} (h : Ordinary u f) (k : Ordinary u g) :
    Ordinary u (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

include hx hy hf in
/-- The correction has tiny rank, using dust twice. -/
lemma two_prime (q : Nat.Primes) {r s : ∀ i, Y i ⟶ Y i}
    (hr : Ordinary u r) (hs : Ordinary u s)
    (h : ∀ i, Joint p q (flare (u i)) (f i) (r i) (s i)) :
    Dust u (fun i => f i ≫ (𝟙 _ - r i)) := by
  have ds : Dust u (fun i => f i ≫ (𝟙 _ - s i)) := by
    refine dust_of_eye hx hy (hf.comp (ordinary_sub (Ordinary.id _) hs)) q
      (Fades.zero.mono fun i => ?_)
    rw [(h i).anchor]
    exact le_of_eq (LengthInf.std _).rk_zero
  have b : ExpLin u (fun i => (flare (u i) + flare (u i) : ℕ)) := by
    simp only [Nat.cast_add]
    exact (expLin_flare u).add (expLin_flare u)
  have o := hf.comp (ordinary_sub (Ordinary.id _) hr)
  exact dust_of_eye hx hy o p ((ds.fades_eye p b).mono fun i => (h i).transfer)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
