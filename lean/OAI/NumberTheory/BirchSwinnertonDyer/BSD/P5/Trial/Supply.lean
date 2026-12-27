module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Trial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Encore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Issue
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Receives
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Exists

/-!
# Return and supplies

Assembly for the exact currency statements.

* Dyadic return using tone.
* Verification of the sheet laws for two-prime interference.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 P3.Odd P4 P5 P5.Trial _root_.CategoryTheory CategoryTheory

namespace P5.Trial

namespace Return

def recoup : Recoup where
  F := Drop.Z
  K := 1
  pin := by intro t; simp [Drop.Z]
  nonneg := Pole.atBase_nonneg _
  one_le := le_rfl

def d := (recoup.refund 3).n
def H := (recoup.refund 3).c * 3

lemma nn : 0 ≤ H := mul_nonneg (zero_le_one.trans (recoup.refund 3).one_le) (by norm_num)

def thin : Thin := ⟨1/3, by norm_num, by norm_num⟩

variable {a : ℝ} (ha : 0 < a)

def jump : Drop where
  a := 3 * a
  a_pos := mul_pos (by norm_num) ha
  k := 3
  k_ge := by decide

lemma gap : Recoup.low (jump ha) thin = ⟨(a,2*a), by change a ≤ _; linarith⟩ := by
  unfold Recoup.low
  congr 1
  · congr 1
    · change 3*a/(3:ℕ) = a; push_cast; ring
    · change (1-1/3)*(3*a) = 2*a; ring

end Return

lemma pin_room {b : Backdrop} {p : Nat.Primes} {s t : ℝ}
    (hs : s ≤ b.mass) (ht : 0 ≤ t) : s ≤ (b.pin p t).mass := by
  rw [mass_pin]; exact hs.trans (le_add_of_nonneg_right ht)

variable (R : Realization) [R.World] (P : Primary)

namespace Return

lemma turns (low : P.Low) (x b) {u : ℝ} (hu : 0 ≤ u) (n) : (gate R P x b hu n).Turns H d := by
  intro p t t' a z w ht le ha span _
  let f := recoup.tone R x (jump ha) thin
  have h : H*a = f.h := mul_assoc _ _ _
  rw [h]
  refine ⟨(R.eye twoP n).map (f.high P ..),
    f.high_sheet P low.drWeights ha ha (pin_room w (ht.trans le))
      (pin_room ((sub_le_self _ f.nn).trans w) ht) le_rfl le_rfl ?_ _ _
      (fun e => (lt_irrefl _ e).elim), ?_⟩
  · rw [Backdrop.pin_pole, Backdrop.pin_pole, add_sub_assoc]
    refine add_le_add le_rfl ?_
    change t • Drop.Z - (3*a) • Drop.Z ≤ _
    rw [← sub_smul]
    exact smul_le_smul_of_nonneg_right (by linarith) (Pole.atBase_nonneg _)
  · change Subobject.MapsTo
      (f.n • (R.eye twoP n).map (R.cropL x P.obj.ι p z (p-f.h) (z-f.h)) -
        (R.eye twoP n).map (f.high P p z (p-f.h) (z-f.h)))
      (R.sheet x P (b.pin threeP u) (2*a) p z twoP n)
      (R.sheet x P (b.pin threeP u) a (p-f.h) (z-f.h) twoP n)
    rw [← Functor.map_nsmul, ← Functor.map_sub, ← f.recombine P le_rfl le_rfl, add_sub_cancel_right]
    refine f.low_sheet P low.drWeights (by positivity) ha (pin_room w hu)
      (pin_room ((sub_le_self _ f.nn).trans w) hu) le_rfl le_rfl le_rfl _ _ (fun _ => ?_)
    rw [← gap ha]
    exact recoup.tone_low ..

end Return

lemma pin_le {b : Backdrop} {p : Nat.Primes} {t t' : ℝ} (h : t ≤ t') :
    (b.pin p t).vals ≤ (b.pin p t').vals :=
  add_le_add le_rfl (Finsupp.single_le_single.mpr h)

open Limits

lemma detect_tail {C : Type*} [Category* C] [Abelian C] {X Y : C} {U : Subobject X}
    {f : X ⟶ Y} (h : Mono (U.arrow ≫ f)) : U ⊓ kernelSubobject f ≤ ⊥ := by
  rw [← (show imageSubobject U.arrow = U from
      (Subobject.push_top _).symm.trans U.push_arrow_top),
    ← Subobject.push_pull, ← Subobject.kernel_comp, Subobject.kernel_eq_bot_iff.mpr h,
    Subobject.push_bot]

lemma pin_cross (b : Backdrop) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (b.pin twoP t).vals ⊓ (b.pin threeP u).vals = b.vals ∧
    (b.pin twoP t).vals ⊔ (b.pin threeP u).vals = ((b.pin twoP t).pin threeP u).vals := by
  have ne : (.finite twoP : Place ℚ) ≠ .finite threeP := by simp [show twoP ≠ threeP by decide]
  classical
  constructor <;> ext i <;>
    simp [Backdrop.pin, Finsupp.single_apply] <;>
    split_ifs with e d d <;> first | exact False.elim (ne (e.trans d.symm)) | simp [ht,hu]

lemma rules (low : P.Low) (x b) {u : ℝ} (hu : 0 ≤ u) (n) : (gate R P x b hu n).Laws where
  shorter w ht ha _ le := R.sheet_shorten x P _ _ ha (pin_room w ht) le
  later le w ht ha _ := R.sheet_tail x P _ _ ha le (pin_room w ht)
  mono w ht h ha k _ := (R.sheet_cutoff x P _ _ ha (pin_room w ht) k).trans
    (R.sheet_mono x P _ _ (ha.trans_le k) (pin_room w ht) (pin_le h))
  up w ha h _ := R.sheet_cutoff x P _ _ ha (pin_room w hu) h
  start w ha _ := R.sheet_mono x P _ _ ha (pin_room w le_rfl)
    (by rw [Backdrop.pin_zero]; exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hu))
  detect w ht ha h le := detect_tail
    (R.sheet_detect_low x P _ _ low.drWeights ha (pin_room w ht) (by rw [mass_pin]; exact h) le)
  meet {p t a z} w ht ha h := by
    change _ ≤ R.sheet x P (b.pin twoP 0) a p z twoP n
    rw [Backdrop.pin_zero]
    exact R.sheet_meet_low x P _ _ low.drWeights ha w (pin_cross b ht hu).1 (pin_cross b ht hu).2
      (by rw [mass_pin,mass_pin]; exact h)

lemma mechanism (low : P.Low) : Mechanics R P Return.H Return.d where
  shift := Return.nn
  pos := (Return.recoup.refund _).pos
  laws := rules R P low
  turns := Return.turns R P low
  lands {M} r p n {a t z} hn ha le sz := by
    have nn : 0 ≤ M.d * r.w := mul_nonneg (zero_le_one.trans M.one_le) r.pos.le
    have hp : 0 ≤ r.fee p n :=
      mul_nonneg (mul_nonneg nn (Nat.cast_nonneg _))
        (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
    have w : r.s ≤ (r.b.pin p (r.fee p n)).mass :=
      pin_room ((r.st.trans (le_add_of_nonneg_right nn)).trans r.width) hp
    exact (R.receives _ _ _ ha w sz _ _ _ (r.lands p n hn) _ (r.entry z)).trans
      (R.sheet_mono _ _ _ _ ha w (pin_le le))
  widen {x b s t a z} p n w ht ha _ := R.sheet_mono _ _ _ _ ha w
    (by simpa only [Backdrop.pin_zero] using pin_le (b := b) (p := p) ht)

/-- The pulse theorem. -/
public theorem duet_low (low : P.Low) : Duet R P := by
  have law := R.kit_laws_low P low
  obtain ⟨β,h,r⟩ := prepared R P low law (R.kit_cheapCrop P) (0:ℝ)
  obtain ⟨M⟩ := Columns.mill_low R P.obj low
  exact Pairing.duet ⟨law,β,by linarith,r,M,_,_,mechanism R P low⟩

public theorem feeds_low (low : P.Low) : (R.kit P).Feeds :=
  (duet_low R P low).feeds

public theorem trials_fast_low (low : P.Low) : (R.kit P).Yields .fast :=
  R.kit_yields_fast_low P (feeds_low R P low).pulses low

open Log Filter Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

omit [R.World] in
lemma divisible : PriceDivisible (Raw R.A) := by
  intro X Y f n hn a t q
  let E := Vol.Ban.evalRaw R.W.actArchA
  refine ⟨q.nn,?_⟩
  have p : price (E.map (n • f)) a (exp (-t)) := q.price
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h
  rw [Functor.map_nsmul,← Nat.cast_smul_eq_nsmul ℝ] at p
  have q := price_smul (t := a) p (n:ℝ)⁻¹ (by
    rw [norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ h))
  rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at q
  exact q

lemma sensor_tol {M v : ℝ} (m : 1 ≤ M) (hv : 1 ≤ v) :
    Realization.eyeUnit twoP (flare v) * exp (-((2*M+40)*v)) ≤
      exp (-(M+5) * pace v) := by
  have low : log twoP.val ≤ 1 :=
    (log_le_sub_one_of_pos (Nat.cast_pos.mpr twoP.prop.pos)).trans (by norm_num [twoP])
  have e : 1 ≤ exp (pace v) := one_le_exp (pace_pos _).le
  have high : Realization.eyeUnit twoP (flare v) ≤ exp (pace v + 1) := by
    rw [Realization.eyeUnit,max_eq_left (flare_pos v)]
    refine (mul_le_of_le_one_right (by positivity) low).trans
      (le_trans ?_ (Quote.double (pace v)))
    linarith [flare_lt v]
  refine (mul_le_mul_of_nonneg_right high (exp_pos _).le).trans ?_
  rw [← exp_add,pace,abs_of_pos (zero_lt_one.trans_le hv)]
  exact exp_le_exp.mpr (by nlinarith)

lemma clears (law : (R.kit P).Laws) : (R.kit P).Clears pace where
  size v hv := exp_le_exp.mpr (by rw [pace,abs_of_pos (zero_lt_one.trans_le hv)]; linarith)
  clean {I v} hv s fit {f} ord {M} m := by
    have g := (Kit.Control.of_fits law fit).good
    obtain ⟨V,h⟩ := eventually_large.mp (cheap_of_tiny g g ord twoP (zero_le_one.trans m))
    refine ⟨V, fun i ge err => ?_⟩
    have le : v i ≤ pace (v i) := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
    have test : (twoP,flare (v i)) ∈ (R.kit P).tests (pace (v i)) :=
      ⟨show (twoP.val:ℝ) ≤ _ by norm_num [twoP]; exact (pace_pos _).le, le_rfl⟩
    have p := h i (ge.trans le) ((err.erase test).trans
      (ENNReal.ofReal_le_ofReal (sensor_tol m (hv i))))
    exact ⟨le_rfl,price_mono p le_rfl (exp_le_exp.mpr (by nlinarith))⟩

/-- Exact continuation, with the log-saving tariff. -/
public theorem encore_low (low : P.Low) :
    ∃ b, 2 ≤ b ∧ (R.kit P).AllWidths b ∧ (R.kit P).Encore b := by
  have law := R.kit_laws_low P low
  have crop := R.kit_cheapCrop P
  obtain ⟨β,h,seed⟩ := prepared R P low law crop (0:ℝ)
  exact Kit.encore law (separates R P) (clears R P law) (divisible R) crop
    (feeds_low R P low) (trials_fast_low R P low) (by linarith) seed

end P5.Trial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
