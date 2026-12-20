module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Places
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Specializes
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

/-!
# Shortening and reduction

API:

* Basic arithmetic and tensor laws for short, redShort.
* `M.spec_mult` at all rational primes.
* `M.map_redShort_bar_le`, `M.bar_le_ker_redShort`.

See also `Killing` for transfer.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

open Sheet LitMult Filter

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
variable {b c : Frame a} {Q R d e : HMat ℕ} {m n : LitMult T.E}

lemma front_short (b Q d m) :
    (M.short b Q d m).front = M.mult b Q d m :=
  Arr.front_back _

lemma front_redShort (v h b Q d m) :
    (M.redShort v h b Q d m).front = M.redMult v h b Q d m :=
  Arr.front_back _

variable [W.Here] [M.Action]

lemma spec_mult (p : Nat.Primes) {h} (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : Adm d m) :
    (W.place p).Specializes h (M.obj b (Q-d)) (M.obj b Q)
      (M.mult b Q d m) (M.redMult (W.place p) h b Q d m) := by
  obtain ⟨_,hm⟩ := hm
  exact ((M.integral hf hm).specializable_of_shift
    (W.coprime (by simp)) (W.extended p) hh).specializes

section
variable [BackAPI] (p : Nat.Primes) {h : ℝ}
local notation "v" => W.place p

lemma map_redShort_bar_le (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : Adm d m) (U) :
    (M.redShort v h b Q d m).map ((v).bar h (M.obj b Q) U) ≤
      (v).bar h (M.obj b (Q-d)) ((M.short b Q d m).map U) :=
  (M.spec_mult p hh hf hm).map_bar_back_le (W.extended p) _

lemma bar_le_ker_redShort (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : Adm d m) {U}
    (hu : U ≤ (M.short b Q d m).ker) :
    (v).bar h (M.obj b Q) U ≤ (M.redShort v h b Q d m).ker := by
  have s := M.spec_mult p hh hf hm
  have j := W.extended p
  refine le_trans ?_ (s.bar_back_ker j)
  exact Ob.perp_anti _ ((j.dom ⟨s.right, Ob.orth_le ..⟩).mono hh
    (j.dom ⟨s.right, Ob.orth_le ..⟩) (Ob.orth_anti _ hu))

end

section
variable (p : Nat.Primes) {h : ℝ}
local notation "v" => W.place p

lemma redMult_congr (hf : b.Fits Q d) (hm : Adm d m) (he : m =ᶠ[divFilter] n) :
    M.redMult v h b Q d m = M.redMult v h b Q d n := by
  rw [redMult, redMult, M.mult_congr hf hm he]

lemma redMult_add (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : Adm d m) (hn : Adm d n) :
    M.redMult v h b Q d (m+n) = M.redMult v h b Q d m + M.redMult v h b Q d n := by
  rw [redMult, M.mult_add hf hm hn]
  exact ((M.spec_mult p hh hf hm).add (M.spec_mult p hh hf hn) (W.extended p)).shadow

lemma redMult_mul (hh : 0 ≤ h) (hd : b.Fits Q d) (he : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n) :
    M.redMult v h b Q (d+e) (m*n) =
      M.redMult v h b Q d m ⊚ M.redMult v h b (Q-d) e n := by
  rw [redMult, M.mult_mul hd he hm hn, ← sub_sub]
  exact ((M.spec_mult p hh hd hm).comp (M.spec_mult p hh he hn) (W.extended p)).shadow

variable [M.Laws]

lemma redMult_one (hh : 0 ≤ h) (hq : b.OK Q) :
    M.redMult v h b Q 0 1 = ((v).red h (M.obj b Q)).id := by
  rw [redMult, M.mult_one hq, sub_zero]
  exact ((v).specializes_id hh (M.bundle hq)).shadow

lemma redMult_zero (hh : 0 ≤ h) (hf : b.Fits Q d) :
    M.redMult v h b Q d 0 =
      ((v).red h (M.obj b (Q-d))).zero ((v).red h (M.obj b Q)) := by
  rw [redMult, M.mult_zero hf]
  exact ((v).specializes_zero hh (M.bundle hf.sub) (M.bundle hf.ok)).shadow

lemma redMult_tensor (hh : 0 ≤ h) (ha : b.Apart c) (hd : b.Fits Q d) (he : c.Fits R e)
    (hm : Adm d m) (hn : Adm e n) :
    M.redMult v h (b ⊔ c) (Q+R) (d+e) (m*n) =
      M.redMult v h b Q d m * M.redMult v h c R e n := by
  rw [redMult, M.mult_tensor ha hd he hm hn,
    M.obj_add ha hd.ok he.ok, add_sub_add_comm, M.obj_add ha hd.sub he.sub]
  exact ((M.spec_mult p hh hd hm).mul (M.spec_mult p hh he hn) (W.extended p)).shadow

end

section

lemma short_congr (hf : b.Fits Q d) (hm : Adm d m) (he : m =ᶠ[divFilter] n) :
    M.short b Q d m = M.short b Q d n :=
  congrArg Arr.back (M.mult_congr hf hm he)

variable [BackAPI]

lemma short_add (hf : b.Fits Q d) (hm : Adm d m) (hn : Adm d n) :
    M.short b Q d (m+n) = M.short b Q d m + M.short b Q d n := by
  rw [short, M.mult_add hf hm hn, Arr.back_add]
  rfl

lemma short_mul (hd : b.Fits Q d) (he : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n) :
    M.short b Q (d+e) (m*n) =
      M.short b (Q-d) e n ⊚ M.short b Q d m := by
  rw [short, M.mult_mul hd he hm hn, Arr.back_comp]
  rfl

lemma short_zero (hf : b.Fits Q d) :
    M.short b Q d 0 = (M.H b Q).zero (M.H b (Q-d)) := by
  rw [short, M.mult_zero hf, Ob.back_zero_arr]
  rfl

lemma short_one (hq : b.OK Q) :
    M.short b Q 0 1 = (M.H b Q).id := by
  rw [short, M.mult_one hq, Ob.back_id]
  rfl

lemma short_tensor (ha : b.Apart c) (hd : b.Fits Q d) (he : c.Fits R e)
    (hm : Adm d m) (hn : Adm e n) :
    M.short (b ⊔ c) (Q+R) (d+e) (m*n) =
      M.short b Q d m * M.short c R e n := by
  rw [short, M.mult_tensor ha hd he hm hn, Arr.back_mul]
  rfl

lemma short_left (ha : b.Apart c) (hd : b.Fits Q d) (hr : c.OK R)
    (hm : Adm d m) :
    M.short (b ⊔ c) (Q+R) d m = M.short b Q d m * (M.H c R).id := by
  simpa only [add_zero, mul_one, M.short_one hr] using
    M.short_tensor ha hd hr.fits_zero hm .one

lemma short_right (ha : b.Apart c) (hq : b.OK Q) (he : c.Fits R e)
    (hn : Adm e n) :
    M.short (b ⊔ c) (Q+R) e n = (M.H b Q).id * M.short c R e n := by
  simpa only [zero_add, one_mul, M.short_one hq] using
    M.short_tensor ha hq.fits_zero he .one hn

end

section
variable (p : Nat.Primes) {h : ℝ}
local notation "v" => W.place p

lemma redShort_congr (hf : b.Fits Q d) (hm : Adm d m) (he : m =ᶠ[divFilter] n) :
    M.redShort v h b Q d m = M.redShort v h b Q d n :=
  congrArg Arr.back (M.redMult_congr p hf hm he)

variable [BackAPI] (hh : 0 ≤ h)
include hh

lemma redShort_add (hf : b.Fits Q d) (hm : Adm d m) (hn : Adm d n) :
    M.redShort v h b Q d (m+n) = M.redShort v h b Q d m + M.redShort v h b Q d n := by
  rw [redShort, M.redMult_add p hh hf hm hn, Arr.back_add]
  rfl

lemma redShort_mul (hd : b.Fits Q d) (he : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n) :
    M.redShort v h b Q (d+e) (m*n) =
      M.redShort v h b (Q-d) e n ⊚ M.redShort v h b Q d m := by
  rw [redShort, M.redMult_mul p hh hd he hm hn, Arr.back_comp]
  rfl

variable [M.Laws]

lemma redShort_zero (hf : b.Fits Q d) :
    M.redShort v h b Q d 0 = ((v).bred h (M.obj b Q)).zero ((v).bred h (M.obj b (Q-d))) := by
  rw [redShort, M.redMult_zero p hh hf, Ob.back_zero_arr]
  rfl

lemma redShort_one (hq : b.OK Q) :
    M.redShort v h b Q 0 1 = ((v).bred h (M.obj b Q)).id := by
  rw [redShort, M.redMult_one p hh hq, Ob.back_id]
  rfl

lemma redShort_tensor (ha : b.Apart c) (hd : b.Fits Q d) (he : c.Fits R e)
    (hm : Adm d m) (hn : Adm e n) :
    M.redShort v h (b ⊔ c) (Q+R) (d+e) (m*n) =
      M.redShort v h b Q d m * M.redShort v h c R e n := by
  rw [redShort, M.redMult_tensor p hh ha hd he hm hn, Arr.back_mul]
  rfl

lemma redShort_left (ha : b.Apart c) (hd : b.Fits Q d) (hr : c.OK R)
    (hm : Adm d m) :
    M.redShort v h (b ⊔ c) (Q+R) d m = M.redShort v h b Q d m * ((v).bred h (M.obj c R)).id := by
  simpa only [add_zero, mul_one, M.redShort_one p hh hr] using
    M.redShort_tensor p hh ha hd hr.fits_zero hm .one

lemma redShort_right (ha : b.Apart c) (hq : b.OK Q) (he : c.Fits R e)
    (hn : Adm e n) :
    M.redShort v h (b ⊔ c) (Q+R) e n = ((v).bred h (M.obj b Q)).id * M.redShort v h c R e n := by
  simpa only [zero_add, one_mul, M.redShort_one p hh hq] using
    M.redShort_tensor p hh ha hq.fits_zero he .one hn

end


end OAI.NumberTheory.BSD.RADCOM.Mix
