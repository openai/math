module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.FrequencyTail
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-!
# Frequency cutoff along a crossing

The specialized cutoff projector only looks at the translated frequency.
Thus crossing intertwines two cutoff projectors after shifting the threshold.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

lemma Band.translate_inside_unique {p : Nat.Primes} {I J : Band} {n m : ℤ}
    (hn : I.translate (n * logPrime p) ≤ J) (hm : I.translate (m * logPrime p) ≤ J) :
    n = m := by
  have aux (n m : ℤ) (a : I.translate (n * logPrime p) ≤ J)
      (b : I.translate (m * logPrime p) ≤ J) : m ≤ n := by
    have h₁ : J.lo ≤ I.lo + n * logPrime p := a.1
    have h₂ : I.hi + m * logPrime p ≤ J.hi := b.2
    have h₃ : J.hi - J.lo < logPrime p := J.ell_lt_logPrime p
    have h : (m : ℝ) < n+1 :=
      lt_of_mul_lt_mul_right (by linarith [I.lo_lt_hi]) (logPrime_pos p).le
    exact Int.le_of_lt_add_one (by exact_mod_cast h)
  exact le_antisymm (aux _ _ hm hn) (aux _ _ hn hm)

lemma Box.Cross.shrink_left {p : Nat.Primes} {B A : Box} {d : ℝ} {n : ℤ}
    (h : Box.Cross p d B A) (hn : A.translate (n * logPrime p) ≤ B) :
    Box.Cross p d (B.withBand (A.band.translate (n * logPrime p))) A := by
  obtain ⟨m,hm,hd⟩ := h
  obtain rfl := Band.translate_inside_unique hn.1 hm.1
  exact ⟨_, ⟨le_rfl,hn.2⟩,hd⟩

namespace Sheet.Table

open Ob Arr Coh.Place

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {p : Nat.Primes} {d : ℝ}

-- Notation in the local reduction.
-- (Parameters p,d are section variables of all lemmas.)
local notation "rR" B:arg A:arg w:arg => Coh.Place.redArr (W.place p) d (F.res B A w)
local notation "rS" B:arg w:arg => Coh.Place.red (W.place p) d (F.S B w)
local notation "cut" B:arg w:arg t:arg =>
  Coh.Place.shadow (W.place p) d (F.S B w) (F.S B w) (Hom.arr (F.freqTail B w t))

namespace PeriodRF

variable (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d) {B A : Box}
include h hp hd

theorem specializes_freqTail (B w t) :
    (W.place p).Specializes d (F.S B w) (F.S B w) (F.freqTail B w t).arr (cut B w t) :=
  ((h.freqSpec B w t).spec h hp hd).specializes

private theorem freq_left (ha : A ≤ B) (w) {t} (ht : A.hi ≤ t) :
    rR B A w ⊚ cut B w t = (rS B w).zero (rS A w) := by
  have s := ((W.place p).specializes_arr hd (h.bundle_S ..) (h.bundle_S ..)
    (h.valid.res B A w)).comp (h.specializes_freqTail hp hd B w t) (W.extended p)
  rw [(h.freqSpec ..).left ha ht] at s
  exact s.unique ((W.place p).specializes_zero hd (h.bundle_S ..) (h.bundle_S ..))

private theorem freq_right (ha : A ≤ B) (w) {t} (ht : t ≤ A.lo) :
    rR B A w ⊚ cut B w t = rR B A w := by
  have s := (W.place p).specializes_arr hd (h.bundle_S ..) (h.bundle_S ..)
    (h.valid.res B A w)
  have s' := s.comp (h.specializes_freqTail hp hd B w t) (W.extended p)
  rw [(h.freqSpec ..).right ha ht] at s'
  exact s'.unique s

theorem iso_redRes_pair {L R : Box} (s : B.Bin L R) (w) :
    ((rR B L w).pair (rR B R w)).Iso := by
  have i := h.localIso_res_pair hp s w d hd
  rwₒ [redArr_pair] at i
  exact i

end PeriodRF

theorem WeakRF.cross_freqTail (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
    (hn : A.translate (n * logPrime p) ≤ B) (w t) :
    cut A w t ⊚ F.cross p d B A w = F.cross p d B A w ⊚ cut B w (t + n * logPrime p) := by
  let C (D : Box) := B.withBand (D.band.translate (n * logPrime p))
  have hnd {D : Box} (ha : D ≤ A) := (Box.translate_le_translate ha _).trans hn
  have cl {D : Box} (ha : D ≤ A) : C D ≤ B := ⟨(hnd ha).1,le_rfl⟩
  have sq {D : Box} (ha : D ≤ A) :
      rR A D w ⊚ F.cross p d B A w = F.cross p d (C D) D w ⊚ rR B (C D) w := by
    have cc : Box.Cross p d (C D) D := (hc.right ha).shrink_left (hnd ha)
    rw [← h.cross_of_le hp hd ha, ← h.cross_of_le hp hd (cl ha),
      h.cross_comp hp hd (.of_le ha) hc, h.cross_comp hp hd cc (.of_le (cl ha))]
  have := (h.specializes_freqTail hp hd A w t).on'
  refine PeriodRF.cut_ext A (rS A w) (fun D => rR A D w) (fun _ => by wt)
    (by rw [h.res_self, redArr_id]) (fun s => (h.iso_redRes_pair hp hd s w).mono) t
    (by wt) (by wt) ?_ ?_
  · intro D ha _ ht
    rwₒ [← comp_assoc, h.freq_left hp hd ha w ht, zero_comp,
      ← comp_assoc, sq ha, comp_assoc, h.freq_left hp hd (cl ha) w (add_le_add_left ht _),
      comp_zero]
    congr 1 <;> wt
  · intro D ha _ ht
    rwₒ [← comp_assoc, h.freq_right hp hd ha w ht,
      ← comp_assoc, sq ha, comp_assoc, h.freq_right hp hd (cl ha) w (add_le_add_left ht _)]

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
