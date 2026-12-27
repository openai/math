module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FreqBox.Bisection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Local

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Specializing cuts, radial maps and period tests
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open H SharedCat

namespace FreqBox
variable {B : FreqBox} {p : Nat.Primes} {w v : ℝ}

theorem width_pole_le_μ (B : FreqBox) (t : Tint) : (B.pole t).width ≤ B.μ :=
  (Pole.width_le_width (B.pole_le_all t)).trans_eq B.width_pole_all

theorem Active.μ_lt (h : B.Active p w) : B.μ < w := (B.μ_lt_active p).trans_le h
theorem Active.pos (h : B.Active p w) : 0 < w := B.μ_pos.trans h.μ_lt
theorem Active.mono (h : B.Active p w) (hv : w ≤ v) : B.Active p v := le_trans h hv
theorem Active.of_le (h : B.Active p w) {C : FreqBox} (hle : C.h ≤ B.h) : C.Active p w :=
  le_trans (mul_le_mul_of_nonneg_right hle (logPeriod_pos _).le) h

theorem band_period (B : FreqBox) (p : Nat.Primes) :
    B.band ⊆ Set.Ico B.x (B.x + logPeriod p) :=
  Set.Ico_subset_Ico_right (by linarith only [lt_logPeriod p, B.len_le])

theorem half_sup (B : FreqBox) (t : Tint) :
    B.halfL.pole t ⊔ B.halfR.pole t = B.pole t := by
  refine le_antisymm (sup_le (pole_mono B.halfL_le _) (pole_mono B.halfR_le _)) ?_
  rintro (x|z)
  · simp
  · rw [pole_inr]
    split
    next h =>
      rcases (B.half_union.symm.subset h.1) with l | r
      · refine le_sup_of_le_left ?_
        show B.h ≤ B.halfL.pole t (.inr z)
        rw [pole_inr, _root_.ite_eq_left ⟨l,h.2⟩]; exact le_rfl
      · refine le_sup_of_le_right ?_
        show B.h ≤ B.halfR.pole t (.inr z)
        rw [pole_inr, _root_.ite_eq_left ⟨r,h.2⟩]; exact le_rfl
    next => exact (le_sup_of_le_left (pole_nonneg _ _)) _

end FreqBox

variable {A : Arith} {X Y : A.C} {w v : ℝ} {P Q : Pole}

namespace H.Depth
variable (d : Depth A)

theorem kernel_redMap_faceπ (s : Cut X) :
    kernelSubobject (d.redMap (faceπ s)) = d.spec s := by
  rw [redMap_kernel_epi, faceπ, Subobject.kernel_proj]; rfl

theorem spec_le_face {s t : Cut X} (h : d.spec s ≤ d.spec t) :
    (sat s).push (faceπ t) ≤ d.down (face t) := by
  refine (Subobject.push_mono _ ((spec_le_iff _).mp h)).trans ?_
  rw [Subobject.push_sup, push_down_of_epi, faceπ, Subobject.push_self_proj, bot_sup_eq]

theorem image_redMap_faceMap {s : Cut X} {t : Cut Y} {f : X ⟶ Y} (ht : Rational t)
    (h : pushCut f s ≤ t) :
    imageSubobject (d.redMap (faceMap f s t)) =
      (imageSubobject (d.redMap f)).push (d.redMap (faceπ t)) := by
  simpa only [redMap_comp, Subobject.image_comp,
      Subobject.image_eq_top_iff.mpr (show Epi (d.redMap (faceπ s)) from inferInstance),
      Subobject.push_top]
    using congrArg (fun g => imageSubobject (d.redMap g)) (faceπ_faceMap ht h)
end H.Depth

namespace Tape
open FreqBox

variable (T : Tape A)

section Base
variable [T.Base]

theorem spec_cut_antitone (d : Depth A) (w : ℝ) (hP : 0 ≤ P) (h : P ≤ Q) :
    d.spec (T.cut w Q) ≤ d.spec (T.cut w P) :=
  d.spec_mono (T.rational_cut _ (hP.trans h)) (T.rational_cut _ hP) (T.cut_antitone _ hP h)

theorem colen_spec_cut (d : Depth A) (hP : 0 ≤ P) (hw : P.width ≤ w) :
    colen (d.spec (T.cut w P)) = P.width * d.cost := by
  rw [d.colen_spec (T.rational_cut _ hP), T.size_cut_of_le hP hw, T.mass_obj,
    posPart_eq_self.mpr ((Pole.width_nonneg hP).trans hw), sub_sub_cancel]

theorem colen_spec_box (d : Depth A) (B : FreqBox) (t : Tint) (hw : B.μ ≤ w) :
    colen (d.spec (T.cut w (B.pole t))) = B.μ / t.deg * d.cost := by
  rw [T.colen_spec_cut d (B.pole_nonneg t) ((B.width_pole_le_μ t).trans hw), B.width_pole t]

theorem spec_cut_sup (d : Depth A) (w : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (span : d.spec (T.cut w P) ⊔ d.spec (T.cut w Q) = ⊤) :
    d.spec (T.cut w (P ⊔ Q)) = d.spec (T.cut w P) ⊓ d.spec (T.cut w Q) := by
  rw [T.cut_sup w hP hQ, d.spec_inf (T.rational_cut _ hP) (T.rational_cut _ hQ) span]

theorem radial_mass (h : w ≤ v) (hQ : 0 ≤ Q) (hw : Q.width ≤ w) :
    mass (face (T.cut w Q)) = mass (face (T.cut v Q)) := by
  rw [T.mass_face_cut_of_le hQ hw, T.mass_face_cut_of_le hQ (hw.trans h)]

theorem defect_radial_eq (p : Nat.Primes) (d : Depth A)
    (h : w ≤ v) (hQ : 0 ≤ Q) (hw : Q.width ≤ w) :
    d.defect (T.radial p w v Q) =
      colen (d.spec (T.cut v Q) ⊔ d.spec (T.cut v ((v-w) • Pole.atBase (.finite p)))) := by
  rw [radial, d.defect_eq_colen _ (T.radial_mass h hQ hw),
    d.image_redMap_faceMap (T.rational_cut _ hQ) (T.push_radix_cut_le p h hQ),
    colen_push, d.kernel_redMap_faceπ, d.redMap_image, T.image_radix p h]; rfl

theorem defect_radial_right_mono (p : Nat.Primes) (d : Depth A) {u : ℝ}
    (h : w ≤ v) (k : v ≤ u) (hQ : 0 ≤ Q) :
    d.defect (T.radial p w v Q) ≤ d.defect (T.radial p w u Q) := by
  rw [← T.radial_comp p h k hQ]; exact d.defect_le_comp _ _

end Base

variable [Shifts A] [T.Good] {B C : FreqBox} {p : Nat.Primes}

theorem spec_span {ι : Type} {s : Finset ι} {t Cs f}
    (test : PeriodTest p B s t Cs f) (hs : s.Nonempty) (act : B.Active p w) (D : ℝ) :
    (A.shiftP p D).spec (T.cut w (B.pole t)) ⊔
      (A.shiftP p D).spec (s.inf' hs (fun i => T.cut w ((Cs i).pole (f i)))) = ⊤ := by
  rw [Depth.sup_spec_eq_top_iff]
  have h := (T.period act.pos).span test hs act t.allowed_univ D
  rw [T.cut_zero, sat_top] at h
  exact top_unique h

theorem spec_span_period (act : B.Active p w) (x : ℝ) (b : B.band ⊆ Set.Ico x (x + logPeriod p))
    (c : C.band ⊆ Set.Ico x (x + logPeriod p))
    (eq : C.h = B.h) (disj : Disjoint B.band C.band) (t u : Tint) (D : ℝ) :
    (A.shiftP p D).spec (T.cut w (B.pole t)) ⊔
      (A.shiftP p D).spec (T.cut w (C.pole u)) = ⊤ := by
  have test : PeriodTest p B {(0 : ℕ)} .all (fun _ => C) (fun _ => .all) :=
    .period x _ b (fun _ _ => c) (fun _ _ => eq) (fun _ _ => disj) (by simp)
  have h := T.spec_span test (Finset.singleton_nonempty _) act D
  rw [Finset.inf'_singleton] at h
  exact top_unique (h.symm.trans_le (sup_le_sup
    (T.spec_cut_antitone _ _ (B.pole_nonneg t) (B.pole_le_all t))
    (T.spec_cut_antitone _ _ (C.pole_nonneg u) (C.pole_le_all u))))

theorem spec_half_span (act : B.Active p w) {d : Depth A} {D : ℝ} (hd : d ≤ A.shiftP p D)
    (t : Tint) :
    d.spec (T.cut w (B.halfL.pole t)) ⊔ d.spec (T.cut w (B.halfR.pole t)) = ⊤ :=
  Depth.sup_spec_eq_top_of_le hd (T.spec_span_period (show B.halfL.Active p w from act) _
    ((le_iff.mp B.halfL_le).1.trans (B.band_period p))
    ((le_iff.mp B.halfR_le).1.trans (B.band_period p)) rfl B.half_disjoint t t D)

theorem spec_half (act : B.Active p w) {d : Depth A} {D : ℝ} (hd : d ≤ A.shiftP p D)
    (t : Tint) :
    d.spec (T.cut w (B.pole t)) =
      d.spec (T.cut w (B.halfL.pole t)) ⊓ d.spec (T.cut w (B.halfR.pole t)) := by
  rw [← T.spec_cut_sup _ _ (pole_nonneg _ _) (pole_nonneg _ _) (T.spec_half_span act hd t),
    half_sup]

omit [Shifts A] [T.Good] in
private theorem spec_le_of_nonpos (q : Shift A) {D : ℝ} (h : D ≤ 0)
    {x y : Cut (T.obj w)} : (q D).spec x ≤ (q D).spec y := by
  simp [Depth.spec_le_iff, q.of_nonpos h]

theorem spec_digit (r : Route) (B : FreqBox) {s : ℝ} (hs : s ≤ w)
    {d : Depth A} (hd : d ≤ A.sector r.sec (B.digitDur r.prime s)) :
    d.spec (T.cut w (s • r.target.pole)) ≤ d.spec (T.cut w (B.pole r.tint)) := by
  apply Depth.spec_le_of_le hd
  rcases lt_or_ge (B.h * logPeriod r.prime) s with h|h
  · have hw : 0 < w := (mul_pos B.pos (logPeriod_pos _)).trans_le (h.le.trans hs)
    refine le_trans ?_ (T.spec_cut_antitone _ _ (B.pole_nonneg r.tint)
      (Q := (B.h * logPeriod r.prime) • r.pool B.x) ?_)
    · rw [Depth.spec_le_iff]
      exact (T.period hw).digit r B.x r.tint.allowed_univ
        (mul_pos B.pos (logPeriod_pos _)) h hs
    · rintro (y|z)
      · rw [pole_inl,Pole.smul_apply,r.pool_isAnchor,mul_zero]
      · rw [pole_inr]
        split
        · rename_i hz
          have hg : z.g ∈ r.group := by
            cases r with
            | whole => trivial
            | single F v g =>
              change _ • _ = _
              rw [show F.res z.g = g from hz.2]
          rw [Pole.smul_apply,Route.pool_inr,_root_.ite_eq_left ⟨B.band_period _ hz.1,hg⟩,
            mul_inv_cancel_right₀ (logPeriod_pos _).ne']
        · exact (smul_nonneg (mul_pos B.pos (logPeriod_pos _)).le (r.pool_nonneg _)) _
  · exact T.spec_le_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr h))

theorem spec_digit_whole (p : Nat.Primes) (B : FreqBox) (t : Tint) {s : ℝ} (hs : s ≤ w)
    {d : Depth A} (hd : d ≤ A.shiftP p (B.digitDur p s)) :
    d.spec (T.cut w (s • Pole.atBase (.finite p))) ≤ d.spec (T.cut w (B.pole t)) :=
  (T.spec_digit (.whole p) B hs hd).trans (T.spec_cut_antitone d w (B.pole_nonneg t)
    (B.pole_le_all t))

theorem spec_cross (r : Route) (i : ℤ) (unram : r.Unram)
    (band : (B.trans (i * logPeriod r.prime)).band = C.band)
    (act : C.Active r.prime w)
    {d : Depth A} (hd : d ≤ A.sector r.sec (B.crossDur r.prime C)) :
    d.spec (T.cut w (C.pole (r.turn i))) ≤ d.spec (T.cut w (B.pole r.tint)) := by
  apply Depth.spec_le_of_le hd
  rcases lt_or_ge B.h C.h with h|h
  · rw [Depth.spec_le_iff]
    exact (T.period act.pos).cross r i B C unram r.tint.allowed_univ band h act
  · have hp := logPeriod_pos r.prime
    exact T.spec_le_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
