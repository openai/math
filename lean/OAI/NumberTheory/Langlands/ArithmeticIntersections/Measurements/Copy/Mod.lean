module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic

/-!
# Copying at modulus from depth
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open ArithmeticGeometry.Langlands

open Filter MeasureTheory Reading
open scoped RealInnerProductSpace ENNReal

variable {p : ℕ} [Fact p.Prime]

section

variable {A : Type} [CommRing A] {X : Type}

/-- Residue extraction by polynomials mod p. -/
lemma residue {B : Subalgebra A (X → A)}
    (hp : ∀ z : X → A, (p : X → A) * z ∈ B) (y : X → ℤ)
    (hy : (fun i => (y i : A)) ∈ B) (z : ZMod p → A) :
    (fun i => z (y i)) ∈ B := by
  let g (c : ZMod p) (i : X) : ℤ := if (y i : ZMod p) = c then 1 else 0
  have true (c : ZMod p) (i : X) : (p : ℤ) ∣ g c i - (1 - (y i - c.val) ^ (p-1)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [g,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val]
    split
    next h => simp [h,Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt]
    next h => simp [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h)]
  have unit (c : ZMod p) : (fun i => (g c i : A)) ∈ B := by
    choose k hk using true c
    have eq : (fun i => (g c i : A)) =
        (p : X → A) * (fun i => (k i : A)) + (1 - ((fun i => (y i : A)) - c.val) ^ (p-1)) := by
      funext i
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.one_apply, Pi.natCast_apply]
      simpa using congrArg (Int.cast (R:=A)) (sub_eq_iff_eq_add.mp (hk i))
    rw [eq]
    exact B.add_mem (hp _) (B.sub_mem (one_mem _) (B.pow_mem (B.sub_mem hy (natCast_mem ..)) _))
  have eq : (fun i => z (y i)) = ∑ c, z c • (fun i => (g c i : A)) := by
    funext; simp [g]
  rw [eq]
  exact B.sum_mem (fun _ _ => B.smul_mem (unit _) _)

end

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {X : Type} [Finite X]
local notation "R" => AinfC p
variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}
variable {a : Apt N} {t : ℝ} {v : Plane}

def Good (s : w.State L) (a : Apt N) (t : ℝ) (x : L → X) (v : Plane)
    (k : ℕ) (y : X → R) : Prop :=
  ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ (w.spectrum s).profile a t x (digit k y) q

variable [ProfileAPI] [DigitLaws]

private lemma good_iff (k) (y : X → R) :
    Good s a t x v k y ↔
      (w.spectrum s).evalDigit t x y ∈ ((w.spectrum s).cutData t a).digitBound k v := by
  simp only [Good,(w.spectrum s).profile_digit]
  rfl

lemma sub_good (hx : w.Held s (0,t) x) (a v k) :
    ∃ B : Subalgebra R (X → R), ∀ y, y ∈ B ↔ Good s a t x v k y := by
  let S := w.spectrum s
  let F : (X → R) →ₐ[R] DigitRing p (S.A t) := {
    S.evalDigit t x with
    map_zero' := map_zero (S.evalDigit t x)
    map_one' := (S.evalDigit_const hx 1).trans (map_one _)
    map_mul' := S.evalDigit_mul hx
    commutes' := S.evalDigit_const hx
  }
  exact ⟨((S.cutData t a).digitBound k v).comap F,fun y => (good_iff k y).symm⟩

lemma good_p_mul (k) (y : X → R) :
    Good s a t x v (k+1) ((p : X → R)*y) ↔ Good s a t x v k y := by
  rw [show (p : X → R)*y = p • y by rw [nsmul_eq_mul]]
  simp only [Good,(w.spectrum s).profile_digit,map_nsmul]
  simp only [nsmul_eq_mul,Spectrum.digitProfile,
    DigitCutData.digitProfile_p_mul]

lemma low (hx : w.Held s (0,t) x) (k) (y : X → ℤ)
    (hy : Good s a t x v (k+1) (fun i => y i)) :
    w.Held s (a.atTime t v) ((fun i => (y i : ZMod p)) ∘ x) := by
  let S := w.spectrum s
  obtain ⟨B,hB⟩ := sub_good hx a v 1
  have hp (z : X → R) : (p : X → R)*z ∈ B := by
    rw [hB, good_p_mul (k:=0)]
    simp [Good,Spectrum.profile_digit,Spectrum.digitProfile]
  have hy1 : (fun i => (y i : R)) ∈ B := by
    rw [hB]
    simp only [Good,Spectrum.profile_digit] at hy ⊢
    exact fun q => (hy q).trans ((S.cutData _ _).digitProfile_anti (by omega) _ _)
  refine (S.bits_iff (hx.comp _) a v).mpr fun z => ?_
  have g := (hB _).mp (residue hp y hy1 z)
  simp only [Good,Spectrum.profile_digit,S.evalDigit_comp hx] at g ⊢
  exact g

omit [DigitLaws] in
lemma via_held (hx : w.Held s (0,t) x) {Y : Type} [Finite Y] (c : X → Y)
    (hc : w.Held s (a.atTime t v) (c ∘ x)) (z : Y → R) (k) :
    Good s a t x v k (z ∘ c) := by
  intro q
  rw [Spectrum.profile_digit,← (w.spectrum s).evalDigit_comp hx,← Spectrum.profile_digit]
  exact ((w.spectrum s).baseline (hx.comp c) hc q).le_depth (valid_digit ..)

lemma mod_global (hx : w.Held s (0,t) x) (k) (y : X → ℤ)
    (hy : Good s a t x v k (fun i => y i)) :
    w.Held s (a.atTime t v) (fun l => (y (x l) : ZMod (p^k))) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero,show (fun l => (y (x l) : ZMod 1)) = fun _ => 0 from Subsingleton.elim ..]
    rw [w.held_iff]
    apply State.Free.of_le
    intro n; simp [Window.record]
  | succ k ih =>
    let c (i) := (y i : ZMod p)
    let rep (v : ZMod p) : ℤ := v.val
    have hc : w.Held s (a.atTime t v) (c ∘ x) := low hx k y hy
    have hd (i) : (p : ℤ) ∣ y i - rep (c i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [c,rep]
    choose z hz using hd
    have good : Good s a t x v k (fun i => z i) := by
      obtain ⟨B,hB⟩ := sub_good hx a v (k+1)
      rw [← good_p_mul, ← hB]
      rw [show (p : X → R) * (fun i => (z i : R)) =
        (fun i => (y i : R)) - ((fun i => (rep i : R)) ∘ c) by
          funext i
          simpa only [Pi.mul_apply,Pi.natCast_apply,Pi.sub_apply,Function.comp_apply,
            Int.cast_mul,Int.cast_sub,Int.cast_natCast] using
            congrArg (Int.cast («R»:=R)) (hz i).symm]
      exact B.sub_mem ((hB _).mpr hy) ((hB _).mpr (via_held hx _ hc _ _))
    refine (Window.held_prod.mpr ⟨hc, ih z good⟩).of ?_
    intro l j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at h₂ ⊢
    rw [sub_eq_iff_eq_add.mp (hz (x l)),sub_eq_iff_eq_add.mp (hz (x j))]
    change c (x l) = c (x j) at h₁
    rw [h₁, add_sub_add_right_eq_sub, ← mul_sub, pow_succ',Nat.cast_mul]
    exact mul_dvd_mul_left _ h₂

section
omit [VerticalSystem] [DigitLaws] [ProfileAPI]

lemma ae_smul {P : Plane → Prop} (h : ∀ᵐ q ∂Λ Plane, P q) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ q ∂Λ Plane, P (r • q) := by
  have hm : Measure.QuasiMeasurePreserving (r • ·) (Λ Plane) (Λ Plane) := by
    refine ⟨by fun_prop, ?_⟩
    rw [map_smul_Λ hr]
    exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _
  exact hm.ae h

lemma ae_octave {P : Plane → Prop} {u : Plane} (hu : u ≠ 0) {r b : ℝ} (hr : 0 < r) (hb : 1 < b)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r (b*r) → P q) :
    ∀ᵐ q ∂Λ Plane, ∃ i : ℤ, P ((b^i) • q) := by
  have hp : 0 < b := zero_lt_one.trans hb
  have hk : ∀ᵐ q ∂Λ Plane, |⟪u,q⟫| ∈ Set.Ico r (b*r) → P q :=
    (h.and (slab_ae_Ico (a:=r) (b:=b*r) hu).ge).mono fun _ g t => g.1 (g.2 t)
  filter_upwards [ae_abs_inner_ne hu 0, ae_all_iff.mpr fun i : ℤ =>
    ae_smul hk (zpow_pos hp i).ne'] with q hq g
  obtain ⟨i,hi,hj⟩ := exists_mem_Ico_zpow (div_pos ((abs_nonneg _).lt_of_ne hq.symm) hr) hb
  refine ⟨-i,g _ ?_⟩
  rw [real_inner_smul_right, abs_mul, abs_of_pos (zpow_pos hp _), zpow_neg]
  exact ⟨(le_inv_mul_iff₀ (zpow_pos hp _)).mpr ((le_div_iff₀ hr).mp hi),
    (inv_mul_lt_iff₀ (zpow_pos hp _)).mpr (by
      rw [← mul_assoc,← zpow_add_one₀ hp.ne']
      exact (div_lt_iff₀ hr).mp hj)⟩

end

lemma profile_phi (hx : w.Held s (0,t) x) (a k) (y : X → R) (i : ℤ) (q) :
    (w.spectrum s).profile a t x (digit k (boxPhi p i ∘ y)) (((p:ℝ)^i) • q) =
      ENNReal.ofReal ((p:ℝ)^i) * (w.spectrum s).profile a t x (digit k y) q := by
  rw [Spectrum.profile_digit,Spectrum.profile_digit,← (w.spectrum s).evalDigit_phi hx]
  exact ((w.spectrum s).cutData ..).digitProfile_phi_zpow ..

lemma copy_mod (hx : w.Held s (0,t) x) {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
    {k : ℕ} {y : X → ℤ}
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r (p*r) → ENNReal.ofReal ⟪v,q⟫ ≤
      (w.spectrum s).profile a t x (digit k (fun i => y i)) q) :
    w.Held s (a.atTime t v) (fun l => (y (x l) : ZMod (p^k))) := by
  apply mod_global hx
  intro q
  by_cases hq : q = 0
  · simp [hq]
  refine (w.spectrum s).profile_glue (valid_digit ..)
    (IsDepth.of_continuous (show Continuous (⟪v, ·⟫) by fun_prop)) ?_ q hq
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  filter_upwards [ae_octave hu hr hp h] with q' hh
  obtain ⟨i,hi⟩ := hh
  have g := zpow_pos (zero_lt_one.trans hp) i
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr g).ne' ENNReal.ofReal_ne_top).mp
  rwa [← ENNReal.ofReal_mul g.le, ← real_inner_smul_right,← profile_phi hx,
    show boxPhi p i ∘ (fun j => (y j : R)) = (fun j => (y j : R)) from
      funext fun j => map_intCast _ _]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
