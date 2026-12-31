module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.FrameVibrato
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Apportion
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Derive Vibrato guards from the cone spray rule
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open scoped NNReal
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [Stabilizers K] {R : Type} [Ring R]

@[expose] public def SprayRule (A : Fabric R (Paint K)) : Prop :=
  ∀ {i j : ℕ} (_ : i ≠ j) {α β : ℝ≥0}, α + β = 1 →
    ∀ {e : Seam K} (nn : 0 ≤ e) (c : HasCompactSupport e)
      {x y : Pin}, 0 ≤ x → 0 ≤ y →
      ConeSpray (e.profile nn (Seam.exists_box c)) y x →
      A.Guard {seam i j ((α:ℝ) • e), tack K j ((β:ℝ) • y)} (tack K i x)

variable {A : Fabric R (Paint K)} [HaveSpray]

private lemma guard (hs : A.SprayRule) {i j : ℕ} (ne : i ≠ j)
    {e : Seam K} {l h b t} (he : e.Sash l h b) (ht : 0 ≤ t)
    (p : Nat.Primes) {x y : Pin} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hit : ∀ v : PlacePt K, y v.pinPoint ≠ 0 → y v.pinPoint = 1 ∧
      v.rational.period = logPrime p ∧ ∀ z, e z ≠ 0 → x (z • v).pinPoint = 1) :
    A.Guard {seam i j e, tack K j ((t * logPrime p) • y)}
      (tack K i (((b + exp (-l)*t) * logPrime p) • x)) := by
  have hp : Real.log 2 ≤ logPrime p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
  have hp0 := (Real.log_pos (by norm_num)).le.trans hp
  have ha := mul_nonneg (Real.exp_pos (-l)).le ht
  let c := b + exp (-l)*t
  have hc : 0 ≤ c := add_nonneg he.thick ha
  let m := c * logPrime p
  have hm := mul_nonneg hc hp0
  have xx : 0 ≤ m • x := smul_nonneg hm hx
  have yy : 0 ≤ (exp l * m) • y := smul_nonneg (mul_nonneg (Real.exp_pos _).le hm) hy
  obtain ⟨α,β,hαβ,hα,hβ⟩ := apportion he.thick ha
  have beta : (β:ℝ) * (exp l * m) = t * logPrime p := by
    rw [mul_left_comm]
    unfold m c
    rw [← mul_assoc (β:ℝ), hβ, ← mul_assoc, ← mul_assoc, ←Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have he' := he.boost hc
  rw [← beta, ← smul_smul]
  nth_rw 1 [← he.apportion hα]
  apply hs ne hαβ he'.nonneg he'.compact xx yy
  refine ConeSpray.of_pos xx fun v hd => ?_
  obtain ⟨hv,hp',hit⟩ := hit v (right_ne_zero_of_mul hd.ne')
  refine (HaveSpray.rules v (Seam.continuous _) hd xx).short (sub_nonneg.mpr he.lo_hi)
    ⟨l, fun z hz => ?_⟩ (hp'.symm ▸ he.short.trans_le hp) (fun z hz => ?_)
  · rw [add_sub_cancel]
    exact he'.span _ hz.ne'
  rw [Voice.smul_apply, Voice.smul_apply, hit z (right_ne_zero_of_mul hz.ne'),
    hv, hp', mul_one, mul_one, one_mul]
  refine max_le ?_ ?_
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (he'.le z) hp0
  · rw [div_le_iff₀ (TimeGroup.scale_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he'.span _ hz.ne').1) hm

omit [HaveSpray] in
public lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.PinPoint.proj_place_smul
    (x : PinPoint) (σ : AbsGal ℚ) (F : GField) :
    (σ • x).place F = F.proj σ • x.place F := by
  apply Place.ext
  intro a
  rw [Place.abv_smul, x.abv_place, PinPoint.abv_place, PinPoint.abv_smul]
  change _ = x.abv (F.emb ((F.proj σ)⁻¹ a))
  rw [← map_inv, F.emb_proj]

omit [HaveSpray] in
private lemma pitch (v : FinPlace ℚ) : v.toPlace.period = logPrime v.p := by
  rw [Place.finite_period, v.q_rat]
  rfl

public theorem SprayRule.vibrato (hs : A.SprayRule) : A.Vibrato where
  base ne _ _ _ _ he v _ ht :=
    guard hs ne he ht _ (Pin.base_nonneg _) (Pin.base_nonneg _) (by
      intro w h
      rw [Pin.base_apply, PlacePt.pinPoint_rational] at h ⊢
      split
      · rename_i hw
        refine ⟨rfl, hw.symm ▸ pitch v, fun z _ => ?_⟩
        rw [Pin.base_apply, PlacePt.pinPoint_smul, PinPoint.rational_smul,
          ite_eq_left (show w.pinPoint.rational = _ from hw)]
      · exact (h (ite_eq_right ‹_›)).elim)
  stud ne _ _ _ _ he F _ hue v _ ht :=
    guard hs ne he ht _ (Pin.stud_nonneg _ _) (Pin.stud_nonneg _ _) (by
      intro w h
      rw [Pin.stud_apply] at h ⊢
      split
      · rename_i hw
        refine ⟨rfl, ?_, fun z hz => ?_⟩
        · rw [← w.pinPoint_rational, ← w.pinPoint.rational_place _, hw]
          change (v.restrict (algebraMap ℚ F)).toPlace.period = _
          rw [pitch, v.p_restrict]
        · rw [Pin.stud_apply, PlacePt.pinPoint_smul, PinPoint.proj_place_smul, hw,
            ← hue _ hz]
          exact ite_eq_left rfl
      · exact (h (ite_eq_right ‹_›)).elim)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
