module

public import OAI.NumberTheory.Langlands.PairHeart
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Belt estimates at a heart

Length and degree are sine and minus cosine at the floor. In particular the
closed slope bound predicates used here support exact truncation. For growth
closure in Fock, also note tameness: kernel and cokernel masses are controlled
by the two endpoints.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open _root_.CategoryTheory Limits Real
open scoped Ac

lemma beltAngle_range (p t : ℝ) : p < beltAngle p t ∧ beltAngle p t < p+1 := by
  unfold beltAngle
  have : -1/2 < arctan t / π :=
    (lt_div_iff₀ pi_pos).mpr (by linarith [neg_pi_div_two_lt_arctan t])
  have : arctan t / π < 1/2 :=
    (div_lt_iff₀ pi_pos).mpr (by linarith [arctan_lt_pi_div_two t])
  constructor <;> linarith

lemma beltAngle_mono (p : ℝ) : Monotone (beltAngle p) := by
  intro x y h
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (arctan_strictMono.monotone h) pi_pos.le)

lemma beltAngle_zero (p : ℝ) : beltAngle p 0 = p + 1/2 := by simp [beltAngle]

lemma turnIm_beltAngle (p t : ℝ) (z : ℂ) :
    turnIm (beltAngle p t) z =
      cos (arctan t) * (-turnRe p z - t * turnIm p z) := by
  rw [turnIm_change _ (p+1/2),
    show π * (p+1/2 - beltAngle p t) = -(arctan t) by
      rw [beltAngle, ← sub_sub, sub_self, zero_sub, mul_neg,
        mul_div_cancel₀ _ pi_pos.ne'],
    turnIm_add_half, turnRe_add_half, sin_neg, cos_neg]
  have h : sin (arctan t) = t * cos (arctan t) :=
    (div_eq_iff (cos_arctan_pos _).ne').mp (by rw [← tan_eq_sin_div_cos, tan_arctan])
  rw [h]
  ring

variable {C : TriCat.{0}} (P : Price C)

private lemma hi_deg (p t : ℝ) (X : P.heart p)
    (h : (P.belt p).hi t X) : t * P.sine p X ≤ (P.belt p).deg X := by
  have hi : P.Icc (beltAngle p t) (beltAngle p t + 1) X.1 :=
    ⟨h, P.low_mono X.2.2 (by linarith [(beltAngle_range p t).1])⟩
  have e := P.turnIm_nonneg_closed hi
  rw [turnIm_beltAngle] at e
  rw [P.sine_apply]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e (cos_arctan_pos t))

private lemma lo_deg (p t : ℝ) (X : P.heart p)
    (h : (P.belt p).lo t X) : (P.belt p).deg X ≤ t * P.sine p X := by
  have hi : P.Icc (beltAngle p t - 1) (beltAngle p t) X.1 :=
    ⟨fun _ hl => P.high_ge X.2.1 (by linarith [(beltAngle_range p t).2]), h⟩
  have e := P.turnIm_nonpos_closed hi
  rw [turnIm_beltAngle, ← mul_zero (cos (arctan t))] at e
  rw [P.sine_apply]
  exact sub_nonpos.mp ((mul_le_mul_iff_right₀ (cos_arctan_pos t)).mp e)

/-- Mass on a closed quadrant. -/
lemma mass_quadrant {p : ℝ} {X : C} (h : P.Icc p (p+1/2) X) :
    P.mass X ≤ turnIm p (P.Z X) + turnRe p (P.Z X) := by
  have i : P.Icc (p+1/4 - 1/4) (p+1/4 + 1/4) X := by
    rw [add_sub_cancel_right, show p+1/4 + 1/4 = p+1/2 by ring]
    exact h
  have u := P.cos_mul_mass_le (by norm_num) i
  rw [turnRe_change _ p,
    show π * (p - (p+1/4)) = -(π/4) by ring,
    mul_one_div, sin_neg, cos_neg, sin_pi_div_four, cos_pi_div_four] at u
  apply (mul_le_mul_iff_right₀ (show 0 < √2 / 2 by positivity)).mp
  linarith

lemma belt_valid (p : ℝ) : (P.belt p).Valid (P.sine p) where
  adds := by
    intro X Y Z f g h
    change -turnRe p (P.Z Y.1) = -turnRe p (P.Z X.1) + -turnRe p (P.Z Z.1)
    rw [P.add (Cuts.shortExact_iff.mp h).ext, turnRe_add, neg_add]
  mass_iso e := P.mass_iso e.unheart
  rank_le X := by
    rw [P.sine_apply]
    exact (le_abs_self _).trans ((abs_turnIm_le ..).trans (P.norm_Z_le_mass X.1))
  deg_le X := by
    change |-turnRe p (P.Z X.1)| ≤ _
    rw [abs_neg]
    exact (abs_turnRe_le ..).trans (P.norm_Z_le_mass X.1)
  hi_mono h hst := fun _ hl => h (hl.trans_le (beltAngle_mono p hst))
  lo_mono h hst := P.low_mono h (beltAngle_mono p hst)
  hi_epi := by
    intro t X Y f hf h u hu
    have i : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
    exact P.high_right (Cuts.shortExact_iff.mp i).ext (h hu) f.ker.obj.2.1
      (hu.trans (beltAngle_range p t).2).le
  lo_monoMap := by
    intro t X Y f hf h
    have i : ShortExactA f f.range.proj := ⟨hf, f.exact_range, f.range.proj_epic⟩
    exact P.low_left (Cuts.shortExact_iff.mp i).ext h f.range.quot.2.2
      (by linarith [(beltAngle_range p t).1])
  hi_deg := hi_deg P p _ _
  lo_deg := lo_deg P p _ _
  hi_mass := by
    intro X h
    change P.Ge (beltAngle p 0) X.1 at h
    rw [beltAngle_zero] at h
    have i : P.Icc (p+1/2) (p+1/2+1/2) X.1 :=
      ⟨h, P.low_mono X.2.2 (by linarith)⟩
    have m := P.mass_quadrant i
    rw [turnRe_add_half, turnIm_add_half, add_comm (-turnRe _ _)] at m
    rw [P.sine_apply]
    exact m
  lo_mass := by
    intro X h
    change P.Low (beltAngle p 0) X.1 at h
    rw [beltAngle_zero] at h
    rw [P.sine_apply]
    change P.mass X.1 ≤ _ - -turnRe p (P.Z X.1)
    rw [sub_neg_eq_add]
    exact P.mass_quadrant ⟨P.high_ge X.2.1, h⟩
  mass_zero := P.mass_of_isZero (isZero_zero _)
  hi_zero _ := P.high_ge (P.high_zero _ (isZero_zero _))
  lo_zero _ := P.low_zero _ (isZero_zero _)
  mass_bip X Y := P.mass_biprod X.1 Y.1
  hi_bip := by
    intro _ X Y h k
    exact P.ge_ext (C.biprod_tri X.1 Y.1).ext h k
  lo_bip := by
    intro _ X Y h k
    exact P.low_ext (C.biprod_tri X.1 Y.1).ext h k
  cut t X := by
    have c := P.cut (beltAngle p t) X.1
    obtain ⟨f,g,h⟩ := c.ext
    exact ⟨⟨_, X.2.upper _⟩, ⟨_, X.2.lower _⟩, .heart f, .heart g,
      Cuts.shortExact_iff.mpr h, P.high_ge c.high, c.low, P.mass_split c⟩

/-- Total mass of kernel and cokernel controlled via the cone. -/
lemma belt_mass_ker_coker (p : ℝ) {X Y : P.heart p} (f : Mor X Y) :
    P.mass f.ker.obj.1 + P.mass f.range.quot.1 ≤ P.mass X.1 + P.mass Y.1 := by
  have i := Cuts.shortExact_iff.mp f.short_factor
  have j := Cuts.shortExact_iff.mp f.range.short
  obtain ⟨H,s⟩ := C.exists_susp f.ker.obj.1
  obtain ⟨_,k⟩ := i.rot s
  obtain ⟨Z,_,t⟩ := C.cone (f.factor.unheart ≫ f.range.incl.unheart)
  have h : P.IsCut (p+1) H Z f.range.quot.1 :=
    ⟨(P.high_susp s).mpr f.ker.obj.2.1, f.range.quot.2.2, k.oct_ext j t⟩
  rw [← P.mass_susp s, ← P.mass_split h]
  exact P.mass_triangle_right t.ext

lemma belt_tame (p : ℝ) : (P.belt p).Tame where
  ker f := (le_add_of_nonneg_right (P.mass_nonneg _)).trans (P.belt_mass_ker_coker p f)
  coker f := (le_add_of_nonneg_left (P.mass_nonneg _)).trans (P.belt_mass_ker_coker p f)

lemma belt_scales {C' : TriCat.{0}} (P' : Price C') (p : ℝ)
    (F : AF (P.heart p) (P'.heart p)) (r : ℝ)
    (z : ∀ X, P'.Z (F X).1 = (r : ℂ) * P.Z X.1)
    (m : ∀ X, P'.mass (F X).1 ≤ r * P.mass X.1)
    (ge : ∀ ⦃a X⦄, P.Ge a X.1 → P'.Ge a (F X).1)
    (lo : ∀ ⦃a X⦄, P.Low a X.1 → P'.Low a (F X).1) :
    (P.belt p).Scales (P'.belt p) F r where
  deg X := by
    change -turnRe p (P'.Z (F X).1) = r * -turnRe p (P.Z X.1)
    rw [z, turnRe_ofReal_mul, mul_neg]
  mass_le := m
  hi h := ge h
  lo h := lo h

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Fock.Reel.Projects

variable {E : Ac.{0}} {S : TriCat.{0}}
  {A : Reel E S} {r : E → ℝ} {P : Price S}

lemma belt_scales (h : A.Projects P r) (p) (e) :
    (P.belt p).Scales (P.belt p) ((A.heart P h.toPreserves p).left e) (r e) :=
  P.belt_scales _ _ _ _ (fun X => h.charge e X.1)
    (fun X => (h.mass e X.1).le)
    (fun _ _ a _ b => h.high e (a b))
    (fun _ _ a => h.low e a)

lemma sine_heart (h : A.Projects P r) (p e X) :
    P.sine p (A.heart P h.toPreserves p e X) = r e * P.sine p X := by
  rw [P.sine_apply, P.sine_apply]
  change turnIm p (P.Z (A e X.1)) = _
  rw [h.charge, turnIm_ofReal_mul]

end OAI.NumberTheory.Langlands.Fock.Reel.Projects
