module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi

/-!

# Integer balls

Lattice simultaneously fills the denominator tests and is discrete at radius
strictly less than one. Exact capacity and a convenient upper bound,
and lifting modulo a prime power.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real
open scoped ENNReal

lemma scale_ball {P : Probe.{0}} (X : Ban ℝ P) {U : P.C} {x : X.obj U} (n : ℕ)
    {s} (h : X.ball s x) : X.ball (n*s) (n • x) := by
  simpa [Scalars.natCast] using X.gauge.scalar_mem n h

lemma scale_ball_iff {P : Probe.{0}} (X : Ban ℝ P) {U : P.C} {x : X.obj U} {n : ℕ}
    (hn : 0 < n) {s} : X.ball (n*s) (n • x) ↔ X.ball s x := by
  refine ⟨fun h => ?_,scale_ball X n⟩
  have e : X.scalar n x = n • x := by simp [Scalars.natCast]
  rw [← e] at h
  have hs := X.gauge.scalar_mem (n:ℝ)⁻¹ h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← RAb.comp_apply, ← Scalars.mul, inv_mul_cancel₀ hn'] at hs
  simpa [inv_mul_cancel_left₀ hn'] using hs

variable {r : Realization} {p : Nat.Primes} {i : Type} [Finite i]
  {U : r.sat.C} {x y : Q r i U} {s t : ℝ}

def ball (r : Realization) (i : Type) [Finite i] (s : ℝ) : (Q r i).Part :=
  box r i ⊓ ((B r i).ball s).preimage (ar r i)

lemma ball_iff : ball r i s x ↔ box r i x ∧ (B r i).ball s (ar r i x) := .rfl

lemma ball_mono (h : s ≤ t) : ball r i s ≤ ball r i t :=
  inf_le_inf_left _ (Part.preimage_mono _ ((B r i).gauge.ball_mono h))

lemma ball_add (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ball r i s x) (hy : ball r i t y) :
    ball r i (s+t) (x+y) := by
  rw [ball_iff,PreAb.Hom.app_add]
  exact ⟨box_group.add hx.1 hy.1,(B r i).gauge.add_mem hs ht hx.2 hy.2⟩

lemma ball_sub (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ball r i s x) (hy : ball r i t y) :
    ball r i (s+t) (x-y) := by
  rw [ball_iff,PreAb.Hom.app_sub]
  exact ⟨box_group.sub hx.1 hy.1,(B r i).gauge.sub_mem hs ht hx.2 hy.2⟩

lemma ball_nsmul (n : ℕ) (hx : ball r i s x) : ball r i (n*s) (n • x) := by
  rw [ball_iff,PreAb.Hom.app_nsmul]
  exact ⟨(box_group.subgroup _).nsmul_mem hx.1 n,scale_ball _ n hx.2⟩

lemma ball_into_iff (v : D r i U) :
    ball r i s (into r i v) ↔ ∀ a, r.W.arch.ball s (r.W.incl (v a)) := by
  rw [ball_iff,and_iff_right (box_into _),← RAb.comp_apply,ar_into]
  rfl

lemma ball_discrete (hx : ball r i s x) (hs : s < 1) : x = 0 := by
  obtain ⟨v,rfl⟩ := (box_iff _).mp hx.1
  suffices v = 0 by simp [this]
  funext a
  exact (r.V_discrete .base hs).le (x := v a) ((ball_into_iff _).mp hx a)

lemma ball_depth (hx : ball r i s x) {n : ℕ} (hd : depth r p i n (ad r p i x))
    (lt : s < (p.val : ℝ) ^ n) : x = 0 := by
  obtain ⟨z,hz,rfl⟩ := depth_box hx.1 hd
  have hn := pow_pos p.2.pos n
  have az : ball r i (s / (p.val ^ n : ℕ)) z := by
    rw [ball_iff,and_iff_right hz,← scale_ball_iff _ hn, mul_div_cancel₀ s (by positivity),
      ← PreAb.Hom.app_nsmul]
    exact hx.2
  rw [ball_discrete az ((div_lt_one (by positivity)).mpr (by exact_mod_cast lt)),smul_zero]

def digit (r : Realization) (s : ℝ) : r.W.disc.Part :=
  (r.W.arch.ball s).preimage r.W.incl

lemma digit_h (s : ℝ) : h (digit r s) ⊥ = ENNReal.ofReal (log (⌊s⌋₊ + 1)) := by
  change h (((r.V .base).arch.ball s).preimage (r.V .base).incl) 0 = _
  rw [← h_image_zero _ (r.embed .base (.of ℤ ℤ)),r.V_ibox,
    ← Part.bot_eq_zero,(r.field_width .base).h_ibox,r.vol_base,one_mul]

lemma ball_image (s : ℝ) :
    ball r i s = (Part.pi fun _ => digit r s).image (into r i) := by
  apply le_antisymm
  · intro U x hx
    obtain ⟨v,rfl⟩ := (box_iff _).mp hx.1
    exact Part.mem_image _ (show (Part.pi fun _ => digit r s) v by
      rw [Part.pi_apply]
      exact (ball_into_iff _).mp hx)
  · rw [Part.image_le_iff_le_preimage]
    intro U v hv
    rw [Part.pi_apply] at hv
    exact (ball_into_iff _).mpr hv

lemma ball_h {i : Type} [Fintype i] (s : ℝ) :
    h (ball r i s) 0 = ENNReal.ofReal (Fintype.card i * log (⌊s⌋₊ + 1)) := by
  rw [ball_image,h_image_zero,← Part.bot_eq_zero,← Part.pi_bot,h_pi_finite]
  simp [digit_h,ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma h_ball {i : Type} [Fintype i] (s : ℝ) (hs : 1 ≤ s) :
    h (ball r i s) 0 ≤ ENNReal.ofReal (Fintype.card i * (Real.log s + Real.log 2)) := by
  rw [ball_h,← log_mul (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  linarith [Nat.floor_le (by linarith : 0 ≤ s)]

lemma round_arch (x : (B r i).obj U) :
    Loc (fun a => ∃ z, box r i z ∧ (B r i).ball 1 (((B r i).obj).res a x - ar r i z)) := by
  have t (b : i) :
      Loc (fun a => ∃ z, r.W.arch.ball 1 (r.W.arch.obj.res a (x b) - r.W.incl z)) := by
    refine ((Part.add_apply ..).mp (r.V_round .base (Part.top_apply (x b)))).mono ?_
    rintro _ a ⟨v,w,hv,hw,e⟩
    obtain ⟨z,_,rfl⟩ := (Part.image_apply_of_mono ..).mp hv
    refine ⟨z,?_⟩
    rw [← e,add_sub_cancel_left]
    exact hw
  refine (Loc.all t).mono ?_
  intro V a h
  choose z hz using h
  refine ⟨_,box_into z, ?_⟩
  rw [← RAb.comp_apply,ar_into]
  exact hz

lemma round_scaled (x : (B r i).obj U) {n : ℕ} (hn : 0 < n) :
    Loc (fun a => ∃ z, box r i z ∧ (B r i).ball n (((B r i).obj).res a x - n • ar r i z)) := by
  refine (round_arch ((B r i).scalar (n:ℝ)⁻¹ x)).mono ?_
  rintro V a ⟨z,hz,h⟩
  refine ⟨_,hz,?_⟩
  rw [PreAb.Hom.natural] at h
  have t := (B r i).gauge.scalar_mem n h
  rw [PreAb.Hom.app_sub,← RAb.comp_apply, ← Scalars.mul, mul_inv_cancel₀ (by positivity)] at t
  simpa [Scalars.natCast] using t

lemma fills_aux (n : ℕ) :
    (box r i).image (ad r p i) ≤
      (ball r i ((p.val : ℝ)^n)).image (ad r p i) + depth r p i n := by
  rw [Part.image_le_iff_le_preimage]
  intro U x hx
  rw [Part.preimage_apply, Part.add_apply]
  refine (round_scaled (ar r i x) (pow_pos p.2.pos n)).mono ?_
  rintro V a ⟨z,hz,h⟩
  have k : ball r i ((p.val : ℝ)^n) ((Q r i).res a x - p.val ^ n • z) := by
    rw [ball_iff,PreAb.Hom.app_sub,PreAb.Hom.app_nsmul,← PreAb.Hom.natural, ← Nat.cast_pow]
    exact ⟨box_group.sub ((box r i).res a hx) ((box_group.subgroup _).nsmul_mem hz _),h⟩
  refine ⟨_,_,Part.mem_image _ k,
    (depth_add n 0).mpr (box_depth (p := p) hz),?_⟩
  rw [PreAb.Hom.app_sub,PreAb.Hom.app_nsmul, PreAb.Hom.natural, sub_add_cancel]

lemma fills (n : ℕ) :
    depth r p i 0 ≤ (ball r i ((p.val : ℝ)^n)).image (ad r p i) + depth r p i n := by
  exact (ad_dense n).trans
    ((add_le_add (fills_aux n) (le_refl _)).trans_eq (by rw [add_assoc,(depth_group ..).add_self]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
