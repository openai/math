module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Proof

/-!
Special value and theta colors.
Two families F and P; invariance and lowering.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Tone

open Function.Periodic CongruenceSubgroup

def mica : ℂ := -Complex.I / Real.sqrt 7
def micaScale : ℂ := π / Real.sqrt 7

lemma micaScale_real : conj micaScale = micaScale := by simp [micaScale]

lemma micaScale_ne : micaScale ≠ 0 := div_ne_zero
  (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr (by positivity))

def tone : Color → ℍ → ℂ
  | none => theta
  | some b => fun z => mica * theta (nbr (some b) z)

def treble : Color → ℍ → ℂ
  | none => thetaOdd
  | some b => fun z => mica * thetaOdd (nbr (some b) z)

lemma theta_period : Period 1 theta := theta_qseries.period one_ne_zero

lemma theta_gap {z w : ℍ} (j : ℤ) (h : (z:ℂ) = j + (w:ℂ)) : theta z = theta w := by
  convert theta_period.int_mul j w using 2
  apply UpperHalfPlane.ext
  simp [h]

lemma treble_tone (r : Color) (z : ℍ) :
    treble r z = (tone r z - tone r ((7/2:ℝ)+ᵥz)) / 2 := by
  cases r with
  | none =>
    rw [treble, tone, thetaOdd, theta_gap (w := (1/2:ℝ)+ᵥz) 3 (z := (7/2:ℝ)+ᵥz)]
    simp; ring
  | some b =>
    have h : nbr (some b) ((7/2:ℝ)+ᵥz) = (1/2:ℝ)+ᵥnbr (some b) z := by
      apply UpperHalfPlane.ext
      rw [nbr_some,coe_vadd,coe_vadd,nbr_some]
      push_cast; ring
    simp only [treble,tone,h,thetaOdd]
    ring

lemma eisen_zero (r : Color) (z : ℍ) :
    eisen r 0 z = micaScale * tone r z := by
  have hq : (Real.sqrt 7:ℂ)^2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  cases r with
  | none =>
    let w := nbr (p := 7) (some 0) (flipZ • z)
    have hw : (w:ℂ) = -1 / (7 * (z:ℂ)) := by
      rw [nbr_some,ZMod.val_zero,coe_flip]
      push_cast
      ring
    rw [eisen,prism,tone,factor_flip,central_zero _ w,theta_inversion hw,micaScale]
    · have hz : (z:ℂ) ≠ 0 := z.ne_zero
      field_simp
      grind [Complex.I_sq]
    · rw [coe_flip,hw]; ring
  | some b =>
    rw [eisen,prism,tone,factor_pass,central_zero _ (nbr (some b) z),micaScale,mica]
    · field_simp
      rw [hq]
      ring
    · rw [act_pass,coe_vadd,nbr_some]
      push_cast
      ring

/-- Treble-colored combination. -/
def crest (u : RowZ) (z : ℍ) := ∑ r, treble r z * shade u r

lemma crest_axis (d : ℤ) (z : ℍ) : crest ![0,d] z = thetaOdd z * X d := by
  simp [crest,shade_axis,mul_ite,treble]

lemma crest_wash (u : RowZ) (z : ℍ) :
    micaScale * crest u z = (wash u 0 z - wash u 0 ((7/2:ℝ)+ᵥz)) / 2 := by
  rw [crest, wash, wash, ← Finset.sum_sub_distrib, Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [treble_tone,eisen_zero,eisen_zero]; ring

lemma crest_move {g : GroupZ} (hg : g ∈ Gamma0 16) (u : RowZ) (z : ℍ) :
    crest u (g • z) = crest (move g u) z * factor g z := by
  obtain ⟨d,-,e,h⟩ := half_slash (by decide) hg
  have w : wash (move d u) = wash (move g u) := by
    unfold wash
    rw [shade_move e]
  have dsw : wash u 0 ∣[(1:ℤ)] d = wash (move g u) 0 :=
    (slash_k_iff ..).mpr (fun x => by rw [wash_move d u sound_zero, w, zpow_one])
  have t := (slash_k_iff ..).mp (h 1 (wash u 0)) z
  simp only [dsw, zpow_one] at t
  apply mul_left_cancel₀ micaScale_ne
  rw [← mul_assoc,crest_wash,crest_wash,wash_move g u sound_zero,t]
  ring

lemma mica_norm : mica * conj mica = 7⁻¹ := by
  have hq : (Real.sqrt 7:ℂ)^2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  simp [mica,div_mul_div_comm,← sq,hq]

private lemma tone_tint (b : F7) (z : ℍ) :
    tone (tint (some b)) (stretch z) = mica * theta (stretch (nbr (some b) z)) := by
  let b' := 32 * b
  have hd : (7:ℤ) ∣ b'.val - 32 * (b.val:ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by simp [b'])
  obtain ⟨j,hj⟩ := hd
  change mica * theta (nbr (some b') (stretch z)) = _
  congr 1
  apply theta_gap j
  rw [nbr_some, coe_stretch,coe_stretch,nbr_some]
  have e := congrArg (Int.cast : ℤ → ℂ) hj
  push_cast at e
  linear_combination e / 7

lemma mica_diag (z : ℍ) :
    z.im * ∑ r, treble r z * conj (north r 0 z) = 2 * micaScale * diag z := by
  have nv (r : Color) : conj (north r 0 z) = micaScale * conj (tone (tint r) (stretch z)) := by
    rw [north,neg_zero,Complex.cpow_zero,one_mul,eisen_zero,map_mul,micaScale_real]
  have nn : treble none z * conj (north none 0 z) = micaScale * weave z := by
    rw [nv,mul_left_comm]; rfl
  have ns (b : F7) : treble (some b) z * conj (north (some b) 0 z) =
      (micaScale / 7) * weave (nbr (some b) z) := by
    rw [nv,tone_tint,map_mul,treble, weave, div_eq_mul_inv, ← mica_norm]
    ring
  rw [Fintype.sum_option,diag,nn]
  simp_rw [ns]
  rw [← Finset.mul_sum]
  ring

/-! ## Expansions -/

def strobe (n : ℕ) := if Even n then 0 else normCount n

@[simp] lemma strobe_zero : strobe 0 = 0 := _root_.ite_eq_left (by simp)

lemma strobe_growth : PolyGrowth strobe := by
  apply Poly.of_le' normCount_growth
  intro n
  rw [abs_norm,strobe]
  split
  · simp
  · exact le_rfl

lemma odd_series : QSeries 1 thetaOdd strobe := by
  have q : qParam 1 ((1/2:ℝ):ℂ) = -1 := by
    rw [qParam, ← Complex.exp_pi_mul_I]
    push_cast
    congr 1
    ring
  intro z
  refine (((theta_qseries z).sub (theta_qseries.shift (1/2) z)).div_const 2).congr_fun
    (fun n => ?_)
  rw [q,strobe]
  split
  · rename_i h
    simp [h.neg_one_pow]
  · rename_i h
    simp only [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

lemma odd_period : Period 1 thetaOdd := odd_series.period one_ne_zero

lemma odd_control : Controlled thetaOdd := odd_series.controlled zero_lt_one strobe_growth

def trebleCoeff : Color → ℕ → ℂ
  | none,n => if 7 ∣ n then strobe (n/7) else 0
  | some b,n => mica * strobe n * qParam 7 b.val ^ n

lemma treble_series (r : Color) : QSeries 7 (treble r) (trebleCoeff r) := by
  cases r with
  | none => simpa using! odd_series.widen (d := 7) (by decide)
  | some b =>
    intro z
    have q : qParam 1 (nbr (some b) z) = qParam 7 b.val * qParam 7 z := by
      rw [← qParam_add,qParam,qParam,nbr_some]
      congr 1
      push_cast
      ring
    refine ((odd_series _).mul_left mica).congr_fun (fun n => ?_)
    rw [q,mul_pow,trebleCoeff]
    ring

lemma treble_calm (r : Color) : Calm (fun _ => treble r) := by
  cases r with
  | none => exact Calm.control odd_control
  | some b => exact (Calm.const _).mul ((Calm.control odd_control).whirl _)

lemma treble_draws (r : Color) : Draws (treble r) (fun _ => 0) :=
  Draws.hol ((treble_series r).holo (by norm_num))

end Tone

section Bands

open CongruenceSubgroup

def chord (v : Color → ℂ → ℍ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  ∑ r, treble r z * v r s z

lemma chord_calm {v} (h : ∀ r, Calm (v r)) : Calm (chord v) :=
  Calm.sum (fun r => (treble_calm r).mul (h r)) _

def south (r : Color) (s : ℂ) (z : ℍ) : ℂ :=
  z.im * conj (north r (conj s) z)

def F := chord north

def P := chord south

lemma south_calm (r : Color) : Calm (south r) := Calm.im.mul (north_calm r).mirror

lemma south_period (r : Color) {s : ℂ} (hs : s ∈ sound) : Period (7/32) (south r s) := by
  intro z
  rw [south,south,north_period _ (sound_conj hs)]
  simp

lemma F_calm : Calm F := chord_calm north_calm

lemma P_calm : Calm P := chord_calm south_calm

lemma P_eq (s : ℂ) (z : ℍ) :
    P s z = z.im * ∑ r, treble r z * conj (north r (conj s) z) := by
  rw [Finset.mul_sum,P,chord]
  exact Finset.sum_congr rfl (fun r _ => mul_left_comm ..)

lemma P_zero (z : ℍ) : P 0 z = 2 * micaScale * diag z := by
  rw [P_eq,map_zero,mica_diag]

variable {s : ℂ}

lemma F_draws (hs : s ∈ high) : Draws (F s) (fun z => s * P s z / (z.im : ℂ)^2) := by
  refine (Draws.sum (s := Finset.univ) (fun r _ => (treble_draws r).mul (north_draws r hs))).adjust (fun z => ?_)
  rw [P,chord,Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [south,zero_mul,zero_add]
  have := cast_t z
  field_simp

lemma F_sum (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Low => crest u.val z * K u.val s z) (2 * F s z) :=
  blend_sum (fun r => north_sum r hs z) _

lemma P_sum (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Low => z.im * (crest u.val z * conj (K u.val (conj s) z))) (2 * P s z) := by
  rw [P_eq,mul_left_comm]
  exact (blend_sum (fun r => north_sum_conj r hs z) _).mul_left _

/-! ## Invariance -/

lemma level_move {g : GroupZ} (hg : g ∈ grp) {u : RowZ} (hu : 32 ∣ u 0) :
    32 ∣ move g u 0 := by
  rw [move_eq]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right (gamma0_iff.mp hg) _)

lemma mezzo : grp ≤ Gamma0 16 := fun _ hg =>
  gamma0_iff.mpr (dvd_trans (by norm_num) (gamma0_iff.mp hg))

def moveLow {g : GroupZ} (hg : g ∈ grp) : Equiv.Perm Low :=
  (move g).subtypeEquiv (fun u => ⟨level_move hg,fun h => by
    simpa [← unmove] using level_move (grp.inv_mem hg) h⟩)

lemma form_invariant {ι : Type*} {w : ι → RowZ} {f : ℍ → ℂ}
    (hf : ∀ z, HasSum (fun i => crest (w i) z * K (w i) s z) (2 * f z))
    {g : GroupZ} (hg : g ∈ Gamma0 16)
    (e : Equiv.Perm ι) (he : ∀ i, w (e i) = move g (w i))
    (z : ℍ) :
    f (g • z) = f z * factor g z ^ 2 := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← mul_assoc]
  refine (hf _).unique (((e.hasSum_iff.mpr (hf _)).mul_right _).congr_fun (fun i => ?_))
  rw [crest_move hg, K_move, Function.comp_apply,he]
  ring

lemma F_invariant (hs : s ∈ sound) : Invariant grp 2 (F s) := by
  intro g hg
  rw [slash_two_iff]
  intro z
  exact roll _ _ (F_calm.analytic _) ((F_calm.mul (Calm.const (factor g z ^ 2))).analytic z)
    (fun _ ht => form_invariant (F_sum ht) (mezzo hg) (moveLow hg) (fun _ => rfl) z) hs

lemma P_invariant (hs : s ∈ sound) : Invariant grp 0 (P s) := by
  rw [invariant_zero_iff]
  intro g hg z
  refine roll _ _ (P_calm.analytic _) (P_calm.analytic _) (fun t ht => ?_) hs
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  refine (P_sum ht _).unique (((moveLow hg).hasSum_iff.mpr (P_sum ht z)).congr_fun (fun u => ?_))
  have e : (moveLow hg u).val = move g u.val := rfl
  rw [Function.comp_apply,e,im_smul_c,crest_move (mezzo hg),K_move,map_mul]
  have ha := factor_ne g z
  have hb : conj (factor g z) ≠ 0 := by simpa using ha
  field_simp

/-! ## Parity correction -/

def dull (u : Low) := Even (u.val 1)

abbrev Dark := {u : Low // dull u}
abbrev Bright := {u : Low // ¬ dull u}

def bleed (s : ℂ) (z : ℍ) : ℂ :=
  (∑ r, treble r z * fieldSum (fun i : Dark => i.val.val) r s z) / 2

private lemma inj : Function.Injective (fun i : Dark => i.val.val) :=
  Subtype.val_injective.comp Subtype.val_injective

lemma bleed_cont (hs : s ∈ high) : Continuous (bleed s) :=
  (continuous_finsetSum _ (fun r _ => (treble_draws r).continuous.mul
    (field_draws inj r hs).continuous)).div_const _

lemma bleed_sum (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Dark => crest u.val.val z * K u.val.val s z) (2 * bleed s z) := by
  rw [bleed,mul_div_cancel₀ _ (by norm_num)]
  unfold crest
  simp only [Finset.sum_mul,mul_assoc]
  refine hasSum_sum (fun r _ => HasSum.mul_left _ ?_)
  exact ((north_sum r hs z).summable.subtype dull).hasSum

lemma bright_sum (hs : s ∈ high) (z : ℍ) :
    HasSum (fun u : Bright => crest u.val.val z * K u.val.val s z)
      (2 * (F s z - bleed s z)) := by
  have h := ((F_sum hs z).summable.subtype (fun u => ¬ dull u)).hasSum
  rw [mul_sub, (F_sum hs z).unique (HasSum.add_compl (s := {u | dull u}) (bleed_sum hs z) h), add_sub_cancel_left]
  exact h

private lemma dark_move {g : GroupZ} (hg : g ∈ Gamma0 16) (u : Dark) :
    32 ∣ move g u.val.val 0 ∧ Even (move g u.val.val 1) := by
  have hc := gamma0_iff.mp hg
  have h₀ := u.val.property
  have h₁ := even_iff_two_dvd.mp u.property
  rw [move_eq, move_eq, even_iff_two_dvd]
  exact ⟨dvd_add (dvd_mul_of_dvd_left h₀ _) (mul_dvd_mul h₁ hc),
    dvd_add (dvd_mul_of_dvd_left (dvd_trans (by norm_num) h₀) _) (dvd_mul_of_dvd_left h₁ _)⟩

private def darkGo {g : GroupZ} (hg : g ∈ Gamma0 16) (u : Dark) : Dark :=
  ⟨⟨_,(dark_move hg u).1⟩,(dark_move hg u).2⟩

private def moveDark {g : GroupZ} (hg : g ∈ Gamma0 16) : Equiv.Perm Dark where
  toFun := darkGo hg
  invFun := darkGo ((Gamma0 16).inv_mem hg)
  left_inv u := inj ((move g).symm_apply_apply u.val.val)
  right_inv u := inj ((move g).apply_symm_apply u.val.val)

lemma bleed_move (hs : s ∈ high) {g : GroupZ} (hg : g ∈ Gamma0 16) (z : ℍ) :
    bleed s (g • z) = bleed s z * factor g z ^ 2 :=
  form_invariant (bleed_sum hs) hg (moveDark hg) (fun _ => rfl) z

end Bands

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
