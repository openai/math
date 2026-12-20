module

public import OAI.NumberTheory.BSD.AG.Jet.Order
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs
public import OAI.NumberTheory.BSD.AG.Metric.LeadAPI
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Metric.Norm

import OAI.NumberTheory.BSD.AG.Metric.Sq
import OAI.NumberTheory.BSD.AG.Jet.MatCost
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.C04.B.Complete.Roots

/-!
# Building the jet matrix: the leading term estimate

Take a section vanishing up to order d at P. Multiply its values at
P+z and P−z and use square isometry; we get a section of double
degree with an estimate costing the inverse metric on the square
of the original fiber at P. Its leading coefficient (degree 2d) at
zero recovers precisely the square (up to sign).

This reduces the required local estimate to division by a power of
the canonical section. All steps are in raw line frames.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Jet

open RankCircuits RankCircuits.EC ShaFiniteness Curve
open PowerSeries Real

variable {E : Geo} {n : ℕ} {P : Pt}

private abbrev baseC (E : Geo) := Curve.over E (Spec ℂ)
private abbrev twist (E : Geo) (n : ℕ) := n • θOver E (Spec ℂ)

/-! ## Attained orders -/

private theorem attain (E : Geo) (P : Pt) (j : ℕ) (hj : j < n) :
    ∃ f : Sects E 1 n, unaryOrder E n P f = j ∨ (j+1=n ∧ unaryOrder E n P f = n) := by
  rcases lt_or_eq_of_le (show j+1 ≤ n from hj) with h|h
  · obtain ⟨f,hf⟩ := exists_unaryOrder E P h
    exact ⟨f, .inl hf⟩
  obtain ⟨f,hf⟩ := exists_with_unaryRoots (n := n) E
    (s := -(j • P) ::ₘ Multiset.replicate j P)
    (by simpa) (by simp)
  refine ⟨f, ?_⟩
  classical
  rw [hf.order, Multiset.count_cons, Multiset.count_replicate, ite_eq_left rfl]
  split
  · exact .inr ⟨h, by rw [h]⟩
  · exact .inl rfl

/-! ## Lift from analytic to AG sections -/

section lift
variable [ToSFAPI]

private def up (f : Sects E 1 n) : Val (baseC E) :=
  (ToSFAPI.complex f.property).choose

private theorem up_section (f : Sects E 1 n) : (twist E n).Section (up f) :=
  (ToSFAPI.complex f.property).choose_spec.1

private theorem to_up (f : Sects E 1 n) : toSF E ℂ (up f) = f :=
  (ToSFAPI.complex f.property).choose_spec.2

private theorem unique (f : Sects E 1 n) (s : Val (baseC E))
    (hs : (twist E n).Section s) (h : toSF E ℂ s = f) : s = up f :=
  ToSFAPI.inj (algebraMap ℂ ℂ).injective hs (up_section f) (h.trans (to_up f).symm)

private def upLin (E : Geo) (n : ℕ) : Sects E 1 n →ₗ[ℂ] Val (baseC E) where
  toFun := up
  map_add' f g := by
    refine (unique (f+g) _ ((up_section f).add (up_section g)) ?_).symm
    rw [map_add, to_up, to_up]
    rfl
  map_smul' c f := by
    refine (unique (c • f) _ ((up_section f).smul c) ?_).symm
    rw [map_smul, to_up]
    rfl

private def lead (E : Geo) (n : ℕ) (P : Pt) (d : ℕ) :
    Sects E 1 n →ₗ[ℂ] ℂ :=
  (coeff d).comp ((series (ofPt E P)).toLinearMap.comp (upLin E n))

private theorem lead_apply (f : Sects E 1 n) (P : Pt) (d : ℕ) :
    lead E n P d f = coeff d (series (ofPt E P) (up f)) := rfl

variable [PtAPI] [CoordAPI] [UnaryBasisAPI]

private theorem lead_mem {F : Amb} (hP : P ∈ Defined E F) [NeZero n]
    (d : ℕ) (i : Fin n) :
    lead E n P d (unaryBasis E n i) ∈ F := by
  let f := unaryBasis E n i
  obtain ⟨s,hs,h⟩ := (ToSFAPI.cov F f.property).mp (fun g _ => UnaryBasisAPI.cov E n i g)
  let iota := algebraMap F ℂ
  have ht := hs.pull (baseMap E iota)
  rw [Line.nsmul_pull] at ht
  have ht' := unique f _ ht h
  let p := ofPtAt E F P
  have hp : (Curve E).map iota p = ofPt E P := test_ofPtAt hP
  have he := series_local (S := LR.of ℂ) ((normalized_θOver _ _).nsmul n) hs p iota
  rw [hp, ht'] at he
  change lead E n P d f ∈ F
  rw [lead_apply, he, coeff_map]
  exact Subtype.property _

end lift

/-! ## The estimate at the origin -/

/-- The input estimate, with indices split and logarithmic cost abbreviated. -/
private def LeadHyp (E : Geo) (c : ℝ) : Prop :=
  ∀ (j m : ℕ) (w : World) (f : Pt → ℂ), f ∈ Sects E 1 m →
    w.v (f 0) ≤ w.loss (exp (c * logBall (j + (m : ℝ)) j)) *
      supS E (j+m) w (sigmaS^j * f)

private theorem leadHyp [LeadBound] (E : Geo) : ∃ c : ℝ, 0 < c ∧ LeadHyp E c := by
  obtain ⟨c,hc,h⟩ := LeadBound.bound E
  refine ⟨c,hc,fun j m w f hf => ?_⟩
  rw [logBall, ← mul_assoc c]
  exact h j m w hf

private theorem origin_bound [ToSFAPI] [CoordAPI] [DivisorAPI] {c : ℝ}
    (h : LeadHyp E c) (w : World) (j : ℕ) (hj : j ≤ n)
    {s : Val (baseC E)} (hs : (twist E n).Section s)
    (hv : Vanishes (R := LR.of ℂ) 0 j s) :
    w.v (coeff j (series (R := LR.of ℂ) 0 s)) ≤ w.loss (exp (c * logBall n j)) *
      supS E n w (toSF E ℂ s) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨t,ht,rfl⟩ := (vanishes_zero_iff hs).mp hv
  change (((j+m) • θOver E (Spec ℂ)) - _).Section _ at ht
  rw [add_nsmul, add_sub_cancel_left] at ht
  rw [map_mul, map_pow, series_ZOver, coeff_self_X_pow_mul]
  rw [constantCoeff_series (R := LR.of ℂ) ((normalized_θOver _ _).nsmul _) ht]
  have he : t (atPt (R := LR.of ℂ) 0) = toSF E ℂ t 0 := by
    rw [toSF_apply, map_zero]
    rfl
  rw [he, map_mul, map_pow, ZOver, toSF_Z, Nat.cast_add]
  exact h j m w _ (ToSFAPI.sect_spec ht)

/-! ## The square trick -/

private def addP (p : Curve E (.of ℂ)) : Hom (baseC E) (baseC E) :=
  (Hom.fst _ _).pair ((test p).comp (Hom.fst _ _) + Hom.snd _ _)

private def subP (p : Curve E (.of ℂ)) : Hom (baseC E) (baseC E) :=
  (Hom.fst _ _).pair ((test p).comp (Hom.fst _ _) - Hom.snd _ _)

private def diffLine (E : Geo) (n : ℕ) (P : Pt) : Line (baseC E) :=
  twist E (2*n) -
    ((twist E n).pull (addP (ofPt E P)) + (twist E n).pull (subP (ofPt E P)))

/-- Square-isometry input, recorded in theta / metric notation. -/
private structure Square (E : Geo) (n : ℕ) (P : Pt) where
  val : Val (baseC E)
  reg : (diffLine E n P).Section val
  zero : val (atPt (R := .of ℂ) 0) = 1
  metric (w : World) (Q : Pt) :
    w.v (toSF E ℂ val Q) * green E w Q ^ (2*n) * green E w P ^ (2*n) =
      green E w (P+Q) ^ n * green E w (P-Q) ^ n

namespace Square
variable (e : Square E n P) {s : Val (baseC E)}

private def pair (e : Square E n P) (s : Val (baseC E)) : Val (baseC E) :=
  e.val * ((addP (ofPt E P)).val s * (subP (ofPt E P)).val s)

private theorem pair_reg (hs : (twist E n).Section s) :
    (twist E (2*n)).Section (e.pair s) := by
  simpa only [diffLine, sub_add_cancel] using!
    e.reg.mul ((hs.pull (addP (ofPt E P))).mul (hs.pull (subP (ofPt E P))))

private theorem pair_eval (s : Val (baseC E)) (Q : Pt) :
    toSF E ℂ (e.pair s) Q =
      toSF E ℂ e.val Q * (toSF E ℂ s (P+Q) * toSF E ℂ s (P-Q)) := by
  have h : test (ofPt E P) (R := .of ℂ) (algebraMap ℂ ℂ) = ofPt E P := test_id _
  simp only [pair, toSF_apply, Val.mul_apply, Hom.val_apply, addP, subP,
    Hom.pair_apply, Hom.add_apply, Hom.sub_apply, Hom.comp_apply,
    Hom.fst_apply, Hom.snd_apply, map_add, map_sub]
  rw [h]

private theorem pair_fee (s : Val (baseC E)) (w : World) (Q : Pt) :
    feeS E 1 (2*n) w (toSF E ℂ (e.pair s)) Q * green E w P ^ (2*n) =
      feeS E 1 n w (toSF E ℂ s) (P+Q) * feeS E 1 n w (toSF E ℂ s) (P-Q) := by
  simp only [feeS, one_smul, e.pair_eval, map_mul]
  rw [mul_mul_mul_comm (w.v (toSF E ℂ s (P+Q))), ← e.metric]
  ring

private theorem pair_bound [ToSFAPI] (hs : (twist E n).Section s) (w : World) :
    supS E (2*n) w (toSF E ℂ (e.pair s)) * green E w P ^ (2*n) ≤
      supS E n w (toSF E ℂ s) ^ 2 := by
  have hpos : 0 < green E w P ^ (2*n) := pow_pos (green_pos ..) _
  rw [← le_div_iff₀ hpos]
  apply supS_le
  intro Q
  rw [le_div_iff₀ hpos, pair_fee, pow_two]
  have h := feeS_le_supS w (ToSFAPI.sect_spec hs)
  exact mul_le_mul (h _) (h _) (feeS_nonneg ..) (supS_nonneg ..)

variable [CoordAPI] [NegAPI]

private theorem pair_series (hs : (twist E n).Section s) :
    series (R := .of ℂ) 0 (e.pair s) =
      series (R := .of ℂ) 0 e.val *
      (series (ofPt E P) s * rescale (-1) (series (ofPt E P) s)) := by
  rw [pair, map_mul, map_mul,
    ← series_minus ((normalized_θOver E (Spec ℂ)).nsmul n) hs (ofPt E P)]
  let a := arc (0 : Curve E (.of ℂ))
  change _ * (s (R := PS (.of ℂ)) (C, _ + a) * s (R := PS (.of ℂ)) (C, _ - a)) = _
  rw [show a = _ from arc_zero E (.of ℂ)]
  rfl

private theorem pair_lead (hs : (twist E n).Section s)
    {d : ℕ} (hv : Vanishes (ofPt E P) d s) :
    Vanishes (R := .of ℂ) 0 (2*d) (e.pair s) ∧
    coeff (2*d) (series (R := .of ℂ) 0 (e.pair s)) =
      (-1)^d * (coeff d (series (ofPt E P) s))^2 := by
  have hn (k : ℕ) : (twist E k).Normalized := (normalized_θOver _ _).nsmul k
  have hu : (diffLine E n P).Normalized :=
    (hn _).sub (((hn _).pull _).add ((hn _).pull _))
  have hc := (constantCoeff_series (R := .of ℂ) hu e.reg 0).trans e.zero
  let f : ℂ⟦X⟧ := series (ofPt E P) s
  have hf : PowerSeries.X ^ d ∣ f := vanishes_iff_dvd.mp hv
  have hg : PowerSeries.X ^ d ∣ rescale (-1) f := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_rescale, X_pow_dvd_iff.mp hf i hi, mul_zero]
  have hd : PowerSeries.X ^ (d+d) ∣ f * rescale (-1) f :=
    by rw [pow_add]; exact mul_dvd_mul hf hg
  rw [vanishes_iff_dvd, e.pair_series hs, two_mul]
  refine ⟨dvd_mul_of_dvd_right hd _, ?_⟩
  rw [coeff_factor hd, hc, one_mul, coeff_mul_leading hf hg, coeff_rescale]
  change _ = _ * (coeff d f)^2
  ring

include e in
private theorem bound [ToSFAPI] [DivisorAPI] {c : ℝ} (h : LeadHyp E c) (w : World)
    (hs : (twist E n).Section s) {d : ℕ} (hd : d ≤ n) (hv : Vanishes (ofPt E P) d s) :
    w.v (coeff d (series (ofPt E P) s)) * green E w P ^ n ≤
      w.loss (exp (c * logBall n d)) * supS E n w (toSF E ℂ s) := by
  obtain ⟨hv',he⟩ := e.pair_lead hs hv
  have b := origin_bound h w _ (Nat.mul_le_mul_left 2 hd) (e.pair_reg hs) hv'
  let D := w.loss (exp (c * logBall n d))
  have heD : w.loss (exp (c * logBall ↑(2*n) ↑(2*d))) = D ^ 2 := by
    push_cast
    rw [logBall_scale, mul_left_comm c, two_mul, exp_add, ← pow_two]
    unfold D
    cases w <;> simp
  rw [he, map_mul, map_pow, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul, heD] at b
  have hD : 0 ≤ D := by unfold D; cases w <;> simp [(exp_pos _).le]
  apply le_of_sq_le_sq _ (mul_nonneg hD (supS_nonneg ..))
  rw [mul_pow, mul_pow D, ← pow_mul, mul_comm n]
  apply (mul_le_mul_of_nonneg_right b (pow_nonneg (green_pos ..).le _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.pair_bound hs w) (sq_nonneg _)

end Square

private theorem exists_square [PtAPI] [CubeAPI] [stage.MetricAPI] (E : Geo) (n : ℕ) (P : Pt) :
    Nonempty (Square E n P) := by
  obtain ⟨i,h₀,h⟩ := theta_shift_square E (test (ofPt E P)) n
  refine ⟨⟨i.val, ?_, ?_, ?_⟩⟩
  · rw [diffLine, twist, twist, Line.nsmul_pull, Line.nsmul_pull]
    exact i.isSection
  · exact congrArg (fun s => Val.app s (R := .of ℂ) (RingHom.id ℂ)) h₀
  · intro w Q
    rw [toSF_apply]
    have hm := h w (RingHom.id ℂ) (ofPt E Q)
    rw [test_id, map_add, map_sub] at hm
    simpa using hm

public theorem jetMatAPI [CubeAPI] [stage.MetricAPI] [UnaryBasisAPI] [LeadBound]
    [PtAPI] [CoordAPI]
    [NegAPI] [ToSFAPI] [DivisorAPI] [RRAPI] :
    JetMatAPI := by
  apply jetMatAPI_of_leading
  intro E
  obtain ⟨c,hc,h⟩ := leadHyp E
  refine ⟨c,hc.le,?_⟩
  intro F _ P hP n _
  obtain ⟨e⟩ := exists_square E n P
  have bridge (f : Sects E 1 n) (k : ℕ) :
      k ≤ unaryOrder E n P f ↔ Vanishes (ofPt E P) k (up f) := by
    rw [vanishes_iff_le_unaryOrder (up_section f), to_up]
  exact ⟨{
    term := lead E n P
    mem := lead_mem hP
    attain := attain E P
    flag k f := (bridge f k).trans vanishes_iff_coeff
    bound w d hd f hf := by
      have b := e.bound h w (up_section f) hd ((bridge f d).mp hf)
      rw [to_up] at b
      exact b
  }⟩


end OAI.NumberTheory.BSD.AG.Jet
