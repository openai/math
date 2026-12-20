module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Scores
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare

/-!
Cancel the rectangle occupancy terms in the section surface inequality.
Deduce a mixed flag inequality at the optimizer of the cut-charged
scalar degree, at finite scores (no limiting scores needed here).
Then prove the parallelogram law at integral probes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Set hiding pair_comm

namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid

open Sheet Energy

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] {V : C.Ob}
  {g : Grid V I Λ} {A : Atlas I Λ}

namespace SurfaceData

private lemma rectangle {L : Type*} [RankLat L] (d : Deg L ℝ)
    (hd : d.deg ⊥ = 0) (P) (hP : d.Adm P)
    {B : ℝ} (hB : 0 < B)
    (hl : ∀ t ≤ -B, cut P t = ⊤) (hu : ∀ t ≥ B, cut P t = ⊥) :
    ∫ t in Ico (-B) B, d.deg (cut P t) = d.fd P + B * d.deg ⊤ := by
  have rw₁ :
      (fun t ↦ d.deg (cut P t)) = fun t ↦
        d.slab P t + (Iic 0).indicator (fun _ ↦ d.deg ⊤) t := by
    funext t
    simp only [Deg.slab, indicator, mem_Iic, sub_add_cancel]
  have rw₂ (t) (ht : t ∉ Ico (-B) B) : d.slab P t = 0 := by
    unfold Deg.slab
    rcases not_and_or.mp ht with h|h
    · have ht' := lt_of_not_ge h
      rw [hl _ ht'.le, ite_eq_left (by linarith), sub_self]
    · have ht' := le_of_not_gt h
      rw [hu _ ht', hd, ite_eq_right (by linarith), sub_self]
  have rw₃ : Ico (-B) B ∩ Iic 0 = Icc (-B) 0 :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,h.2.trans_lt hB⟩,h.2⟩⟩
  rw [rw₁, integral_add hP.integrable.integrableOn
      ((integrable_const _).indicator measurableSet_Iic),
    setIntegral_eq_integral_of_forall_compl_eq_zero rw₂,
    setIntegral_indicator measurableSet_Iic, rw₃, setIntegral_const,
    Real.volume_real_Icc, zero_sub, neg_neg, max_eq_left hB.le]
  rfl

variable (h : g.SurfaceData A) (x y : I → ℤ)

section
variable {J : Type} [Fintype J] {Y : J → V.Lat}
  (hY : ∀ j, (g.dLat A).Reg (Y j)) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j)

include ha hY in
/-- Key finite-score inequality at the cut-charged scalar optimizer. -/
theorem payment_le (r : J → ℤ) (n) :
    let P := (g.charLat A x Y a).opt
    g.payment A x y (fun j ↦ (Y j).val) a r ≤
      (h.U y n).fd P + ∑ j, a j * (r j : ℝ)^2 * pair (indic (Y j)) P := by
  intro P
  have hp := h.char_good x Y ha
  obtain ⟨B₀,hB₀,hl,hu⟩ := h.support x Y ha
  let Z := fun j ↦ (Y j).val
  obtain ⟨B,H,hB,hpay⟩ := h.bound x y n Z hY a ha r B₀
  let D := (g.delta A x).addCuts Z a
  let b := fun j ↦ a j * (r j : ℝ)^2
  let f := fun W ↦ h.s y n W + (∑ j, b j * len (W ⊓ Z j)) + H * len W
  change g.payment A x y Z a r + B * f V.full + H * D.deg V.full ≤
    ∫ t in Ico (-B) B, f (D.hi t) at hpay
  let z := fun j ↦ indic (Y j)
  let d := ((h.U y n).charges z b).charge (indic ⊤) H
  have f_eq (W : V.Lat) : f W = d.deg W := by
    rw [Deg.deg_charge, Deg.deg_charges, pair_indic, top_inf_eq, smul_eq_mul, mul_comm _ H]
    refine congrArg (fun s ↦ (h.U y n).deg W + s + H * len W)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [z]
    rw [pair_indic, inf_comm (Y j), smul_eq_mul, mul_comm _ (b j)]
    rfl
  have bot : d.deg ⊥ = 0 := by
    simp only [d, Deg.deg_charge, Deg.deg_charges, z, h.U_bot,
      pair_indic, inf_bot_eq, len_bot, zero_smul, Finset.sum_const_zero, add_zero]
  have rw₁ : (fun t ↦ f (D.hi t)) = fun t ↦ d.deg (cut P t) := by
    funext t
    have he : D.hi t = (cut P t).val := by
      rw [hp.cut_opt]
      exact (g.charLat_copy A x Y a).hi hp.full.toGood t
    rw [he]
    exact f_eq _
  have rw₂ : len P = D.deg V.full :=
    hp.len_opt.trans ((g.charLat_copy A x Y a).eq ⊤).symm
  have hc := (h.U_adm y n P).charges z b
  have fd : d.fd P = (h.U y n).fd P + (∑ j, b j * pair (z j) P) + H * D.deg V.full := by
    rw [hc.fd_charge, (h.U_adm y n P).fd_charges, pair_comm (indic ⊤),
      indic_top, pair_anchor, one_mul, rw₂, smul_eq_mul, mul_comm _ H]
    simp only [smul_eq_mul, mul_comm _ (b _)]
  rw [rw₁, rectangle d bot P (hc.charge _ _) (hB₀.trans_le hB)
    (fun t ht ↦ hl _ (ht.trans (neg_le_neg hB))) (fun t ht ↦ hu _ (hB.trans ht)),
    fd, ← f_eq, add_right_comm] at hpay
  change _ + _ + B * f V.full ≤ _ + _ + B * f V.full at hpay
  simpa only [add_le_add_iff_right] using hpay

include ha in
lemma size_le (n) :
    let P := (g.charLat A x Y a).opt
    size P ^ 2 ≤ (h.U x n).fd P + ∑ j, a j * pair (indic (Y j)) P := by
  intro P
  have hp := h.char_good x Y ha
  have ha' : (g.deltaLat A x).Adm P :=
    (Deg.adm_charges _ _).mp hp.adm_opt
  have he : size P ^ 2 = (g.charLat A x Y a).fd P :=
    hp.size_sq_opt.trans hp.fd_opt.symm
  rw [he, charLat, ha'.fd_charges]
  exact add_le_add (h.fd_le_U x n ha')
    (Finset.sum_congr rfl (fun j _ ↦ by rw [smul_eq_mul, mul_comm])).le

end

private def avg (g : Grid V I Λ) (A : Atlas I Λ) (x y : I → ℤ) (W : V.Lat) : ℝ :=
  ((g.deltaLat A (y+x)).deg W + (g.deltaLat A (y-x)).deg W) / 2

variable {W : V.Lat}

private lemma two_charge (hW : (g.dLat A).Reg W)
    (n m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ P, g.euler A (zSq x) (zSq y) + R * avg g A x y W +
        dist (dil R (indic W)) P ^ 2 ≤
      (h.U x n).fd P + (h.U y m).fd P := by
  let Y := fun _ : Bool ↦ W
  let a := fun _ : Bool ↦ R/2
  let r := fun i : Bool ↦ if i then (1 : ℤ) else -1
  have ha (i) : 0 ≤ a i := div_nonneg hR (by norm_num)
  have hpay := h.payment_le x y (Y := Y) (fun _ ↦ hW) ha r m
  have hsz := h.size_le x (Y := Y) ha n
  let P := (g.charLat A x Y a).opt
  have rw₁ : g.payment A x y (fun j ↦ (Y j).val) a r =
      g.euler A (zSq x) (zSq y) + R * avg g A x y W + R^2 * len W := by
    have len_eq : len W.val = len W := rfl
    simp only [payment, Y, a, r, avg, deltaLat, Deg.comap, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, inf_idem, one_smul, neg_smul,
      ← sub_eq_add_neg, len_eq, Int.cast_neg, Int.cast_one]
    ring
  change _ ≤ (h.U y m).fd P + ∑ j, _ * pair _ P at hpay
  change size P ^ 2 ≤ _ at hsz
  rw [rw₁] at hpay
  simp only [Fintype.sum_bool, Y, a, r, Bool.false_eq_true, ↓reduceIte,
    Int.cast_neg, Int.cast_one] at hpay hsz
  refine ⟨P,?_⟩
  rw [dist_sq_eq, size_dil hR, mul_pow, size_sq_indic, pair_dil_left hR]
  linear_combination hpay + hsz

private lemma slope {d e : ℝ} (C : ℝ) (h : ∀ R : ℝ, 0 ≤ R → R * (d-e) ≤ C) : d ≤ e := by
  by_contra! he
  obtain ⟨R,hR⟩ := exists_gt (max 0 (C / (d-e)))
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hR
  exact (h R h0.le).not_gt ((div_lt_iff₀ (sub_pos.mpr he)).mp h1)

private lemma avg_le_U (hW : (g.dLat A).Reg W)
    (n m : ℕ) :
    avg g A x y W ≤ (h.U x n).deg W + (h.U y m).deg W := by
  obtain ⟨k,hk⟩ := h.U_lipschitz x n
  obtain ⟨l,hl⟩ := h.U_lipschitz y m
  let K : ℝ := (k+l : NNReal)
  refine slope (K^2/4 - g.euler A (zSq x) (zSq y)) (fun R hR ↦ ?_)
  obtain ⟨P,hP⟩ := h.two_charge x y hW n m hR
  let Q := dil R (indic W)
  have hb := (hk.add hl).dist_le_mul P (dil R (indic W))
  rw [Real.dist_eq, dist_comm] at hb
  have ht := le_of_abs_le hb
  rw [Deg.fd_dil_of_bot (h.U_bot ..) hR,
    Deg.fd_dil_of_bot (h.U_bot ..) hR, Deg.fd_indic_of_bot (h.U_bot ..),
    Deg.fd_indic_of_bot (h.U_bot ..), smul_eq_mul, smul_eq_mul] at ht
  change _ ≤ K * dist Q P at ht
  change _ + dist Q P ^ 2 ≤ _ at hP
  linear_combination hP + ht + sq_nonneg (dist Q P - K/2)

omit [C.Complete] in
lemma hypo (b) (hb : ∀ n, b ≤ (h.U x n).deg W) :
    (g.deltaLat A x).Reg W ∧ b ≤ (g.deltaLat A x).deg W :=
  (h.scores.hypograph x W.property b).mpr hb

include h

private lemma avg_le (hW : (g.dLat A).Reg W) :
    avg g A x y W ≤ (g.deltaLat A x).deg W + (g.deltaLat A y).deg W :=
  sub_le_iff_le_add'.mp (h.hypo y _ (fun m ↦
    sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp
      (h.hypo x _ (fun n ↦ sub_le_iff_le_add.mpr (h.avg_le_U x y hW n m))).2))).2

theorem parallelogram (hW : (g.dLat A).Reg W) :
    (g.deltaLat A (x+y)).deg W + (g.deltaLat A (x-y)).deg W =
      2 * (g.deltaLat A x).deg W + 2 * (g.deltaLat A y).deg W := by
  have double (z) : (g.deltaLat A (z+z)).deg W = 4 * (g.deltaLat A z).deg W := by
    have hv := h.surface.scale z (Y := W.val) hW 2
    norm_num [two_smul] at hv
    exact hv
  have ha := h.avg_le y x hW
  have hb := h.avg_le (x-y) (x+y) hW
  unfold avg at ha hb
  rw [show x+y+(x-y) = x+x by abel,
    show x+y-(x-y) = y+y by abel, double, double] at hb
  linarith only [ha,hb]

end SurfaceData

/-- Parallelogram functions on an integer lattice come from a quadratic form. -/
private lemma polarization (f : (I → ℤ) → ℝ)
    (hf : ∀ x y, f (x+y) + f (x-y) = 2*f x + 2*f y) :
    ∃ D : (1 : Beta).Form I, ∀ x : I → ℤ,
      D.quad (fun i ↦ x i) = f x := by
  have zero : f 0 = 0 := by
    have hp := hf 0 0
    rw [zero_add, sub_zero] at hp
    linarith
  let b := fun x y ↦ (f (x+y) - (f x + f y))/2
  have comm (x y) : b x y = b y x := by
    dsimp only [b]; rw [add_comm x, add_comm (f x)]
  have bz (x) : b x 0 = 0 := by simp [b, zero]
  have diag (x) : b x x = f x := by
    have hp := hf x x
    rw [sub_self, zero] at hp
    dsimp only [b]
    linarith
  have jensen (x y z) :
      b x (y+z) + b x (y-z) = 2 * b x y := by
    dsimp only [b]
    rw [← add_assoc, ← add_sub_assoc]
    linarith only [hf (x+y) z, hf y z]
  have double (x y) : b x (y+y) = 2 * b x y := by
    simpa only [sub_self, bz, add_zero] using jensen x y y
  let L (x) : (I → ℤ) →+ ℝ :=
    { toFun := b x
      map_zero' := bz x
      map_add' := by
        intro y z
        have hp := jensen x (y+z) (y-z)
        rw [show y+z+(y-z) = y+y by abel, show y+z-(y-z) = z+z by abel,
          double, double] at hp
        linarith only [hp] }
  let e (i : I) : I → ℤ := Pi.single i 1
  have expansion (x y) : b x y = ∑ i, b x (e i) * y i := by
    have he : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    calc
      _ = L x (∑ i, y i • e i) := by rw [he]; rfl
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
          rfl)
  let M : SymMat I := {
    mat := Matrix.of fun i j ↦ b (e i) (e j)
    isSymm := Matrix.ext (fun i j ↦ comm (e j) (e i)) }
  refine ⟨(1 : Beta).form M, fun x ↦ ?_⟩
  change (∑ i, (x i : ℝ) * ∑ j, b (e i) (e j) * x j) = _
  rw [← diag, expansion]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [comm x, expansion, mul_comm]

theorem provide_deltaQuad [SurfaceTheorem] : DeltaQuad := by
  constructor
  intro C _ _ _ _ V I Λ _ _ _ g A Y hY x
  obtain ⟨h⟩ := (SurfaceTheorem.surface g A).data
  have hp := polarization (fun z ↦ (g.delta A z).deg Y)
    (fun u v ↦ h.parallelogram u v (W := ⟨Y,d_le hY⟩) hY)
  exact Classical.epsilon_spec hp x

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
