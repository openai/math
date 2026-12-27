module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingTail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {α β : Type} {u : α → ℝ}

private lemma bump (F : Level) (dual : α → Bool) {ε : Ctrl u ℝ}
    (he : UnitScale u ε) (he' : ∀ i, ε i ≤ 1/100) :
    ∃ s : Ctrl u Seam, 0 ≤ s ∧ (∀ i, mass (s i) = 1 - 3*ε i) ∧
      (∀ i z, s i z ≠ 0 → |z.t| ≤ (ε i)^2) ∧
      ∀ i z, s i z ≠ 0 → F.res z.g = 1 ∧ if dual i then 0 ≤ z.t else z.t ≤ 0 := by
  let r i := (ε i)^2 / 2
  let x i := if dual i then r i else -r i
  have hp i : 0 < r i := half_pos (pow_pos (he.pos i) _)
  have hr : Lin u r := (Lin.const u 1).of_le' (fun i => by
    rw [abs_of_pos (hp i)]
    dsimp only [r]
    nlinarith [he.pos i, he' i])
  have hx : Lin u x := hr.of_le (fun i => by simp [x, apply_ite abs])
  have hi : ExpLin u (fun i => (r i)⁻¹) := ((ExpLin.const u 2).mul (he.inv.pow 2)).congr
    (fun i => by simp [r, div_eq_mul_inv])
  let b := Seam.controlled_colBump F (fun _ => 1) hx hr hp hi
  let c i := 1 - 3*ε i
  have hc : ExpLin u c := (.const u 1 : ExpLin _ _).sub ((ExpLin.const u 3).mul ε.expLin)
  let s : Ctrl u Seam := ⟨_, b.seam_smul hc⟩
  have supp i z (h : s i z ≠ 0) :=
    Seam.colBump_support (g := (1 : F.G)) (x := x i) (r := r i) (z := z) (right_ne_zero_of_mul h)
  refine ⟨s, fun i => smul_nonneg (show 0 ≤ c i by dsimp [c]; linarith [he' i])
    (Seam.colBump_nonneg _ _ _ _), fun i => ?_, fun i z h => ?_, fun i z h => ?_⟩
  · change mass (c i • _) = c i
    rw [Seam.mass_smul, Seam.mass_eq, Seam.colBump_mu _ _ _ (hp i), mul_one]
  · obtain ⟨⟨lo,hi⟩,_⟩ := supp i z h
    unfold x r at lo hi
    apply abs_le.mpr; split_ifs at * <;> constructor <;> linarith
  · obtain ⟨⟨lo,hi⟩,hz⟩ := supp i z h
    refine ⟨hz,?_⟩
    unfold x at lo hi
    split_ifs at * <;> linarith

private abbrev graph (c : α → ℝ) (i : α) : α × ℝ := (i, c i)

private lemma fare_of_small {p : Ctrl u Seam} {δ : Ctrl u ℝ}
    (h : ∀ i, (p i).Small (δ i)) :
    Fare p δ δ := by
  have H := p.controlled.weakCtrl.switchPanel (Lin.const u 0) (fun _ => false)
  refine ⟨_,_,⟨H.bundle,H.fits (fun i => (p i).switchPanel_fits _ _),rfl,rfl⟩,
    fun i => (h i).switch_mu _, fun i => ?_⟩
  change mass (rev _) ≤ _
  rw [Seam.mass_rev]
  exact (h i).switch_nu _

private lemma truncations (s : Ctrl u Seam) (hs : ∀ i z, s i z ≠ 0 → z.t ≤ 1) :
    ∃ Z : Ctrl (fun p : α × ℝ => u p.1) Seam,
      0 ≤ Z ∧ apart (sub Prod.fst s) Z ∧
      ∀ δ : Ctrl u ℝ, UnitScale u δ →
        ∃ c, Seam.Short u (sub (graph c) Z) ∧ Fare (s + sub (graph c) Z) δ δ := by
  let p : Ctrl u Seam := ⟨fun i => (-(s i)).pad 1 1,
    s.controlled.neg.weakCtrl.pad (ExpLin.const _ _) (Lin.const ..)⟩
  have hp i : 0 ≤ p i := Seam.pad_nonneg _ _ _
  have hn : s + p ∈ nulls _ := by
    intro i
    change s i + p i ∈ nulls Seam
    rw [add_comm]
    simpa [p] using Seam.pad_nulls (-(s i)) 1 1
  have ha i : apart (p i) (s i) := by
    intro z
    by_contra! h
    have h₁ : 1 + 1 ≤ z.t := Seam.pad_support h.1
    linarith [hs i z h.2]

  -- Z contains all truncations; control does not depend on time.
  let Z : Ctrl (fun q : α × ℝ => u q.1) Seam :=
    ⟨fun q => (p q.1).cut q.2, (sub Prod.fst p).controlled.cut Prod.snd⟩
  refine ⟨Z, fun q => Seam.cut_nonneg (hp q.1) _,
    fun q => Apart.symm (Seam.apart_cut (ha q.1) _), ?_⟩

  intro δ hd
  let c i := (p i).tailTime (δ i)
  have hc : Lin u c := p.controlled.tailTime hd.pos hd.inv
  have hf : Fare (p - sub (graph c) Z) δ δ := fare_of_small
    (fun i => (p i).small_tail (hd.pos i) le_rfl)
  refine ⟨c,Seam.Short.cut _ hc,hf.neg.congr ?_⟩
  rw [sub_neg_eq_add]
  convert hn using 1
  abel

private lemma rev_mass (s : Seam) (hs : 0 ≤ s)
    (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/100) (hm : mass s = 1 - 3*e)
    (ht : ∀ z, s z ≠ 0 → |z.t| ≤ e^2) :
    1 - 4*e ≤ mass (rev s) ∧ mass (rev s) ≤ 1 - 2*e := by
  rw [Seam.mass_rev]
  have h₁ := Profile.nu_le_of_support (s.toProfile_nonneg.mpr hs)
    (fun z h => (abs_le.mp (ht z h)).2)
  have h₂ := Profile.mu_le_of_support (s.toProfile_nonneg.mpr hs)
    (fun z h => (abs_le.mp (ht z h)).1)
  rw [neg_neg] at h₂
  rw [Seam.mass_eq] at hm
  rw [hm] at h₁ h₂
  have h : Real.exp (e^2) ≤ 1 + e := (exp_sq_le he he').trans (by nlinarith)
  constructor
  · by_contra! g
    have hg := h₂.trans_lt (mul_lt_mul_of_pos_left g (Real.exp_pos _))
    nlinarith [hg.trans_le (mul_le_mul_of_nonneg_right h (by linarith))]
  · nlinarith [h₁.trans (mul_le_mul_of_nonneg_right h (by linarith))]

private lemma smul_nonzero (w : Ctrl u ℝ) (s : Ctrl u Seam)
    (i : α) (z : TimeAxis) : (w • s) i z ≠ 0 → s i z ≠ 0 :=
  fun h => right_ne_zero_of_mul h

private lemma eventual_endGood (s : Ctrl u Seam) {ε : Ctrl u ℝ}
    (he : UnitScale u ε)
    (ht : ∀ i z, s i z ≠ 0 → |z.t| ≤ (ε i)^2)
    (hm : ∀ i, 1 - 4*ε i ≤ mass (s i) ∧ mass (s i) ≤ 1 - 2*ε i) :
    ∀ᶠ w in tiny u, EndGood (w • s) w ε := by
  obtain ⟨y, hf⟩ := Fare.cheap s he
  have hn := (s.controlled.seam_decay_of_le le_rfl).norm 1
  filter_upwards [tiny.unit u, tiny.mul_le hn (he.mul he), tiny.mul_le y.expLin he]
    with w hw hnorm hy
  refine ⟨fun i z h => ht i z (smul_nonzero w s i z h), fun i => ?_, fun i => ?_, fun i => ?_,
    hf.smul (fun _ => (hw.pos _).le) (mul_comm ..).le hy⟩
  · rw [Ctrl.smul_apply, Seam.toProfile_smul, sq]
    exact ((s i).smooth.hasDecay le_rfl).norm_smul (w i) 1 |>.trans (by
      rw [abs_of_pos (hw.pos i)]; exact hnorm i)
  · simp only [Ctrl.sub_apply, Ctrl.mul_apply, ofNat_apply, Ctrl.mass_apply, Ctrl.smul_apply,
      Seam.mass_smul]
    linarith only [mul_le_mul_of_nonneg_left (hm i).1 (hw.pos i).le]
  · simp only [Ctrl.sub_apply, Ctrl.mul_apply, ofNat_apply, Ctrl.mass_apply, Ctrl.smul_apply,
      Seam.mass_smul]
    linarith only [mul_le_mul_of_nonneg_left (hm i).2 (hw.pos i).le]

private lemma energy_small (s : Seam) {e w : ℝ} (hw : 0 ≤ w) (h : w * s.energy ≤ e) :
    (w • s).energy ≤ e * w := by
  rw [Seam.toProfile_smul, Profile.energy_smul]
  linarith only [mul_le_mul_of_nonneg_right h hw]

private lemma fare_contraction {s : Ctrl u Seam} {δ w : Ctrl u ℝ}
    (hs : Fare s δ δ) (hd : UnitScale u δ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Fare (w • s) δ δ :=
  hs.smul hw (mul_le_of_le_one_left (fun _ => (hd.pos _).le) hw')
    (mul_le_of_le_one_left (fun _ => (hd.pos _).le) hw')

private lemma eventual_pad (s : Ctrl u Seam)
    (hs : ∀ i z, s i z ≠ 0 → z.t ≤ 1) {ε : Ctrl u ℝ} (he : UnitScale u ε) :
    ∀ᶠ w in tiny u, ∀ E : Edge u, E.s = w • s → E.w = w → E.ε = ε →
      ∀ δ : Ctrl u ℝ, UnitScale u δ → Nonempty (E.Pad δ) := by
  obtain ⟨Z, hZ, ha, hr⟩ := truncations s hs
  obtain ⟨y, hy⟩ := Fare.cheap Z (show UnitScale _ (1 : Ctrl _ ℝ) from UnitScale.one _)
  have h := he.comp (fun p : α × ℝ => p.1)
  filter_upwards [tiny.le he,
    tiny.le (UnitScale.one u),
    tiny.mul_le_pull u Prod.fst (mass Z).expLin h,
    tiny.mul_le_pull u Prod.fst (mass (rev Z)).expLin h,
    tiny.mul_le_pull u Prod.fst Z.controlled.energy h,
    tiny.mul_le_pull u Prod.fst y.expLin h]
    with w hw hw' hx hx' hu hv
  rintro E hE rfl rfl δ hd
  obtain ⟨c, hc, hδ⟩ := hr δ hd

  exact ⟨{
    z := E.w • sub (graph c) Z
    nonneg := fun i => smul_nonneg (E.w_nonneg i) (hZ (graph c i))
    short := hc.smul _
    apart := by
      rw [hE]
      intro i z
      exact (ha (graph c i) z).imp (fun h => mul_eq_zero_of_right _ h)
        (fun h => mul_eq_zero_of_right _ h)
    left := fun i => (Seam.mass_smul ..).trans_le (hx (graph c i))
    right := by
      rw [rev_smul]
      intro i
      exact (Seam.mass_smul ..).trans_le (hx' (graph c i))
    energy := fun i => energy_small _ (E.w_nonneg i) (hu (graph c i))
    fare := (hy.comp (graph c)).smul E.w_nonneg ((mul_one _).trans_le hw)
      fun i => hv (graph c i)
    residual := by
      rw [hE, ← smul_add]
      exact fare_contraction hδ hd E.w_nonneg hw'
  }⟩

theorem hasEdges (u : α → ℝ) (F : Level) (dual : α → Bool) {b : ℝ} (hb : 0 < b) :
    HasEdges u F dual b := by
  filter_upwards [tiny.unit u,
    tiny.le_const u (show (0:ℝ) < 1/100 by norm_num)] with ε he he'
  obtain ⟨s, hs, hm, ht, hf⟩ := bump F dual he he'
  have hl := eventual_endGood s he ht (fun i => by
    rw [hm]; constructor <;> linarith [he.pos i])
  have hr := eventual_endGood (rev s) he
    (fun i z hz => by
      have : s i z⁻¹ ≠ 0 := right_ne_zero_of_mul hz
      simpa using ht i z⁻¹ this)
    (fun i => rev_mass (s i) (hs i) (ε i) (he.pos i).le (he' i) (hm i) (ht i))
  have hp := eventual_pad s (fun i z hz => le_trans (abs_le.mp (ht i z hz)).2 (by
      nlinarith [he.pos i, he' i])) he
  obtain ⟨S, hS, hw, hleft, hright, henergy, hpad⟩ :=
    tiny.shares hb ((tiny.le he).and (hl.and (hr.and ((tiny.mul_le s.controlled.energy he).and hp))))
  refine ⟨{
    toShares := S
    ε := ε
    ε_unit := he
    ε_small := he'
    w_small := hw
    s := S.w • s
    nonneg := fun i => smul_nonneg (S.unit.pos i).le (hs i)
    left := hleft
    right := by rw [rev_smul]; exact hright
    energy := fun i => energy_small _ (S.unit.pos i).le (henergy i)
  }, rfl, hS, ?_, hpad _ rfl rfl rfl⟩

  exact fun i z hz => hf i z (smul_nonzero S.w s i z hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
