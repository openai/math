module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck

import OAI.NumberTheory.BSD.RADCOM.EC.Coord.External
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Factors
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverWidth
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Width
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagonalPrime
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! # Conditioned frames on all widths

First finite axes: diagonal by tensor products, general by isogeny.
Then global axes, and assemble `FrameAPI`.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open CategoryTheory AG AG.Space Filter

variable (E : Curve)


lemma good_color (a : Color) {p} (hp : E.Good p) : (a.curve E).Good p := by
  cases a
  · exact hp
  · refine ⟨hp.1,?_⟩
    change ¬(p.val : ℤ) ∣ -4
    rw [dvd_neg]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) hp.1

lemma color_clip (a : Color) (r : RP) {x} (hx : 1 ≤ x) :
    (a.curve E).clip r x ≤ E.clip r x := by
  cases r with
  | none => exact le_rfl
  | some p =>
    by_cases hp : E.Good p
    · rw [clip_good _ (good_color E a hp), E.clip_good hp]
    · rw [E.clip_bad hp]
      exact clip_le _ _ hx

lemma unary_const [BandBasis] [BandAPI] (a : Color) {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, w ≤ C ∧ ∀ D n : ℕ, (n : ℝ) = D^2 * w → ∀ ⦃r⦄ (v : Abs r),
      ((a.curve E).bandFrame n).Loss v (n • (a.curve E).theta KB)
        (E.clip r (Real.exp (C * D))) := by
  obtain ⟨c,hc,h⟩ := BandAPI.bound (a.curve E)
  refine ⟨max w (c * √w), le_max_left .., fun D n hn r v => ?_⟩
  have h1 : 1 ≤ Real.exp (c * √n) := Real.one_le_exp (by positivity)
  refine ((h n r v).loss (zero_le_one.trans (one_le_clip _ _ h1))).mono
    ((color_clip E a r h1).trans (E.clip_mono _ (Real.exp_le_exp.mpr ?_)))
  rw [hn, mul_comm _ w, Real.sqrt_mul hw.le, Real.sqrt_sq (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

section FiniteAxes
variable {ι : Type} [Fintype ι] {c : ι → Color} {A : HMat ι}

omit [Fintype ι] in
lemma nat_diag (hi : A.Integral True c) (hp : A.PosDef) (i) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) = A.diagonal i := by
  obtain ⟨b,hb⟩ := hi.int_diagonal i
  have hb' : 0 < b := by exact_mod_cast hb.symm ▸ hp.diagonal_pos i
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hb'.le
  exact ⟨n, by exact_mod_cast hb', by exact_mod_cast hb⟩


lemma dim_diagonal [WidthRank] (hi : A.Standard True c) (hp : A.PosDef)
    (hd : A.Diagonal) (n : ι → ℕ) (hn : ∀ i, (n i : ℝ) = A.diagonal i) :
    Module.finrank KB (E.width kbI c A).sects = ∏ i, n i := by
  apply (Nat.cast_injective (R := ℝ))
  rw [WidthRank.finrank E kbI hi A.on_univ (hp.posDefOn _), Nat.cast_prod]
  have ed : (A.restr Finset.univ).det = A.det :=
    A.det_select (Equiv.subtypeUnivEquiv Finset.mem_univ)
  rw [ed, hd.eq_diag, HMat.det_diag]
  exact Finset.prod_congr rfl fun i _ => by rw [hn, abs_of_pos (hp.diagonal_pos i)]

lemma width_diagonal (hd : A.Diagonal) (n : ι → ℕ) (hn : ∀ i, (n i : ℝ) = A.diagonal i) :
    E.width kbI c A = ∑ i, (n i • ((c i).curve E).theta KB).pull (E.axis KB c i) := by
  rw [hd.eq_diag, E.width_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hn, Int.floor_natCast, natCast_zsmul, Line.pull_nsmul]
  rfl


variable [BandBasis] [BandAPI] [WidthRank]

lemma factor_diagonal
    (ha : ∀ᶠ D in divFilter, (D^2 • A).Doubled True c)
    (hp : A.PosDef) (hd : A.Diagonal) :
    Frame.Factor E (fun D => E.width kbI c (D^2 • A)) (Nat.card ι) 1 := by
  classical
  choose C _ hC using fun i => unary_const E (c i) (hp.diagonal_pos i)
  let sz := ∏ i, A.diagonal i
  let cost := ∑ i, C i
  have hsz : 0 < sz := Finset.prod_pos fun i _ => hp.diagonal_pos i
  refine ⟨max sz cost, hsz.trans_le (le_max_left ..), ?_⟩
  filter_upwards [ha, divFilter.eventually_pos] with D hD hpos
  let W := D^2 • A
  have wi : W.Standard True c := hD.standard
  have eW : W = (D : ℝ)^2 • A := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have wd : W.Diagonal := eW.symm ▸ hd.smul _
  have wp : W.PosDef := eW.symm ▸ hp.smul (by positivity)
  choose n hn en using nat_diag wi.integral wp
  have en' (i) : (n i : ℝ) = D^2 * A.diagonal i := by
    rw [en, eW, HMat.diagonal_smul]
  have := WidthRank.finite E kbI c W
  let F := fun i => ((c i).curve E).bandFrame (n i)
  have eg {r} (v : Abs r) := Frame.external_good
    (F := F) (width_diagonal E (c := c) wd n en)
    (fun _ => (theta_canonical _).nsmul _)
    (fun i => bandFrame_for _ (hn i)) (fun i => bandFrame_basis _ _)
    (by simp only [Fintype.card_fin]; exact (dim_diagonal E wi wp wd n en).le)
    (fun i => hC i D (n i) (en' i) v)
  obtain ⟨basis,good,-⟩ := eg (Classical.ofNonempty : Abs none)
  refine ⟨_,_,Frame.external F, good.lax
    (Frame.external_over (fun _ => bandFrame_over ..) basis), ?_, ?_⟩
  · intro r v
    apply (eg v).2.2.mono
    rw [← E.clip_prod, ← Real.exp_sum, ← Finset.sum_mul]
    exact E.clip_mono _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)))
  · calc
      _ = (D : ℝ) ^ (2 * Nat.card ι) * sz := by
        simp [Fintype.card_pi, Nat.card_eq_fintype_card, en', Finset.prod_mul_distrib,
          sz, pow_mul]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

variable [CubeLaw] [UnaryCover] [UnaryDeck]

lemma factor_finite
    (ha : ∀ᶠ D in divFilter, (D^2 • A).Doubled True c)
    (hp : A.PosDef) :
    Frame.Factor E (fun D => E.width kbI c (D^2 • A)) (Nat.card ι) 1 := by
  refine Frame.factor_one fun p hg => ?_
  obtain ⟨d,hd,wi⟩ := (divFilter.eventually_pos.and ha).exists
  obtain ⟨B,C,m,hm,hprime,hB,hC,hBC,hCB,hdiag⟩ :=
    HMat.Integral.exists_diag_p wi.standard.integral p.property
      (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 5) hg.1))
  have e (n : ℕ) : (n • A).pull B = n • (A.pull B) := by
    simpa only [Nat.cast_smul_eq_nsmul] using HMat.smul_pull B (n : ℝ) A
  have hd' : (A.pull B).Diagonal := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℝ] at hdiag
    have hpos : (0 : ℝ) < (↑(d^2 : ℕ)) := by positivity
    rw [← inv_smul_smul₀ hpos.ne' (A.pull B)]
    exact hdiag.smul _
  have hp' : (A.pull B).PosDef := by
    apply hp.pull
    intro x hx
    have hz : C * B * x = 0 := by rw [QMat.mul_assoc, hx, QMat.mul_zero]
    rw [hCB, ← Nat.cast_smul_eq_nsmul ℝ, QMat.smul_mul, QMat.one_mul] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by positivity)
  have ha' : ∀ᶠ D in divFilter, (D^2 • (A.pull B)).Doubled True c :=
    ha.mono fun _ h => by rw [← e]; exact h.pull hB
  obtain ⟨b,hb,hf⟩ := E.factor_diagonal ha' hp' hd'
  let N := m^(2*Nat.card ι)
  refine ⟨N, pow_pos hm _, (fun h => hprime (p.property.dvd_of_dvd_pow h)),
    N+b, by positivity, ?_⟩
  filter_upwards [divFilter.eventually_pos, ha, hf] with D hD wi hf
  rw [← e] at hf
  have he : E.lin kbI c c C ≫ E.lin kbI c c B = m • 𝟙 _ := by
    have one : (1 : QMat ι ι).Integral True c c := QMat.Graded.one
    rw [← E.lin_mul kbI hB hC, hBC, E.lin_nsmul kbI one, lin_one]
  have hi : kbI.isSome → iField ≤ iField := fun _ => le_rfl
  exact Frame.Cert.isogeny hm
    (UnaryAux.fibers_pi (fun i => (c i).curve E) KB (by exact_mod_cast hm.ne'))
    (UnaryDeck.pi _ _) (E.lin_additive ..) (E.lin_additive ..) he
    (E.over_lin kbI c c hi _) (E.over_lin kbI c c hi _)
    (E.over_width kbI c hi _) (E.width_canonical ..) hD
    (hf.iso (E.over_width kbI c hi _)
      ((E.over_width kbI c hi _).pull (E.over_lin kbI c c hi _))
      (E.ready_lin kbI wi hB))

end FiniteAxes

/-! ## Put finite-support frame on global axes -/

lemma split_comap {X Y : Space KB} {p : X ⟶ Y} {q : Y ⟶ X} {L : Line Y}
    (e : q ≫ p = 𝟙 _) (hs : Function.Surjective (L.Γpull p)) :
    ∀ t ∈ (L.pull p).sects, p.comap (q.comap t) = t := by
  intro t ht
  obtain ⟨u,hu⟩ := hs ⟨t,ht⟩
  have et : p.comap u.val = t := congrArg Subtype.val hu
  rw [← et, ← comp_comap q, e, id_comap]

variable {A : HMat ℕ} {s : Finset ℕ}

lemma exists_frames [BandBasis] [BandAPI] [WidthRank] [CubeLaw] [UnaryCover] [UnaryDeck]
    (ha : A.Width s) (hp : A.PosDefOn s) :
    ∃ f, E.FramesOK A s f := by
  suffices Frame.Factor E (fun D => E.dLine D A) s.card 1 from this.good
  have e (D : ℕ) : (D^2 • A).restr s = D^2 • (A.restr s) := by
    simpa only [Nat.cast_smul_eq_nsmul] using HMat.smul_restr s ((D^2 : ℕ) : ℝ) A
  have ha' : ∀ᶠ D in divFilter, (D^2 • A.restr s).Doubled True (color ∘ Subtype.val) :=
    ha.allowed.eventually_doubled_sq.mono fun D wi => by rw [← e]; exact wi.restr _
  obtain ⟨C,hC,hf⟩ := E.factor_finite ha' hp.restr
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with D h
  rw [← e, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  have on : (D^2 • A).On s := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ha.on.smul _
  change Frame.Cert E (E.width kbI color (D^2 • A)) _ _ _ _
  rw [← E.width_restr_of_on kbI color on]
  have ep := E.pad_axes KB color (f := fun i : s => i.val) Subtype.val_injective
  exact h.along (E.width_canonical ..) (E.axes_additive ..) (E.over_axes _ _) ep
    (split_comap ep (E.axes_Γpull_bijective color Subtype.val_injective _).surjective)

/-! ## Strict shape cases -/

lemma ok_zero : E.FramesOK 0 s (E.frame 0) := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [divFilter.eventually_pos] with D hD
  have ew : E.dLine D 0 = 0 := by rw [dLine, smul_zero]; exact E.width_zero ..
  rw [frame_zero, ew]
  exact ⟨Frame.one_for _,Frame.one_over _,
    fun v => (Frame.one_loss _ v).mono
      (E.one_le_clip _ (Real.one_le_exp (by positivity))),
    by simpa using one_le_pow₀ (by exact_mod_cast hD : 1 ≤ (D : ℝ)) (n := 2*s.card)⟩

lemma ok_axis [BandBasis] [BandAPI] (i : ℕ) {w : ℝ} (hw : 0 < w)
    (ha : (w • (QMat.unitRow i).sq).Width s) :
    E.FramesOK (w • (QMat.unitRow i).sq) s (E.frame (w • (QMat.unitRow i).sq)) := by
  have ed : (w • (QMat.unitRow i).sq).diagonal i = w := by
    simp [QMat.sq_unitRow, HMat.diagonal_diagId]
  have hi : i ∈ s := by
    by_contra h
    exact hw.ne' (ed.symm.trans (ha.on.diagonal_eq_zero h))
  have hrat := ha.allowed.rat_diagonal i
  rw [ed] at hrat
  obtain ⟨C,hC,hl⟩ := E.unary_const (color i) hw
  refine ⟨C,hw.trans_le hC,?_⟩
  filter_upwards [divFilter.eventually_pos, eventually_usize hw.le hrat] with D hD en
  rw [mul_comm] at en
  have hn : 0 < usize w D := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    rw [en]; positivity
  rw [frame_axis E i hw]
  have ew : E.dLine D (w • (QMat.unitRow i).sq) =
      (usize w D • ((color i).curve E).theta KB).pull (E.axis KB color i) := by
    rw [dLine, wLine, QMat.sq_unitRow, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
      Nat.cast_pow, ← en, width_diagId_singleton_smul, Int.floor_natCast,
      natCast_zsmul, Line.pull_nsmul]
    rfl
  rw [ew]
  refine ⟨(bandFrame_for _ hn).along (E.axisInsert_axis i) ?_,
    E.axisFrame_over i _,
    fun v => (hl D _ en v).along (E.axisInsert_axis i) (E.axis_additive ..)
      ((theta_canonical _).nsmul _), ?_⟩
  · rw [← ew]
    intro t ht
    ext R x
    have on : (D^2 • w • (QMat.unitRow i).sq).On {i} := by
      rw [QMat.sq_unitRow, ← Nat.cast_smul_eq_nsmul ℝ]
      exact ((HMat.on_diagId _).smul _).smul _
    apply E.width_sect_apply kbI color on ht
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    change (E.axisInsert _ ≫ E.axis KB color _) (x _) = _
    rw [axisInsert_axis]; rfl
  · change (usize w D : ℝ) ≤ _
    rw [en, mul_comm]
    have hs : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
    exact mul_le_mul hC (pow_le_pow_right₀ (by exact_mod_cast hD) (by omega))
      (by positivity) (hw.le.trans hC)

variable [BandBasis] [BandAPI] [WidthRank] [CubeLaw] [UnaryCover] [UnaryDeck]

lemma ok (ha : A.Width s) (hp : A.PosDefOn s) :
    E.FramesOK A s (E.frame A) := by
  by_cases hz : A = 0
  · subst A; exact E.ok_zero
  by_cases he : ∃ (i : ℕ) (w : ℝ), 0 < w ∧ A = w • (QMat.unitRow i).sq
  · obtain ⟨i,w,hw,rfl⟩ := he
    exact E.ok_axis i hw ha
  exact E.frame_other ha hp hz (fun _ _ hw e => he ⟨_,_,hw,e⟩)
    (E.exists_frames ha hp)

public theorem proveFrameAPI : FrameAPI where
  ok E _ _ := E.ok
  rank E A s ha hp := by
    obtain ⟨C,_,hC⟩ := E.ok ha hp
    filter_upwards [hC, divFilter.eventually_pos, ha.allowed.eventually_doubled_sq]
      with D hf hD wi
    have on : (D^2 • A).On s := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ha.on.smul _
    have pos : (D^2 • A).PosDefOn s := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; exact hp.smul (by positivity)
    rw [hf.toFor.rank_proj, dLine, wLine, WidthRank.finrank E kbI wi.standard on pos,
      ← Nat.cast_smul_eq_nsmul ℝ, HMat.smul_restr, HMat.det_smul,
      Nat.card_eq_fintype_card, Fintype.card_coe, abs_of_nonneg (by positivity),
      Nat.cast_pow, ← pow_mul, mul_comm]

end OAI.NumberTheory.BSD.RADCOM.Curve
