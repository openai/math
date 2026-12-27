module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shadows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof

open MeasureTheory Real Set _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

/-- Step approximation on a band by a depth per small cell. -/
public lemma band (a b : ℝ) (F : Level) {δ : ℝ} (hδ : 0 < δ)
    (f : TimeCell → ℝ) :
    ∃ A : Pole, A.IsAnchor ∧ A.AtLevel F ∧
      (∀ z : TimeAxis, z.t ∉ Ico a b → A (.inr z) = 0) ∧
      (∀ z : TimeAxis, z.t ∈ Ico a b → ∃ c : TimeCell, z ∈ c.set ∧
        c.F = F ∧ c.dur ≤ δ ∧ A (.inr z) = f c) := by
  obtain ⟨r,e,h⟩ := (Pole.isAnchor_band a b).level_run (Pole.band_nonneg a b)
    (Pole.atLevel_band a b F) hδ
  have mem (z : TimeAxis) : z.t ∈ Ico a b ↔ ∃ i, z ∈ (r.tick i).cell.set := by
    rw [← r.pole_inr_pos, e, Pole.band_inr]
    split <;> simp_all only [zero_lt_one, lt_self_iff_false]
  refine ⟨∑ i, f (r.tick i).cell • (r.tick i).cell.pole, ?_, ?_, ?_, ?_⟩
  · intro w
    simp
  · exact Pole.AtLevel.sum (fun i _ =>
      ((Cell.time (r.tick i).cell).atLevel.mono (h i).1.le).smul _)
  · intro z hz
    rw [mem,not_exists] at hz
    simp [TimeCell.pole_inr,hz]
  · intro z hz
    obtain ⟨i, hi⟩ := (mem z).mp hz
    refine ⟨_,hi,(h i).1,(h i).2,?_⟩
    rw [Pole.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [TimeCell.pole_inr, hi]
    intro j _ hj
    simp [TimeCell.pole_inr, disjoint_left.mp (r.disjoint hj.symm) hi]

section cell
variable {p : Profile} {F : Level} {b C : ℝ}

structure Raw (p : Profile) (F : Level) (b C : ℝ) : Prop where
  b_pos : 0 < b
  c_pos : 0 < C
  tail (z : TimeAxis) : p z ≤ C * exp (-(2*b)*|z.t|)
  lip {v w : TimeAxis} {δ : ℝ} : CloseTime F δ v w → p v ≤ p w + C*δ

lemma raw {a : ℝ} (hp : p.AtLevel F) (hd : p.HasDecay a)
    (hb : 0 < b) (ha : a-1/2 = 2*b)
    (hc : 0 < C) (h₀ : p.decayNorm a 0 ≤ C)
    (h₁ : 3 * p.decayNorm a 1 ≤ C) :
    Raw p F b C := by
  refine ⟨hb,hc,fun z => ?_, ?_⟩
  · rw [← ha]
    exact ((le_abs_self _).trans (hd.bound.abs_le z)).trans
      (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
  intro v w δ h
  have e : p w = p.rawFibers v.g w.t :=
    hp (TimeType.ext rfl h.color.symm)
  rw [e, ← sub_le_iff_le_add']
  have hv := hd.rawFibers
  have hmv : ‖p.rawFibers v.g v.t - p.rawFibers v.g w.t‖ ≤ C * ‖v.t-w.t‖ := by
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le _ _ (mem_univ _) (mem_univ _)
    · exact fun _ _ => ((hv.smooth _).differentiable (by simp)).differentiableAt
    intro x _
    have := hv.le_norm (le_refl 1) v.g x
    rw [iteratedDeriv_one] at this
    refine ((le_mul_of_one_le_left (norm_nonneg _) ?_).trans this).trans ?_
    · rw [one_le_exp_iff, ha]; positivity
    · apply le_trans _ h₁
      simpa only [pow_one] using (hd.norm_rawFibers 1)
  exact ((le_abs_self _).trans hmv).trans (mul_le_mul_of_nonneg_left h.time hc.le)

lemma width_lower {A : Pole} (ha : A.IsAnchor) (x : TimeAxis)
    (hb : 0 < b) {β : ℝ}
    (h : ∀ u : TimeAxis, p (u/x) ≤ A (.inr u) + β * exp (-b * |(u/x).t|)) :
    p.mu - β * (2/b) ≤ A.width := by
  have h₁ := A.integrable_inr.comp_mul_right x
  have h₂ := (Profile.integrable_time_exp (G := GQ) hb).const_mul β
  rw [sub_le_iff_le_add, Pole.width_eq_add]
  simp only [ha _, integral_zero, zero_add]
  rw [← integral_mul_right_eq_self _ x,
    ← Profile.integral_time_exp (G := GQ) hb,
    ← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_mono p.integrable (h₁.add h₂)
  intro z
  simpa using h (z*x)

/-- Properties of a shadow after choosing bounds. -/
public structure Good (p : Profile) (F : Level) (C L : ℝ) (y : Tick) (A : Pole) : Prop where
  nonneg : 0 ≤ A
  covers : p.Covers A y.pole
  level : A.AtLevel F
  bound (u : TimeAxis) : A (.inr u) ≠ 0 →
    |u.t - y.cell.mid| ≤ L ∧ A (.inr u) ≤ C

variable {L β δ : ℝ} {y : Tick}

lemma Good.shrink {A} (hA : Good p F C L y A) {m : ℝ} (hm : 0 ≤ m) (h : m ≤ A.width) :
    ∃ A' : Pole, Good p F C L y A' ∧ A'.width = m := by
  rcases h.eq_or_lt with e|h
  · exact ⟨A,hA,e.symm⟩
  let c := m/A.width
  have hw := hm.trans_lt h
  have h₀ : 0 ≤ c := div_nonneg hm hw.le
  have h₁ : c ≤ 1 := (div_le_one hw).mpr h.le
  have ha : c • A ≤ A := by simpa using smul_le_smul_of_nonneg_right h₁ hA.nonneg
  refine ⟨c • A, ⟨smul_nonneg h₀ hA.nonneg,
    hA.covers.mono le_rfl ha le_rfl (hA.covers.left.smul c) y.isAnchor, hA.level.smul c, ?_⟩,
    by rw [Pole.width_smul]; exact div_mul_cancel₀ _ hw.ne'⟩
  intro u hu
  have h' := hA.bound u (right_ne_zero_of_mul hu)
  exact ⟨h'.1,(ha _).trans h'.2⟩

lemma Raw.small (h : Raw p F b C) (hβ : 0 < β)
    (hL : C ≤ β * exp (b*L)) (z : TimeAxis) (hz : L ≤ |z.t|) :
    p z ≤ β * exp (-b * |z.t|) := by
  refine (h.tail z).trans ((mul_le_mul_of_nonneg_right hL (exp_pos _).le).trans ?_)
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hz h.b_pos.le])) hβ.le

lemma Raw.upper (h : Raw p F b C) (z : TimeAxis) : p z ≤ C :=
  (h.tail z).trans (mul_le_of_le_one_right h.c_pos.le <| exp_le_one_iff.mpr <|
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [h.b_pos]) (abs_nonneg _))

lemma Raw.pays (h : Raw p F b C)
    (hδ' : δ ≤ 1) (hy : y.Thin δ)
    {u v w : TimeAxis} (hu : CloseTime F δ w u)
    (hv : CloseTime F δ y.cell.center v)
    (ht : |u.t - y.cell.mid| ≤ L) :
    u.R * (p (w/y.cell.center) - (2*C + exp (L+1))*δ) + v.R * y.depth ≤ p.thick u v := by
  have e : v.R ≤ u.R * exp (L+1) := by
    rw [TimeType.R,TimeType.R,← exp_add, exp_le_exp]
    have hv' := (abs_le.mp hv.time).1
    rw [TimeCell.center_t] at hv'
    linarith only [hv',hδ',(abs_le.mp ht).1]
  have hp := h.lip (hu.div hv)
  calc
    _ ≤ u.R * (p (u/v) + C*(δ+δ) - (2*C + exp (L+1))*δ) + u.R * exp (L+1) * δ :=
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hp _) u.R_pos.le)
        (mul_le_mul e hy.2 y.pos.le (v.R_pos.le.trans e))
    _ = p.thick u v := by rw [Profile.thick]; ring

lemma Raw.recover (h : Raw p F b C)
    (hδ : 0 < δ) (hβ : 0 < β)
    (hcost : (4*C + exp (L+1))*δ ≤ β * exp (-b*L))
    {u v w : TimeAxis} (hu : CloseTime F δ w u) (ht : |(u/v).t| ≤ L) :
    p (u/v) ≤ (p (w/v) - (2*C + exp (L+1))*δ)⁺ + β * exp (-b*|(u/v).t|) := by
  refine le_trans ?_ (add_le_add (le_posPart _) (hcost.trans ?_))
  · exact (h.lip (hu.symm.div (.refl (x := v) hδ.le))).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr h.b_pos.le))) hβ.le

lemma Raw.shadow (h : Raw p F b C)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β)
    (hL : C ≤ β * exp (b*L))
    (hcost : (4*C + exp (L+1))*δ ≤ β * exp (-b*L))
    (hy : y.Thin δ) (hF : F ≤ y.cell.F) :
    ∃ A : Pole, Good p F C L y A ∧ p.mu - β*(2/b) ≤ A.width := by
  let m := (2*C + exp (L+1))*δ
  have hm : 0 ≤ m := by have := h.c_pos; unfold m; positivity
  let x := y.cell.center
  let S := Ico (x.t-L) (x.t+L)
  obtain ⟨A,ha,hf,h₀,h₁⟩ := band (x.t-L) (x.t+L) F hδ
    (fun c => (p (c.center/x) - m)⁺)
  have inS (u : TimeAxis) (hu : A (.inr u) ≠ 0) : u.t ∈ S :=
    by_contra fun hn => hu (h₀ _ hn)
  have hin (u : TimeAxis) (hu : u.t ∈ S) :
      |u.t - x.t| ≤ L ∧ ∃ w, CloseTime F δ w u ∧ A (.inr u) = (p (w/x) - m)⁺ := by
    obtain ⟨c,hc,hf',hd,he⟩ := h₁ u hu
    exact ⟨abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩, c.center,
      (CloseTime.cell (subset_closure c.center_mem) (subset_closure hc)).mono hf'.ge hd, he⟩
  refine ⟨A, ⟨?_,⟨ha,y.isAnchor,?_⟩,hf,?_⟩, width_lower ha x h.b_pos ?_⟩
  · rintro (w|u)
    · exact (ha w).ge
    by_cases hu : u.t ∈ S
    · obtain ⟨_,w,_,e⟩ := hin u hu
      rw [e]; exact posPart_nonneg _
    · exact (h₀ u hu).ge
  · intro u v hu hv
    have hpos := (Pole.thick_pos _ _).mp hu
    obtain ⟨ht,w,hc,e⟩ := hin u (inS u hpos.ne')
    have hv' := Tick.thick_pos.mp hv
    have e' : A (.inr u) = p (w/x) - m := by
      rcases max_choice (p (w/x) - m) 0 with e'|e'
      · exact e.trans e'
      · exact absurd (e.trans e') hpos.ne'
    rw [Tick.thick_eq hv', Pole.thick, e']
    exact h.pays hδ' hy hc ((CloseTime.cell (subset_closure y.center_mem)
      (subset_closure hv')).mono hF hy.1) ht
  · intro u hu
    obtain ⟨ht,w,_,e⟩ := hin u (inS _ hu)
    exact ⟨ht,e.trans_le (max_le ((sub_le_self _ hm).trans (h.upper _)) h.c_pos.le)⟩
  · intro u
    by_cases hu : u.t ∈ S
    · obtain ⟨ht,w,hc,e⟩ := hin u hu
      rw [e]
      exact h.recover hδ hβ hcost hc ht
    · rw [h₀ _ hu,zero_add]
      apply h.small hβ hL
      rw [TimeType.div_t]
      exact le_of_not_gt fun hz => hu
        ⟨by linarith only [(abs_lt.mp hz).1], by linarith only [(abs_lt.mp hz).2]⟩

end cell

/-- All sufficiently thin ticks have shadows, with a common bound N. -/
public structure Window (p : Profile) (ε : ℝ) (F : Level) (N : ℝ) : Prop where
  ge : 1 ≤ N
  has (y : Tick) : F ≤ y.cell.F → y.Thin N⁻¹ →
    ∃ A : Pole, Good p F N N y A ∧ A.width = (p.mu - ε)⁺

variable {p : Profile} {F : Level}

lemma Good.mono {y : Tick} {A} {C L C' L' : ℝ} (h : Good p F C L y A)
    {F'} (hF : F ≤ F') (hc : C ≤ C') (hl : L ≤ L') :
    Good p F' C' L' y A :=
  ⟨h.nonneg,h.covers,h.level.mono hF,fun _ hu =>
    ⟨(h.bound _ hu).1.trans hl,(h.bound _ hu).2.trans hc⟩⟩

public lemma Window.mono {ε N : ℝ} (h : Window p ε F N)
    {F'} (hF : F ≤ F') {N'} (hN : N ≤ N') : Window p ε F' N' := by
  refine ⟨h.ge.trans hN, fun y hF' hy => ?_⟩
  have he := inv_anti₀ (zero_lt_one.trans_le h.ge) hN
  obtain ⟨A,ha,hw⟩ := h.has y (hF.trans hF') ⟨hy.1.trans he, hy.2.trans he⟩
  exact ⟨A,ha.mono hF hN hN,hw⟩

lemma Raw.window {b C : ℝ} (h : Raw p F b C) {ε β L N : ℝ}
    (hβ : 0 < β) (hε : β*(2/b) = ε)
    (hband : ell (β⁻¹ * C) ≤ b*L)
    (hn : 1 ≤ N) (hc : C ≤ N) (hl : L ≤ N)
    (hmesh : (exp (b*L) * β⁻¹) * (4*C + exp (L+1)) ≤ N) :
    Window p ε F N := by
  have hL : C ≤ β * exp (b*L) := by
    rw [← inv_mul_le_iff₀ hβ]
    refine le_trans ?_ (exp_le_exp.mpr hband)
    rw [exp_ell]
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have hn' := zero_lt_one.trans_le hn
  have hcost : (4*C + exp (L+1))*N⁻¹ ≤ β * exp (-b*L) := by
    rwa [mul_inv_le_iff₀ hn', ← inv_mul_le_iff₀ (by positivity : 0 < β*exp (-b*L)),
      mul_inv_rev, neg_mul, exp_neg, inv_inv]
  refine ⟨hn,fun y hF hy => ?_⟩
  obtain ⟨A,ha,hw⟩ := h.shadow (inv_pos.mpr hn') (inv_le_one_of_one_le₀ hn)
    hβ hL hcost hy hF
  rw [hε] at hw
  exact (ha.mono le_rfl hc hl).shrink (posPart_nonneg _)
    (max_le hw (Pole.width_nonneg ha.nonneg))

section family
variable {I K : Type} {u ε : I → ℝ}

lemma window {p : I → Seam} (hp : Controlled u p)
    (he : ∀ i, 0 < ε i) (hε : ExpLin u (fun i => (ε i)⁻¹)) :
    ∃ (F : Level) (N : I → ℝ), ExpLin u N ∧ ∀ i, Window (p i).toProfile (ε i) F (N i) := by
  obtain ⟨F,hF⟩ := hp.seam_level
  obtain ⟨a,ha,hd⟩ := hp.seam_decay
  let b := (a-1/2)/2
  have hb : 0 < b := half_pos (sub_pos.mpr ha)
  let C i := max (max (1 : ℝ) ((p i).decayNorm a 0)) (3*(p i).decayNorm a 1)
  have hr i : Raw (p i).toProfile F b (C i) :=
    raw (hF i) (hd.decay i) hb (by unfold b; ring)
      (zero_lt_one.trans_le (le_max_of_le_left (le_max_left ..)))
      (le_max_of_le_left (le_max_right ..)) (le_max_right ..)
  have hc : ExpLin u C :=
    ((ExpLin.const _ _).max (hd.norm 0)).max ((ExpLin.const _ _).mul (hd.norm 1))
  let β i := ε i * (b/2)
  have hβ : ExpLin u (fun i => (β i)⁻¹) :=
    ((ExpLin.const u ((b/2)⁻¹)).mul hε).congr (fun _ => (mul_inv_rev ..).symm)
  let L i := ell ((β i)⁻¹ * C i) / b
  have hl : Lin u L := (hβ.mul hc).ell.div_const b
  let X i := (exp (b*L i) * (β i)⁻¹) * (4*C i + exp (L i+1))
  have hx : ExpLin u X :=
    ((hl.const_mul b).exp.mul hβ).mul (((ExpLin.const _ _).mul hc).add
      (hl.add (Lin.const _ _)).exp)
  refine ⟨F,_,((ExpLin.const _ 1).max hc).max (hl.expLin.max hx), fun i => ?_⟩
  have hβε : β i * (2/b) = ε i := by unfold β; field_simp
  have hband : ell ((β i)⁻¹ * C i) = b * L i :=
    (mul_div_cancel₀ _ hb.ne').symm
  exact (hr i).window (mul_pos (he i) (half_pos hb)) hβε hband.le
    (le_max_of_le_left (le_max_left ..)) (le_max_of_le_left (le_max_right ..))
    (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))

/-- Common majorant for finitely many exponentially bounded quantities. -/
public lemma common_expLin [Finite K] {M : I → K → ℝ}
    (h : ∀ k, ExpLin u (fun i => M i k)) :
    ∃ N : I → ℝ, ExpLin u N ∧ ∀ i, 1 ≤ N i ∧ ∀ k, M i k ≤ N i := by
  classical
  let := Fintype.ofFinite K
  suffices ∀ s : Finset K, ∃ N, ExpLin u N ∧ ∀ i, 1 ≤ N i ∧ ∀ k ∈ s, M i k ≤ N i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, .const _ 1, by simp⟩
  | insert k s _ ih =>
    obtain ⟨N,hN,hn⟩ := ih
    refine ⟨_,hN.max (h k), fun i => ⟨le_max_of_le_left (hn i).1, fun j hj => ?_⟩⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_max_right ..
    · exact le_max_of_le_left ((hn i).2 _ hj)

public lemma windows [Finite K] {p : I → K → Seam}
    (hp : ∀ k, Controlled u (fun i => p i k))
    (he : ∀ i, 0 < ε i) (hε : ExpLin u (fun i => (ε i)⁻¹)) :
    ∃ (F : Level) (N : I → ℝ), ExpLin u N ∧
      ∀ i, 1 ≤ N i ∧ ∀ k, Window (p i k).toProfile (ε i) F (N i) := by
  choose E M hM hw using fun k => window (hp k) he hε
  obtain ⟨F,hF⟩ := (Set.finite_range E).bddAbove
  obtain ⟨N,hN,hn⟩ := common_expLin (M := fun i k => M k i) hM
  exact ⟨F,N,hN,fun i => ⟨(hn i).1,fun k => (hw k i).mono (hF ⟨k,rfl⟩) ((hn i).2 k)⟩⟩
end family

public theorem smooth_thin (hp : p.Smooth) (_hn : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (R : ℝ) (δ : ℝ), 0 < δ ∧ 0 < R ∧
      ∀ y : Tick, F ≤ y.cell.F → y.Thin δ →
      ∃ A : Pole, 0 ≤ A ∧ p.Covers A y.pole ∧ A.width = (p.mu - ε)⁺ ∧
        ∀ u, A (.inr u) ≠ 0 → |u.t - y.cell.mid| ≤ R := by
  obtain ⟨F,N,_,hw⟩ := window (Controlled.const (fun _ : Unit => 0) (⟨p,hp⟩ : Seam))
    (ε := fun _ => ε) (fun _ => hε) (.const _ _)
  have hN := zero_lt_one.trans_le (hw ()).ge
  refine ⟨F,N (),(N ())⁻¹,inv_pos.mpr hN,hN,fun y hF hy => ?_⟩
  obtain ⟨A,ha,hw⟩ := (hw ()).has y hF hy
  exact ⟨A,ha.nonneg,ha.covers,hw,fun u hu => (ha.bound u hu).1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof
