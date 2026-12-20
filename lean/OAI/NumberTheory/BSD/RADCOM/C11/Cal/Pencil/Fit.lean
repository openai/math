module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Spool
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.WidthMean

/-!
# Quantitative estimates from the game

Tune two weights b,c for the scalar potential argument. Then,
given the compatibility of width, dispersion and trace with
that argument, we have pencil selection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

def loss : ℝ := 2 * (thetaCost : ℝ)^2 + 1

private def Prices (K γ K' : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 ≤ ε →
  ∃ (b c : ℝ), 0 ≤ b ∧ 0 ≤ c ∧ c ≤ b ∧ 2 / Real.sqrt n ≤ b ∧
  ∀ (w d t w' d' t' : ℝ),
    N ≤ n → γ ≤ w → d ≤ K^2 → -(ε * Real.sqrt n) ≤ t →
    w' ≤ 2 * K → 0 ≤ d' → t' ≤ K * (ε * Real.sqrt n) →
    w + c * t - b * (loss * d + 2) ≤ w' - b * d' + c * t' →
    γ / 2 ≤ w' ∧ d' ≤ (K')^2 ∧
      -(K' * (ε + 1 / Real.sqrt n) * Real.sqrt n) ≤ t'

private theorem prices {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ (K' : ℝ) (N : ℕ), K ≤ K' ∧ Prices K γ K' N := by
  have hl : 0 ≤ loss := by unfold loss; positivity
  let D := loss * K^2 + 3 + K
  have hD : 0 < D := by unfold D; positivity
  let b := (γ/2) / D
  have hb : 0 < b := by unfold b; positivity
  have hbD : b * (loss * K^2 + 3 + K) = γ / 2 := div_mul_cancel₀ _ hD.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2).eventually
      (ge_mem_nhds hb)
  let K' := max K (2*K / b)
  have hK' : 1 ≤ K' := hK.trans (le_max_left ..)
  have key : 2*K ≤ b*K' := (div_le_iff₀' hb).mp (le_max_right ..)
  refine ⟨K', N, le_max_left .., fun n hn ε hε => ?_⟩
  have hR : 0 < Real.sqrt n := by positivity
  by_cases hn' : N ≤ n
  swap
  · refine ⟨_, 0, ?_, le_rfl, ?_, le_rfl, fun _ _ _ _ _ _ h => (hn' h).elim⟩ <;> positivity
  let c := b / (ε * Real.sqrt n + 1)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c * (ε * Real.sqrt n + 1) = b := div_mul_cancel₀ _ (by positivity)
  have hc'' : c * (ε * Real.sqrt n) ≤ b := by linarith only [hc',hc]
  refine ⟨b, c, hb.le, hc.le, ?_, hN n hn', ?_⟩
  · exact div_le_self hb.le (le_add_of_nonneg_left (by positivity))
  intro w d t w' d' t' _ hw hd ht hw' hd' ht' h
  have cert : γ/2 + b*K ≤ w' - b*d' + c*t' := by
    linear_combination h + hw + c * ht + hc'' + b*loss * hd + hbD
  have cert' : γ/2 + b*d' ≤ w' := by
    linear_combination cert + K * hc'' + c * ht'
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans cert', ?_, ?_⟩
  · refine le_trans (?_ : d' ≤ K') (le_self_pow₀ hK' (by norm_num))
    apply le_of_mul_le_mul_left _ hb
    exact (le_add_of_nonneg_left (half_pos hγ).le).trans (cert'.trans (hw'.trans key))
  · rw [mul_assoc, add_mul, div_mul_cancel₀ _ hR.ne']
    apply le_of_mul_le_mul_left _ hc
    linear_combination cert + hw' + key - K' * hc' + b * hd' +
      (mul_nonneg hb.le (zero_le_one.trans hK)) + (half_pos hγ).le

section
variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

def P (y : A.W.Flag) : PermObj C A.Λ A.I := { A.P with F := y }

def W (y : A.W.Flag) : ℝ := (P A y).pooledWidth A.n / A.n

def spool (c : Chart A.W.columnShell ℝ) : Spool A.W A.I A.Λ :=
  ⟨A.grid.letter, A.P.π, c⟩

lemma spool_g (c) : (spool A c).g = A.paper.letter := rfl

structure Reels (c : Chart A.W.columnShell ℝ) : Prop where
  sound : (spool A c).Sound
  reg (Y) : c.single.FinReg Y ↔ A.h.FinReg Y
  trace (Y) : A.h.FinReg Y → c.single.fd Y = A.tr Y

structure Cover : Prop where
  disp (c y) : (spool A c).dispersion y = (P A y).dispersion
  lip (y z) : W A z ≤ W A y + 2 / Real.sqrt A.n * dist y z
  charges (c) : (spool A c).Charges (W A)

private lemma size_le (hrk : A.W.rk = 1) {y : A.W.Flag} {L} (hcap : InCap (-L) L y) :
    size y ≤ L := by
  have e : rate A.W.Flag = 1 := (total_obj (X := A.W.Flag)).symm.trans hrk
  simpa only [e, Real.sqrt_one, mul_one] using hcap.size_le_sqrt

variable [C.Ab] [C.Rectangle] [SectionBasic] [SectionPencil]
variable {A} {K γ K' : ℝ} {N : ℕ} {β : Beta} {ε : ℝ}

private lemma choose (hK' : K ≤ K') (hp : Prices K γ K' N) (hε : 0 ≤ ε)
    (h : A.Valid β K γ ε) {c} (hc : Reels A c) (hw : Cover A) :
    ∃ m : Mixed A, m.Valid ∧
      (N ≤ A.n → m.Bounds K' (γ/2) (K' * (ε + 1 / Real.sqrt A.n))) := by
  obtain ⟨b,r,hb,hr,hbr,hlip,hfit⟩ := hp A.n h.n ε hε
  obtain ⟨p,y,hits,hcap,hy,hd,hplayed⟩ :=
    (spool A c).play (W A) _ hc.sound (hw.charges _) h.raw.rk
      h.width.bound (fun t f => h.zone f t) (fun a t => h.shift a t)
      ((hc.reg _).mpr h.reg) hb hr hbr
      (fun u v => (hw.lip u v).trans (by gcongr))
  let m : Mixed A := ⟨p, y⟩
  have hy' := (hc.reg _).mp hy
  refine ⟨m, ⟨hits,hy',hd⟩, fun hN => ?_⟩
  rw [hw.disp, hw.disp, spool_g, show (spool A c).h = c from rfl,
    hc.trace _ h.reg, hc.trace _ hy'] at hplayed
  have hn : 0 < (A.n : ℝ) := by exact_mod_cast h.n
  have rk := h.raw.rk
  have w_lo : γ ≤ W A A.P.F := by
    apply (le_div_iff₀ hn).mpr
    change _ ≤ A.P.pooledWidth A.n
    simpa only [rk,mul_one] using h.width.width_ge
  have d_hi : A.P.dispersion ≤ K^2 := by
    simpa only [rk,mul_one] using h.width.dispersion_le
  have w_hi : W A y ≤ 2 * K := by
    apply (div_le_iff₀ hn).mpr
    refine ((P A y).pooledWidth_le hcap _).trans ?_
    rw [show (P A y).X.total.rk = 1 from rk, mul_one, mul_assoc, mul_assoc, Real.mul_self_sqrt hn.le]
    exact (mul_assoc ..).ge
  have d_lo : 0 ≤ (P A y).dispersion := by
    rw [← hw.disp c]
    exact (spool A c).P.disp_nonneg ..
  have t_hi : A.tr y + (A.paper.letter.price p.atlas p.tr).fd y ≤ K * (ε * Real.sqrt A.n) :=
    calc
      _ ≤ A.tr y := add_le_of_nonpos_right
            (A.paper.letter.price_nonpos p.tr_nonneg hits.tr_zero hd)
      _ ≤ ε * size y := h.upper _ hy'
      _ ≤ ε * (K * Real.sqrt A.n) := mul_le_mul_of_nonneg_left (size_le A rk hcap) hε
      _ = _ := mul_left_comm ..
  obtain ⟨w,d,t⟩ := hfit _ _ _ _ _ _ hN w_lo d_hi h.lower w_hi d_lo t_hi hplayed
  refine ⟨⟨h.width.pos,hy'.simple,?_,?_,?_⟩, t⟩
  · have k := mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg A.n)
    exact hcap.mono (neg_le_neg k) k
  · exact d.trans (show K'^2 ≤ K'^2 * A.P.X.total.rk by rw [rk,mul_one])
  · change _ * A.P.X.total.rk ≤ _
    rw [rk, mul_one]
    exact (le_div_iff₀ hn).mp w

end

/-- Selection from local compatibilities. -/
theorem selection [SectionBasic] [SectionPencil]
    (h : ∀ {C : Sheet} [C.Ab] [C.Linear KB] [C.Length] [C.Complete]
      [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]
      {A : StageA C} {β : Beta} {K γ ε},
      A.Valid β K γ ε → Cover A ∧ ∃ c, Reels A c) :
    Selection where
  choose K γ hK hγ := by
    obtain ⟨K', N, hK', hp⟩ := prices hK hγ
    refine ⟨K', N, hK.trans hK', ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hε hA
    obtain ⟨hw,c,hc⟩ := h hA
    exact choose hK' hp hε hA hc hw

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
