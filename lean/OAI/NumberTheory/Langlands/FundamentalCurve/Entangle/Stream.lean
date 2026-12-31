module

public import OAI.NumberTheory.Langlands.FuelAxial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimPD
public import OAI.NumberTheory.Langlands.RankLimit.RelaxExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-!
# Energy-bounded chart limits: scalar values
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

structure Stream (q : RankLimit U L s M) (ι : Type) [Fintype ι] where
  c : ∀ i, Chart (L i) ι
  κ : Fin 2 → ℝ
  e : I → Form (Test ι)
  scale : ∀ i, 0 < s i
  ax : ∀ i, AX (c i) κ (e i)
  low : ∀ X ∈ tests ι, ∀ Y ∈ tests ι, ∃ b : ℝ, ∀ᶠ i in U.f, b ≤ s i * e i X Y
  high : ∀ X ∈ tests ι, ∃ C, ∀ᶠ i in U.f, s i * ((c i).w X).toReal ≤ C

namespace Stream

variable (S : Stream q ι)

def val (X) := q.val (fun i => (S.c i).extD X)

def cap (X) := q.relax (fun i => (S.c i).extD X)

def atCut (X : Test ι) (a : ∀ i, L i) (i) := s i * (S.c i).d X (a i)

def extCut (X : Test ι) (a : ∀ i, L i) (i : I) : EReal :=
  (s i : EReal) * (S.c i).extD X (a i)

theorem on {a i} (ha : (S.c i).reg (a i)) : S.extCut X a i = S.atCut X a i := by
  simp [extCut, atCut, Chart.extD,ha]

theorem off {a i} (ha : ¬(S.c i).reg (a i)) : S.extCut X a i = ⊥ := by
  simp [extCut,Chart.extD,ha, EReal.coe_mul_bot_of_pos (S.scale i)]

theorem tendsto_val (X a) : Tendsto (S.extCut X a) U.f (𝓝 (S.val X a)) :=
  q.tendsto_val _ _

theorem le (X a) : S.val X a ≤ S.cap X (q a) :=
  q.le_relax _ _ (S.tendsto_val X a)

theorem cap_le {y b} (h : ∀ a, q a = y → S.val X a ≤ b) : S.cap X y ≤ b := by
  apply q.relax_le
  intro a ha z hz
  exact (tendsto_nhds_unique hz (S.tendsto_val X a)).trans_le (h a ha)

theorem regularly {a} (h : S.val X a ≠ ⊥) : ∀ᶠ i in U.f, (S.c i).reg (a i) := by
  filter_upwards [(S.tendsto_val X a).eventually_ne h] with i hi
  exact of_not_not (fun hn => hi (S.off hn))

theorem hit {a t} (h : S.val X a = (t : ℝ)) : Tendsto (S.atCut X a) U.f (𝓝 t) := by
  rw [← EReal.tendsto_coe, ← h]
  refine (S.tendsto_val X a).congr' ?_
  filter_upwards [S.regularly (by rw [h]; exact EReal.coe_ne_bot _)] with i hi
  exact S.on hi

theorem of_hit {a t} (ha : ∀ᶠ i in U.f, (S.c i).reg (a i))
    (h : Tendsto (S.atCut X a) U.f (𝓝 t)) : S.val X a = (t : ℝ) :=
  tendsto_nhds_unique (S.tendsto_val X a) <|
    (EReal.tendsto_coe.mpr h).congr' (ha.mono (fun _ hi => (S.on hi).symm))

theorem high_bill (hx : X ∈ tests ι) :
    ∃ C, ∀ᶠ i in U.f, s i * billRaw (S.c i).reg ((S.c i).d X) ≤ C :=
  S.high _ hx

variable [∀ i, CutOK (L i)]

theorem upper (hx : X ∈ tests ι) :
    ∃ C, ∀ᶠ i in U.f, ∀ x, (S.c i).reg x → s i * (S.c i).d X x ≤ C := by
  obtain ⟨C,h⟩ := S.high_bill hx
  obtain ⟨R,r⟩ := (q.tendsto_rk ⊤).isBoundedUnder_le
  refine ⟨(C+R)/2, ?_⟩
  filter_upwards [h,r] with i hi ri
  change s i * rk (⊤ : L i) ≤ R at ri
  intro x hx'
  have hs := (S.scale i).le
  linarith [mul_le_mul_of_nonneg_left (((S.ax i).paid hx).cash hx' zero_le_one) hs,
    mul_le_mul_of_nonneg_left (rk_mono (show x ≤ ⊤ from le_top)) hs]

theorem cap_upper (hx : X ∈ tests ι) : ∃ C : ℝ, ∀ y, S.cap X y ≤ C := by
  obtain ⟨C,h⟩ := S.upper hx
  refine ⟨C, fun y => S.cap_le ?_⟩
  intro a _
  apply le_of_tendsto (S.tendsto_val X a)
  filter_upwards [h] with i hi
  by_cases e : (S.c i).reg (a i)
  · rw [S.on e]
    exact EReal.coe_le_coe_iff.mpr (hi _ e)
  · rw [S.off e]; exact bot_le

theorem cap_ne (hx : X ∈ tests ι) (y) : S.cap X y ≠ ⊤ :=
  let ⟨_,h⟩ := S.cap_upper hx
  ((h y).trans_lt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _))).ne

theorem val_ne (hx : X ∈ tests ι) (a) : S.val X a ≠ ⊤ :=
  ((S.le X a).trans_lt (lt_top_iff_ne_top.mpr (S.cap_ne hx _))).ne

theorem val_real (hx : X ∈ tests ι) {a} (ha : S.val X a ≠ ⊥) :
    ∃ t : ℝ, S.val X a = t := ⟨_, (EReal.coe_toReal (S.val_ne hx _) ha).symm⟩

omit [∀ i, CutOK (L i)] in
theorem val_bot (X) : S.val X ⊥ = 0 := by
  rw [← EReal.coe_zero]
  refine S.of_hit (Eventually.of_forall (fun i => (S.c i).reg_bot)) ?_
  apply tendsto_const_nhds.congr
  simp [atCut]

theorem top_ok (hx : X ∈ tests ι) : S.val X ⊤ ≠ ⊥ := by
  obtain ⟨C,h⟩ := S.high_bill hx
  obtain ⟨R,r⟩ := (q.tendsto_rk ⊤).isBoundedUnder_le
  have : (↑(-(C+R)/2 : ℝ) : EReal) ≤ S.val X ⊤ := by
    apply ge_of_tendsto (S.tendsto_val X ⊤)
    filter_upwards [h,r] with i hi ri
    change s i * rk (⊤ : L i) ≤ R at ri
    rw [S.on (by exact (S.c i).reg_top), EReal.coe_le_coe_iff]
    change _ ≤ s i * (S.c i).d X ⊤
    have e := ((S.ax i).paid hx).cash_dual (S.c i).reg_bot zero_le_one
    simp at e
    linarith [mul_le_mul_of_nonneg_left e (S.scale i).le]
  exact ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le this).ne'

private theorem sign {t C : ℝ} (h : ∀ N : ℝ, 0 ≤ N → 2*N*t ≤ C) : t ≤ 0 := by
  by_contra! ht
  have c := h 0 le_rfl
  have h' := h ((C+1)/t) (div_nonneg (by linarith) ht.le)
  rw [mul_assoc,div_mul_cancel₀ _ ht.ne'] at h'
  linarith

theorem cap_bot [CutOK M] (hx : X ∈ tests ι) : S.cap X ⊥ = 0 := by
  refine le_antisymm (S.cap_le ?_) (by simpa [val_bot] using S.le X ⊥)
  intro a ha
  by_cases g : S.val X a = ⊥
  · rw [g]; exact bot_le
  obtain ⟨t,ht⟩ := S.val_real hx g
  obtain ⟨C,h⟩ := S.high_bill hx
  rw [ht, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  apply sign (C := C)
  intro N hn
  have u := ((S.hit ht).const_mul (2*N)).sub ((q.tendsto_rk a).const_mul (N^2))
  rw [ha, rk_bot, mul_zero, sub_zero] at u
  apply le_of_tendsto u
  filter_upwards [h,S.regularly g] with i hi ri
  simp only [atCut]
  linarith [mul_le_mul_of_nonneg_left (((S.ax i).paid hx).cash ri hn) (S.scale i).le]

theorem cap_top (hx : X ∈ tests ι) : S.cap X ⊤ = S.val X ⊤ := by
  refine le_antisymm (S.cap_le ?_) (by simpa using S.le X ⊤)
  intro a ha
  by_cases g : S.val X a = ⊥
  · rw [g]; exact bot_le
  obtain ⟨t,ht⟩ := S.val_real hx g
  obtain ⟨v,hv⟩ := S.val_real hx (S.top_ok hx)
  obtain ⟨C,h⟩ := S.high_bill hx
  rw [ht, hv, EReal.coe_le_coe_iff, ← sub_nonpos]
  apply sign (C := C)
  intro N hn
  have u := (((S.hit ht).sub (S.hit hv)).const_mul (2*N)).sub
    (((q.tendsto_rk ⊤).sub (q.tendsto_rk a)).const_mul (N^2))
  rw [ha, show q ⊤ = ⊤ by simp, sub_self, mul_zero, sub_zero] at u
  apply le_of_tendsto u
  filter_upwards [h,S.regularly g] with i hi ri
  simp only [atCut,Pi.top_apply]
  linarith [mul_le_mul_of_nonneg_left (((S.ax i).paid hx).cash_dual ri hn) (S.scale i).le]

theorem val_add (hx : X ∈ tests ι) (hy : Y ∈ tests ι) (a) :
    S.val (X+Y) a = S.val X a + S.val Y a := by
  apply tendsto_nhds_unique (S.tendsto_val (X+Y) a)
  refine (Tendsto.comp (EReal.continuousAt_add (.inl (S.val_ne hx _)) (.inr (S.val_ne hy _)))
    ((S.tendsto_val X a).prodMk_nhds (S.tendsto_val Y a))).congr ?_
  intro i
  change S.extCut X a i + S.extCut Y a i = _
  by_cases h : (S.c i).reg (a i)
  · simp [S.on h, atCut, Chart.d_add, mul_add]
  · simp [S.off h]

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
