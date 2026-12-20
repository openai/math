module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.MRP.Gain
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Catalysis in a rank ultraproduct

Iterate the booster componentwise; normalize catalysts by tensoring so
their ranks lie in [1,2]; in the ultralimit we reach full crossing.
For general arrows it suffices to use right fractions (change source
by an isomorphism).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP
open Arr Ob OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

section Component
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]

private theorem normalize (small : ∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1)
    {r : ℝ} (hr : 0 < r) : ∃ Y : C.Ob, 1 ≤ r * Y.rk ∧ r * Y.rk ≤ 2 := by
  obtain ⟨X,hx,kx⟩ := small
  have pow (Z : C.Ob) (n : ℕ) : (Z ^ n).rk = Z.rk ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, rk_one]
    | succ n ih => rw [pow_succ, pow_succ, rk_mul, ih]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hr) kx

  have h : 0 < r * X.rk^n := by positivity
  have k : 1 ≤ 1 / (r * X.rk^n) := by
    rw [le_div_iff₀ h, one_mul, mul_comm]
    exact ((lt_div_iff₀ hr).mp hn).le
  obtain ⟨m,h1,h2⟩ := exists_nat_pow_near k (by norm_num : (1:ℝ)<2)
  refine ⟨X^n * (1 ⊞ 1)^(m+1), ?_⟩
  rw [rk_mul, pow, pow, rk_plus, rk_one, one_add_one_eq_two]
  constructor
  · rw [← mul_assoc, mul_comm]
    exact ((div_lt_iff₀ h).mp h2).le
  · rw [pow_succ]
    linarith only [(le_div_iff₀ h).mp h1]

variable [C.PureRects]

private theorem close_square {X : C.Ob} {A B : C.Cut}
    (ha : A ≤ X.full) (hb : B ≤ X.full) (n : ℕ) :
    ∃ W : C.Ob, 0 < W.rk ∧ ∃ f, (f :ₒ X * W ⟶ X * W) ∧
      f.Adequate (X * W) (A * W.full) (B * W.full) (boostRate n) := by
  rcases X.rk_nonneg.eq_or_lt with hz|hx
  · refine ⟨1, by rw [rk_one]; exact one_pos, ?_⟩
    rw [mul_one, full_one, mul_one, mul_one]
    refine ⟨X.id, by wt, ?_⟩
    have h := adequate_start X.id X A B
    unfold Adequate at h ⊢
    rw [← hz, mul_zero] at h ⊢
    exact h

  induction n with
  | zero =>
    exact ⟨1, by rw [rk_one]; exact one_pos, (X*1).id, by wt, adequate_start ..⟩
  | succ n ih =>
    obtain ⟨W,hw,f,hf,k⟩ := ih
    refine ⟨W * (X*W) * (1 ⊞ 1), ?_, boost (X*W) f, ?_⟩
    · rw [rk_mul, rk_mul, rk_mul, rk_plus, rk_one]
      positivity
    · have k' := k.step hf (Cut.mul_le_full ha le_rfl) (Cut.mul_le_full hb le_rfl)
      rw [full_mul, full_mul, ← mul_assoc X, ← mul_assoc X W,
        ← mul_assoc A, ← mul_assoc B, ← mul_assoc A W.full, ← mul_assoc B W.full]
      exact ⟨boost_on .., k'⟩

private theorem close_square_norm (small : ∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1)
    (a b : C.Arr) (mid : a.tgt = b.src) (n : ℕ) :
    ∃ W : C.Ob, 1 ≤ W.rk ∧ W.rk ≤ 2 ∧ ∃ f, (f :ₒ a.tgt * W ⟶ b.src * W) ∧
      min (len a * W.rk) (len b * W.rk) - len (b * W.id ⊚ f ⊚ a * W.id)
        ≤ boostRate n * (a.tgt.rk * W.rk) := by
  have ha := a.im_le_full
  have hb : b.ker ≤ a.tgt.full := by wt
  obtain ⟨W,hw,f,hf,k⟩ := close_square ha hb n
  obtain ⟨Y,hY,kY⟩ := normalize small hw
  refine ⟨W*Y, by rwa [rk_mul], by rwa [rk_mul], f * Y.id, by wt, ?_⟩
  have k' := k.mul hf (Cut.mul_le_full ha le_rfl) (Cut.mul_le_full hb le_rfl) Y
  have ker : a.tgt.rk - len b.ker = len b := by rw [mid, ← b.len_add_ker, add_sub_cancel_right]
  rw [Adequate, mul_assoc a.tgt, mul_assoc a.im, mul_assoc b.ker, ← full_mul,
    Cut.len_mul ha le_rfl, Cut.len_mul hb le_rfl, len_im, len_full, rk_mul a.tgt, ← sub_mul, ker] at k'
  rwₒ [← gain_cross, im_mul, im_id, ker_mul_id]
  exact k'

private theorem close_cross
    (a b : C.Arr) (n : ℕ) :
    ∃ (W : C.Ob), ∃ f, 1 ≤ W.rk ∧ W.rk ≤ 2 ∧ (f :ₒ a.tgt * W ⟶ b.src * W) ∧
      ((∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1) →
        min (len a * W.rk) (len b * W.rk) - len (b * W.id ⊚ f ⊚ a * W.id)
          ≤ boostRate n * ((a.tgt.rk + b.src.rk) * W.rk)) := by
  by_cases! small : ¬ ∃ X : C.Ob, 0 < X.rk ∧ X.rk < 1
  · exact ⟨1, (a.tgt * 1).zero (b.src * 1), by rw [rk_one], by rw [rk_one]; norm_num,
      by wt, fun h => (small h).elim⟩
  obtain ⟨W,hw,kw,f,hf,k⟩ := close_square_norm small
    (a.tgt.inl b.src ⊚ a) (b ⊚ a.tgt.snd b.src) (by wt) n
  refine ⟨W,a.tgt.snd b.src * W.id ⊚ f ⊚ a.tgt.inl b.src * W.id, hw, kw, by wt, fun _ => ?_⟩
  rwₒ [(mono_inl ..).len_comp, (epi_snd ..).len_comp, tgt_comp, tgt_inl,
    rk_plus, comp_mul_id, comp_mul_id, comp_assoc] at k
  rwa [comp_assoc, comp_assoc]

end Component

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
variable {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Biexact]
  [∀ i, (C i).Rectangle] [∀ i, (C i).Length] [∀ i, (C i).ProductLength]

private theorem match_arr
    (small : ∃ X : (UP U C).Ob, 0 < X.rk ∧ X.rk < 1)
    {a b : ∀ i, (C i).Arr} (ha : FitsArr U a) (hb : FitsArr U b)
    (h : len (arr U a) = len (arr U b)) :
    ∃ W : (UP U C).Ob, 0 < W.rk ∧
      ∃ f, (f :ₒ (arr U a).tgt * W ⟶ (arr U b).src * W) ∧
        len (arr U b * W.id ⊚ f ⊚ arr U a * W.id) = len (arr U a) * W.rk := by
  have often : ∀ᶠ i in (U : Filter ι), ∃ X : (C i).Ob, 0 < X.rk ∧ X.rk < 1 := by
    obtain ⟨X,hx,kx⟩ := small
    obtain ⟨x,fit,rfl⟩ := ob_lift X
    exact ((ob_rk fit).eventually (Ioo_mem_nhds hx kx)).mono fun i hi => ⟨x i, hi⟩
  obtain ⟨n,hn⟩ := FreeUl.exists_tendsto (U := U)
  have tn : Tendsto (fun i => boostRate (n i)) U (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds).const_div_atTop _

  choose W f hw kw hf bound using fun i => close_cross (a i) (b i) (n i)
  have fw : Fits U W := ⟨2, .of_forall kw⟩
  have ff : FitsArr U f :=
    .of_on (ha.tgt.mul fw) (hb.src.mul fw) (.of_forall hf)
  have tw := ob_rk fw
  refine ⟨ob U W, lt_of_lt_of_le one_pos (ge_of_tendsto' tw hw), arr U f, ?_, ?_⟩
  · rw [tgt_arr, src_arr, ← ob_mul ha.tgt fw, ← ob_mul hb.src fw]
    exact arr_on (.of_forall hf)
  apply le_antisymm
  · apply (len_comp_le_right ..).trans
    apply (len_comp_le_right ..).trans
    rw [tensor_length, len_id]
  · have fa := ha.mul fw.id
    have fb := hb.mul fw.id
    have k := le_of_tendsto_of_tendsto
      ((((arr_len ha).mul tw).min ((arr_len hb).mul tw)).sub
        (arr_len (fb.comp (ff.comp fa))))
      (tn.mul (((ob_rk ha.tgt).add (ob_rk hb.src)).mul tw))
      (often.mono fun i hi => bound i hi)
    rw [← h, min_self, zero_mul, sub_nonpos, arr_comp fb (ff.comp fa), arr_comp ff fa,
      arr_mul hb fw.id, arr_mul ha fw.id, arr_id fw] at k
    exact k

/-- Rank ultraproducts with some fractional rank are catalytic. -/
public theorem catalytic
    (small : ∃ X : (UP U C).Ob, 0 < X.rk ∧ X.rk < 1) :
    (UP U C).Catalytic where
  match_equal a b h := by
    obtain ⟨s,x,ds,hx,ms,ex⟩ := exists_fraction a
    obtain ⟨t,y,dt,hy,mt,ey⟩ := exists_fraction b
    obtain ⟨W,hw,f,hf,k⟩ := match_arr small hx hy (by
      rw [← ex, ← ey, ds.iso.epi.len_comp ms, dt.iso.epi.len_comp mt, h])
    rw [← ex, ← ey, tgt_comp, src_comp] at hf
    rwₒ [← ex, ← ey, comp_mul_id, comp_mul_id, ds.iso.epi.len_comp] at k
    refine ⟨W,hw,arr U t * W.id ⊚ f, by wt, ?_⟩
    rwₒ [← ((ds.iso.mul (iso_id W)).epi.len_comp
      (f := arr U s * W.id))]
    simpa only [comp_assoc] using k

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
