module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim

/-!
# Test grid forcing the joint-rank law
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open Filter Real Topology SharedCat _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace Harbor

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff} (H : Harbor A t)
  {c : Coords σ} {w r : ℝ}

namespace Test

/-! The test frequency strip begins at r and runs for length
≤ r² (a full period). We test an entire grid of boxes of length
1/r, in all colors, at thickness w/(r²+2r). This schedule
uses the fixed-window lower bounds for crossing dues and avoids
an iterated limit. -/

def n (r : ℝ) := ⌊r^3⌋₊
def h (w r : ℝ) := w / (r^2 + 2*r)

def mass (w r : ℝ) := (n r : ℝ) * (h w r * r⁻¹)
def tailN (r : ℝ) := (n r : ℝ) / exp r

lemma h_pos (hw : 0 < w) (hr : 0 < r) : 0 < h w r := by unfold h; positivity

lemma ratio_lim : Tendsto (fun r => (n r : ℝ) / r^3) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))

lemma tail_lim : Tendsto tailN atTop (𝓝 0) := by
  have e := ratio_lim.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)
  rw [one_mul] at e
  refine e.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),exp_neg,tailN,div_eq_mul_inv]

lemma main_lim (w : ℝ) : Tendsto (fun r => h w r * r^2) atTop (𝓝 w) := by
  have e : Tendsto (fun r : ℝ => 1 + 2/r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.add
      (tendsto_const_nhds.div_atTop (a := (2:ℝ)) tendsto_id)
  have e' := tendsto_const_nhds (x := w) |>.div e one_ne_zero
  rw [div_one] at e'
  refine e'.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  simp only [h,Pi.div_apply]
  field_simp

lemma mul_lim (w : ℝ) : Tendsto (fun r => h w r * r) atTop (𝓝 0) :=
  ((main_lim w).div_atTop tendsto_id).congr' ((eventually_gt_atTop 0).mono fun r hr => by
    simp only [id_eq]; field_simp)

lemma h_lim (w : ℝ) : Tendsto (h w) atTop (𝓝 0) :=
  ((mul_lim w).div_atTop tendsto_id).congr' ((eventually_gt_atTop 0).mono fun _ hr =>
    mul_div_cancel_right₀ _ hr.ne')

lemma mass_lim (w : ℝ) : Tendsto (mass w) atTop (𝓝 w) := by
  have e := ratio_lim.mul (main_lim w)
  rw [one_mul] at e
  refine e.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  unfold mass
  field_simp

lemma rem_lim (t : Tariff) (F : Level) (w : ℝ) :
    Tendsto (fun r => remainder t F w (h w r) r⁻¹) atTop (𝓝 0) := by
  simpa [remainder,div_eq_mul_inv,← mul_assoc,mul_right_comm] using
    (((Real.continuous_exp.tendsto _).comp tendsto_inv_atTop_zero).mul
      (((mul_lim w).mul_const (t.r (some F))).const_add w)).sub
        ((((h_lim w).const_mul 2).mul_const (logPeriod two)).const_sub w)

lemma estimate (hw : 0 < w) (Y : A.gen.Cut (wire F c w))
    (hr : 0 < r) (hl : r⁻¹ ≤ 0.54) (p) (hp : r^2 = logPeriod p) (hun : F.Unram p)
    (k M : ℝ) (hk : 0 < k)
    (hM : ∀ B : FreqBox, B.len = r⁻¹ → B.h = h w r → r ≤ B.x → B.x ≤ r + r^2 →
      ∀ g, k * dirDist Y (H.ker c w B (.single F g)) ≤ M) :
    k * (cap F c * mass w r - codim Y) ≤ n r * (F.degree : ℝ) * M := by
  have hl' := inv_pos.mpr hr
  let B (i : Fin (n r)) := FreqBox.ofLen (r + (i:ℕ)*r⁻¹) _ _ hl' hl (h_pos hw hr)
  have hx i : r ≤ (B i).x := le_add_of_nonneg_right (by positivity)
  have hy i : (B i).y ≤ r + r^2 := by
    have hi : ((i:ℕ):ℝ)+1 ≤ r^3 :=
      le_trans (by exact_mod_cast i.isLt) (show (n r : ℝ) ≤ _ from Nat.floor_le (by positivity))
    rw [show r^3 = r^2*r by ring, ← div_le_iff₀ hr,div_eq_mul_inv] at hi
    simp only [B,FreqBox.ofLen_y]
    linarith only [hi]
  have before (i j) (h : i < j) : (B i).y ≤ (B j).x := by
    have e : ((i:ℕ):ℝ)+1 ≤ (j:ℕ) := by exact_mod_cast h
    simp only [B,FreqBox.ofLen_y,FreqBox.ofLen_x]
    linarith only [mul_le_mul_of_nonneg_right e hl'.le]
  let := Fintype.ofFinite F.G
  let I := Fin (n r) × F.G
  let C (i : I) := B i.1
  let s (i : I) := Shade.single F i.2
  let X (i : I) := H.ker c w (C i) (s i)
  have card : (Finset.univ : Finset I).card = n r * F.degree := by
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card,F.card_G]
  have sep : Independent p Finset.univ C s := by
    refine ⟨⟨r,fun i _ => Set.Ico_subset_Ico (hx _) (hp ▸ hy i.1)⟩,?_⟩
    intro i _ j _ hij
    rcases lt_trichotomy i.1 j.1 with lt|eq|gt
    · exact Or.inl (FreqBox.band_disjoint.mpr (Or.inl (before _ _ lt)))
    · exact Or.inr ⟨F,le_rfl,hun,i.2,j.2,fun e => hij (Prod.ext eq e),rfl,rfl⟩
    · exact Or.inl (FreqBox.band_disjoint.mpr (Or.inr (before _ _ gt)))
  have ha (i) : (C i).Active p w := by
    change h w r * _ ≤ _
    rw [← hp,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hw.le
  have he : codim (⨅ i ∈ Finset.univ, X i) = cap F c * mass w r := by
    refine (H.codim_meet Finset.univ C s c hw.le sep (fun i _ => ha i)).trans ?_
    simp only [s,C,B,Shade.units_single,FreqBox.μ,FreqBox.ofLen_len,FreqBox.ofLen_h]
    rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_mul,cap,mass]
    ring
  calc
    _ ≤ k * dirDist Y (⨅ i ∈ Finset.univ, X i) := by
      rw [dirDist_eq_codim_sub,he]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (codim_anti le_sup_left) _) hk.le
    _ ≤ k * ∑ i, dirDist Y (X i) :=
      mul_le_mul_of_nonneg_left (dirDist_biInf_right ..) hk.le
    _ ≤ ∑ _i : I, M := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        hM (B i.1) (FreqBox.ofLen_len ..) rfl (hx _) ((B i.1).xy.le.trans (hy _)) i.2
    _ = _ := by rw [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_mul]

lemma bot_of_thin (hw : 0 < w) {Y : A.gen.Cut (wire F c w)} (hy : H.Thin Y) :
    Y = ⊥ := by
  obtain ⟨k,hk,δ,hδ,N,hN,hy⟩ := hy
  suffices k * (cap F c * w - codim Y) ≤ 0 by
    symm
    apply eq_of_codim bot_le
    rw [codim_bot,H.len_wire c hw.le]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right this hk)
  let R (p : Nat.Primes) := √(logPeriod p)
  have hR : Tendsto R cofinite atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite)))
  let e (r : ℝ) := F.degree * (cost A Y * tailN r +
    c.volume * mass w r * remainder t F w (h w r) r⁻¹)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using ((tail_lim.const_mul (cost A Y)).add
      (((mass_lim w).const_mul c.volume).mul (rem_lim t F w))).const_mul (F.degree:ℝ)
  refine le_of_tendsto_of_tendsto
    (((((mass_lim w).const_mul (cap F c)).sub_const (codim Y)).const_mul k).comp hR)
    (he.comp hR) ?_
  filter_upwards [F.eventually_unram,hR.eventually (eventually_ge_atTop N),
    ((h_lim w).comp hR).eventually_le_const hδ,
    (tendsto_inv_atTop_zero.comp hR).eventually_le_const
      (show 0 < min δ 0.54 by positivity)] with p hun hp hh hl
  let r := R p
  have hr : 0 < r := ((logPeriod_pos two).trans hN).trans_le hp
  let M := cost A Y / exp r +
    c.volume * (h w r * r⁻¹) * remainder t F w (h w r) r⁻¹
  obtain ⟨hl,hl'⟩ := le_min_iff.mp hl
  refine (estimate H hw Y hr hl' p (sq_sqrt (logPeriod_pos p).le) hun k M hk
    (fun B bl bh bx bx' g => ?_)).trans_eq ?_
  · have bw : B.h * (B.x+N) ≤ w := by
      have hp : N ≤ r := hp
      rw [bh,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only [bx',hp]) hw.le
    refine (hy B (le_trans hp bx) (bh.trans_le hh) (bl.trans_le hl) bw g).trans ?_
    rw [FreqBox.μ,bh,bl]
    exact add_le_add (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
      (exp_pos r) (exp_le_exp.mpr bx)) le_rfl
  · change _ = e r
    unfold M e tailN mass
    ring

end Test

variable {ι : Type} (I : Finset ι) (B : ι → FreqBox) (g : ι → F.G)

lemma joint_small (c) (hw : 0 < w)
    (hw' : w < ∑ i ∈ I, (B i).μ / F.degree) (sep : Apart I B g) :
    H.meet I B (fun i => .single F (g i)) c w = ⊥ :=
  Test.bot_of_thin H hw (H.thin I B g hw' sep _ (H.finite_meet I B _ c hw.le)
    (fun i hi => iInf₂_le i hi))

lemma rank_joint (c) (hw : 0 ≤ w) (sep : Apart I B g) :
    codim (H.meet I B (fun i => .single F (g i)) c w) =
      cap F c * min w (∑ i ∈ I, (B i).μ / F.degree) := by
  let m := ∑ i ∈ I, (B i).μ / F.degree
  apply le_antisymm
  · rw [mul_min_of_nonneg _ _ (cap_nonneg F c)]
    refine le_min ((codim_le_len _).trans_eq (H.len_wire _ hw))
      ((H.codim_meet_le I B _ c hw).trans_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Shade.units_single,cap,mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr F.degree_pos.ne')]
  · refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (min w m))
      (tendsto_const_nhds.mul tendsto_id)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rcases le_or_gt u 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (cap_nonneg F c) h) (codim_nonneg _)
    · obtain ⟨hu,hu'⟩ := lt_min_iff.mp (show u < min w m from hu)
      have e := H.codim_meet_mono I B (fun i => .single F (g i)) c h.le hu.le
      rw [H.joint_small I B g c h hu' sep,codim_bot,H.len_wire _ h.le] at e
      exact e

lemma size_joint (c) (hw : 0 ≤ w) (sep : Apart I B g) :
    size (H.meet I B (fun i => .single F (g i)) c w) =
      cap F c * (w - (∑ i ∈ I, (B i).μ / F.degree))⁺ := by
  have e := H.rank_joint I B g c hw sep
  rw [codim,H.len_wire _ hw] at e
  have aux (x : ℝ) : (w-x)⁺ = w - min w x := by
    rcases le_total w x with h|h
    · rw [min_eq_left h, sub_self, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    · rw [min_eq_right h,posPart_eq_self.mpr (sub_nonneg.mpr h)]
  rw [aux,mul_sub,← e,sub_sub_cancel]

/-- Shade is equivalent to all colors together, with rank prescribed
whenever B fits by mass. -/
lemma colors (c) (hw : 0 ≤ w) (B) (s : Shade F) :
    H.ker c w B s = ⨅ g ∈ s.colors, H.ker c w B (.single F g) ∧
    (B.μ ≤ w → codim (H.ker c w B s) = s.units c * B.μ) := by
  have e := H.rank_joint s.colors (fun _ => B) id c hw (fun _ _ _ _ h he => (h he).elim)
  let X := H.meet s.colors (fun _ => B) (fun g => .single F g) c w
  let m := B.μ / s.deg
  have he : codim X = cap F c * min w m := by
    refine e.trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← s.card_colors,Nat.cast_mul]
    have hd := s.cast_deg_pos
    have hc : (0 : ℝ) < s.colors.card := Nat.cast_pos.mpr (Finset.card_pos.mpr s.colors_nonempty)
    have eq : s.colors.card * (B.μ / ((s.deg:ℝ)*s.colors.card)) = m := by
      unfold m
      field_simp
    rw [eq]
  have mul : cap F c * m = s.units c * B.μ := by unfold m Shade.units; ring
  have hle : H.ker c w B s ≤ X := le_iInf₂ fun g hg => H.ker_single c hw B s hg
  have heq : H.ker c w B s = X := by
    refine eq_of_codim hle ?_
    rw [he,mul_min_of_nonneg _ _ (cap_nonneg F c),mul]
    exact le_min ((codim_le_len _).trans_eq (H.len_wire _ hw)) (H.codim_le c hw B s)
  have hm : m ≤ B.μ := div_le_self B.μ_pos.le (by exact_mod_cast s.deg_pos)
  exact ⟨heq,fun h => by rw [heq,he,min_eq_right (hm.trans h),mul]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor
