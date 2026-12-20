module

public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Kernel

variable {A : AC} {G : PhaseGroup}

section

variable (T : Kernel A G) (z : Z G)

/-- Focusing filter at `z`: `T.Focus` with accuracy going to zero. -/
def focus : Filter (Profile G) where
  sets := {s | ∃ ε > 0, ∀ δ ≤ ε, ∀ F, T.Focus F z δ → F ∈ s}
  univ_sets := ⟨1, zero_lt_one, fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨ε, he, h⟩ hst
    exact ⟨ε, he, fun δ hd F hF => hst (h δ hd F hF)⟩
  inter_sets := by
    rintro s t ⟨ε, he, h⟩ ⟨ε', he', h'⟩
    exact ⟨min ε ε', lt_min he he', fun δ hd F hF =>
      ⟨h δ (le_min_iff.mp hd).1 F hF, h' δ (le_min_iff.mp hd).2 F hF⟩⟩

lemma focus_lsc : ∀ᶠ F in T.focus z, F.Lsc :=
  ⟨1, zero_lt_one, fun _ _ _ h => h.lsc⟩

lemma focus_pos : ∀ᶠ F in T.focus z, 0 < F.mass :=
  ⟨1, zero_lt_one, fun _ _ _ h => h.pos⟩

lemma focus_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ F in T.focus z, F.mass < ε :=
  ⟨ε, he, fun _ hd _ h => h.small.trans_le hd⟩

lemma focus_thin {ε : ℝ} (he : 0 < ε) : ∀ᶠ F in T.focus z, F.Thin z ε :=
  ⟨ε, he, fun _ hd _ h => h.thin.mono hd⟩

lemma focus_mass : Tendsto Profile.mass (T.focus z) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => (T.focus_pos z).mono fun _ hx => h.trans hx, fun _ => T.focus_small z⟩

lemma focus_height : Tendsto Profile.height (T.focus z) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun _ h => .of_forall fun P => h.trans_le P.height_nonneg
  · intro b hb
    filter_upwards [T.focus_thin z (half_pos hb)] with P hP
    exact hP.height.trans_lt (half_lt_self hb)

lemma focus_ratio : Tendsto (fun F : Profile G => F.comass / F.mass)
    (T.focus z) (𝓝 z.freq) := by
  apply tendsto_order.2
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  constructor
  · intro b hb
    have h := hid.neg.rexp.const_mul z.freq
    rw [neg_zero, Real.exp_zero, mul_one] at h
    obtain ⟨ε, he, hε⟩ := (hpos.and (h.eventually (lt_mem_nhds hb))).exists
    filter_upwards [T.focus_thin z he, T.focus_pos z] with F ht hp
    exact hε.trans_le ((le_div_iff₀ hp).mpr ht.le_comass)
  · intro b hb
    have h := hid.rexp.const_mul z.freq
    rw [Real.exp_zero, mul_one] at h
    obtain ⟨ε, he, hε⟩ := (hpos.and (h.eventually (gt_mem_nhds hb))).exists
    filter_upwards [T.focus_thin z he, T.focus_pos z] with F ht hp
    exact ((div_le_iff₀ hp).mpr ht.comass_le).trans_lt hε

lemma focus_comass : Tendsto Profile.comass (T.focus z) (𝓝 0) := by
  have h := (T.focus_ratio z).mul (T.focus_mass z)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [T.focus_pos z] with F hp
  exact div_mul_cancel₀ _ hp.ne'

lemma focus_comass_pos : ∀ᶠ F in T.focus z, 0 < F.comass := by
  filter_upwards [(T.focus_ratio z).eventually (lt_mem_nhds z.freq_pos),
    T.focus_pos z] with F h hp
  change 0 < F.comass / F.mass at h
  cash only [h, hp]

lemma focus_good {w : ℝ} (hw : 0 < w) :
    ∀ᶠ F in T.focus z, (T.tape w).Good (T.K w F) := by
  refine ⟨w, hw, fun δ hd F h => ?_⟩
  exact ((T.tape w).deg_ne_bot _).mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (h.cost hd))

end

namespace Base

variable {T : Kernel A G} (h : T.Base) (z : Z G)

include h

lemma focus_neBot : (T.focus z).NeBot := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨ε, he, hs⟩
  obtain ⟨F, hF⟩ := h.focus z ε he
  exact hs ε le_rfl F hF

lemma focus_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ F in T.focus z, T.Focus F z ε := by
  refine ⟨ε, he, fun δ hd F hF =>
    ⟨hF.lsc, hF.thin.mono hd, hF.pos, hF.small.trans_le hd, ?_⟩⟩
  intro w hw
  apply le_trans _ (hF.cost (hd.trans hw))
  rw [WithBot.coe_le_coe]
  cash only [hd, hF.pos, h.rho_pos]

lemma focus_len {w : ℝ} (hw : 0 < w) :
    ∀ᶠ F in T.focus z, len (T.K w F) = T.rho * (w - F.mass) := by
  filter_upwards [T.focus_small z hw] with F hf
  rw [h.rank_K, max_eq_left (sub_nonneg.mpr hf.le)]

lemma focus_codim {w : ℝ} (hw : 0 < w) :
    ∀ᶠ F in T.focus z, (T.tape w).rank - len (T.K w F) = T.rho * F.mass := by
  filter_upwards [h.focus_len z hw] with F hf
  rw [hf, h.rank, max_eq_left hw.le]
  ring

lemma focus_cost {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ F in T.focus z, -(T.rho * (w * F.comass + ε * F.mass)) ≤
      (T.tape w).price (T.K w F) := by
  filter_upwards [h.focus_eventually z (lt_min hw he), T.focus_good z hw] with F hF hg
  have c := hF.cost (min_le_left ..)
  rw [(T.tape w).deg_eq hg, WithBot.coe_le_coe] at c
  apply le_trans _ c
  exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_right ..) hF.pos.le)) h.rho_pos.le)

lemma focus_obj {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ F in T.focus z, 0 ≤ (T.tape w).price (T.K w F) +
      F.comass * len (T.K w F) + T.rho * ε * F.mass := by
  have ht : ∀ᶠ F in T.focus z, F.comass < ε / 2 :=
    (T.focus_comass z).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [ht, h.focus_cost z hw (half_pos he), h.focus_len z hw] with F hf hc hl
  rw [hl]
  have hε := mul_le_mul_of_nonneg_left hf.le (mul_nonneg h.rho_pos.le F.mass_nonneg)
  cash only [hc, hε]

lemma focus_price {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ F in T.focus z, -(T.rho * F.mass * (w * z.freq + ε)) ≤
      (T.tape w).price (T.K w F) := by
  have ht : ∀ᶠ F in T.focus z, w * (F.comass / F.mass) < w * z.freq + ε / 2 :=
    ((T.focus_ratio z).const_mul w).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  filter_upwards [ht, h.focus_cost z hw (half_pos he), T.focus_pos z] with F hf hc hp
  rw [← mul_div_assoc, div_lt_iff₀ hp] at hf
  apply le_trans _ hc
  rw [neg_le_neg_iff, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.rho_pos.le
  cash only [hf]

end Base

class FocusAPI : Prop where
  call_K {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (w : ℝ) {P : Profile G} (hP : P.Lsc) :
    (T.tape w).D.callOn (T.K w P) (-P.comass) = 0
  focus_call {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (z : Z G) {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ F in T.focus z,
      (T.tape w).D.callBetween (T.K w F) ⊤ (w * z.freq) ≤
        T.rho * ε * F.mass
  focus_mask {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (z : Z G) {M : Profile G} (hM : M.Lsc)
      {w ε : ℝ} (hw : M.mass < w) (he : 0 < ε) :
    ∀ᶠ F in T.focus z, ∀ᶠ n in Rot.up,
      let X := T.K w (M.tr (Rot.τ n))
      len X - len (X ⊓ T.K w F) = T.rho * F.mass ∧
      ((T.tape w).Good X →
        (T.tape w).D.callBetween (X ⊓ T.K w F) X ((w - M.mass) * z.freq) ≤
          T.rho * ε * F.mass)
  focus_co {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (z : Z G) {w : ℝ} (hw : 0 < w)
      {B : A.Bundle} (hB : B.Neutral) {X : B.Cut} (hX : B.Good X)
      {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ F in T.focus z,
      let Y := (T.K w F).cross X
      (T.tape w ⊗ᵦ B).Good Y ∧
        T.rho * F.comass * (B.price X / z.freq + w * len X - ε) ≤
          (T.tape w ⊗ᵦ B).price Y + F.comass * len Y

namespace Good
export FocusAPI (call_K focus_call focus_mask focus_co)
end Good

end OAI.NumberTheory.BSD.Kernel
