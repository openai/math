module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.White

/-!
# Boosters and labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio Filter REC

variable {K : Type} [Group K] [TopologicalSpace K]
  {η : ℝ} {e : Seam K} {l : Label K}

lemma Label.Valid.card (v : l.Valid) : Postcard l.e :=
  ⟨_, _, v.sash⟩

lemma Label.Allowed.short (h : l.Allowed η) : Short η l.e :=
  ⟨h.1.card, h.2⟩

lemma label_of_short (h : Short η e) :
    ∃ l : Label K, l.Allowed η ∧ l.e = e := by
  obtain ⟨c,b,s⟩ := h.1
  have ten : Tendsto (fun k => ((dy k : ℝ) / 2)^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
        |>.atTop_div_const (by norm_num : (0:ℝ)<2))
  obtain ⟨k,hk⟩ := (ten.eventually (eventually_ge_atTop
    (10^8 * Real.exp (c+0.1)))).exists
  exact ⟨⟨e,k,c,b⟩, ⟨⟨s,hk⟩, h.2⟩, rfl⟩

lemma valid_of_postcard (h : Postcard e) :
    ∃ l : Label K, l.Valid ∧ l.e = e :=
  let ⟨l,a,eq⟩ := label_of_short (short_full.mpr h)
  ⟨l,a.1,eq⟩

private lemma low_center : ∃ c, 10^8 * Real.exp (c+0.1) ≤ ((dy 0 : ℝ) / 2)^10 := by
  refine ⟨Real.log ((((dy 0 : ℝ) / 2)^10) / 10^8) - 0.1, ?_⟩
  rw [sub_add_cancel, Real.exp_log] <;> norm_num [dy]

private lemma space : 2*0.06 < Real.log 2 :=
  lt_of_lt_of_le (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))

lemma White.short (w : White η e) (h : η ≤ 0.12) : Short (η/2) e := by
  obtain ⟨a,b,lt,sub,pos,s,-⟩ := w
  have t : e.Sash a b (e.weight 0) := by
    refine ⟨pos, lt.le, e.weight_nonneg _, by linarith [space], fun z => ?_, ?_⟩
    · exact (le_abs_self _).trans <| (e.bound_apply z 0).trans <|
        mul_le_of_le_one_left (e.weight_nonneg _) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (by unfold cone; positivity)))
    · exact fun z h => Set.Ioo_subset_Icc_self ((s z).mp h)
  exact ⟨card t (by linarith), _, le_rfl, _, _, centered t (by linarith) (by linarith)⟩

lemma White.exists_label (w : White η e) (h : η ≤ 0.12) :
    ∃ l : Label K, l.Valid ∧ l.e = e :=
  let ⟨l,g,t⟩ := label_of_short (w.short h)
  ⟨l,g.1,t⟩

lemma Label.Valid.allowed_white (v : l.Valid) (h : η ≤ 0.12) (w : White η l.e) :
    l.Allowed (η/2) := ⟨v, (w.short h).2⟩

private lemma support_white {c s : ℝ} (pos : 0 < s) (lt : 2*s < η) (nn : 0 ≤ e)
    (support : ∀ z, e z ≠ 0 ↔ |z.1.toAdd - c| < s)
    (bare : ∀ t g, e (t,g) = e (t,1)) : White η e := by
  refine ⟨c-s,c+s,by linarith,by linarith,nn,(fun z => ?_),bare⟩
  rw [support, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma Label.Allowed.le_white (hη : 0 < η) (lt : η ≤ 0.12) (a : l.Allowed (η/3)) :
    ∃ e : Seam K, White η e ∧ l.e ≤ e := by
  obtain ⟨r,le,c,b,w⟩ := a.2
  obtain ⟨e,b',f,p,s,bare,-⟩ := high_edge_exact K c (show 0 < η/3 by positivity)
    (show η/3 < (5/12)*η by linarith) (by linarith [space]) 0 b
  refine ⟨e,support_white (by positivity) (by linarith) f.nonneg s bare, ?_⟩
  exact below_plateau w f.nonneg (fun z h => p z (h.trans le))

lemma Desk.exists_white_booster (d : Desk K) (y : ℕ) (hη : 0 < η) :
    ∃ l : Label K, l.Allowed η ∧ White η l.e ∧ d.Boosts y l := by
  obtain ⟨c,speed⟩ := low_center
  let s := min (η/3) 0.01
  have h₀ : 0 < s := lt_min (by positivity) (by norm_num)
  have h₁ : s ≤ 0.01 := min_le_right _ _
  have h₂ : s ≤ η/3 := min_le_left _ _
  obtain ⟨f,b,a,-,p,bare,-,mass⟩ := high_edge_exact K c (half_pos h₀)
    (half_lt_self h₀) (by linarith [space]) (d.width y + 1) 0
  let l : Label K := ⟨f,0,c,b⟩
  have v : l.Valid :=
    ⟨widen a (show c-0.06 ≤ _ by linarith)
      (show _ ≤ c+0.06 by linarith) (by linarith [space]), speed⟩
  exact ⟨l, ⟨v,s,by linarith,c,b,a⟩, support_white h₀ (by linarith) a.nonneg p bare,
    v, rfl, ⟨c,b,widen a (by linarith) (by linarith) (by linarith [space])⟩, mass⟩

lemma Desk.exists_booster (d : Desk K) (y : ℕ) (hη : 0 < η) :
    ∃ l : Label K, l.Allowed η ∧ d.Boosts y l := by
  obtain ⟨l,a,-,b⟩ := d.exists_white_booster y hη
  exact ⟨l,a,b⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
