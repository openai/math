module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ix.IndexOp

/-!
# Reed score laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Reed

open Filter Mixed Topology
open scoped NNReal

variable {K : GField} {L : Type*} [CompleteLattice L]

theorem ramp_nonneg (D : Reed K L) (f) : 0 ≤ D.ramp f := Score.ofPositive_nonneg

theorem weight_nonneg (D : Reed K L) (p t) : 0 ≤ D.weight p t := Score.ofPositive_nonneg

theorem taper_nonneg (D : Reed K L) (f g) : 0 ≤ D.taper f g := Score.ofPositive_nonneg

namespace Valid

variable [Ranked L] {D : Reed K L} {r w : ℝ} (h : D.Valid r w) {i j : Ix}
include h

theorem r_pos : 0 < r :=
  pos_of_mul_pos_left (by rw [← h.rank_top]; exact h.rk_pos) h.w_pos.le

theorem index_mono (hi : 0 ≤ i) (hij : i ≤ j) : D.index i ≤ D.index j :=
  sup_eq_right.mp (by rw [← h.index_sup hi (hi.trans hij), sup_eq_right.mpr hij])

theorem index_top (hi : 0 ≤ i) (hw : w ≤ i.degree) : D.index i = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.rank_top, h.index_rank hi, min_eq_left hw])

theorem slot_rank_step {f : Profile K.G} (hf : f.Step) :
    rk (D.slot f) = r * min w f.mass := by
  rw [h.rank hf, h.rank_top, ← mul_assoc, mul_div_cancel_right₀ _ h.w_pos.ne', mul_comm]

variable [CutOK L] {s : ℝ}

theorem index_zero : D.index 0 = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [h.index_rank le_rfl, rk_bot, map_zero,
    min_eq_right h.w_pos.le, mul_zero])).symm

theorem weight_tail (p : Nat.Primes) (t : ℝ) (hs : t ≤ s) :
    D.index (Finsupp.single p (max (t-s) 0)) = ⊥ := by
  rw [max_eq_right (sub_nonpos.mpr hs), Finsupp.single_zero, h.index_zero]

theorem weight_range (p : Nat.Primes) (t : ℝ) :
    (D.weight p t).InRange 0 (max t 0) :=
  Score.ofPositive_range (le_max_right _ _) fun _ h' =>
    h.weight_tail p t ((le_max_left _ _).trans h'.le)

theorem weight_smooth (p : Nat.Primes) (t : ℝ) :
    Score.Smooth (fun s => D.index (Finsupp.single p (max (t-s) 0))) := by
  have nn (s : ℝ) : (0 : Ix) ≤ Finsupp.single p (max (t-s) 0) :=
    Finsupp.single_nonneg.mpr (le_max_right _ _)
  refine ⟨?_, fun _ _ _ _ hst => h.index_mono (nn _) ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop t] with s hs using h.weight_tail p t hs
  · exact Finsupp.single_le_single.mpr (max_le_max_right _ (sub_le_sub_left hst _))
  · simp_rw [h.index_rank (nn _), Finsupp.degree_single]
    fun_prop

theorem gt_weight (p : Nat.Primes) (t : ℝ) (hs : 0 ≤ s) :
    (D.weight p t).gt s = D.index (Finsupp.single p (max (t-s) 0)) :=
  (h.weight_smooth p t).gt hs

theorem ge_weight (p : Nat.Primes) (t : ℝ) (hs : 0 < s) :
    (D.weight p t).ge s = D.index (Finsupp.single p (max (t-s) 0)) :=
  (h.weight_smooth p t).ge hs

variable {f g : Profile K.G}

theorem slot_smooth (x : ℝ → Profile K.G) (hx : ∀ s, (x s).Step)
    (ht : ∀ᶠ s in atTop, x s = 0) (hm : Antitone x) (hc : Continuous x) :
    Score.Smooth fun s => D.slot (x s) := by
  refine ⟨?_, fun _ _ _ _ le => h.mono (hx _) (hx _) (hm le), ?_⟩
  · filter_upwards [ht] with s hs
    rw [hs, h.zero]
  · simp_rw [h.slot_rank_step (hx _)]
    fun_prop

theorem ramp_tail (hs : 1 ≤ s) :
    D.slot ((1-s).toNNReal • f) = ⊥ := by
  rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr hs), zero_smul, h.zero]

theorem ramp_range :
    (D.ramp f).InRange 0 1 :=
  Score.ofPositive_range zero_le_one fun _ h' => h.ramp_tail h'.le

theorem ramp_smooth (hf : f.Step) :
    Score.Smooth (fun s => D.slot ((1-s).toNNReal • f)) := by
  refine h.slot_smooth _ (fun _ => hf.smul _) ?_ ?_ (by fun_prop)
  · filter_upwards [eventually_ge_atTop 1] with s hs
    rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr hs), zero_smul]
  · intro a b hab z
    rw [Profile.smul_apply, Profile.smul_apply]
    exact mul_le_mul_of_nonneg_right (by simp only [Real.coe_toNNReal']; gcongr) (f.nonneg _)

theorem gt_ramp (hf : f.Step) (hs : 0 ≤ s) :
    (D.ramp f).gt s = D.slot ((1-s).toNNReal • f) :=
  (h.ramp_smooth hf).gt hs

theorem ge_ramp (hf : f.Step) (hs : 0 < s) :
    (D.ramp f).ge s = D.slot ((1-s).toNNReal • f) :=
  (h.ramp_smooth hf).ge hs

omit [Ranked L] [CutOK L] h in
private theorem tail {c : ℝ≥0} (hb : f ≤ c • g) (hs : (c : ℝ) ≤ s) :
    f - s.toNNReal • g = 0 := by
  ext z
  rw [Profile.sub_apply, Profile.smul_apply]
  show _ = 0
  exact max_eq_right (sub_nonpos.mpr <| (hb z).trans (by
    rw [Profile.smul_apply, Real.coe_toNNReal']
    exact mul_le_mul_of_nonneg_right (hs.trans (le_max_left ..)) (g.nonneg _)))

theorem taper_tail {c : ℝ≥0} (hb : f ≤ c • g) (hs : (c : ℝ) ≤ s) :
    D.slot (f - s.toNNReal • g) = ⊥ := by
  rw [tail hb hs, h.zero]

theorem taper_range {c : ℝ≥0} (hb : f ≤ c • g) :
    (D.taper f g).InRange 0 c :=
  Score.ofPositive_range c.coe_nonneg fun _ h' => h.taper_tail hb h'.le

theorem taper_smooth {c : ℝ≥0} (hf : f.Step) (hg : g.Step) (hb : f ≤ c • g) :
    Score.Smooth (fun s => D.slot (f - s.toNNReal • g)) := by
  refine h.slot_smooth _ (fun _ => hf.sub (hg.smul _)) ?_ ?_ (by fun_prop)
  · filter_upwards [eventually_ge_atTop (c : ℝ)] with s hs using tail hb hs
  · intro a b hab z
    simp only [Profile.sub_apply, Profile.smul_apply]
    simp only [Real.coe_toNNReal']
    have := g.nonneg z
    gcongr

theorem gt_taper {c : ℝ≥0} (hf : f.Step) (hg : g.Step) (hb : f ≤ c • g) (hs : 0 ≤ s) :
    (D.taper f g).gt s = D.slot (f - s.toNNReal • g) :=
  (h.taper_smooth hf hg hb).gt hs

theorem ge_taper {c : ℝ≥0} (hf : f.Step) (hg : g.Step) (hb : f ≤ c • g) (hs : 0 < s) :
    (D.taper f g).ge s = D.slot (f - s.toNNReal • g) :=
  (h.taper_smooth hf hg hb).ge hs

end Valid
end Reed

namespace Reed

open Mixed

variable {K : GField} {L M : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Reed K L} {E : Reed K M} {P : ScorePair L M}
  {r w r' w' : ℝ}

theorem Sync.admits (h : D.Sync E P) : D.Admits P :=
  ⟨fun hf => ⟨_, h.ramp hf⟩, fun p t => ⟨_, h.weight p t⟩⟩

/-- Cut-side correspondence. -/
structure Matches (D : Reed K L) (E : Reed K M) (P : ScorePair L M) : Prop where
  slot {f : Profile K.G} (hf : f.Step) : P.cut (D.slot f) (E.slot f)
  index {i : Ix} (hi : 0 ≤ i) : P.cut (D.index i) (E.index i)

theorem Sync.slot (h : D.Sync E P) (hD : D.Valid r w) (hE : E.Valid r' w')
    {f : Profile K.G} (hf : f.Step) : P.cut (D.slot f) (E.slot f) := by
  simpa [hD.gt_ramp hf le_rfl, hE.gt_ramp hf le_rfl] using (h.ramp hf).gt 0

theorem Sync.index (h : D.Sync E P) (hD : D.Valid r w) (hE : E.Valid r' w')
    {i : Ix} (hi : 0 ≤ i) : P.cut (D.index i) (E.index i) := by
  apply Ix.induction hi
  · rw [hD.index_zero, hE.index_zero]
    exact P.bot
  · intro p t ht
    simpa [hD.gt_weight p t le_rfl, hE.gt_weight p t le_rfl, ht] using (h.weight p t).gt 0
  · intro i j hi hj pi pj
    rw [hD.index_sup hi hj, hE.index_sup hi hj]
    exact pi.sup pj

theorem Sync.matches_of_valid (h : D.Sync E P) (hD : D.Valid r w) (hE : E.Valid r' w') :
    D.Matches E P :=
  ⟨fun hf => h.slot hD hE hf, fun hi => h.index hD hE hi⟩

theorem Matches.valid (h : D.Matches E P) (hD : D.Valid r w) :
    E.Valid (P.ratio*r) w where
  w_pos := hD.w_pos
  rk_pos := by rw [P.top.rk]; exact mul_pos P.pos hD.rk_pos
  rank_top := by rw [P.top.rk, hD.rank_top, mul_assoc]
  sup hf hg := by
    rw [← (h.slot (hf.sup hg)).eq ((h.slot hf).sup (h.slot hg))]
    exact hD.sup hf hg
  rank hf := by
    rw [(h.slot hf).rk, hD.rank hf, P.top.rk,
      ← mul_div_assoc, mul_left_comm]
  index_sup hi hj := by
    rw [← (h.index (hi.trans le_sup_left)).eq ((h.index hi).sup (h.index hj))]
    exact hD.index_sup hi hj
  index_rank hi := by rw [(h.index hi).rk, hD.index_rank hi, mul_assoc]

private theorem sync_aux {x : Score L} {y : Score M} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∃ z, P.rel x z) (hcut : ∀ s, 0 ≤ s → P.cut (x.gt s) (y.gt s)) : P.rel x y := by
  obtain ⟨z, hz⟩ := h
  have : 0 ≤ z := (P.zero.le hz).mp hx
  have eq : z = y := by
    apply Score.ext_gt
    intro s
    rcases lt_or_ge s 0 with hs|hs
    · have aux (u : Score M) (hu : 0 ≤ u) : u.gt s = ⊤ := by
        have h₀ : ⊤ ≤ u.ge 0 := by simpa [Score.zero_def] using hu 0
        exact top_unique (h₀.trans (u.ge_le_gt hs))
      rw [aux z this, aux y hy]
    · exact ((hz.gt s).eq (hcut s hs)).mp rfl
  rwa [← eq]

theorem Matches.sync (h : D.Matches E P) (hD : D.Valid r w) (ha : D.Admits P) :
    D.Sync E P where
  ramp hf := sync_aux (D.ramp_nonneg _) (E.ramp_nonneg _) (ha.ramp hf) <| by
    intro s hs
    rw [hD.gt_ramp hf hs, (h.valid hD).gt_ramp hf hs]
    exact h.slot (hf.smul _)
  weight p t := sync_aux (D.weight_nonneg _ _) (E.weight_nonneg _ _) (ha.weight p t) <| by
    intro s hs
    rw [hD.gt_weight _ _ hs, (h.valid hD).gt_weight _ _ hs]
    exact h.index (Finsupp.single_nonneg.mpr (le_max_right _ _))

theorem Admits.exists_matches (ha : D.Admits P) (hD : D.Valid r w) :
    ∃ E, D.Matches E P := by
  classical
  have pf (f : Profile K.G) : ∃ y, f.Step → P.cut (D.slot f) y := by
    by_cases hf : f.Step
    · obtain ⟨z, hz⟩ := ha.ramp hf
      exact ⟨z.gt 0, fun _ => by simpa [hD.gt_ramp hf le_rfl] using hz.gt 0⟩
    · exact ⟨⊥, fun h => (hf h).elim⟩
  have pi (i : Ix) : ∃ y, 0 ≤ i → P.cut (D.index i) y := by
    by_cases hi : 0 ≤ i
    · suffices ∃ y, P.cut (D.index i) y from
        this.imp fun _ h _ => h
      apply Ix.induction hi
      · exact ⟨⊥, by rw [hD.index_zero]; exact P.bot⟩
      · intro p t ht
        obtain ⟨z, hz⟩ := ha.weight p t
        exact ⟨z.gt 0, by simpa [hD.gt_weight _ _ le_rfl, ht] using hz.gt 0⟩
      · rintro i j hi hj ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y ⊔ z, by rw [hD.index_sup hi hj]; exact hy.sup hz⟩
    · exact ⟨⊥, fun h => (hi h).elim⟩
  choose slot hs using pf
  choose index hi using pi
  exact ⟨⟨slot, index⟩, ⟨hs _, hi _⟩⟩

end Reed

end OAI.NumberTheory.Langlands.ArithmeticIntersections
