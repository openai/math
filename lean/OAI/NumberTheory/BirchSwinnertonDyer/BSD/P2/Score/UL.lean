module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace

/-!
# Score limits

With a lattice map on families as in `Tracks`, we give tightness criteria
for existence. When the map realizes a rank limit (including nonnegative
linear averages), uniformly bounded scores have traces converging to the
trace of their limit.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.P2.Score
open SharedCat

variable {I : Type*} {X : I → Type*} {Y : Type*}
  [∀ i, CompleteLattice (X i)] [CompleteLattice Y]

namespace Tracks

variable {φ : BoundedLatticeHom (∀ i, X i) Y}
  {f g : ∀ i, Score (X i)} {F G : Score Y}


lemma le_of_levels (hf : Tracks φ f F) (hg : Tracks φ g G)
    (h : ∀ t, φ (fun i => (f i).level t) ≤ φ (fun i => (g i).level t)) :
    F ≤ G := fun t => by
  rw [hf.level, hg.level]
  exact iInf₂_mono fun a _ => h a

lemma mono (hf : Tracks φ f F) (hg : Tracks φ g G)
    (h : ∀ i, f i ≤ g i) : F ≤ G :=
  hf.le_of_levels hg fun _ => OrderHomClass.mono φ fun i => h i _

lemma bounds (hf : Tracks φ f F) {a b : ℝ}
    (h : ∀ i, Score.const a ≤ f i ∧ f i ≤ Score.const b) :
    Score.const a ≤ F ∧ F ≤ Score.const b :=
  ⟨(Tracks.const a).mono hf fun i => (h i).1, hf.mono (.const b) fun i => (h i).2⟩

lemma exists_iff :
    (∃ F, Tracks φ f F) ↔
      (⨆ t, φ (fun i => (f i).level t)) = ⊤ ∧ (⨅ t, φ (fun i => (f i).level t)) = ⊥ := by
  constructor
  · rintro ⟨F,hF⟩
    constructor
    · apply top_unique
      rw [← F.exhaustive]
      refine iSup_le fun t => ?_
      obtain ⟨s, hs⟩ := exists_lt t
      exact le_iSup_of_le s (hF.level_le hs)
    · apply bot_unique
      rw [← F.separates]
      exact iInf_mono hF.le_level
  · rintro ⟨he, hs⟩
    exact ⟨ofAnti _ (fun _ _ h => OrderHomClass.mono φ fun i => (f i).antitone h) he hs,
      of_level fun _ => rfl⟩


lemma exists_of_empty_tails {a b : ℝ}
    (ha : φ (fun i => (f i).level a) = ⊤)
    (hb : φ (fun i => (f i).level b) = ⊥) :
    ∃ F, Tracks φ f F :=
  exists_iff.mpr ⟨top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le)⟩

lemma exists_of_bounds {a b : ℝ}
    (h : ∀ i, Score.const a ≤ f i ∧ f i ≤ Score.const b) :
    ∃ F, Tracks φ f F := by
  obtain ⟨c,hc⟩ := exists_gt b
  exact exists_of_empty_tails (a := a) (b := c)
    ((congrArg φ <| funext fun i => (const_le_iff _).mp (h i).1).trans (map_top φ))
    ((congrArg φ <| funext fun i => level_bot_of_lt (h i).2 hc).trans (map_bot φ))

lemma exists_of_tight [MetricSpace Y] [LengthLattice Y]
    (ha : ∀ d, d < size (⊤ : Y) → ∃ t, d < size (φ fun i => (f i).level t))
    (hb : ∀ d : ℝ, 0 < d → ∃ t, size (φ fun i => (f i).level t) < d) :
    ∃ F, Tracks φ f F := by
  refine exists_iff.mpr ⟨?_,?_⟩
  · by_contra hn
    obtain ⟨t, ht⟩ := ha _ (size_strictMono (lt_top_iff_ne_top.mpr hn))
    exact ht.not_ge (size_mono (le_iSup_of_le t le_rfl))
  · by_contra hn
    obtain ⟨t, ht⟩ := hb _ (size_bot.symm.trans_lt (size_strictMono (bot_lt_iff_ne_bot.mpr hn)))
    exact ht.not_ge (size_mono (iInf_le _ t))


end Tracks

namespace Trap

structure Holds (P : ℝ → ℝ → ℝ) (d : ℝ → ℝ) : Prop where
  add : ∀ a b c, P a b + P b c = P a c
  mem {a b} : a ≤ b → P a b ∈ Icc ((b-a)*d b) ((b-a)*d a)

lemma tendsto {N : Type*} {l : Filter N} {P : N → ℝ → ℝ → ℝ} {d : N → ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    (hp : ∀ᶠ n in l, Holds (P n) (d n)) (hq : Holds Q e)
    (hd : ∀ x, Tendsto (fun n => d n x) l (𝓝 (e x))) {a b} (hab : a ≤ b) :
    Tendsto (fun n => P n a b) l (𝓝 (Q a b)) := by
  have aux (k : ℕ) : ∀ {x y ε : ℝ}, x ≤ y →
      (1/2)^k * ((y-x)*(e x-e y)) < ε →
      ∀ᶠ n in l, dist (P n x y) (Q x y) < ε := by
    induction k with
    | zero =>
      intro x y ε hxy hε
      rw [pow_zero, one_mul, mul_sub] at hε
      filter_upwards [hp,
        (((hd x).const_mul (y-x)).sub_const _).eventually (gt_mem_nhds hε),
        (tendsto_const_nhds.sub ((hd y).const_mul (y-x))).eventually (gt_mem_nhds hε)]
        with n hn h₁ h₂
      rw [Real.dist_eq, abs_lt, neg_lt_sub_iff_lt_add]
      exact ⟨by linarith only [h₂, (hq.mem hxy).2, (hn.mem hxy).1],
        (sub_le_sub (hn.mem hxy).2 (hq.mem hxy).1).trans_lt h₁⟩
    | succ k ih =>
      intro x y ε hxy hε
      let z := (x+y)/2
      have e₁ : x ≤ z := by unfold z; linarith
      have e₂ : z ≤ y := by unfold z; linarith
      have he : (1/2)^k * ((z-x)*(e x-e z)) + (1/2)^k * ((y-z)*(e z-e y)) < ε := by
        refine lt_of_eq_of_lt ?_ hε
        unfold z; ring
      obtain ⟨δ,hδ₁,hδ₂⟩ := exists_between (lt_sub_iff_add_lt.mpr he)
      filter_upwards [hp, ih e₁ hδ₁, ih e₂ (lt_sub_comm.mp hδ₂)] with n hn h₁ h₂
      rw [← hn.add x z y, ← hq.add x z y]
      exact (dist_add_add_le ..).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_sub_cancel _ _))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun k : ℕ => (1/2)^k * ((b-a)*(e a-e b))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).mul_const ((b-a)*(e a-e b))
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact aux k hab hk


lemma Holds.map {P : I → ℝ → ℝ → ℝ} {d : I → ℝ → ℝ}
    (hp : ∀ i, Holds (P i) (d i))
    (w : (I → ℝ) →ₗ[ℝ] ℝ) (hw : Monotone w) :
    Holds (fun x y => w (fun i => P i x y)) (fun x => w (fun i => d i x)) where
  add x y z := by
    rw [← map_add]
    exact congrArg w (funext fun i => (hp i).add x y z)
  mem {x y} hxy := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
    exact ⟨hw fun i => ((hp i).mem hxy).1, hw fun i => ((hp i).mem hxy).2⟩

private lemma integral (f d : ℝ → ℝ) (hf : Antitone f)
    (h : ∀ a b, a < b → d b ≤ f a ∧ f b ≤ d a) :
    Holds (fun a b => ∫ t in a..b, f t) d where
  add _ _ _ := intervalIntegral.integral_add_adjacent_intervals
    hf.intervalIntegrable hf.intervalIntegrable
  mem {a b} hab := by
    constructor
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const
        hf.intervalIntegrable (fun _ hx => (h _ _ hx.2).1)
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hab hf.intervalIntegrable
        intervalIntegrable_const (fun _ hx => (h _ _ hx.1).2)

end Trap


namespace Tracks

variable {φ : BoundedLatticeHom (∀ i, X i) Y}
  {f : ∀ i, Score (X i)} {F : Score Y}
  [∀ i, MetricSpace (X i)] [∀ i, LengthLattice (X i)] [∀ i, CompleteSpace (X i)]
  [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

/-- Averaged traces. -/
lemma tendsto_linear_trace (hf : Tracks φ f F) {N : Type*} {l : Filter N}
    (w : N → (I → ℝ) →ₗ[ℝ] ℝ) (hw : ∀ᶠ n in l, Monotone (w n))
    (hr : ∀ x : ∀ i, X i,
      Tendsto (fun n => w n (fun i => size (x i))) l (𝓝 (size (φ x))))
    {a b : ℝ} (hb : ∀ i, Score.const a ≤ f i ∧ f i ≤ Score.const b) :
    Tendsto (fun n => w n (fun i => (f i).trace)) l (𝓝 F.trace) := by
  let c := min a b
  have hcb : c ≤ b := min_le_right ..
  have hca := min_le_left a b
  let P (i) (x y) := ∫ t in x..y, size ((f i).level t)
  let Q (x y) := ∫ t in x..y, size (F.level t)
  have hp (i) : Trap.Holds (P i) (fun t => size ((f i).level t)) :=
    Trap.integral _ _ (fun _ _ h => size_mono ((f i).antitone h))
      (fun _ _ h => ⟨size_mono ((f i).antitone h.le), size_mono ((f i).antitone h.le)⟩)

  have hq : Trap.Holds Q (fun t => size (φ fun i => (f i).level t)) :=
    Trap.integral _ _ (fun _ _ h => size_mono (F.antitone h))
      (fun _ _ h => ⟨size_mono ((hf.le_level _).trans (F.antitone h.le)),
        size_mono (hf.level_le h)⟩)
  have ht := Trap.tendsto (hw.mono fun n hn => Trap.Holds.map hp (w n) hn) hq
    (fun t => hr (fun i => (f i).level t)) hcb
  have hs : Tendsto (fun n => w n (fun i => size (⊤ : X i))) l (𝓝 (size (⊤ : Y))) := by
    rw [← TopHomClass.map_top φ]; exact hr ⊤
  rw [trace_interval hcb ((const_mono hca).trans (hf.bounds hb).1) (hf.bounds hb).2]
  refine ((hs.const_mul c).add ht).congr (fun n => ?_)
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  exact congrArg (w n) (funext fun i =>
    (trace_interval hcb ((const_mono hca).trans (hb i).1) (hb i).2).symm)


lemma tendsto_trace {l : Filter I} (hf : Tracks φ f F)
    (hr : ∀ x : ∀ i, X i,
      Tendsto (fun i => size (x i)) l (𝓝 (size (φ x))))
    {a b : ℝ} (hb : ∀ᶠ i in l, Score.const a ≤ f i ∧ f i ≤ Score.const b) :
    Tendsto (fun i => (f i).trace) l (𝓝 F.trace) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have mono' (x y : ∀ i, X i) (h : ∀ᶠ i in l, x i ≤ y i) : φ x ≤ φ y := by
    rw [← inf_eq_left, ← InfHomClass.map_inf]
    have hle : φ (x ⊓ y) ≤ φ x := OrderHomClass.mono φ inf_le_left
    by_contra hn
    have h' := size_strictMono (lt_of_le_of_ne hle hn)
    exact h'.not_ge (le_of_tendsto_of_tendsto (hr x) (hr (x ⊓ y)) <|
      h.mono fun i hi => size_mono (le_inf le_rfl hi))
  have hlo : Score.const a ≤ F := (Tracks.const _).le_of_levels hf fun t =>
    mono' _ _ <| hb.mono fun _ h => h.1 t
  have hhi : F ≤ Score.const b := hf.le_of_levels (.const _) fun t =>
    mono' _ _ <| hb.mono fun _ h => h.2 t

  have hc := (hf.sup (.const a)).inf (.const b)
  rw [sup_eq_left.mpr hlo, inf_eq_left.mpr hhi] at hc
  refine (hc.tendsto_linear_trace (LinearMap.proj) (.of_forall fun i _ _ h => h i) hr
    (a := min a b) (fun i => ⟨le_inf
      (le_sup_of_le_right (const_mono (min_le_left ..)))
      (const_mono (min_le_right ..)), inf_le_right⟩)).congr' ?_
  filter_upwards [hb] with i hi
  change ((f i ⊔ Score.const a) ⊓ Score.const b).trace = _
  rw [sup_eq_left.mpr hi.1, inf_eq_left.mpr hi.2]

end Tracks
end BSD.P2.Score

end OAI.NumberTheory.BirchSwinnertonDyer
