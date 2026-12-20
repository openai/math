module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepJoin
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMap
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric
public import OAI.NumberTheory.BSD.RADCOM.C02.SepChart

/-!
# Casting metric separation through a deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G C03.Casting Sheet

namespace Chart

variable {P : Type} {ν : P → ℝ} {W : Coh} {S : Stage ν}
  {sh : P → ℝ → W.C.Ob → W.C.Ob}
  {A : S.F} {B : W.C.Ob} {k D : ℕ} [NeZero k] [NeZero D]

def mixed (x : S.X (S.F.copy (slots D) ▣ A)) (g : Mixer k D) :=
  mix ((slots k).prod (slots D)) g (repped (slots k) (slots D) x)

variable [W.Strict]

private lemma eta_cols (I : Slots) :
    W.η.ob (B.cols I) = (W.η.ob B).cols I :=
  W.η.ob_stack _ (fun _ => W.η.dom_all _)

private lemma r_cols (r : W.r B = 1) (I : Slots) :
    W.r (B.cols I) = (Fintype.card I : ℝ) := by
  unfold Coh.r at *
  rw [eta_cols]
  unfold Ob.cols
  rw [Stack.rk_total]
  simp [r]

variable [W.G.Linear ℚ] (T : Deck S sh A B) (p : ℕ)
  (j : RowBridge (W.η.ob B) k D)

variable [RecognitionAPI.{1}] [CutAPI.{1}]
  (x : S.X (S.F.copy (slots D) ▣ A))

omit [W.Strict] in
lemma chart_repped (i) :
    chart (T.slots ((slots k).prod (slots D))) p (repped (slots k) (slots D) x) i =
      j.arr.map (rowRepeat (W.η.ob B) k D (chart (T.slots (slots D)) p x i)) := by
  unfold chart OAI.NumberTheory.ShaFiniteness.Levels.sample repped
  rw [ind_cut_act, ind_cut_stack_const]
  exact T.cut_stack _ _ (fun _ => isInd_ind _) j.arr j.on j.inc

omit [W.Strict] in
lemma chart_mixed (g : Mixer k D) (i) :
    chart (T.slots ((slots k).prod (slots D))) p (mixed x g) i =
      j.arr.map ((rowMix (W.η.ob B) g).map
        (rowRepeat (W.η.ob B) k D (chart (T.slots (slots D)) p x i))) := by
  rw [← Arr.map_comp, j.mix, Arr.map_comp, ← chart_repped]
  unfold mixed chart OAI.NumberTheory.ShaFiniteness.Levels.sample
  rw [ind_cut_mix]
  exact T.cut_mix _ _ (isInd_ind _)

variable [ScoreAPI.{1}]

include j in
lemma error_aux (r : W.r B = 1) (hx : InCap (-20) 20 x) (g : Mixer k D) :
    let u := fun i => rowRepeat (W.η.ob B) k D (chart (T.slots (slots D)) p x i)
    let v := fun i => (rowMix (W.η.ob B) g).map (u i)
    |√(distSq (mesh p) u v / (k * D)) - Sep.displ x k g| ≤ 2 * mesh p := by
  let I := (slots k).prod (slots D)
  have a : InCap (-20) 20 (repped (slots k) (slots D) x) :=
    (inCap_stack _ (fun _ => hx)).gact _
  have b : InCap (-20) 20 (mixed x g) :=
    ⟨by simpa only [mixed, mix_anchor] using (mix_le_iff I g _ _).mpr a.1,
     by simpa only [mixed, mix_anchor] using (mix_le_iff I g _ _).mpr a.2⟩
  have rank : W.r (B.cols I) = k * (D : ℝ) := by
    rw [r_cols r]
    change (Fintype.card (Fin k × Fin D) : ℝ) = _
    simp
  have h := dist_chart_error (T.slots I) p (by rw [r_cols r]; exact Nat.cast_pos.mpr Fintype.card_pos) a b

  rw [rank, funext (chart_repped T p j x), funext (chart_mixed T p j x g),
    distSq_map j.iso.mono] at h
  · exact h
  · rw [j.on.src]; exact fun _ => Stack.box_le_full ..
  · rw [j.on.src]
    intro i
    rw [← (rowMix_on (W.η.ob B) g).tgt]
    exact Arr.map_le_full ..

theorem meets (one : W.r B = 1) (r : Request)
    (join : ∀ k, RowBridge (W.η.ob B) k r.D)
    (x : S.X (S.F.copy (slots r.D) ▣ A)) (hx : InCap (-20) 20 x)
    (hm : Meets r (Sep.displ x)) :
    CatMeets r (W.η.ob B) (chart (T.slots (slots r.D)) r.p x) := by
  have err (k : ℕ) [NeZero k] (g : Mixer k r.D) :
      |catDispl r (W.η.ob B) (chart (T.slots (slots r.D)) r.p x) k g -
        Sep.displ x k g| ≤ 2 * (eps r.p / 1000) :=
    error_aux T _ (join k) x one hx g
  refine {
    one := one
    onRow := ?_
    anti := chart_anti ..
    upper := ?_
    lower := ?_ }
  · intro i
    have h := chart_le_full (T.slots (slots r.D)) r.p x i
    rw [eta_cols] at h
    exact h
  · intro i
    linarith [(abs_le.mp (err _ (r.tests i).g)).2, hm.upper i, eps_pos r.p]
  · linarith [(abs_le.mp (err _ (transpose r.D))).1, hm.lower, eps_le_one r.p]

end Chart

variable {P : Type} {ν : P → ℝ} {W : Coh} {S : Stage ν}
  {sh : P → ℝ → W.C.Ob → W.C.Ob} {d : ℕ → ℕ}

/-- A categorical separation witness realized by clear cuts. -/
def ClearHas (r : Request) (W : Coh) : Prop :=
  ∃ (B : W.C.Ob) (x : r.ix → W.G.Cut), W.Neutral B ∧
    (∀ i, W.Clear (row B r.D).total (x i)) ∧ CatMeets r (W.η.ob B) x

theorem StageSep.clear_aux [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}]
    [W.Strict] [W.G.Linear ℚ]
    (join : ∀ B : W.G.Ob, ∀ k D, RowBridge B k D)
    (h : StageSep d S) (supply : Supply S sh) (r : Request) (hr : d r.p ≤ r.D) :
    ClearHas r W := by
  obtain ⟨A, x, lo, hi, h0, hm⟩ := h r hr
  obtain ⟨B, one, T⟩ := supply.deck A
  obtain ⟨T⟩ := T
  exact ⟨B, _, Chart.neutral T.raw,
    Chart.chart_clear (T.slots (slots r.D)) r.p h0,
    Chart.meets T one r (join _ · _) x ⟨lo, hi⟩ hm⟩

end OAI.NumberTheory.BSD.RADCOM.Sep
