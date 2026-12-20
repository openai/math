module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric
import OAI.NumberTheory.BSD.RADCOM.C02.FocusZero

/-!
# Stability of separation under metric stage operations
-/

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G

variable {P : Type} {ν : P → ℝ} {T : Stage ν} {D₀ : ℕ → ℕ}

lemma StageSep.trim (h : StageSep D₀ T) : StageSep D₀ T.trim := by
  intro r hr
  obtain ⟨A, X, lo, hi, cost, hm⟩ := h r hr
  exact ⟨A, ⟨X, T.clean_trim cost⟩, lo, hi, cost, hm⟩

lemma StageSep.reset [ResetAPI] (h : StageSep D₀ T) : StageSep D₀ T.reset := by
  intro r hr
  obtain ⟨A, X, lo, hi, cost, hm⟩ := h r hr
  exact ⟨A, X, lo, hi, ((T.reset_le X).trans_eq cost).antisymm (T.reset.h_nonneg _), hm⟩


lemma StageSep.dup [Dup.Rich T.F] (h : StageSep D₀ T) : StageSep D₀ (Dup.stage T) := by
  intro r hr
  obtain ⟨A, X, lo, hi, cost, hm⟩ := h r hr
  have m : Monotone (fun x : T.X (T.F.copy (slots r.D) ▣ A) => Dup.inject T.X x) := by
    intro x y e
    rw [← inf_eq_left, ← Dup.inject_law.inf, inf_eq_left.mpr e]
  have l := m lo
  have u := m hi
  simp only [Dup.inject_law.shift, Emb.zero] at l u
  refine ⟨A, Dup.inject T.X X, l, u, (Dup.height_inject ..).trans cost, ?_⟩
  change Meets r (displ (Dup.inject T.X X))
  have e : displ (Dup.inject T.X X) = displ X := by
    funext k _ g
    dsimp only [displ, repped]
    rw [← Dup.inject_stack, ← Emb.act, ← Dup.inject_mix, Emb.dist]
  rwa [e]

private lemma focus_meets {A : T.F} {r : Request} {X : T.X (T.F.copy (slots r.D) ▣ A)}
    (f : Focus T) (hd : f.d A = 0) (h : Meets r (displ X)) :
    Meets r (displ (f.gx.project X)) := by
  have e : displ (f.gx.project X) = displ X := by
    funext k _ g
    dsimp only [displ, repped]
    rw [← Horizon.project_stack, ← Horizon.project_act, ← Horizon.project_mix]
    exact ((f.still_gx (f.copy _)).ten (f.still_gx hd)).dist ..
  rwa [e]

lemma StageSep.focus [ResetAPI] [TransverseAPI.{1}] (h : StageSep D₀ T) (ht : T.Trimmed) :
    StageSep D₀ (T.universal.stage ht.pinned) := by
  intro r hr
  obtain ⟨A, X, lo, hi, cost, hm⟩ := h r hr
  let B : T.pinned.F := ⟨A, 0, center_zero, T.h_zero⟩
  let Y : T.pinned.X (T.pinned.F.copy (slots r.D) ▣ B) := X
  let f := T.universal
  have d : f.d B = 0 := rfl
  have hy : InCap (-20) 20 Y := ⟨lo, hi⟩
  obtain ⟨l,u⟩ := ((f.still_gx (f.copy _)).ten (f.still_gx d)).cap hy
  exact ⟨B, f.gx.project Y, l, u, ((f.h_project ht.pinned Y).trans_eq cost).antisymm
    ((f.stage ht.pinned).h_nonneg _), focus_meets f d hm⟩

lemma StageSep.scaled [RescaleAPI.{1}] (h : StageSep D₀ T) (c : ℝ) :
    StageSep D₀ (T.scaled c) := by
  intro r hr
  obtain ⟨A, X, lo, hi, cost, hm⟩ := h r hr
  let f := Rescale.factor c
  have hf := Rescale.factor_pos c
  have j : 0 ≤ f⁻¹ := inv_nonneg.mpr hf.le
  let Y : T.X.scaled c (T.F.copy (slots r.D) ▣ A) := rescale c (dil f⁻¹ X)
  refine ⟨A, Y, ?_, ?_, ?_, ?_⟩
  · change anchor (-20 / f) ≤ dil f⁻¹ X
    rw [div_eq_inv_mul, ← dil_anchor j]
    exact dil_mono _ lo
  · change dil f⁻¹ X ≤ anchor (20 / f)
    rw [div_eq_inv_mul, ← dil_anchor j]
    exact dil_mono _ hi
  · rw [Scaled.height]
    change _ * T.h (dil f⁻¹ X) = _
    rw [T.arith.dil_clean cost, mul_zero]
  · have e : displ Y = displ X := by
      funext k _ g
      dsimp only [displ, repped]
      rw [Scaled.dist_eq, Scaled.val_mix, Scaled.val_act, Scaled.val_stack,
        show Y.val = dil f⁻¹ X from rfl, stack_dil, act_dil, mix_dil, dist_dil j,
        mul_inv_cancel_left₀ hf.ne']
    change Meets r (displ Y)
    rwa [e]

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL Filter Ultra
open scoped Topology

section
variable {ι : Type 1} {u : Ultrafilter ι} [Free u]
  {F : ι → Frame} [∀ i, Copies (F i)] {W : ∀ i, Web (F i)}
  [∀ i, Lat (W i)] [∀ i, Blocks (W i)] {A : frame u F}

omit [∀ i, Copies (F i)] [∀ i, Blocks (W i)] in
lemma cap_lim {x : ∀ i, W i (A i)} {a b : ℝ}
    (h : ∀ᶠ i in (u : Filter ι), InCap a b (x i)) :
    ∃ y : web u W A, InCap a b y ∧ Lim x y := by
  have la : Lim (fun i => anchor a) (anchor a : web u W A) := lim_anchor tendsto_const_nhds
  have lb : Lim (fun i => anchor b) (anchor b : web u W A) := lim_anchor tendsto_const_nhds
  have m := Near.of_le_tendsto (la.dist lb) (h.mono fun i h => dist_mono_left h.1 h.2)
  obtain ⟨y, l⟩ := (m.symm.trans la.bounded).lim
  exact ⟨y, ⟨la.le l (h.mono fun _ => And.left), l.le lb (h.mono fun _ => And.right)⟩, l⟩

omit [Free u]

lemma repped_lim (I J : Slots) {x : ∀ i, W i ((F i).copy J ▣ A i)}
    {y : web u W ((frame u F).copy J ▣ A)} (h : Lim x y) :
    Lim (fun i => repped I J (x i)) (repped I J y) := by
  unfold repped
  rw [assoc_total, fuse_total, id_total, par_total, inv_total, seq_total]
  exact (lim_stack I (fun _ => h)).gact _

lemma displ_lim {D k : ℕ} [NeZero D] [NeZero k] (g : Mixer k D)
    {x : ∀ i, W i ((F i).copy (slots D) ▣ A i)}
    {y : web u W ((frame u F).copy (slots D) ▣ A)} (h : Lim x y) :
    Tendsto (fun i => displ (x i) k g) u (𝓝 (displ y k g)) :=
  (repped_lim _ _ h).dist ((repped_lim _ _ h).gmix _ _)

end

lemma StageSep.ultra [ResetAPI] {ι : Type 1} (u : Ultrafilter ι) [Free u]
    {S : ι → Stage ν} (h : ∀ i, StageSep D₀ (S i)) :
    StageSep D₀ (stage u S) := by
  intro r hr
  choose A x lo hi cost meets using fun i => h i r hr
  let B : (stage u S).F := A
  let C : (stage u S).F := (stage u S).F.copy (slots r.D) ▣ B
  obtain ⟨y, cap, lim⟩ := cap_lim (u := u) (A := C) (x := x) (.of_forall fun i => ⟨lo i, hi i⟩)
  let z : (stage u S).X C := ⟨y, cap.capped.tight⟩
  refine ⟨B, z, cap.1, cap.2, le_antisymm ?_ ((stage u S).h_nonneg _), ⟨?_, ?_⟩⟩
  · exact stage_le lim (.of_forall fun i => (cost i).le)
  · intro j
    exact le_of_tendsto' (displ_lim _ lim) (fun i => (meets i).upper _)
  · exact ge_of_tendsto' (displ_lim _ lim) (fun i => (meets i).lower)

theorem stable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}] :
    C02.Stable (ν := ν) (StageSep D₀) where
  trim := StageSep.trim
  reset := StageSep.reset
  dup h _ := h.dup
  focus := StageSep.focus
  scaled h c _ := h.scaled c
  ultra u _ _ := StageSep.ultra u

end OAI.NumberTheory.BSD.RADCOM.Sep
