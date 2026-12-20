module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.ThenDig

/-!
# Projection with vanishing excess
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First.World
open Tape C04 Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type} {U : Ultrafilter ι} {T : ι → First}
variable {d e : ∀ i, Dim (T i).M} {w u : ℝ}
variable (X : World U T d w) (Y : World U T e u)
variable (hT : ∀ᶠ i in U, (T i).Valid)
include hT

lemma subsingleton (hw : w ≤ 0) : Subsingleton X.L := by
  apply subsingleton_of_bot_eq_top
  rw [← X.cone.lim_bot, ← X.cone.lim_top]
  apply X.cone.congr
  filter_upwards [hT] with i hi
  exact ((T i).subsingleton_L (d i) hw).allEq ..

lemma tendsto_factor (hw : 0 < w) :
    Tendsto (fun i => (T i).factor (d i)) U (𝓝 (total X.L / w)) := by
  apply (X.cone.tendsto_total'.div_const w).congr'
  filter_upwards [hT] with i hi
  rw [(T i).total_L_of_nonneg _ hw.le, mul_div_cancel_right₀ _ hw.ne']

lemma dcut_top {x : DI} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ DI.wt x) :
    X.dcut x = ⊤ := by
  rw [dcut, ← X.cone.lim_top]
  apply X.cone.congr
  filter_upwards [hT] with i hi
  exact (T i).dcut_top _ hx hw h

lemma dcut_sup {x y : DI} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    X.dcut (x ⊔ y) = X.dcut x ⊔ X.dcut y := by
  rw [dcut, dcut, dcut, ← X.cone.lim_sup]
  apply X.cone.congr
  filter_upwards [hT] with i hi
  exact (T i).dcut_sup _ hx hy hw

lemma disjoint_dcut {x y : DI} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : DI.wt x + DI.wt y = w) (h : x ⊔ y = x+y) :
    Disjoint (X.dcut x) (X.dcut y) := by
  rw [disjoint_iff, dcut, dcut, ← X.cone.lim_inf, ← X.cone.lim_bot]
  apply X.cone.congr
  filter_upwards [hT] with i hi
  exact ((T i).isCompl_dcut _ hx hy hw h).inf_eq_bot

private lemma upgrade_image {p : Pull X.L Y.L} (he : p.Epi)
    {x : DI} (hx : 0 ≤ x) (hu : 0 ≤ u) (hw : u + DI.wt x = w)
    (h : ∀ z : DI, 0 ≤ z → p.map (X.dcut (x+z)) ≤ Y.dcut z)
    (z : DI) (hz : 0 ≤ z) :
    p.map (X.dcut (x+z)) = Y.dcut z := by
  have hw0 : 0 ≤ w := hw ▸ add_nonneg hu (DI.wt_nonneg hx)
  rcases le_total u (DI.wt z) with hzu|hzu
  · rw [Y.dcut_top hT hz hu hzu, X.dcut_top hT (add_nonneg hx hz) hw0
      (by rw [map_add]; linarith), he.top]
  obtain ⟨y,hy,hwt,hs⟩ := exists_di_compl hz hzu
  have hd := Y.disjoint_dcut hT hz hy hwt hs
  have hj : p.map (X.dcut (x+z)) ⊔ Y.dcut y = ⊤ := by
    apply top_le_iff.mp
    apply le_trans _ (sup_le_sup le_rfl (h y hy))
    rw [← Pull.map_sup, ← X.dcut_sup hT (add_nonneg hx hz) (add_nonneg hx hy) hw0,
      ← add_sup, hs, X.dcut_top hT (add_nonneg hx (add_nonneg hz hy)) hw0
        (by rw [map_add, map_add]; linarith), he.top]
  have hmod := sup_inf_assoc_of_le (Y.dcut y) (h z hz)
  rw [hj, top_inf_eq, hd.symm.eq_bot, sup_bot_eq] at hmod
  exact hmod.symm

lemma projection
    {A : ∀ i, IMat (d i) (e i)} {x : DI} {s : ι → ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hw : u + DI.wt x = w)
    (hs : Tendsto s U (𝓝 0))
    (hn : ∀ᶠ i in U, 0 ≤ s i)
    (hA : ∀ᶠ i in U, (A i).Small (T i).K (s i))
    (hf : ∀ᶠ i in U, (A i).Full) :
    X.Projection Y A x s := by
  rcases eq_or_lt_of_le hu with hu0|hu0
  · have := Y.subsingleton hT hu0.ge
    exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have hsu : ∀ᶠ i in U, s i ≤ u := hs.eventually (ge_mem_nhds hu0)
  have hzero : Tendsto (fun i => (T i).factor (e i) * s i) U (𝓝 0) := by
    simpa using (Y.tendsto_factor hT hu0).mul hs
  have expand (S : ∀ i, (T i).L (d i) (w + s i)) :
      (X.proj Y A x).map (X.cone.lim (fun i => ((T i).drop (d i) (w+s i) w).map (S i))) =
        Y.cone.lim (fun i => ((T i).mat ((A i).thenDig x) (w+s i) u).map (S i)) := by
    rw [proj, map_lim, Y.cone.eq_iff_dist']
    have hzero' : Tendsto (fun i => 2 * ((T i).factor (e i) * s i)) U (𝓝 0) := by
      simpa using hzero.const_mul 2
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hzero'
    filter_upwards [hT, hA, hn, hsu] with i hi ha hn' hu'
    exact (T i).expand_gap hn' hu' ((ha.thenDig hx).mono (by linarith)) (S i)
  have he : (X.proj Y A x).Epi := by
    apply top_le_iff.mp
    apply le_trans _ ((expand (fun _ => ⊤)).ge.trans ((X.proj Y A x).map_mono le_top))
    rw [← Y.cone.lim_top]
    apply Y.cone.mono
    filter_upwards [hT, hA, hn, hf] with i hi ha hn' hf'
    exact ((T i).epi_mat ((ha.thenDig hx).mono (by linarith)) (hf'.thenDig x)
      hu (show u ≤ w+s i by linarith [DI.wt_nonneg hx])).top.ge
  refine ⟨he, upgrade_image X Y hT he hx hu hw ?_, expand⟩
  intro z hz
  rw [proj, dcut, map_lim, dcut, Y.cone.le_iff']
  refine squeeze_zero' (.of_forall fun _ => gap_nonneg ..) ?_ hzero
  filter_upwards [hT, hA, hn, hsu] with i hi ha hn' hu'
  exact (T i).thenDig_dcut_gap hx hz hn' hu' hw ha

end OAI.NumberTheory.BSD.RADCOM.First.World
