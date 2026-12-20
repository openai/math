module
import OAI.NumberTheory.BSD.C02.Fence.Assist
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C02.Boreal.Stable

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil G AR
open OAI.NumberTheory.Transcendence.Schanuel.CAT UL

namespace OAI.NumberTheory.BSD.C02

open BSD.Sep

variable {P : Type} {ν : P → ℝ} {s : Schedule} {S : Stage ν}

lemma MSeparates.trim (h : MSeparates s S) : MSeparates s S.trim := by
  intro r hr
  obtain ⟨A, x, hx, hm⟩ := h r hr
  exact ⟨A, ⟨x, S.clean_trim (hx.antisymm (S.h_nonneg _))⟩, hx,
    hm.lower, hm.upper, hm.swap, hm.gate⟩

lemma MPieces.emb {F : Frame} [Copies F] {W V : Web F}
    [Lat W] [Blocks W] [Lat V] [Blocks V] (e : Emb W V)
    (he : e.Law)
    (em : ∀ {A} (I : Slots) g (x : W (F.copy I ▣ A)),
      e (mix I g x) = mix I g (e x))
    {r : Sep.Request} {A} {x : W (F.copy r.D.slots ▣ A)}
    (h : MPieces s r x) : MPieces s r (e x) := by
  have mono {A} : Monotone (fun x : W A => e x) :=
    fun _ _ hxy => inf_eq_left.mp (by rw [← he.inf, inf_eq_left.mpr hxy])
  have ed (g : Gate r.D) : g.mDisp (e x) = g.mDisp x := by
    have hr : e (g.mReps x) = g.mReps (e x) := by
      simp only [Gate.mReps, e.act, Blocks.stack_const, e.ten, e.zero]
    rw [Gate.mDisp, ← hr, ← em, e.dist]
    rfl
  exact ⟨(he.anchor _).symm.trans_le (mono h.lower), (mono h.upper).trans_eq (he.anchor _),
    h.swap.trans_eq (ed _).symm, fun i => (ed _).trans_le (h.gate i)⟩

open Scaled in
lemma MSeparates.scaled [RescaleAPI.{1}] (h : MSeparates s S) (c : ℝ) :
    MSeparates s (S.scaled c) := by
  intro r hr
  obtain ⟨A, x, hx, hm⟩ := h r hr
  exact ⟨A, _, by rw [height_inlay, hx.antisymm (S.h_nonneg _), mul_zero],
    hm.emb (inlay S.X c) (inlay_law c) (inlay_mix c)⟩

open Dup in
lemma MSeparates.dup [Rich S.F] (h : MSeparates s S) : MSeparates s (Dup.stage S) := by
  intro r hr
  obtain ⟨A, x, hx, hm⟩ := h r hr
  exact ⟨A, _, (height_inject S x).trans_le hx,
    hm.emb (inject S.X) inject_law inject_mix⟩

lemma MPieces.project {r : Sep.Request} {A : S.F}
    (f : Focus S) (hA : f.d A = 0) {x : S.X (S.F.copy r.D.slots ▣ A)}
    (h : MPieces s r x) : MPieces s r (f.gx.project x) := by
  have ed (g : Gate r.D) : g.mDisp (f.gx.project x) = g.mDisp x := by
    have hr : f.gx.project (g.mReps x) = g.mReps (f.gx.project x) := by
      rw [Gate.mReps, Gate.mReps, Horizon.project_act, Horizon.project_stack]
    have hz (I : Slots) : f.d (S.F.copy I ▣ A) = 0 := by rw [← f.ten, f.copy, hA, Web.ten_zero]
    rw [Gate.mDisp, ← hr, ← Horizon.project_mix, f.dist_project_zero (hz _)]
    rfl
  exact ⟨(f.project_anchor ..).symm.trans_le (Tra.proj_mono _ h.lower),
    (Tra.proj_mono _ h.upper).trans_eq (f.project_anchor ..),
    h.swap.trans_eq (ed _).symm, fun i => (ed _).trans_le (h.gate i)⟩

lemma MSeparates.rebase [TransverseAPI.{1}] [ResetAPI] (h : MSeparates s S)
    (ht : S.Trimmed) : MSeparates s (S.universal.stage ht.pinned) := by
  intro r hr
  obtain ⟨A, x, hx, hm⟩ := h r hr
  -- Use decoration zero on A to retain the full displacements.
  let A' : S.pinned.F := ⟨A, 0, center_zero, S.h_zero⟩
  let x' : S.pinned.X (S.pinned.F.copy r.D.slots ▣ A') := x
  have hm' : MPieces s r x' := ⟨hm.lower, hm.upper, hm.swap, hm.gate⟩
  exact ⟨A', _, (S.universal.h_project ht.pinned x').trans hx,
    hm'.project S.universal rfl⟩

open Filter Ultra
open scoped Topology

lemma MSeparates.ultra [ResetAPI] {ι : Type 1} (U : Ultrafilter ι) [Free U]
    {S : ι → Stage ν} (h : ∀ i, MSeparates s (S i)) :
    MSeparates s (Ultra.stage U S) := by
  intro r hr
  choose As x hx hm using fun i => h i r hr
  let V := Ultra.web U (fun i => (S i).X)
  let F := Ultra.frame U (fun i => (S i).F)
  let A : F := As
  let B := F.copy r.D.slots ▣ A
  have ha (t) : Lim (fun i => anchor t) (anchor t : V B) := lim_anchor tendsto_const_nhds
  have hb : Near U x 0 :=
    Near.of_le_lim (ha s.K) ((ha (-s.K)).dist (ha s.K))
      (.of_forall fun i => dist_mono_right (hm i).lower (hm i).upper)
  let y : V B := point U 0 x
  have hy : Lim x y := hb.lim_point
  have l : anchor (-s.K) ≤ y := (ha _).le' hy (fun i => (hm i).lower)
  have u : y ≤ anchor s.K := hy.le' (ha _) (fun i => (hm i).upper)
  have ed (g : Gate r.D) : Tendsto (fun i => g.mDisp (x i)) U (𝓝 (g.mDisp y)) := by
    have hm' : Lim (fun i => g.mReps (x i)) (g.mReps y) := by
      unfold Gate.mReps Win.fuse
      rw [assoc_total, inv_total, fuse_total, id_total, par_total, seq_total]
      exact (Ultra.lim_stack _ (fun _ => hy)).gact _
    exact hm'.dist (hm'.gmix ..)
  exact ⟨A, ⟨y, Capped.tight ⟨_, _, l, u⟩⟩, Ultra.stage_le hy (.of_forall hx), l, u,
    ge_of_tendsto' (ed (Gate.swap r.D)) (fun i => (hm i).swap),
    fun j => le_of_tendsto' (ed (r.gate j)) (fun i => (hm i).gate j)⟩

lemma MSeparates.robust (s : Sep.Schedule) : BorealStable (ν := ν) (MSeparates s) where
  trim := MSeparates.trim
  scale h _ := h.scaled _
  ultra U := MSeparates.ultra U
  dup := MSeparates.dup
  rebase := MSeparates.rebase

end OAI.NumberTheory.BSD.C02
