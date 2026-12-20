module

public import OAI.NumberTheory.BSD.C06.Orient.Geometry
import OAI.NumberTheory.BSD.C06.Forge.Table
import OAI.NumberTheory.BSD.C06.Forge.Quad
import OAI.NumberTheory.BSD.AG.Widths.Square

/-!
# Pattern table
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient.Table

open Scene Edge

variable {σ τ : Type}

def world (σ : Type) : Scene where
  Piece := Pattern σ
  scope := Pattern.scope
  allDiv := Pattern.allDiv
  join := (· ∪ ·)
  rename := Pattern.rename
  scope_join := Pattern.scope_union
  join_comm _ := Pattern.union_comm ..
  join_assoc := Pattern.union_assoc
  scope_rename := Pattern.scope_rename
  rename_id := Pattern.rename_id
  rename_congr _ := Pattern.rename_congr
  rename_comp h h' := (Pattern.rename_comp h h').symm
  rename_join d _ h := Pattern.rename_union d h

def reletter (k : σ → τ) : (world σ).Hom (world τ) where
  map u := Pattern.map u k
  scope_map _ := Pattern.scope_map ..
  map_join _ := Pattern.map_union ..
  map_rename _ := Pattern.map_rename ..

lemma law (F : Frame.Good σ) : (world σ).Law F.poly where
  on' := F.on
  rename hf _ _ := F.rename hf _
  split := F.split

lemma positive (F : Frame.Good σ) : (world σ).Positive F.poly :=
  F.nonneg

def pair (c : Color) (i : σ) : (world σ).Pair c .M :=
  .ofEdge (Pattern.single (base c) i) (base c) (Pattern.scope_single ..) (base_color c)

lemma reletter_pair (k : σ → τ) (c : Color) (i : σ) :
    (reletter k).pair (pair c i) = pair c (k i) :=
  Pair.ext (Pattern.map_single ..) rfl rfl

lemma pair_scope (c : Color) (i : σ) :
    (pair c i).scope = (base c).scope := Pattern.scope_single ..

lemma normalEdge (F : Frame.Good σ) (c : Color) (i : σ) (e : Edge) (h : e.a.color = c) :
    Pair.Normalized (A := world σ) (.ofEdge (Pattern.single e i) e (Pattern.scope_single ..) h) F.poly := by
  intro s t
  let x : Axis → ℝ := fun j => if j = e.a then s else t
  have xa : x e.a = s := ite_eq_left rfl
  have xb : x e.b = t := ite_eq_right e.ne.symm
  have hx : Frame.diagW (Pattern.single e i).scope x = s • e.a.sq + t • e.b.sq := by
    rw [Pattern.scope_single, Edge.scope, Frame.diagW, diag_eq_sum_sq]
    simp [e.ne, xa, xb]
  change F.poly (Pattern.single e i) (s • e.a.sq + t • e.b.sq) = s+t
  rw [← hx, F.diag, Frame.diagVal_single, xa, xb]

lemma normal (F : Frame.Good σ) (c : Color) (i : σ) :
    (pair c i).Normalized F.poly := normalEdge F c i _ (base_color c)

def pairTwin (c : Color) (i : σ) : (world σ).Pair c .M :=
  .ofEdge (Pattern.single (twin c) i) (twin c) (Pattern.scope_single ..) (twin_color c)

lemma fresh_pair (c : Color) (i j : σ) :
    (pair c j).fresh (pair c i).scope = pairTwin c j := by
  rw [pair_scope]
  unfold Pair.fresh
  apply Pair.ext
  · rw [Pair.rename_p, pair_scope]
    exact Pattern.rename_single (renames c) j
  · rw [Pair.rename_a, pair_scope]; rfl
  · rw [Pair.rename_b, pair_scope]; rfl

set_option backward.isDefEq.respectTransparency false in
lemma pairing_arr (F : Frame.Good σ) (c : Color) (i j : σ) :
    pairing (pair c i).arr (pair c j).arr F.poly = F.traceTest c i j := by
  rw [Pair.pairing_testPair, fresh_pair]; rfl

set_option backward.isDefEq.respectTransparency false in
lemma pairing_turnBoth (F : Frame.Good σ) (i j : σ) :
    pairing (pair .M i).arr.turnBoth (pair .M j).arr F.poly = F.phaseTest i j := by
  rw [Pair.pairing_testPhase, fresh_pair]; rfl

def vec (i : σ) : Fin 4 → (world σ).Arr .E .M :=
  let X := (pair .E i).arr
  let B := (pair .M i).arr
  let I := (pair .E i).phase
  ![X, I.comp X, B.comp X, (I.comp B).comp X]

lemma reletter_vec (k : σ → τ) (i : σ) (a : Fin 4) :
    (reletter k).arr (vec i a) = vec (k i) a := by
  fin_cases a <;>
    simp [vec, Hom.arr_comp, ← Hom.pair_arr, ← Hom.pair_phase, reletter_pair]

def gram (F : Frame.Good σ) (i j : σ) : Cross :=
  fun a b => pairing (vec i a) (vec j b) F.poly

lemma continuous_gram (i j : σ) : Continuous (fun F => gram F i j) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    (pairing ..).continuous.comp Frame.Good.isEmbedding_poly.continuous

lemma gram_res (F : Frame.Good τ) (k : σ → τ) (i j : σ) :
    gram (F.res k) i j = gram F (k i) (k j) := by
  funext a b
  simp only [gram, ← reletter_vec]
  exact ((reletter k).pairing_arr (fun _ => rfl) ..).symm

lemma realized [Nonempty σ] (F : Frame.Good σ) : Nonempty (Realization F (gram F)) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  exact ⟨{
    T := (law F).table _ (normal F .E i₀)
    s := fun i => {
      X := (pair .E i).arr
      B := (pair .M i).arr
      I := (pair .E i).phase }
    matchup := fun _ _ => rfl
    ipX := pairing_arr F .E
    ipB := pairing_arr F .M
    ipP := fun i j =>
      ((law F).phase_conj (normal F .E i) _ _).trans (pairing_turnBoth F i j)
    ipI := fun i => (law F).phase_self (normal F .E i)
    pure := fun i =>
      ((law F).pairing_ids (normal F .E i₀) _).trans ((law F).phase_trace (normal F .E i))
  }⟩

set_option backward.isDefEq.respectTransparency false in
lemma trace_le (F : Frame.Good σ) (c : Color) (i : σ) :
    F.traceTest c i i ≤ 1 := by
  rw [← pairing_arr, pairing_def, Pair.arr_scope, ← Pair.arr_fresh]
  refine (law F).rawPair_le (positive F) (normal F c i) ?_ ((pair c i).disjoint _).symm
  rw [fresh_pair]
  exact normalEdge F c i _ (twin_color c)

@[implicit_reducible]
public def kit : TableKit where
  gram := gram
  continuous_gram := continuous_gram
  gram_res := gram_res
  realized := realized
  trace_le := trace_le

end OAI.NumberTheory.BSD.C06.Orient.Table
