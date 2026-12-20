module

public import OAI.NumberTheory.BSD.C06.Orient.Score
public import OAI.NumberTheory.BSD.C06.Orient.Motion

/-!
# Geometric control of two-edge scores

At a *good state* (the possible values of a joint Euler label), applying the
scene algebra gives a trace table and a probe from each letter. We explain how
the frame changes and score bounds then work.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient

/-- A trace table realization of a good state and its (cross-)Gram matrices. -/
structure Realization {σ : Type} (F : Frame.Good σ) (g : σ → σ → Cross) where
  T : TraceActs.{0} Color
  s : σ → Probe T .E .M
  matchup (i j : σ) : (s i).gram (s j) = g i j
  ipX (i j : σ) : T.ip (s i).X (s j).X = F.traceTest .E i j
  ipB (i j : σ) : T.ip (s i).B (s j).B = F.traceTest .M i j
  ipP (i j : σ) :
    T.ip (T.comp (T.comp (s i).I (s i).B) (T.rev (s i).I)) (s j).B = F.phaseTest i j
  ipI (i : σ) : T.ip (s i).I (s i).I = 1
  pure (i : σ) : T.ip (s i).I (T.one .M) = 0

/-- Gram entries determined continuously by the state; probes in one table.
The interface isolates the dependency on the scene algebra.
No probability measure is needed here. -/
class TableKit where
  gram {σ : Type} (F : Frame.Good σ) : σ → σ → Cross
  continuous_gram {σ : Type} (i j : σ) : Continuous (fun F => gram F i j)
  gram_res {σ τ : Type} (F : Frame.Good σ) (k : τ → σ) (i j : τ) :
    gram (F.res k) i j = gram F (k i) (k j)
  realized {σ : Type} [Nonempty σ] (F : Frame.Good σ) :
    Nonempty (Realization F (gram F))
  trace_le {σ : Type} (F : Frame.Good σ) (c : Color) (i : σ) :
    F.traceTest c i i ≤ 1

end OAI.NumberTheory.BSD.C06.Orient

namespace OAI.NumberTheory.BSD.C06.Frame.Good

open Orient TableKit
open scoped Quaternion
open Filter Topology

variable {σ τ : Type} {r : ℝ}

variable [TableKit]

def β (F : Frame.Good σ) (i : σ) : ℍ := beta (gram F i i)

/-- Change from j to i frame, meaningful when both are live. -/
def rot (F : Frame.Good σ) (i j : σ) : Rot := shift (F.β i) (F.β j) (gram F i j)

private lemma continuous_β (i : σ) : Continuous fun F : Frame.Good σ => F.β i :=
  continuous_beta.comp (continuous_gram i i)

lemma measurable_rot (i j : σ) : Measurable fun F : Frame.Good σ => F.rot i j :=
  measurable_shift (continuous_β i) (continuous_β j) (continuous_gram i j)

private lemma β_res (F : Frame.Good σ) (k : τ → σ) (i : τ) :
    (F.res k).β i = F.β (k i) := by simp [β, gram_res]

@[simp] lemma rot_res (F : Frame.Good σ) (k : τ → σ) (i j : τ) :
    (F.res k).rot i j = F.rot (k i) (k j) := by simp [rot, β_res, gram_res]

variable {F : Frame.Good σ} {i j k : σ}

private lemma valid (t : Realization F (gram F)) (hr : r ≤ 1)
    (hi : F.Live r i) : Probe.Valid (t.s i) :=
  Probe.valid (by decide) (by rintro (_|_) <;> simp)
    { ipX := (t.ipX i i).trans hi.1
      ipB := (t.ipB i i).trans hi.2.1
      ipI := t.ipI i
      pure := t.pure i
      live := by rw [t.ipP]; exact hi.2.2.trans_le hr }

private lemma realize_β (t : Realization F (gram F)) (i : σ) : (t.s i).β = F.β i := by
  rw [Probe.β, t.matchup]; rfl

private lemma realize_rot (t : Realization F (gram F)) (i j : σ) :
    (t.s i).rot (t.s j) = F.rot i j := by
  rw [Probe.rot, realize_β, realize_β, t.matchup]; rfl

lemma triangle (hr : r ≤ 1) (hi : F.Live r i) (hj : F.Live r j) (hk : F.Live r k) :
    F.rot i j * F.rot j k = F.rot i k := by
  have : Nonempty σ := ⟨i⟩
  obtain ⟨t⟩ := realized F
  rw [← realize_rot t, ← realize_rot t, ← realize_rot t]
  exact (valid t hr hi).triangle (valid t hr hj) (valid t hr hk)

private lemma self (hr : r ≤ 1) (hi : F.Live r i) :
    scoreB (F.β i) (F.β i) 1 = 1 ∧ scoreP (F.β i) (F.β i) 1 < r := by
  have : Nonempty σ := ⟨i⟩
  obtain ⟨t⟩ := realized F
  have h := valid t hr hi
  have hb := h.ipB h
  have hp := h.ipP h
  rw [realize_β, h.rot_self, t.ipB] at hb
  rw [realize_β, h.rot_self, t.ipP] at hp
  rw [←hb, ←hp]
  exact hi.2

lemma mixed_nhds (hr : r ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (f : Frame.Good Unit) (hf : f.Live r ()) (i j : σ) :
    ∃ U ∈ 𝓝 f, ∃ V ∈ 𝓝 (1 : Rot), ∀ F : Frame.Good σ,
      F.res (fun _ => i) ∈ U ∩ {p | p.Live r ()} →
      F.res (fun _ => j) ∈ U ∩ {p | p.Live r ()} →
      F.rot i j ∈ V →
      F.Mixed r ε i j := by
  have : Nonempty σ := ⟨i⟩
  obtain ⟨hb,hp⟩ := self hr hf
  obtain ⟨U,hU,V,hV,h⟩ := score_nhds _ hb r hp ε hε
  refine ⟨_, (continuous_β ()).continuousAt.preimage_mem_nhds hU, V,hV, ?_⟩
  intro F hi hj hv
  simp only [Set.mem_inter_iff, Set.mem_preimage, β_res, Set.mem_ofPred_eq, live_res] at hi hj
  obtain ⟨t⟩ := realized F
  have vi := valid t hr hi.2
  have vj := valid t hr hj.2
  rw [Mixed, ←t.ipX, ←t.ipB, ←t.ipP, vi.ipX vj, vi.ipB vj, vi.ipP vj,
    realize_β, realize_β, realize_rot]
  exact h _ hi.1 _ hj.1 _ hv

end OAI.NumberTheory.BSD.C06.Frame.Good
