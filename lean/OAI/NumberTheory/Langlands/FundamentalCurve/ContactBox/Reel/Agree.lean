module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Stream
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactInnerEngine

/-!
# Axis-by-axis coalescence gives a common limit

In a sequence of raw boards change the shade in a single column; nowhere
else. Raw and active stage scores coalesce (when streaming in that column),
with no requirement at all on the other columns. Since the active stage
for that column doesn't see the change, the change in raw scores vanishes
in the limit. By finite telescoping we can thus synchronize raw scores for
arrays streaming columnwise, **even independently choosing all sectors**.
This improves convergence too: if streaming on subsequences as well,
synchronize any subsequence with the homogeneous source used to
construct the engine, to get convergence even for the original sequence.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel

open Filter _root_.Topology

variable {R : Ac.{0}} [Tensor R]
  {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]
  [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
  {B : Site K} {p : ℝ → WinRead S} {z : Reel S K}

section
variable {I C : Type} [Fintype I] [Finite C]
  (w : Shape I) (v : Magazine C) (x : Script K I C)

private lemma change_one (i : I) (a b : ℕ → I → z.Color)
    (ha : Streaming B p z (fun n => a n i))
    (hb : Streaming B p z (fun n => b n i))
    (eq : ∀ n j, j ≠ i → a n j = b n j) :
    Tendsto (fun n => (z.board p w v (a n)).raw.score x -
      (z.board p w v (b n)).raw.score x) atTop (𝓝 0) := by
  have h := (hb.coalesces w v b i x rfl).sub (ha.coalesces w v a i x rfl)
  rw [sub_zero] at h
  refine h.congr (fun n => ?_)
  have same : (z.board p w v (a n)).active i = (z.board p w v (b n)).active i :=
    congrArg (fun r => z.play i r (p (w i)))
      (Line.ext rfl rfl (funext fun j => eq n j j.property))
  rw [same]
  ring

private lemma changes (a b : ℕ → I → z.Color)
    (ha : ∀ i, Streaming B p z (fun n => a n i))
    (hb : ∀ i, Streaming B p z (fun n => b n i)) :
    Tendsto (fun n => (z.board p w v (a n)).raw.score x -
      (z.board p w v (b n)).raw.score x) atTop (𝓝 0) := by
  classical
  let c (s : Finset I) n i := if i ∈ s then a n i else b n i
  suffices ∀ s, Tendsto (fun n => (z.board p w v (c s n)).raw.score x -
      (z.board p w v (b n)).raw.score x) atTop (𝓝 0) by
    simpa [c] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [c]
  | @insert i s hi ih =>
    have h := change_one (B := B) (p := p) w v x i (c (insert i s)) (c s)
      (by simpa [c] using ha i) (by simpa [c,hi] using hb i)
      (by intro _ j hj; simp [c,hj])
    simpa only [sub_add_sub_cancel,add_zero] using h.add ih

end

/-- The raw limit on every array which is streaming in all columns (and likewise on
subsequences) can be realized by a single engine. -/
theorem common_engine [S.Independent] [HasRoll]
    {e : ℕ → z.Color} (h : Streaming B p z e) :
    ∃ E : Engine B, ∀ {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      (r : ℕ → I → z.Color),
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ i, Streaming B p z (fun n => r (φ n) i)) →
      Stage.Limit atTop (fun n => (z.board p w v (r n)).raw) (E.stage w v) := by
  let E := h.source.engine UFrame.omega_le_atTop
  refine ⟨E,?_⟩
  intro I C _ _ w v r hr x s hs
  change ∀ᶠ n in atTop, (z.board p w v (r n)).raw.score x ∈ s
  by_contra! hf
  obtain ⟨φ,hm,he⟩ := extraction_of_frequently_atTop hf
  let f a := (z.board p w v a).raw.score x
  have hs₀ : Tendsto (fun n => f (fun _ => e n)) UFrame.omega.f
      (𝓝 ((E.stage w v).score x)) :=
    (h.source.result _ w v).limit x
  have hs₁ := (changes w v x (r ∘ φ) (fun n _ => e n) (hr φ hm) (fun _ => h)).mono_left
    UFrame.omega_le_atTop
  have t : Tendsto (fun n => f (r (φ n))) UFrame.omega.f (𝓝 ((E.stage w v).score x)) := by
    simpa only [f, Function.comp_apply, sub_add_cancel,zero_add] using hs₁.add hs₀
  obtain ⟨n,hn⟩ := (t.eventually (eventually_mem_set.mpr hs)).exists
  exact he n hn

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel
