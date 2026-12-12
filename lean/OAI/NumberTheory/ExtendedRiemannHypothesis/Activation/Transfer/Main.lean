module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Pools

/-!
# Transfer theorem proof

Reduce failure to cheaply certify to failure in some virtual spectral algebra.
We build stages from the finite-depth pool construction, and apply compactness.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set

variable {R k L X : Type} [CommRing R] [Field k] {T : Bose R L X}
  {π : R →+* k} {p m : ℕ}
  {D : Set Momentum} {g : Momentum → ℝ}

/-- Ask for a failing momentum, subject to the constraint that every point
of a label spectrum should be low on each corresponding certificate. -/
private def problem (T : Bose R L X) (p n : ℕ) (z : L → R)
    (hD : IsCompact D) (hg : ContinuousOn g D) : Problem R L where
  D := D
  closed := hD.isClosed
  z := z
  n := n
  constraint y i P Q := ∀ f, T.Tag p i (Signal.C y) f → P ∈ D ∧ f.eval Q ≤ g P
  closed_constraint y i := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hD.isClosed.preimage continuous_fst).isClosed_le
        (f.continuous_eval.comp continuous_snd).continuousOn
        (continuous_coe_real_ereal.comp_continuousOn
          (hg.comp continuousOn_fst (fun _ h => h)))

private lemma stage
    (kernel : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (hn : n ≤ m)
    (hD : IsCompact D) (hg : ContinuousOn g D) (pos : ∀ P ∈ D, 0 < g P)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R))
    {Y : Type} {U : Bose R L Y} {e : X → Y} (he : T.Embeds U e)
    (bad : ¬ ∃ f, U.Tag p n (Signal.C z) f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P)
    {H : ℝ} (hH : ∀ P ∈ D, g P ≤ H)
    {S : Set (Signal R L Y)} (init : ∀ y ∈ F, Signal.C y ∈ S)
    (c : Chain U C H d S) :
    Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
  -- Extract a point failing all profiles.
  have h₀ : ∃ f, U.Tag p n (Signal.C z) f := ⟨_, .read (.tap (.center z))⟩
  have h := mt (compact_tag hD hg h₀) bad
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  -- Fix that gap for the entire ring.
  let G : Gap π m U := ⟨p, kernel, g P, pos P hP⟩
  have hG : G.G ≤ H := hH P hP
  refine ⟨{
    B := Signal R L Y
    s := G.spectra
    P := P
    mem := hP
    fail := ?_
    respects := ?_
    pool := c.pool
    mono := c.mono
    base := fun y hy => c.start.symm.subset (init y hy)
    operations := fun j hj => (c.step j hj).operations
    split := ?_
    product := ?_
  }⟩
  · change P ∈ G.spec n (Signal.C z)
    intro f hf
    rw [min_eq_left hn] at hf
    exact h f hf
  · intro y i Q hq f hf
    exact ⟨hP, G.bound hq (by simpa using! he.tag hf)⟩
  · intro j hj x hx
    obtain ⟨_, hres, parts⟩ := (c.step j hj).resolve x hx
    exact hres.split parts hG
  · intro j hj x hx y hy i Q hq
    obtain ⟨_, hu, -⟩ := (c.step j hj).resolve x hx
    obtain ⟨_, hv, -⟩ := (c.step j hj).resolve y hy
    exact hu.product hv hG hq

/-- Transfer from virtual spectral algebras (our r:interface). -/
public theorem transfer : Theorem := by
  intro R k L X _ _ _ T π surj p m kernel z n hn D hD g hg pos test Y _ U e he ε hε
  by_contra fail
  have allStages (d C F) (hc : C.Nonempty) :
      Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
    -- Build pools, starting with the finite set of label requests.
    let S : Set (Signal R L Y) := Signal.C '' (F : Set (L → R))
    have hS : Pool U S :=
      ⟨F.finite_toSet.image _, by rintro _ ⟨y, _, rfl⟩; exact .center y⟩
    obtain ⟨b, hb⟩ := (hD.image_of_continuousOn hg).bddAbove
    have hH : 0 < max b 1 := lt_max_of_lt_right one_pos
    have := hc.to_subtype
    obtain ⟨Z, V, f, path, ⟨c⟩⟩ := build_chain (C := C) hH hε d hS
    -- Any successful certificate here would contradict `fail`.
    refine stage kernel z hn hD hg pos d C F (he.trans path.embeds)
      (fun h => fail ⟨_, _, _, path, h⟩)
      (fun P hP => (hb (mem_image_of_mem g hP)).trans (le_max_left ..)) ?_ c
    intro y hy
    exact ⟨_, mem_image_of_mem _ hy, Signal.rename_C _ _⟩
  obtain ⟨A, φ, P, hP, bad, respects⟩ := compactness surj allStages
  exact test P hP A φ (fun y i f hf Q hlt hq => hlt.not_ge
    (respects y i Q hq f hf).2) bad

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
