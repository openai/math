module

public import OAI.NumberTheory.Langlands.Prism.PrismLinks

/-!
# Limiting prism
-/

open Filter hiding map_top map_inf

namespace OAI.NumberTheory.Langlands.BTLimit

private lemma mass {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] (p : Y) :
    rk (⊤ : BTWin p 1) = BT.mass Y := by
  have h := BTWin.len_eq (⊤ : BTWin p 1)
  change 1 * _ = rk (shift p 1) - rk p at h
  simpa [rk_shift] using h

public theorem exists_prism {I : Type*} {U : UFrame I} {c : I → ℝ}
    {L : I → Type*} {M : Type*} {X : I → Type*} {Y : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [CompleteLattice M] [Ranked M]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [Lattice Y] [Ranked Y] [BT Y] {o : ∀ i, X i} {p : Y}
    (T : BTLimit U o c p) (P : ∀ i, Prism (L i) (o i))
    {R : RankLimit U L c M} (hr : Function.Surjective R) :
    ∃ Q, Prism.Limits P Q R T := by
  let z w (x : ∀ i, L i) := T.win w (fun i => (P i).rect w (x i))
  have ranks w x : rk (z w x) = rk (R x) :=
    tendsto_nhds_unique ((T.win _).tendsto_rk _)
      ((R.tendsto_rk _).congr fun i => by rw [Prism.rk_rect])
  have mono w : Monotone (z w) :=
    fun _ _ h => (T.win _).mono (.of_forall fun i => (P i).rect_mono _ (h i))
  have stable w {x y} (h : R x ≤ R y) : z w x ≤ z w y := by
    have e : z w (x ⊓ y) = z w x :=
      eq_of_le_of_rk_ge (mono w inf_le_left)
        (by rw [ranks, ranks, map_inf, inf_eq_left.mpr h])
    exact e.symm.trans_le (mono w inf_le_right)
  choose f hf using hr
  refine ⟨⟨fun w m => z w (f m), ?_, ?_, ?_, ?_⟩, fun w x =>
    (stable w (hf _).ge).antisymm (stable w (hf _).le)⟩
  · intro w x y h
    exact stable _ (by rwa [hf, hf])
  · intro w x
    rw [ranks, hf]
  · intro w a v h m
    unfold z
    rw [T.layer_win h]
    exact congrArg (T.win _) (funext fun i => (P i).layer_rect h _)
  · rw [← mass p, ← map_top (T.win 1), ← map_top R]
    refine tendsto_nhds_unique ((T.win _).tendsto_rk _) ((R.tendsto_rk _).congr fun i => ?_)
    change c i * rk (⊤ : L i) = c i * rk (⊤ : BTWin (o i) 1)
    rw [mass, (P i).mass]

end OAI.NumberTheory.Langlands.BTLimit
