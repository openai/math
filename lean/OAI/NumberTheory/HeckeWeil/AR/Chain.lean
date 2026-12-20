module

public import OAI.NumberTheory.HeckeWeil.AR.Scores

/-!
# Chains in one coordinate

Any chain in the object lattice fits among the cuts of a single flag.
Use negative length as the parameter where a given object should occur;
fill in antitonically and left-continuously. Thus also two chains fit in
a common score representation (see `ScoreProof`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X] [CutTheory X]

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  have ag : Antitone g :=
    fun s _ h => iSup_le fun U => le_iSup (fun V : S s => V.val) ⟨U, U.2.1, h.trans U.2.2⟩
  let f (t : ℝ) := ⨅ s : Iio t, g s.val
  have bound {s t} (h : s < t) : f t ≤ g s := iInf_le (fun a : Iio t => g a.val) ⟨s, h⟩
  have af : Antitone f := fun _ _ h => le_iInf fun s => bound (lt_of_lt_of_le s.2 h)
  have lower {t U} (hu : U ∈ D) (ht : t ≤ -len U) : U ≤ f t :=
    le_iInf fun s => le_iSup (fun V : S s.val => V.val) ⟨U, hu, le_trans (le_of_lt s.2) ht⟩
  have left t : ContinuousWithinAt f (Iic t) t := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have k : Tendsto (fun s : Iio t => g s.val) atTop (𝓝 (f t)) :=
      tendsto_atTop_iInf (fun _ _ h => ag h)
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp k ε he).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (af hu.2)]
    rw [dist_comm, dist_rank_of_le (bound s.2)] at hs
    exact (sub_le_sub (len_mono (bound hu.1)) le_rfl).trans_lt hs
  have k : IsFil f := isFil_bounded f af left (-len (⊤ : Obj X)) 0
    (fun _ h => top_unique (lower (mem_insert _ _) h))
    (by
      intro t ht
      obtain ⟨s, h0, h⟩ := exists_between ht
      apply bot_unique
      refine (bound h).trans (iSup_le fun U => ?_)
      exact False.elim (h0.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _)))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  refine (eq_of_len (lower (mem_insert_of_mem _ hu) le_rfl) ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' tg.len.neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (bound h₂))))

end OAI.NumberTheory.HeckeWeil.AR
