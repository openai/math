module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# When transferred objects are Stone

Say a family is `Full` for the transfer when its transfer is Stone
with compact transferred predicates. This holds for
* small families;
* anytime one small subfamily transfers to the whole transfer;
* transferred modules of finite length, provided
  `Cardinal.mk (ℚ × (src i).M) ≤ κ i` eventually.

Thus one can arrange Stone transfers without knowing in advance
a bound on source cardinalities.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter
open scoped Topology

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
variable {κ : I → Cardinal.{0}} (T : Transfer src u s κ)

/-- The family transfers into the Stone class with all
invariant predicates transferring to compact predicates. -/
structure Full (X : I → Type) [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)] :
    Prop where
  stone : T.target.Stone (T.Obj X)
  compact {A : ∀ i, Set (X i)} :
    (∀ᶠ i in u, (src i).Stable (A i)) → T.target.Compact (T.set A)

section

variable {X : I → Type} [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Set (X i)}

private theorem small_presented
    (ha : ∀ i, (src i).Stable (A i)) (hne : ∀ i, (A i).Nonempty)
    (hk : ∀ᶠ i in u, Cardinal.mk (A i) ≤ κ i) :
    T.target.Compact (T.set A) ∧ (T.set A = univ → T.target.Stone (T.Obj X)) := by
  let Y (i : I) : Type := (ha i).sub
  have : ∀ i, Nonempty (Y i) := fun i => (hne i).to_subtype
  let f (i : I) : Y i → X i := Subtype.val
  have hy : T.target.Stone (T.Obj Y) := T.stone Y hk
  have hf : ∀ᶠ i in u, (src i).Equivar (f i) := Eventually.of_forall fun _ _ _ => rfl
  have hr : range (T.map f) = T.set A := by
    rw [← T.set_range hf]
    exact T.set_congr (Eventually.of_forall fun _ => Subtype.range_val)
  rw [← hr]
  refine ⟨hy.range (T.equivar_map hf), fun h => ?_⟩
  have hi := T.injective_map hf (Eventually.of_forall fun _ => Subtype.val_injective)
  apply hy.quotient (T.equivar_map hf) (range_eq_univ.mp h)
  simp only [hi.eq_iff]
  exact (hy.prod hy).equalizer hy equivar_fst equivar_snd

theorem compact_set_of_small
    (ha : ∀ᶠ i in u, (src i).Stable (A i)) (hk : ∀ᶠ i in u, Cardinal.mk (A i) ≤ κ i) :
    T.target.Compact (T.set A) := by
  classical
  rcases (T.set A).eq_empty_or_nonempty with h|h
  · rw [h]; exact compact_empty
  have hn := (T.set_nonempty_iff ha).mp h
  let P i := (src i).Stable (A i) ∧ (A i).Nonempty
  let B i := if P i then A i else univ
  have hba : ∀ᶠ i in u, B i = A i := (ha.and hn).mono fun _ hi => ite_eq_left hi
  rw [← T.set_congr hba]
  refine (T.small_presented ?_ ?_ ?_).1
  · intro i; dsimp [B]; split; exact ‹P i›.1; exact stable_univ
  · intro i; dsimp [B]; split; exact ‹P i›.2; exact univ_nonempty
  · filter_upwards [hk, hba] with _ h e using e.symm ▸ h

theorem full_of_cover
    (ha : ∀ i, (src i).Stable (A i)) (hne : ∀ i, (A i).Nonempty)
    (hk : ∀ᶠ i in u, Cardinal.mk (A i) ≤ κ i) (hu : T.set A = univ) :
    T.Full X := by
  constructor
  · exact (T.small_presented ha hne hk).2 hu
  intro B hb
  rw [← inter_univ (T.set B), ← hu, ← T.set_inter]
  apply T.compact_set_of_small
  · exact hb.mono fun i hi => hi.inter (ha i)
  · exact hk.mono fun _ hi => (Cardinal.mk_subtype_mono inter_subset_right).trans hi

theorem full (hk : ∀ᶠ i in u, Cardinal.mk (X i) ≤ κ i) : T.Full X :=
  ⟨T.stone X hk, fun ha => T.compact_set_of_small ha
    (hk.mono fun _ hi => (Cardinal.mk_subtype_le _).trans hi)⟩

end

private theorem witness (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] :
    ∃ A : Set X, E.Stable A ∧ A.Nonempty ∧ Cardinal.mk A ≤ Cardinal.mk (ℚ × E.M) ∧
      E.h A {0} = E.length X := by
  let L (x : X) := E.cost {m | m • x ∈ ({0} : Set X)}
  obtain ⟨g, hg⟩ := countable_iSup L
  let f (p : ℚ × E.M) := p.2 • g p.1
  refine ⟨range f, ?_, range_nonempty f, Cardinal.mk_range_le,
    le_antisymm (E.h_mono (subset_univ _) Subset.rfl) ?_⟩
  · rintro m _ ⟨p, rfl⟩
    exact ⟨(p.1, m * p.2), mul_smul m p.2 (g p.1)⟩
  · apply E.h_le.mpr
    intro x _
    calc
      L x ≤ ⨆ q, L (g q) := by rw [hg]; exact le_iSup L x
      _ ≤ _ := iSup_le fun q => E.le_h (show g q ∈ range f from ⟨(q,1), one_smul E.M _⟩) {0}

variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]

/-- Stone fullness from finite transferred length (no source size bound). -/
theorem full_of_length
    (hk : ∀ᶠ i in u, Cardinal.mk (ℚ × (src i).M) ≤ κ i)
    (hf : T.target.length (T.Obj X) ≠ ⊤) : T.Full X := by
  choose A ha hn hc he using fun i => witness (src i) (X i)
  apply T.full_of_cover ha hn (hk.mono fun i hi => (hc i).trans hi)
  have hae : ∀ᶠ i in u, (src i).Stable (A i) := Eventually.of_forall ha
  have hlen : T.target.h (T.set A) {0} = T.target.length (T.Obj X) := by
    have ht := T.tendsto_h (B := fun _ => {0}) hae
      (Eventually.of_forall fun _ => compact_zero _ |>.stable)
    simp only [he, T.set_zero] at ht
    exact tendsto_nhds_unique ht (T.tendsto_length X)
  have hsum := T.target.h_add_h (⊤ : Submodule T.target.R (T.Obj X))
    (by exact T.stable_set hae) ((T.set_nonempty_iff hae).mpr (Eventually.of_forall hn))
    (subset_univ _)
  rw [hlen, length_top] at hsum
  apply eq_univ_of_univ_subset
  rw [← T.set_univ, T.set_subset_iff (Eventually.of_forall fun _ => stable_univ) hae, T.set_univ]
  apply (ENNReal.add_left_inj hf).mp
  rw [zero_add]
  exact hsum

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
