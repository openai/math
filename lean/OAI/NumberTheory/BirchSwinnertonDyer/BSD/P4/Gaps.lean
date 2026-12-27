module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# Control of interval-star costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 BSD.Bound

namespace Ribbon

variable {α β : Type}

abbrev FringeDiff (X Y : α → Ribbon) :=
  {j : α × ℝ // j.2 ∈ (Y j.1).leaves \ (X j.1).leaves}

/-- Reciprocal gap control on new leaves. -/
def Gaps (u : α → ℝ) (X Y : α → Ribbon) : Prop :=
  ExpLin (fun j : FringeDiff X Y => u j.1.1) (fun j =>
    ((Y j.1.1).width j.1.2 - ((Y j.1.1).star.spoke j.1.2).mass)⁻¹)

namespace Gaps

variable {u : α → ℝ} {v : β → ℝ} {X Y : α → Ribbon}

lemma reindex (h : Gaps u X Y) (g : β → α) (lin : Lin v (u ∘ g)) :
    Gaps v (X ∘ g) (Y ∘ g) :=
  (ExpLin.comp h (fun j : FringeDiff (X ∘ g) (Y ∘ g) => ⟨(g j.1.1,j.1.2),j.2⟩)).mono
    (lin.comp (fun j : FringeDiff (X ∘ g) (Y ∘ g) => j.1.1))

lemma of_gapped (h : Gapped u Y) : Gaps u X Y := by
  unfold Gapped at h
  unfold Gaps
  have t := ExpLin.comp h (fun j : FringeDiff X Y => ⟨j.1,(Finset.mem_sdiff.mp j.2).1⟩)
  exact t

lemma of_subset (h : ∀ i, (Y i).leaves ⊆ (X i).leaves) : Gaps u X Y :=
  (ExpLin.const _ 0).congr fun j =>
    ((Finset.mem_sdiff.mp j.2).2 (h _ (Finset.mem_sdiff.mp j.2).1)).elim

lemma of_finite [Finite α] : Gaps u X Y := by
  let F (j : FringeDiff X Y) :
      Σ i, {x // x ∈ (Y i).leaves \ (X i).leaves} :=
    ⟨j.1.1,j.1.2,j.2⟩
  have : Finite (FringeDiff X Y) :=
    Finite.of_injective F (by
      rintro ⟨⟨i,x⟩,h⟩ ⟨⟨j,y⟩,k⟩ e
      cases e; rfl)
  suffices ∀ (f : FringeDiff X Y → ℝ), ExpLin (fun j => u j.1.1) f from this _
  intro f
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => |f j|)).bddAbove
  exact (ExpLin.const _ b).of_le' fun _ => hb ⟨_,rfl⟩

lemma bonus {C} (h : Gaps u X Y) (hy : Ribbon.Ctrl C u Y) :
    ExpLin u (fun i => ∑ x ∈ (Y i).leaves \ (X i).leaves,
      ((Y i).star.spoke x).bonus ((Y i).width x)) := by
  let Z i := (Y i).keep {x | x ∉ (X i).leaves}
  have g : Geo u Z := hy.toGeo.keep _
  have hl i : (Z i).leaves = (Y i).leaves \ (X i).leaves := by
    ext; simp [Z]
  have gap : Gapped u Z := by
    unfold Gaps at h
    unfold Gapped
    have t := ExpLin.comp h (fun j : Fringe Z => ⟨j.1,by rw [←hl]; exact j.2⟩)
    exact t
  have card : ExpLin u (fun i => (Z i).leaves.card) :=
    hy.leaves_card.expLin.of_le' fun i => by
      rw [abs_of_nonneg (by positivity),Nat.cast_le,hl]
      exact Finset.card_le_card Finset.sdiff_subset
  exact (g.bonus card gap).congr fun i => by rw [Ribbon.bonus,hl]; rfl

end Gaps

end Ribbon

namespace Dart

variable {α β : Type}

/-- Control of dart families (no width demands between nonactivating spokes). -/
structure Ctrl (C : Context) (u : α → ℝ) (D : α → Dart) : Prop where
  X : Ribbon.Ctrl C u (fun i => (D i).X)
  Y : Ribbon.Ctrl C u (fun i => (D i).Y)
  valid (i) : (D i).Valid C
  gap : Ribbon.Gaps u (fun i => (D i).X) (fun i => (D i).Y)

namespace Ctrl

variable {u : α → ℝ} {v : β → ℝ} {D : α → Dart} {C : Context}

lemma reindex (h : Ctrl C u D) (g : β → α) (lin : Lin v (u ∘ g)) : Ctrl C v (D ∘ g) :=
  ⟨h.X.reindex g lin,h.Y.reindex g lin,fun _ => h.valid _,h.gap.reindex g lin⟩

lemma one {X} (h : Ribbon.Ctrl C u X) : Ctrl C u (fun i => Dart.one (X i)) :=
  ⟨h,h,fun _ => valid_one _ (h.valid _),.of_subset fun _ => le_rfl⟩

lemma surcharge (h : Ctrl C u D) : ExpLin u (fun i => (D i).surcharge) :=
  h.gap.bonus h.Y

lemma ceil (h : Ctrl C u D) : ExpLin u (fun i => ((D i).data C).ceil) :=
  (h.X.ceil.max h.Y.ceil).add h.surcharge

lemma floor (h : Ctrl C u D) : ExpLin u (fun i => ((D i).data C).floor) :=
  (h.X.floor.min h.Y.floor).sub h.surcharge

lemma offset (h : Ctrl C u D) (x : α → ℝ) :
    Spoke.Ctrl u (fun i => (D i).offset (x i)) := by
  classical
  refine ((h.Y.toGeo.edge x).ite (.zero _) (fun i => x i ∈ (D i).keys)).congr fun i => ?_
  by_cases hi : x i ∈ (D i).keys
  · rw [ite_eq_left hi,Dart.offset_mem _ hi, Ribbon.edge_of_mem _ ((h.valid i).keys hi)]
  · rw [ite_eq_right hi,Dart.offset_notMem _ hi]

end Ctrl

end Dart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
