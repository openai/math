module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System
public import OAI.NumberTheory.Langlands.AG.Space

/-! # Perfection preserves limits -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Space InvSystem
variable {k : Type} [Field k] {ι : Type} [Preorder ι]
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  {s : InvSystem k ι} {X : Space k}
  {π : ∀ i, X ⟶ s.obj i}

private def row (s : InvSystem k ι) (n : ℕ) : InvSystem k ι where
  obj i := (s.obj i).rootStage p n
  map h := (s.map h).rootStage p n
  map_refl i := by rw [s.map_refl,Hom.rootStage_id]
  map_trans h h' := by rw [←Hom.rootStage_comp,s.map_trans]

private lemma row_limit (h : s.IsLimit π) (n) :
    (row p s n).IsLimit (fun i => (π i).rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨?_,?_,?_⟩
    · intro i j e
      exact congrArg (·.baseChange (rootTwist p)) (ih.comm e)
    · intro A
      exact @IsLimit.lift _ _ _ _ _ _ _ ih (rootAlg p A)
    · intro A
      exact @IsLimit.uniq _ _ _ _ _ _ _ ih (rootAlg p A)

def perfectSystem (s : InvSystem k ι) : InvSystem k ι where
  obj i := (s.obj i).perfection p
  map h := (s.map h).perfection p
  map_refl i := by rw [s.map_refl,Hom.perfection_id]
  map_trans h h' := by rw [←Hom.perfection_comp,s.map_trans]

lemma perfectSystem_limit (h : s.IsLimit π) :
    (perfectSystem p s).IsLimit (fun i => (π i).perfection p) where
  comm e := (Hom.perfection_comp ..).symm.trans (congrArg (Hom.perfection p) (h.comm e))
  uniq x y eq := RootSeq.ext (funext fun n =>
    (row_limit p h n).uniq (x.val n) (y.val n)
      (fun i => congrArg (fun z => z.val n) (eq i)))
  lift {A} x hx := by
    have lift (n) := (row_limit p h n).lift (fun i => (x i).val n)
      (fun e => congrArg (fun z => z.val n) (hx e))
    choose y hy using lift
    refine ⟨⟨y,?_⟩,fun i => RootSeq.ext (funext fun n => hy n i)⟩
    intro n
    refine (row_limit p h n).uniq _ _ (fun i => ?_)
    rw [hy,←(x i).step n,←hy]
    exact ((π i).rootStage p n).naturality (rootProj p A) _

end OAI.NumberTheory.Langlands.AG.ChartBuild
