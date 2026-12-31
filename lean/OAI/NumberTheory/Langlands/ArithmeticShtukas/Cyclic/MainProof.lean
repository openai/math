module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.MainAction
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeBuild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.LevelEcho
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.NeutralProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ArenaInsert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Extension
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CoordinateExists

/-!
# Cyclic Satake for bounded spherical labels: assembly
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications Step

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {n : ℕ}
  {b : ℕ} (l : Atlas F p n) [NeZero n]
  [ChowBM (Base p)] [Biv (Space (Base p))] [Good (pt (Base p))]
  [MarkActionLaws p.val (Base p) n l.Emb] [ChowPointAPI (Base p)]
  [CorrMatrix p.val (Base p) n l.Emb] [Crossing p.val (Base p) n l.Emb]
  [ChainOrientation p.val (Base p) n l.Emb] [CorrMatrixLaws p.val (Base p) n l.Emb]
  [CrossingLaws p.val (Base p) n l.Emb]

variable [PostmarkAPI p.val (Base p) n l.Emb] [MarkProper p.val (Base p) n l.Emb]
  [CycleAPI (Base p)] [Orientation (Base p)] [FlatBasic (Base p)]
  [J.Valid p.val (Base p) n l.perm]

theorem buildMain (cyc : CyclicAction l)
    (h : ¬ p.val ∣ b) : Nonempty (MainAction l b) := by
  obtain ⟨ops,comp⟩ := cyc.compatible (message l b)
  obtain ⟨label,hl⟩ := label_level h l
  exact ⟨{
    nonneutral w h := by
      let := Fintype.ofFinite l.Emb
      have : Subsingleton ((theater l b).space w) := vacuous_mark (message l b) h
      exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim ..)⟩
    label := label
    labeled φ := by
      obtain ⟨_,r,g,-⟩ := hl φ
      exact ⟨_,r,g⟩
    ops := ops
    compatible := comp
    realization f hf := by
      obtain ⟨α,ha⟩ := cyc.images hf
      exact ⟨α, ha, fun _ hb => Realizes.unique hb ha⟩
    span f hf :=
      Submodule.span_mono (Set.image_mono (fun _ hg => Built.intertwines ℂ hg))
        ((generationQ _ _ _ _).2 f hf)
    flip _ _ _ _ hx hy := by
      refine ⟨?_, realizes_cross hx hy⟩
      erw [crossing, qmap_tensor, qmap_tensor, qmap_one, qmap_one, qmap_swap]
      exact intertwines_one.tensor (intertwines_swap.tensor intertwines_one)
    coordinates := coordinateExists _ _
    diagonal := scope_diagonal l
    states {φ} _ _ O he hs := by
      obtain ⟨w,-,eq,sph⟩ := hl φ
      rw [← eq]
      exact cyc.generates _ (sph _ he) hs ops comp O
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
