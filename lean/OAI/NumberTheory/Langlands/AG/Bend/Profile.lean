module

public import OAI.NumberTheory.Langlands.AG.Bend.Twin
public import OAI.NumberTheory.Langlands.AG.Bend.Detect
public import OAI.NumberTheory.Langlands.AG.EO.Euler
public import OAI.NumberTheory.Langlands.AG.EO.Descent

/-!
# Equivariant deformation detects operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

open EO

private lemma morphism_ext {f g : Y ⟶ V s}
    (a : H.Map (GDV s) f) (b : H.Map (GDV s) g)
    (hf : f = g)
    (ha : (a.trans (action s).map).arr = (b.trans (action s).map).arr) :
    Nonempty (GD.Transform a b) :=
  ⟨.ofEq hf (by
    subst g
    ext _ x
    exact Subtype.ext (Prod.ext
      (congrArg (fun f => f.app x) ha)
      ((a.src x).trans (b.src x).symm)))⟩

private lemma pull_eq {f g : X ⟶ Y} (z : EStamp (GD.discrete Y))
    (a : G.Map (GD.discrete Y) f) (b : G.Map (GD.discrete Y) g) (h : f = g) :
    z.pull a = z.pull b := by
  subst g
  have e : a.arr = b.arr := by ext _ x; exact (a.src x).trans (b.src x).symm
  cases a; cases b; cases e; rfl

variable {S T : Space k} (P : Profile G S)
variable {u : Set X.Pt} {w₀ : Set S.Pt}

abbrev area (u : Set X.Pt) := region s.stamp u

lemma lift {z : EStamp (GD.discrete S)} (h : P.Sees s z) (c : P.Cut u w₀) :
    ∃ Q : Profile (GDV s) (V z),
      Q.Cut (area s u) (area z w₀) ∧
      (P.post (atEnd s)).Over Q (one z.stamp) ∧
      ∀ {A} (y : Q.U A), t _ (Q.f.app y) = t _ (Q.cover.app y) := by
  let q := pb.fst (root z.stamp) P.cover
  let r := pb.snd (root z.stamp) P.cover
  have sq : r ≫ P.cover = q ≫ root _ := (pb.condition ..).symm
  let d := GD.pairMap sq
  let n : (GD.pair q).Map (GDV z) q :=
    (GD.pairToDiscrete q).trans (GD.fromDiscrete _ (𝟙 _))
  have hs := EStamp.Same.pull d (EStamp.Same.symm h)
  change (s.pull (d.trans P.map)).Same
    (z.pull (d.trans (GD.pairToDiscrete P.cover))) at hs
  rw [pull_eq _ _ (n.trans (action z).map) sq] at hs
  obtain ⟨v, o, ho, ha, ht, e⟩ := twin s z _ _ hs
  refine ⟨⟨_, q, zarFst _ P.surj, v, o⟩, ?_, ?_, ht⟩
  · change ptMap q ⁻¹' ((pole z).supp ∩ _) = ptMap v ⁻¹' ((pole s).supp ∩ _)
    rw [Set.preimage_inter, Set.preimage_inter, e]
    congr 1
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      ← ptMap_comp, ← ptMap_comp, ho, ← sq, ptMap_comp, ptMap_comp, c.iff]
  · let i := pb.lift (P.cover ≫ one z.stamp) (𝟙 P.U)
      (show _ ≫ root z.stamp = _ ≫ P.cover from rfl)
    refine ⟨i, rfl, morphism_ext s _ _ ?_ ?_⟩
    · ext _ x
      exact (tail_one s _ _ (congrArg (fun f => f.app (i.app x)) ho) (ht (i.app x))).symm
    · have e : i ≫ q = P.cover ≫ one z.stamp := rfl
      exact congrArg ((GD.pairMap e).arr ≫ ·) ha.symm

variable [ChowBM k] [Biv (Space k)]

lemma pull_zero {u : Set (V s).Pt} (Q : Profile (GDV s) S) (c : Q.Cut u w₀)
    (g : T ⟶ S)
    (h : ∀ {A} (x : T A) y, Q.cover.app y = g.app x → t _ (Q.f.app y) = 0)
    (α : EO (GDV s) u) (e : EO.pull (atStart s) rfl α = 0) :
    SupOp.pull g rfl (Q.act c α) = 0 := by
  let q := pb.fst g Q.cover
  let r := pb.snd g Q.cover
  have sq : r ≫ Q.cover = q ≫ g := (pb.condition ..).symm
  let v : pb g Q.cover ⟶ W s := {
    app x := ⟨Q.f.app x.val.2, h _ _ x.property.symm⟩
    naturality φ x := Subtype.ext (Q.f.naturality φ x.val.2)
  }
  let R : Profile (GDW s) T := ⟨_, q, zarFst _ Q.surj, v,
    ((GD.pairMap sq).trans Q.map).lift v rfl⟩
  have o : (R.post (atStart s)).Over Q g := ⟨r, sq, ⟨.ofEq rfl rfl⟩⟩
  have cr : R.Cut (ptMap (start s.stamp).ι ⁻¹' u) (ptMap g ⁻¹' w₀) := by
    change ptMap q ⁻¹' _ = ptMap v ⁻¹' _
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      ← ptMap_comp, ← ptMap_comp, ← sq, ptMap_comp, c.iff, ← ptMap_comp]
    rfl
  rw [o.act (cr.post _ rfl) c rfl, ← R.act_pull cr _ rfl, e, map_zero]

variable (p : ℕ) [Fact p.Prime]
variable [Orientation k] [BMLaws (Space k)]
variable [CycleAPI k] [AffineHomotopyAPI k]
variable [ZeroCast k p] [PerfectRing k p] [ChowModelAPI k]

include p in
/-- Equivariant operations on the deformation, supported at the pole over `u`,
that vanish at 0 also vanish at 1. -/
lemma deformEO (hu : IsClosed u) (i : u ⊆ s.supp)
    (α : EO (GDV s) (area s u)) (e : EO.pull (atStart s) rfl α = 0) :
    EO.pull (atEnd s) (region_one _ i) α = 0 := by
  apply EO.ext'
  intro S P w c
  obtain ⟨z, hz⟩ := P.exists_sees s
  obtain ⟨Q, d, o, ht⟩ := lift s P hz c
  have j := c.mono hz.cut i
  rw [P.act_pull, map_zero, ← o.act _ d (region_one _ j)]
  apply deform _ p (c.closed hu) j
  refine pull_zero s Q d _ ?_ α e
  intro A x y hy
  rw [ht y, hy]
  exact x.property

end Bend
end OAI.NumberTheory.Langlands.AG
