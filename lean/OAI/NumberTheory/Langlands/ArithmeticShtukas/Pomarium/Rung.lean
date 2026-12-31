module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Promotes.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.DG.Presented
import OAI.NumberTheory.Langlands.DG.SeqUP
import OAI.NumberTheory.Langlands.DG.TwNatural

/-!
# Using a sequence presentation for promotion

`promotes_of_scripts` proves `Promotes` using factorization
`A → cpx A → C` of the seed functor:

1. Bounded enhanced functors from C to D preserve colimits of
   presenting sequences, by the price condition on those sequences
   (with directly complete prices on both C and D). So, by
   `Presents.up`, transformations correspond to transformations of
   the restrictions to complexes.
2. For these restrictions, by `cpx.control` and the no-negative-Ext
   hypothesis, it suffices to compare on seeds.

`promotes_of_face` specializes this argument to the generation
statement: each crate of a face presents C (the `box` field of
`FaceGoal`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open _root_.CategoryTheory DG

variable {A : Type} [Category.{0} A]
variable {C : DGCat.{0}} [Stable C]

variable [Preadditive A] [Linear ℚ A]
variable [RoofLaw]

theorem promotes_of_scripts {S : Diag seq (cpx A) → Prop} {j : Enh (cpx A) C}
    (p : seq.Presents S j) {P : Price C.triCat} (dc : P.DirectComplete)
    (e : ∀ X, S X → P.Pres j X) :
    Promotes (cpx.ι A ⋙ j.h) P where
  dc := dc
  bijective {D} _ {Q} qc {F G} f g n := by
    have x : ∀ X, S X → P.FiniteProfile (j.comp X) :=
      fun X h => Price.StrongSeq.finite (e X h)
    have b := (p.up D).bijective F G (f.realizes dc qc x) (g.realizes dc qc x)
    let F' := (j.pre D).h.obj F
    let G' := (j.pre D).h.obj G
    have t : ∀ a b, D.NoNeg (F'.ob ((cpx.ι A).obj a)) (G'.ob ((cpx.ι A).obj b)) := n
    constructor
    · intro α β h
      refine b.1 ((cpx.control D).ext t fun a => ?_)
      rw [atV_pre, atV_pre]
      exact congrArg (fun v => v.app a) h
    · intro d
      obtain ⟨β, hβ⟩ := (cpx.control D).lift_app
        (F := F.comp j) (G := G.comp j) t d.app
        (fun k => by
          rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]
          exact d.naturality k)
      obtain ⟨α, rfl⟩ := b.2 β
      refine ⟨α, NatTrans.ext (funext fun a => ?_)⟩
      exact (atV_pre j α ((cpx.ι A).obj a)).symm.trans (hβ a)

open LatticeModifications Supply PIT Shuttle

theorem promotes_of_face
    {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M} {F : Face}
    {sub : F ⊆ H.st.F} {P : Price C.triCat}
    {j : Enh (cpx (Raw H v)) C} {θ}
    (face : FaceGoal sub P j θ) (dc : P.DirectComplete) (B : Crate F) :
    Promotes (B.pour H v sub ⋙ cpx.ι _ ⋙ j.h) P := by
  have h := promotes_of_scripts (face.box B) dc (fun _ e => e.2)
  rw [Crate.restrict, DGCat.Obj.comp_h, Strict.enh_h, ← Functor.assoc, cpx.ι_map] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
