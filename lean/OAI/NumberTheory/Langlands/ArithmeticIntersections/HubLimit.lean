module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Hub limits
-/

public section
noncomputable section

theorem OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Cut.tRight {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {A C : ∀ i, (R i).Bundle} {B D : S.Bundle} {b : Bridge p A B}
    {X Y} (h : b.Cut X Y) (d : Bridge p C D) :
    (b.tensor d).Cut (fun i => (Langlands.tRight (C i).gen).sub (X i)) ((Langlands.tRight D.gen).sub Y) := by
  simpa only [Sb.tensor_top] using h.tensor d.Cut_top

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith
open scoped Ac

variable {O : Arith} {ι : Type}

theorem Zone.Stable.limit [LimitsAPI] [DiagonalFamilyAPI] [Full O] [Trimmed O]
    {Z : Zone O} (stable : Z.Stable)
    (U : UFrame ι) [U.CI] {h : ι → Hub O} (hz : ∀ i, Z (h i)) :
    ∃ k, Z k ∧ Nonempty (HubLimit U h k) := by
  obtain ⟨T, L, s, core, _, _, _⟩ := LimitsAPI.trim U (fun i => (h i).R)
  obtain ⟨m, ⟨diag⟩⟩ := DiagonalFamilyAPI.diag core.pass (fun i => (h i).m)
    (fun i => (h i).strong)
  let k : Hub O := ⟨T, m, diag.strong⟩
  let l : HubLimit U h k := ⟨L, s, core, diag⟩
  exact ⟨k, stable U hz k l, ⟨l⟩⟩

namespace HubLimit

variable {U : UFrame ι} {h : ι → Hub O} {k : Hub O}
variable (l : HubLimit U h k) {P : ∀ i, (h i).R.Bundle} {Q : k.R.Bundle}
variable (b : Bridge l.core.pass P Q) {A B : O.B}


/-- Bridge for a bundle with spectator. -/
abbrev plate (A : O.B) :
    Bridge l.core.pass (fun i => (h i).obj (P i) A) (k.obj Q A) :=
  b.tensor (l.diag.bridge A)

theorem genMor_F (f : Mor A B) :
    (l.diag.bridge A).GenMor (l.diag.bridge B)
      (fun i => (h i).F.map f) (k.F.map f) := by
  have g := (l.diag.bridge A).GenMor_mor (l.diag.bridge B)
    (fun i => (h i).m.c.map (O.obj.map f))
  erw [l.diag.mor] at g
  exact g

theorem genMor_mul (A B : O.B) :
    ((l.diag.bridge A).tensor (l.diag.bridge B)).GenMor (l.diag.bridge (A ⊗ₒ B))
      (fun i => ((h i).F.mul A B).hom) (k.F.mul A B).hom := by
  have g := ((l.diag.bridge A).tensor (l.diag.bridge B)).GenMor_mor
    (l.diag.bridge (Bundle.tensor A B)) (fun i => ((h i).m.tc.mul _ _).hom)
  erw [l.diag.tensor] at g
  have e (k' : Hub O) : (k'.F.mul A B).hom =
      ((k'.m.bundle A).tensor (k'.m.bundle B)).map (k'.m.bundle (A ⊗ₒ B)) (k'.m.tc.mul _ _).hom :=
    Mor.aid_seq _
  simp only [e]
  exact g

/-- The resulting plate limit. -/
def plateLimit : PlateLimit U h (fun i => (P i).gen) k Q.gen where
  rel {A} := (l.plate b A).Cut
  old A p := ((l.diag.bridge A).GenMor_tBraid b).push ((l.diag.cut A p).tRight b)
  top := (l.plate b _).Cut_top
  bot := (l.plate b _).Cut_bot
  inf := Bridge.Cut.inf
  sup := Bridge.Cut.sup
  map f _ _ hx := (b.GenMor_aid.tMap (l.genMor_F f)).push hx
  pre f _ _ hx := (b.GenMor_aid.tMap (l.genMor_F f)).pull hx
  cyl {A} B _ _ hx :=
    (b.GenMor_aid.tMap (l.genMor_mul A B)).push
      ((b.GenMor_tAssoc _ _).push (hx.tRight (l.diag.bridge B)))
  rank := Bridge.Cut.tendsto_rk
  lift := (l.plate b _).exists_Cut

theorem rel_plateLimit {X Y} :
    (l.plateLimit b).rel (A := A) X Y ↔ (l.plate b A).Cut X Y := Iff.rfl

end HubLimit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
