module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.AFBasic

/-!
# The reduction between viewer widths

Statement literally on the cuts of the two viewers.
Using aperture inclusion is no longer necessary in order to state
the equation. Along with FF exactness of broaden, this specifies the
meaning on **all** viewer cuts: namely, viewer cut = slot presentation
(unique after padding), reduce on wires epic, and pulling cuts back
along this reduction is literal inverse image on the physical
presentation after slots. Quotient/subobject descriptions suffice
for the viewer hearts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun A.armor.B.N (FB C)} (m : Film A F)
    {c d : Width} {X : A.armor.B.N}

/-- Physical realization of depth scalars on all wires with slots. -/
def Scalars : Prop :=
  ∀ (d : Width) (s : ℝ) i (X : A.armor.B.N),
    (m.amp d).spin i (X := X) (Y := X) (tau s _) =
      (A.scalar d s).app ((A.armor.eye d).eval X)

theorem transom_wide (hm : m.Scalars) (le : c.val ≤ d.val) (i)
    (p : Sb (win c (F (m.pack.bat i ⊗ₒ X)))) :
    (A.center.W.down le X).pull ((A.widen c).sb ((m.amp c).close i p)) =
      (A.widen d).sb ((m.amp d).close i ((down _ le).pull p)) := by
  obtain ⟨q, rfl⟩ : ∃ q, (up _ le).pull q = p := ⟨_, (monic_up _ _).pull_push p⟩
  erw [m.panel le, ← Mor.seq_pull, Wires.down_up, ← Mor.seq_pull, down_up,
    ← (m.amp d).spin_pull i (X := X) (Y := X)]
  erw [hm d _ i X, Porthole.Emb.pull, Cloud.widen_map]
  rfl

open Depths

/-- Literal compatibility of reduce through all slot cuts. -/
theorem transom (hm : m.Scalars) (le : c ≤ d) (i)
    (p : Sb (win c (F (m.pack.bat i ⊗ₒ X)))) :
    (A.reduce le X).pull ((A.broaden le).sub ((m.amp c).close i p)) =
      (m.amp d).close i ((down _ (show c.val ≤ d.val from le)).pull p) := by
  apply (A.widen d).sb_injective
  rw [← m.transom_wide hm, Cloud.widen_sb, (Aperture.exact _ _).sub_pull,
    ← (A.broaden_exact le).seq_sub, Cloud.widen_sb]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film
