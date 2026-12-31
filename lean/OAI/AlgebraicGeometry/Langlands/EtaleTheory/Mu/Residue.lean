module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Basis

/-! # Trivialization by a choice of primitive section -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open CategoryTheory

variable {X Y : Spc} {n m : ℕ} [NeZero n] [NeZero m]

lemma killed_sh (X : Spc) (n : ℕ) [NeZero n] : (Mu X n).Killed n := killed

namespace Basis

variable (b : Basis X n)

def fromResidue : (Sh.residue etale X n).Hom (Mu X n) :=
  Sh.fromConst (fun p => (b.scale p).comp ULift.ringEquiv.toAddEquiv.toAddMonoidHom)
    (fun _ => b.mem_scale _)

lemma fromResidue_pt (p) (x : Ab.residue n) :
    b.fromResidue.pt p x = b.scale p x.down := rfl

lemma bijective_from : b.fromResidue.Bijective :=
  fun p => (b.scale_bijective p).comp ULift.ringEquiv.bijective

def toResidue : (Mu X n).Hom (Sh.residue etale X n) where
  pt p := ULift.ringEquiv.symm.toAddEquiv.toAddMonoidHom.comp (b.coord p)
  mem := by
    intro U u s h
    apply b.bijective_from.injective.mem
    change (Mu X n).Mem u (fun p => b.scale _ (b.coord _ (s p)))
    simpa only [scale_coord]

lemma toResidue_pt (p x) : b.toResidue.pt p x = ULift.up (b.coord p x) := rfl

lemma bijective_to : b.toResidue.Bijective := by
  intro p
  exact ULift.ringEquiv.symm.bijective.comp (AddEquiv.ofBijective _ (b.scale_bijective p)).symm.bijective

lemma from_to : b.fromResidue.comp b.toResidue = Sh.id _ := by
  ext p x
  exact b.scale_coord p x

lemma to_from : b.toResidue.comp b.fromResidue = Sh.id _ := by
  ext p x
  exact congrArg ULift.up (b.coord_scale p x.down)

lemma pull_from (u : Y ⟶ X) : (b.pull u).fromResidue = b.fromResidue.pull u := rfl
lemma pull_to (u : Y ⟶ X) : (b.pull u).toResidue = b.toResidue.pull u := rfl

lemma down_from (h : m ∣ n) :
    (Mu.down X h).comp b.fromResidue = (b.down h).fromResidue.comp (Sh.residueCast _ _ h) := by
  ext p x
  exact b.down_scale p h x.down

lemma down_to (h : m ∣ n) :
    (b.down h).toResidue.comp (Mu.down X h) = (Sh.residueCast _ _ h).comp b.toResidue := by
  ext p x
  exact congrArg ULift.up (b.coord_down p h x)

end Basis
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
