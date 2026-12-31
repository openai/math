module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing.Clear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
public import OAI.NumberTheory.Langlands.WireSys.Cooling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDiagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackWire
import OAI.NumberTheory.Langlands.WireSys.Tariff.Returns.Return

/-!
# Cooling condition from arithmetic returns
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
open scoped Ac
open WireSys Filter

variable {R : Arith} [R.Coherent] [R.NeutralTensor] [R.IsDense]
  (pr : R.Pricing)

private theorem returns [LimitsAPI] [DiagonalAPI] {Λ} (ec : R.EC Λ) :
    pr.quoted.Returns pr.clear := by
  intro U hu X s hs
  have : U.CI := ⟨id, tendsto_id'.mpr hu⟩
  obtain ⟨T,L,z,l,m,d,b,_,_,_,_,_⟩ := ec.exists_loop U
  have he := (b.isoN d.strong X).and ((b.mulN d.strong X X).and
    ((eventually_countable_ball hs).mpr (fun x _ => b.wire_map d.strong x)))
  obtain ⟨r,⟨g,hg,hg'⟩,et,em⟩ := he.exists
  let F := r.roundN d.strong
  let a : IsoA (F X) X := ⟨r.backN d.strong X,g,hg,hg'⟩
  let D := d.passAlong r.toMap r.strong (reg_of_coherent R)
  refine ⟨F,D.shadow,a.symm,?_,?_,?_⟩
  · intro Y x hx
    simp_rw [Diagonal.shadow_cut]
    exact Bridge.exists_Cut_of_tight _ (pr.tight_iff.mp hx)
  · intro Y x p hp
    rw [Diagonal.shadow_cut] at hp
    rw [pr.mem_clear]
    exact pr.free_iff (B := F Y) hp
  · intro x hx p hp
    rw [Diagonal.shadow_cut] at hp
    have heq : R.wires.map (r.backN d.strong _) p = x := by
      rw [hp.unique (D.cut (R.ofN (X ⊗ₒ X)) x)]
      exact em x hx
    let y : R.wires.pred (F X ⊗ₒ F X) := (R.wires.pullEmb F).pair X X p
    have ey : R.wires.map (F.mul X X).hom y = p := R.wires.map_hom_inv _ _
    have emul : R.wires.map (a.tensor a).hom y = x := by
      have et' : (F.mul X X).hom ≫ₐ r.backN d.strong _ = (a.tensor a).hom := et
      rw [← et', R.wires.map_seq, ey]
      exact heq
    change y = R.wires.map (a.tensor a).inv x
    rw [← emul, R.wires.map_inv_hom]

public theorem canCool [LimitsAPI] [DiagonalAPI] [ClearSplitAPI]
    [R.wires.Attained] [R.wires.Independent] (r : R.DescentScope) :
    pr.quoted.CanCool :=
  let ⟨_,ec⟩ := r.1
  (returns pr ec).canCool (pr.clear_allSplit r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
