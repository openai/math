module

public import OAI.NumberTheory.Langlands.ED.Mirage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AF

/-! # Producing mirages by approximation -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith Filter Topology
open scoped Ac ENNReal
variable [Division]
variable {d : Type} [Fintype d]
variable {I : Type} {U : UFrame I}
variable {R S : Arith}

namespace Mirage

theorem iso (X : I → RelDiagram d R) {m n : I → TMap R S}
    (e : ∀ i, TMap.Iso (m i) (n i)) :
    Mirage U (fun i => (X i).post (m i).toAddMap) (fun i => (X i).post (n i).toAddMap) := by
  refine ⟨fun W i => (e i).g.app (X i W).gen, fun W => ?_,?_⟩
  · refine tendsto_const_nhds.congr fun i => Eq.symm (edist_eq_zero.mpr ?_)
    erw [Form.reframe_eq_iff,Bundle.integral_form,Bundle.integral_form]
    exact ⟨⟨_,(e i).square.bundle_map _⟩,⟨_,(e i).symm.square.bundle_map _⟩⟩
  · intro i W V f
    let g : AI (m i).g (n i).g := (e i).g.toAI
    change (n i).g.relMap ((X i).rel f) = (g.app _).inv.asRel ≫ᵣ (m i).g.relMap ((X i).rel f) ≫ᵣ (g.app _).hom.asRel
    rw [g.relMap_natural, ← RelA.seq_assoc, ← RelA.seq_asRel,
      IsoA.inv_hom,RelA.aid_asRel,RelA.refl_seq]

omit [Division] in
private lemma rel_surj {A B : Ac} [Abel A] [Abel B] {F : AF A B} (e : F.IsEquiv)
    {X Y} : Function.Surjective (F.relMap (X := X) (Y := Y)) := by
  intro r
  obtain ⟨s,h⟩ := e.sub_surjective ((F.bipIso X Y).hom.pull r.sb)
  refine ⟨.ofSb s,?_⟩
  rw [← RelA.sb_inj, AF.sb_relMap, RelA.sb_ofSb,h,(F.bipIso X Y).hom_epic.push_pull]

theorem approximate [U.CI] (m : AddMap R S) (e : m.g.IsEquiv)
    (dense : ∀ Z, DenseRange (fun L : Form Z => m.form L))
    (X : I → RelDiagram d S) :
    ∃ Y : I → RelDiagram d R, Mirage U X (fun i => (Y i).post m) := by
  obtain ⟨n,h⟩ := UFrame.CI.exists_tendsto U
  let ε (i) := ENNReal.ofReal (1 / (n i + 1 : ℝ))
  have lim : Tendsto ε U.f (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp h)
  have ex (W : Width d) (i : I) : ∃ (B : R.Bundle)
      (x : IsoA (X i W).gen (m.g B.gen)),
      edist ((X i W).form.reframe x) (m.bundle B).form ≤ ε i := by
    obtain ⟨Z,⟨u⟩⟩ := e.essSurj (X i W).gen
    have pos : 0 < ε i := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨_,⟨L,rfl⟩,hL⟩ := EMetric.mem_closure_iff.mp
      (dense Z ((X i W).form.reframe u.symm)) (ε i) pos
    exact ⟨L.rep,u.symm,hL.le⟩
  choose B x hx using ex
  choose rel hr using fun i {W V} (f : Division.Arrow W V) => rel_surj e
    ((x W i).inv.asRel ≫ᵣ (X i).rel f ≫ᵣ (x V i).hom.asRel)
  exact ⟨fun i => ⟨fun W => B W i, @rel i⟩, x,
    fun W => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => bot_le) (hx W), @hr⟩

end Mirage
end OAI.NumberTheory.Langlands.ED
