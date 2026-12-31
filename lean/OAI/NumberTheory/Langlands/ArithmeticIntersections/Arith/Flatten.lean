module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatFiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleRow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.FunctorExt

/-!
Flattening. When scaling degrees to zero and passing to a trimmed (even
pair) limit, all old bundles become neutral. Thus a dense trimmed input's
generic category embeds into that neutral category.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flatten

noncomputable section
open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R T L : Arith} {s : Map T L}
  {c : I → {x : ℝ // 0 < x}}
  (hc : Tendsto (fun i => (c i).val) U.f (𝓝 0))
  (l : ALim U (fun i => R.scale (c i)) s)


section
variable [Coherent R]

include hc

private theorem vanish (A : R.Bundle) :
    ∃ b : I → ℝ, Tendsto b U.f (𝓝 0) ∧ ∀ i X, (A.scale (c i)).d X ≤ b i := by
  obtain ⟨d,hd⟩ := (reg_of_coherent R).bound A
  refine ⟨_, by simpa only [zero_mul] using hc.mul_const d, fun i X => ?_⟩
  erw [Bundle.scale_d, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (hd _) (EReal.coe_nonneg.mpr (c i).2.le)

omit [Coherent R] in
private theorem vanish_deg (A : R.Bundle) :
    Tendsto (fun i => (A.scale (c i)).deg) U.f (𝓝 0) := by
  simpa only [Bundle.scale_deg, zero_mul] using hc.mul_const A.deg

theorem ui (A : R.Bundle) : UI U (fun i => A.scale (c i)) := by
  obtain ⟨b,hb,h⟩ := vanish hc A
  have h0 (i) : (A.scale (c i)).tiltSup [] 0 ≤ b i := by
    apply iSup_le
    intro X
    simpa using h i X
  refine ⟨⟨_,.of_forall fun i => (A.scale_rank (c i)).le⟩, ?_,?_⟩
  · exact fun ε he => ⟨0,(hb.eventually (gt_mem_nhds he)).mono fun i hi =>
      (h0 i).trans (EReal.coe_le_coe_iff.mpr hi.le)⟩
  · intro ε he
    refine ⟨0, ?_⟩
    filter_upwards [hb.eventually_lt ((vanish_deg hc A).add_const ε) (by simpa)] with i hi
    rw [neg_zero, zero_mul, add_zero]
    exact (h0 i).trans (EReal.coe_le_coe_iff.mpr hi.le)

theorem neutral (A : R.Bundle) : (l.bundle (ui hc A)).Neutral := by
  refine ⟨tendsto_nhds_unique (l.deg _) (vanish_deg hc A), fun X => ?_⟩
  have := l.reg.coherent
  have := l.reg_wide.coherent
  rw [← l.strong.d]
  obtain ⟨Z,_,hz⟩ := l.lower (ui hc A) (s.g.sub X)
  obtain ⟨b,hb,h⟩ := vanish hc A
  have he := EReal.tendsto_coe.mpr hb
  rw [EReal.coe_zero] at he
  exact le_of_tendsto_of_tendsto' hz he (fun i => h i (Z i))

end

private def diag (U : UFrame I) (R : Arith) : TFun R.G (GSeq U (fun _ => R)) :=
  (U.seqSub _).liftT (TFun.pi (fun _ => TFun.id R.G)) fun _ =>
    ⟨_,.of_forall fun _ => le_rfl⟩

private def horiz [Coherent R] : TFun R.B (UISeq l.closed) :=
  l.closed.sub.liftT (TFun.pi (fun i => R.scaleRowsT (c i))) fun _ => ui hc _

private theorem diag_exact (U : UFrame I) (R : Arith) : (diag U R).Exact := by
  intro X Y Z f g h
  have e := AF.pi_exact (I := I) (F := fun _ => AF.id R.G) (fun _ _ _ _ _ _ h => h) h
  exact ⟨e.monic,e.exact,e.epic⟩

private theorem assoc {A B C D : Ac.{0}} [Tensor A] [Tensor B] [Tensor C] [Tensor D]
    (f : TFun A B) (g : TFun B C) (h : TFun C D) :
    (f.seq g).seq h = f.seq (g.seq h) := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun x y => ?_) ?_
  all_goals
    apply heq_of_eq
    apply IsoA.ext
    simp only [TFun.seq, STFun.seq, AF.seq, IsoA.trans_hom, AF.iso, Mor.seq_assoc, AF.map_seq]

-- Constant generic family, bundle family. Square commutes including structure maps.
private theorem square [Coherent R] :
    (horiz hc l).seq l.closed.genT = R.genT.seq (diag U R) := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun x y => ?_) ?_
  · apply heq_of_eq
    apply IsoA.ext
    apply ULift.down_injective
    funext i
    change aid _ ≫ₐ R.gen.map (aid (x ⊗ₒ y)) = aid _ ≫ₐ aid _
    rw [AF.map_aid]
  · apply heq_of_eq
    apply IsoA.ext
    apply ULift.down_injective
    funext i
    change aid _ ≫ₐ R.gen.map (aid (tUnit R.B)) = aid _ ≫ₐ aid _
    rw [AF.map_aid]

include hc l in
theorem embeds [TensorFactorAPI.{0}] [Full R] [Trimmed R] [Full T] :
    ∃ F : TFun R.G T.N, F.Scales 1 := by
  let h := horiz hc l
  let k : TFun R.G (GSeq U (fun i => R.scale (c i))) := diag U R
  let H : TFun R.B T.N := T.nSub.liftT (h.seq l.b) fun _ => neutral hc l _
  have e1 : (k.seq l.g).Scales 1 := by
    refine AF.scales_one_iff.mpr ⟨fun _ _ _ _ _ z => l.exact (diag_exact U R z), fun X => ?_⟩
    exact tendsto_nhds_unique (l.rank (k X)) tendsto_const_nhds
  have e2 : (T.nGenT.seq s.gT).Scales 1 := T.scales_nGen.seq_one
    (show s.gT.Scales 1 from AF.scales_one_iff.mpr ⟨s.exactG,s.rank_eq⟩)
  apply lift_generic (H := H) e1 e2
  rw [← assoc]
  have e : H.seq T.nGenT = (h.seq l.b).seq T.genT := rfl
  have e' : h.seq l.closed.genT = R.genT.seq k := square hc l
  rw [e, assoc h l.b, assoc h, ← assoc R.genT, ← e', assoc h]
  exact TI.pre h l.fiber

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flatten
