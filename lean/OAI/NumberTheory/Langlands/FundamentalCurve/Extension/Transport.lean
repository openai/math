module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Model

/-! Height inclusions along lifted maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith WireSys ED
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] {G : Type} [Group G]
variable {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}
  {M : Model D} {N : Model E} {c c' : Bool} {s : Scalar R} {t : Scalar S}
variable {f : Map R S} {hf : f.Strong} {car : hf.wireEmb.Carries D E}
    {m : BasedMap M.F (hf.neutral.seq N.F)}

abbrev scalar (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (M : Model D) :
    Scalar M.R :=
  fun a => M.F.mapUnit (s a)

lemma scalar_valid (hs : s.Valid) : (scalar D s M).Valid where
  add a b := (congrArg M.F.mapUnit (hs.add a b)).trans (M.F.mapUnit_add (s a) (s b))
  mul a b := (congrArg M.F.mapUnit (hs.mul a b)).trans (M.F.mapUnit_seq (s a) (s b))
  one := (congrArg M.F.mapUnit hs.one).trans M.F.mapUnit_aid

abbrev shift (D : R.wires.SubRightAct (TimeGroup G)) (M : Model D) (z : TimeGroup G) :=
  (translate D M z).bundleAF

lemma based_similarity (m : BasedMap M.F (hf.neutral.seq N.F))
    (hs : s.Valid) (ht : t.Valid) (sc : ∀ a, f.cT.mapUnit (s a) = t a) :
    (scalar D s M).Similarity (scalar E t N) m.bundleT 1 := by
  have seq {C D E : Ac} [Tensor C] [Tensor D] [Tensor E] (u : TFun C D) (v : TFun D E)
      (a : Mor (tUnit C) (tUnit C)) :
      (u.seq v).mapUnit a = v.mapUnit (u.mapUnit a) := by
    change (v.unit.hom ≫ₐ v.map u.unit.hom) ≫ₐ v.map (u.map a) ≫ₐ
      v.map u.unit.inv ≫ₐ v.unit.inv = _
    simp only [TFun.mapUnit, AF.map_seq, Mor.seq_assoc]
  apply m.heightSimilarity (scalar_valid hs) (scalar_valid ht)
  intro a
  refine (m.mapUnit_base (s a)).trans ((seq _ _ _).trans ?_)
  exact congrArg N.F.mapUnit (sc a)

lemma Valid.translate_similarity [BasedLiftAPI c] [BasedTestAPI]
    (h : Valid D c M) (hs : s.Valid) (sd : D.ScalesDegree) (z : TimeGroup G) :
    ∃ a, (scalar D s M).Similarity (scalar D s M) (translate D M z).bundleT a := by
  obtain ⟨a,pos,d⟩ := (h.translated sd z).2
  refine ⟨a,scalar_valid hs,scalar_valid hs,
    (translate D M z).target_preserves (fun b => (translate D M z).mapUnit_base (s b)),
    fun X => h.rank sd z _, fun X => ?_, pos⟩
  exact (d _).trans (by simp only [zero_mul, add_zero]; rfl)

variable [Division]

private lemma seq_iso {R S T U : Arith} (i : TMap R S) (j : TMap S U) (k : TMap R T)
    (l : TMap T U) (iso : (i.seq j).Iso (k.seq l)) {d : Type} [Fintype d]
    (A : Diagram d R.B) :
    ((A.post i.bundleAF).post j.bundleAF).IsoOn
      ((A.post k.bundleAF).post l.bundleAF) Set.univ := by
  let e W := iso.c.app (R.obj (A W))
  exact ⟨fun W => (e W).hom, fun W => (e W).inv,
    fun _ _ _ _ f => iso.c.natural (R.obj.map (A.map f)),
    fun _ _ _ _ f => iso.c.symm.natural (R.obj.map (A.map f)),
    fun W _ => ⟨(e W).hom_inv,(e W).inv_hom⟩⟩

variable [TopologicalSpace G] {H J : HilbRep (TimeGroup G)}

abbrev Marked (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (M : Model D)
    (k : Marks M.R H) :=
  k.Good (scalar D s M) (shift D M)

variable [BasedLiftAPI c] [BasedLiftAPI c'] [BasedTestAPI] [BasedUniqueAPI]
    [Division.Laws] [PencilExtension.{0}]

lemma Lift.marked_pull
    (hm : Lift car M N m) (h : Valid D c M) (h' : Valid E c' N)
    (sd : D.ScalesDegree) (se : E.ScalesDegree)
    (hs : s.Valid) (ht : t.Valid) (sc : ∀ a, f.cT.mapUnit (s a) = t a)
    {k : Marks N.R J} (hk : Marked E t N k) :
    Marked D s M (k.pull m.bundleAF) := by
  apply hk.pull (based_similarity m hs ht sc)
  · intro _ _ _ ha z
    exact (h.translate_similarity hs sd z).choose_spec.horiz ha
  · intro _ _ A z
    obtain ⟨i⟩ := hm.square_iso h h' sd se z
    exact seq_iso (translate D M z).toTMap m.toTMap m.toTMap
      (translate E N z).toTMap i.toIso A

lemma relates_actual [ResolutionAPI c] [ResolutionAPI c'] [HeightAPI]
    (h : D.HeightSetup s c) (h' : E.HeightSetup t c')
    (sc : ∀ a, f.cT.mapUnit (s a) = t a)
    {m : BasedMap (D.sub.horiz c).F (hf.neutral.seq (E.sub.horiz c').F)}
    (hm : Lift car (D.sub.horiz c).toArithModel (E.sub.horiz c').toArithModel m) :
    ∃ i, (actual D s c).Relates (D.sub.scalar s c) ((actual E t c').pull m.bundleAF) i :=
  Marks.exists_relates (actual_good h)
    (hm.marked_pull (valid_horiz h.form) (valid_horiz h'.form)
      h.scales h'.scales h.scalar h'.scalar sc (actual_good h')) (actual_total h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
