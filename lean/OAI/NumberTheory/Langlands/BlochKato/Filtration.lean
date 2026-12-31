module

public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.CutAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Existence of weight filtrations

P9 `mx:filtration`. Construct a weight cut at each index, using a simple
subobject, induction for the quotient, and weakly reversed-weight splitting.
Any such cut is the canonical one (CutAPI).
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

open Langlands.FRep Filter

variable [PeriodRings]

/-- For this part it suffices to know splitting when the middle is already
geometric. -/
@[expose] public def GeoSplit : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}
    {i : X.Hom Y} {q : Y.Hom Z}, ShortExact i q → Y.Geometric →
    X.WeightsIn ι (Set.Ici j) → Z.WeightsIn ι (Set.Iic j) →
    ∃ s : Z.Hom Y, Function.RightInverse s q

public theorem WeightSplitting.geoSplit [WeightSplitting] [GeoAPI] : GeoSplit := by
  intro F _ _ p _ X Y Z ι j i q e h hi hq
  obtain ⟨ha,hc⟩ := e.ses.geometric h
  exact WeightSplitting.split ⟨e,h.1,h.3,ha,hc,hi,hq⟩

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}
    {i : X.Hom Y} {q : Y.Hom Z} {T : Z.Subrep}

omit [PeriodRings] in
private theorem low_step (e : ShortExact i q) (h : X.WeightsIn ι (Set.Iic j))
    (hc : Z.IsWeightCut ι j T) :
    Y.IsWeightCut ι j (T.comap q) := by
  constructor
  · exact (e.pull T).ses.weightsIn_iff.mpr ⟨h,hc.low⟩
  · exact hc.high.of_embeds ⟨_, q.mapQ_injective rfl⟩

variable [GeoAPI] (sp : GeoSplit)
include sp

private theorem high_step (e : ShortExact i q) (hg : Y.Geometric)
    (h : X.WeightsIn ι (Set.Ioi j)) (hc : Z.IsWeightCut ι j T) :
    ∃ S, Y.IsWeightCut ι j S := by
  obtain ⟨s,hs⟩ := sp (e.pull T) (hg.sub _) (h.mono Set.Ioi_subset_Ici_self) hc.low
  let f : (Z.sub T).Hom Y := (Y.subtype _).comp s
  refine ⟨f.range, hc.low.of_isSubquotient
    (Hom.isSubquotient _ f.rangeRestrict_surjective), ?_⟩
  have hp : f.range.map q = T := by
    have eq : q.comp f = Z.subtype T := by
      ext x
      exact congrArg Subtype.val (hs x)
    rw [← Representation.IntertwiningMap.range_comp, eq, Z.range_subtype]
  exact (e.quot rfl hp).ses.weightsIn_iff.mpr ⟨h.quot _, hc.high⟩

private theorem existence [GeoWeightPurity] (hg : Y.Geometric) :
    ∃ S, Y.IsWeightCut ι j S := by
  induction Y using ses_induction with
  | zero Y h =>
    exact ⟨_, (weightsIn_of_dim_eq_zero h).cut_top⟩
  | step X Y Z e hs ih =>
    obtain ⟨hx,hz⟩ := e.geometric hg
    obtain ⟨k,w⟩ := hx.simple_weight hs ι
    obtain ⟨i,q,e⟩ := e
    obtain ⟨T,hc⟩ := ih hz
    rcases le_or_gt k j with hj | hj
    · exact ⟨_, low_step e (w.weightsIn hj) hc⟩
    · exact high_step sp e hg (w.weightsIn hj) hc

omit [GeoAPI] in
private theorem pure (hg : Y.Geometric) (w : Y.HasWeight ι j) : Y.Semisimple := by
  apply Y.semisimple_iff_retract.mpr
  intro S
  have e := Y.shortExact_sub_quot S
  obtain ⟨s,hs⟩ := sp e hg ((w.sub S).weightsIn (Set.self_mem_Ici (a := j)))
    ((w.quot S).weightsIn Set.self_mem_Iic)
  let r : Y.Hom Y := 1 - s.comp (Y.mkQ S)
  have h x : r x ∈ S := by
    apply (Y.mkQ_eq_zero ..).mp
    change Y.mkQ S (x - s (Y.mkQ S x)) = 0
    rw [map_sub, hs _, sub_self]
  refine ⟨r.codRestrict _ h, fun x => Subtype.ext ?_⟩
  change x.1 - s (Y.mkQ S (Y.subtype S x)) = _
  rw [e.zero, map_zero, sub_zero]

private theorem filt [GeoWeightPurity] (hg : Y.Geometric) :
    Y.HasWeightFiltration ι := by
  obtain ⟨t,fin,h⟩ := hg.finite_weights ι
  constructor
  · intro j
    obtain ⟨S,c⟩ := existence (ι := ι) (j := j) sp hg
    rwa [c.fil_eq]
  · obtain ⟨a,ha⟩ := fin.bddBelow
    filter_upwards [eventually_lt_atBot a] with j hj
    exact (h.mono (fun _ hx => Set.mem_Ioi.mpr (hj.trans_le (ha hx)))).cut_bot.fil_eq
  · obtain ⟨b,hb⟩ := fin.bddAbove
    filter_upwards [eventually_ge_atTop b] with j hj
    exact (h.mono (fun _ hx => Set.mem_Iic.mpr ((hb hx).trans hj))).cut_top.fil_eq

public theorem GeoSplit.theory [GeoWeightPurity] : WeightFiltrationTheory where
  mixed hX _ :=
    { toHasWeightFiltration := filt sp hX
      geometric_gr := fun _ => hX.of_subquotient (isSubquotient_subquot ..)
      weight_gr := (filt sp hX).gr
      pure := fun hw => pure sp hX hw }

end OAI.NumberTheory.Langlands.BlochKato
