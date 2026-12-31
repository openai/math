module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt

/-!
# Passage of neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

theorem UI.of_neutral (hr : ∃ c, ∀ᶠ i in U.f, (A i).rank ≤ c)
    (h : ∀ᶠ i in U.f, (A i).Neutral) : UI U A where
  rank := hr
  upper _ he := by
    use 0
    filter_upwards [h] with i hi
    exact ((Bundle.neutral_iff_tilt _).mp hi).2.trans (by exact_mod_cast he.le)
  lower _ he := by
    use 0
    filter_upwards [h] with i hi
    rw [neg_zero, hi.deg, zero_mul, zero_add, zero_add]
    exact ((Bundle.neutral_iff_tilt _).mp hi).2.trans (by exact_mod_cast he.le)

theorem Bridge.neutral (b : Bridge p A B)
    (h : ∀ᶠ i in U.f, (A i).Neutral) : B.Neutral :=
  (Bundle.neutral_iff_tilt _).mpr
    ⟨tendsto_nhds_unique b.tendsto_deg
        (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.deg.symm)),
      le_of_tendsto (b.tendsto_tiltSup_nil tendsto_const_nhds)
        (h.mono fun _ hi => ((Bundle.neutral_iff_tilt _).mp hi).2)⟩

abbrev NSeq (U : UFrame I) (R : I → Arith) := U.SeqCat fun i => (R i).N

@[instance_reducible]
def NSeq.bd (X : NSeq U R) (i : I) : (R i).Bundle := (R i).ofN (X.1 i)

theorem NSeq.ui (X : NSeq U R) : UI U (bd X) :=
  UI.of_neutral X.2 (.of_forall fun i => (R i).neutral_ofN _)

@[instance_reducible]
def NSeq.incl (cl : UIClosed U R) : AF (NSeq U R) (UISeq cl) where
  obj X := UISeq.of _ (ui X)
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

namespace Passage

variable (p : Passage U R S)

@[instance_reducible]
def neutralAF : AF (NSeq U R) S.N :=
  S.nSub.lift ((NSeq.incl _).seq p.bundleT.toAF) fun X =>
    (p.bridge (NSeq.ui X)).neutral (.of_forall fun i => (R i).neutral_ofN _)

theorem tendsto_len_neutral (X : NSeq U R) :
    Tendsto (fun i => len (R i).N (X.1 i)) U.f (𝓝 (len S.N (p.neutralAF X))) :=
  (p.bridge (NSeq.ui X)).tendsto_rank

theorem mor_neutral {X Y : NSeq U R} (f : Mor X Y) :
    (p.bridge (NSeq.ui X)).mor (p.bridge (NSeq.ui Y))
      (fun i => (R i).nObj.map ((U.seqEval _ i).map f)) = S.nObj.map (p.neutralAF.map f) := by
  change aid _ ≫ₐ S.nObj.map (p.neutralAF.map f) ≫ₐ aid _ = _
  simp

theorem neutral_exact : p.neutralAF.Exact := by
  intro X Y Z f g h
  have hh := (p.bridge (NSeq.ui X)).mor_short (p.bridge (NSeq.ui Y)) (p.bridge (NSeq.ui Z))
    (.of_forall fun i => (R i).exact_nObj ((U.seqEval_exact i) h))
  rw [p.mor_neutral f,p.mor_neutral g] at hh
  exact ⟨hh.monic,hh.exact,hh.epic⟩

variable [∀ i, NeutralTensor (R i)]

@[instance_reducible]
def neutralBundleT : TFun (NSeq U R) S.B where
  toAF := (NSeq.incl _).seq p.bundleT.toAF
  mul X Y := p.bundleT.mul (NSeq.incl _ X) (NSeq.incl _ Y)
  mul_nat f g := p.bundleT.mul_nat ((NSeq.incl _).map f) ((NSeq.incl _).map g)
  assoc X Y Z := p.bundleT.assoc (NSeq.incl _ X) (NSeq.incl _ Y) (NSeq.incl _ Z)
  braid X Y := p.bundleT.braid (NSeq.incl _ X) (NSeq.incl _ Y)
  unit := p.bundleT.unit
  lunit X := p.bundleT.lunit (NSeq.incl _ X)
  runit X := p.bundleT.runit (NSeq.incl _ X)

/-- The functor between neutral categories (bounded sequences at source). -/
@[instance_reducible]
def neutralT [NeutralTensor S] : TFun (NSeq U R) S.N :=
  { S.nSub.liftT p.neutralBundleT (fun X => (p.neutralAF X).2) with toAF := p.neutralAF }

end Passage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
