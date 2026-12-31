module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.LimitCat
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.WireRealization

/-! # Test wires before quotient -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open Filter Topology
open scoped Ac

variable {I : Type} (U : UFrame I)
  (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

abbrev rack := U.ranked (fun _ => C)

namespace Spool
local notation "P" => rack U C

@[instance_reducible] def wires : FullSub (P).Seq where
  mem X := Live U (fun i => len C ((P).eval i X))
  zero := by
    change Live U (fun _ => len C 0)
    simpa using (Live.zero (V := U))
  add {X Y} h k := by
    change Live U (fun i => len C (bip ((P).eval i X) ((P).eval i Y)))
    simp
    exact h.add k

instance : (wires U C).MulClosed := by
  constructor; intro X Y h k
  change Live U (fun i => len C ((P).eval i X ⊗ₒ (P).eval i Y))
  simp
  exact Live.mul h k

instance : (wires U C).UnitClosed := by
  constructor
  change Live U (fun _ => len C (tUnit C))
  simpa using (Live.one (V := U))

end Spool

abbrev Spool := (Spool.wires U C).cat

namespace Spool
local notation "P" => rack U C

variable [Serre.Available.{0}]

@[instance_reducible] def q : TFun (Spool U C) (P).cat :=
  (wires U C).inclT.seq (P).qT

variable {U C}

def pad (X : (P).Seq) : Spool U C :=
  ⟨bip X (tUnit _), by
    change Live U (fun i => len C (bip ((P).eval i X) (tUnit _)))
    simp
    right
    refine ⟨fun i => add_pos_of_nonneg_of_pos ((len C).nonneg _) one_pos,
      len (P).cat ((P).q X) + 1,
      add_pos_of_nonneg_of_pos ((len _).nonneg _) one_pos, ?_⟩
    exact (U.ranked_transfers _ _).add tendsto_const_nhds⟩

omit [Serre.Available.{0}] in
private lemma epic_fst (X : (P).Seq) :
    (bip.fst : Mor (bip X (tUnit _)) X).Epic :=
  Mor.Epic.of_seq (f := bip.inl) (by
    rw [bip.inl_fst]; exact (IsoA.refl _).hom_epic)

lemma dense : (q U C).SubquotDense := by
  intro X
  exact ⟨pad ((P).repr X), _, aid _, (P).q.map bip.fst,
    (IsoA.refl _).hom_monic, (P).q_exact.map_epic (epic_fst ((P).repr X))⟩

lemma range_all {X : Spool U C} (p : Sb ((q U C).obj X)) :
    ∃ (Y : Spool U C) (f : Mor Y X), p = ((q U C).map f).range := by
  obtain ⟨s, k⟩ : ∃ s : Sb X.1, (P).q.sub s = p := (P).quo.sub_surj p
  refine ⟨pad s.obj, show Mor (pad s.obj).1 X.1 from bip.fst ≫ₐ s.incl, ?_⟩
  change p = ((P).q.map (bip.fst ≫ₐ s.incl)).range
  rw [← (P).q_exact.sub_range, (epic_fst s.obj).range_seq, Sb.range_incl, k]

omit [Serre.Available.{0}] in
@[instance_reducible] def eval (U : UFrame I) (C : Ac.{0}) [Tensor C] [Abel C]
    [Measured C] [TensorMeasured C] (i : I) : AF (Spool U C) C :=
  (wires U C).incl.seq ((rack U C).eval i)

def Ready (X : Spool U C) : Prop := ∀ i, 0 < len C (eval U C i X)

omit [Serre.Available.{0}] in
lemma ready {X : Spool U C} (h : ¬ IsZeroA X) : Ready X := by
  rcases X.2 with hz|⟨hx,-⟩
  · refine (h ?_).elim
    apply ULift.down_injective
    exact funext fun i => Measured.faithful _ (hz i)
  · exact hx

lemma tendsto_rank {X Y : Spool U C} (f : Mor X Y) :
    Tendsto (fun i => (len C).rk ((eval U C i).map f)) U.f
      (𝓝 ((len _).rk ((q U C).map f))) :=
  (U.ranked_transfers _).rk ((q U C).obj X) ((q U C).obj Y) _

end Spool
end OAI.ArithmeticGeometry.Langlands.LAND.Local
