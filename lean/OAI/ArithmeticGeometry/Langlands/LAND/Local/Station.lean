module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Spool
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Vista
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.ArithmeticGeometry.Langlands.LAND.Local.RankBridge
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# The station: spectators in an extension of the observed wire category

Wires map to neutral bundles (via the input functor), giving a section of
the seated category by zero decoration. The resulting map into a vista
model preserves ranks: they can be calculated inseparably by the shear test.
Thus this is canonically equivalent to a functor out of the rank-limit category,
by wire extension.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac

variable [LMS.RevalueAPI.{0}]
    {I J : Type} (U : UFrame I) (V : UFrame J)
    (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {R : Arith} [R.Full] {v : R.Place} (e : v.Eval)

/-- Blueprint for a station. -/
structure Loom where
  pure : e.system.Pure
  σ : J → I
  refines : Tendsto σ V.f U.f
  F : TFun C R.N
  scales : F.Scales 1

namespace Loom

variable {U V C e} (s : Loom U V C e)

/-- Embed in zero seats. -/
@[instance_reducible] def demo : TFun C (Seat.cat e.system) :=
  (s.F.seq R.nInclT).seq (Seat.enter _)

@[instance_reducible] def demoAt (j : J) : TFun (Spool U C) (Seat.cat e.system) :=
  ((Spool.wires U C).inclT.seq ((rack U C).evalT (s.σ j))).seq s.demo

@[instance_reducible] def whole :
    TFun (Spool U C) (V.prodCat (fun _ => Seat.cat e.system)) :=
  (TFun.pi s.demoAt).seq (V.prodQT _)

/-- The hall rows corresponding to measured wires. -/
@[instance_reducible] def dress : TFun (Spool U C) (Hall.cat V e.system) :=
  (Hall.rack V e.system).liftT s.whole fun X => by
    change Live V (fun j => len R.N (s.F.obj (Spool.eval U C (s.σ j) X)))
    simp only [s.scales.len_eq]
    exact Live.reindex (f := fun i => len C (Spool.eval U C i X)) X.2 s.refines

@[instance_reducible] def dressRow {X : Spool U C} (hx : Spool.Ready X) :
    Row (Hall.cat V e.system) :=
  ⟨s.dress.obj X, (), fun j => (hx (s.σ j)).trans_eq (s.scales.len_eq _).symm⟩

variable [Serre.Available.{0}]

lemma rank_dress (w : Vista V e.system) {X Y : Spool U C} (f : Mor X Y) :
    (len w.H.D).rk ((s.dress.seq w.H.F).map f) = (len _).rk ((Spool.q U C).map f) := by
  by_cases hf : f = 0
  · simp [hf]
  have hx := Spool.ready (X := X) fun h => hf (h.eq_from f)
  have hy := Spool.ready (X := Y) fun h => hf (h.eq_to f)
  refine w.H.rank_of_shake (Row.same (s.dressRow hx) (s.dressRow hy)) _ _ ?_
  intro t ht
  have hg := w.tendsto_shake (Row.same (s.dressRow hx) (s.dressRow hy))
    (fun j => (s.demoAt j).map f) t
  apply tendsto_nhds_unique hg

  refine (((Spool.tendsto_rank f).comp s.refines).mul_const t).congr fun j => ?_
  rw [Function.comp_apply, ← s.scales.rk_eq]
  exact (shake_chair e ((hx (s.σ j)).trans_eq (s.scales.len_eq _).symm)
    ((hy (s.σ j)).trans_eq (s.scales.len_eq _).symm)
    (s.F.map ((Spool.eval U C _).map f)) ht.le).symm

end Loom

variable [Serre.Available.{0}]
variable {U V C e}

structure Station (s : Loom U V C e) where
  w : Vista V e.system
  G : TFun (rack U C).cat w.H.D
  scales : G.Scales 1
  iso : TI ((Spool.q U C).seq G) (s.dress.seq w.H.F)

instance [HasHorizons] [LMS.VLimitTheory.{0}] [HasWireExtensions.{0}]
    (s : Loom U V C e) : Nonempty (Station s) := by
  have := s.pure
  obtain ⟨w⟩ := (inferInstance : Nonempty (Vista V e.system))
  obtain ⟨m⟩ : Nonempty ((Spool.q U C).wireSys.Emb (s.dress.seq w.H.F).wireSys) := by
    apply rankBridge
    · intro X Y f
      change rk (((s.dress.seq w.H.F).map f).push ⊤) = rk (((Spool.q U C).map f).push ⊤)
      rw [Mor.push_top, Mor.push_top]
      exact s.rank_dress w f
    · intro X p
      obtain ⟨Y,f,rfl⟩ := Spool.range_all p
      exact ⟨Y,f,(Mor.push_top _).symm⟩
  obtain ⟨G, i, hg, -⟩ := HasWireExtensions.exists_wire_extension Spool.dense m
  exact ⟨w, G, hg, i⟩


omit [LMS.RevalueAPI.{0}] in
lemma Spool.q_mul (X Y : Spool U C) :
    ((q U C).mul X Y).hom = aid _ := by
  have h := (rack U C).q.map_aid (X.1 ⊗ₒ Y.1)
  exact (Mor.aid_seq _).trans h

omit [Serre.Available.{0}] in
lemma Loom.dress_mul (s : Loom U V C e) (X Y : Spool U C) :
    (s.dress.mul X Y).hom =
    V.arrow ((s.dress.obj X) ⊗ₒ (s.dress.obj Y)).1 (s.dress.obj (X ⊗ₒ Y)).1
      (fun j => ((s.demoAt j).mul X Y).hom) := by
  exact Mor.aid_seq (V.arrow _ _ (fun j => ((s.demoAt j).mul X Y).hom))

omit [Serre.Available.{0}] in
lemma Loom.demoAt_mul (s : Loom U V C e) (X Y : Spool U C) (j : J) :
    ((s.demoAt j).mul X Y).hom =
      (s.demo.mul (Spool.eval U C (s.σ j) X) (Spool.eval U C (s.σ j) Y)).hom := by
  let i := Spool.eval U C (s.σ j)
  change (s.demo.mul (i X) (i Y)).hom ≫ₐ s.demo.map (aid _ ≫ₐ aid (i X ⊗ₒ i Y)) = _
  rw [Mor.aid_seq, s.demo.map_aid, Mor.seq_aid]

omit [Serre.Available.{0}] [TensorMeasured C] in
lemma Loom.demo_mul (s : Loom U V C e) (X Y : C) :
    (Seat.drop _).map (s.demo.mul X Y).hom = R.nIncl.map (s.F.mul X Y).hom := by
  change aid _ ≫ₐ aid _ ≫ₐ _ = _
  erw [Mor.aid_seq, Mor.aid_seq]
  rfl

end OAI.ArithmeticGeometry.Langlands.LAND.Local
