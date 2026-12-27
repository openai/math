module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TowerClosed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import Mathlib.CategoryTheory.Idempotents.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FiniteLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change

/-! # Consequences of rank-completeness on PMats -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.TowerEnd
open P2 QSlot
open scoped ERankMetric

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

section
variable [Category* C] [Preadditive C] [HasCokernels C]
  {X : T ⥤ C} {ps : List (Cut T)} {d : T}

lemma IsoFee.of_levels (hd : 0 ≤ d)
    (h : ∀ n t (e : t ≤ t+d), IsIso ((QSlot X (level ps n)).map (homOfLE e))) :
    IsoFee X ps d := by
  intro qs hq t e
  obtain ⟨n,hn⟩ := hq.exists_level
  have : (((Sat.id X).relax hd).qslot (level ps n)).IsInvertible := by
    refine .of_app₀ fun t => ?_
    simpa using h n t (le_add_of_nonneg_right hd)
  simpa using (this.res hn hn).app₀ t

end

variable {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {M : Type*} [Category* M] [Preadditive M]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]
  {P : Obj M ⥤ A} {r : RayData I W T} {X : Sh I T (Obj M)}
  {ps : List (Cut T)}

lemma Setting.of_mat [IsIdempotentComplete M] (h : IsPMat r X)
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] (hp : PMatProbe P) :
    Setting r P X where
  left := inferInstance
  right := inferInstance
  measures := hp
  full := inferInstance
  mat := h.qslot
  epi he := he.epi_high h.conc_high
  regular_level he := he.nsmul

section
variable [IsDirectedOrder W] [IsOrderedAddMonoid W] [P.Additive]
  [Length.Complete (LengthInf.Fin A)] (S : Setting r P X) (hp : Regular X ps)
include S hp

lemma Setting.hasCube :
    letI := rank P X ps
    Events.HasCube (TowerEnd X ps) := by
  let := rank P X ps
  have (u : ℕ × T) :
      Events.HasCube (End (P.obj ((Γ (QSlot X (level ps u.1))).obj u.2))) :=
    Events.hasCube_of_elen (S.finite (S.regular_level hp u.1) u.2)
  exact .of_isClosedEmbedding _ (S.closedEmbedding hp)

lemma Setting.hasPasting :
    letI := rank P X ps
    Events.HasPasting (TowerEnd X ps) := by
  let := rank P X ps
  have (u : ℕ × T) :
      Events.HasPasting (End (P.obj ((Γ (QSlot X (level ps u.1))).obj u.2))) :=
    Events.hasPasting_of_elen (S.finite (S.regular_level hp u.1) u.2)
  exact .of_isClosedEmbedding _ (S.closedEmbedding hp)

end

end BSD.SharedCat.TowerEnd

namespace BSD.P2
open SharedCat

universe h

variable {M L N : Type*} [Category.{h} M] [Category.{h} L] [Category.{h} N]
  [Preadditive M] [Preadditive L] [Preadditive N]

lemma StackExact.day (μ : BiAdd M L N) : StackExact μ.day where
  left := day_left_exact μ
  right _ := ⟨inferInstance,inferInstance⟩
  either := .inr fun _ => inferInstance

variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
  {B : Type*} [Category* B] [Abelian B] [LengthInf B]

namespace PMatProbe

/-- Coefficient change under which tower relations are closed. -/
structure Carries (P : Obj M ⥤ A) (Q : Obj N ⥤ B) (F : Obj M ⥤ Obj N) : Prop where
  left : PreservesFiniteLimits F
  right : PreservesFiniteColimits F
  repr {c} : (reps M).essImage c → (reps N).essImage (F.obj c)
  continues : Continues P Q F

namespace Carries

variable {P : Obj M ⥤ A} {Q : Obj N ⥤ B} {F G : Obj M ⥤ Obj N}

lemma add (h : Carries P Q F) : F.Additive :=
  have := h.left
  Functor.additive_of_preserves_binary_products _


lemma of_iso (e : F ≅ G) (h : Carries P Q F) : Carries P Q G where
  left := have := h.left; preservesFiniteLimits_of_natIso e
  right := have := h.right; preservesFiniteColimits_of_natIso e
  repr hc := (h.repr hc).ofIso (e.app _)
  continues := h.continues.of_iso (.refl _) (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e _))

lemma change (f : M ⥤ N) [f.Additive]
    (h : RankProbe.Bounds (reps M ⋙ P) (f ⋙ reps N ⋙ Q)) :
    Carries P Q (Obj.change f) where
  left := inferInstance
  right := inferInstance
  repr hc := Obj.repr_change _ hc
  continues := h

lemma day_left (μ : BiAdd L M N) {c} (hc : (reps L).essImage c)
    (h : ∀ b, RankProbe.Bounds (reps M ⋙ P) (μ.left b ⋙ reps N ⋙ Q)) :
    Carries P Q (μ.day.left c) := by
  obtain ⟨b,⟨e⟩⟩ := hc
  exact (change _ (h b)).of_iso ((μ.dayLeftReps b).symm ≪≫ μ.day.toFunctor.mapIso e)

lemma day_right (μ : BiAdd M L N) {c} (hc : (reps L).essImage c)
    (h : ∀ b, RankProbe.Bounds (reps M ⋙ P) (μ.right b ⋙ reps N ⋙ Q)) :
    Carries P Q (μ.day.right c) := by
  obtain ⟨b,⟨e⟩⟩ := hc
  exact (change _ (h b)).of_iso ((μ.dayRightReps b).symm ≪≫ μ.day.flip.toFunctor.mapIso e)


end Carries
end PMatProbe

open SharedCat.TowerEnd
namespace Txn

variable {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type} [Finite J] [LinearOrder J]
  {V : Type} [AddCommGroup V] [PartialOrder V]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

variable {r : RayData I W T} {s : RayData J V U}
  {P : Obj M ⥤ A} {Q : Obj N ⥤ B}
  {X : Sh I T (Obj M)} {Y : Sh J U (Obj N)}
  {F : Obj M ⥤ Obj N} {τ : TMap T U} {S : Txn F τ X Y}
  {ps : List (Cut T)} {qs : List (Cut U)}

/-- A transaction's compatibility with ranks and ray regimes. -/
structure Sound (_ : Txn F τ X Y) (r : RayData I W T) (s : RayData J V U)
    (P : Obj M ⥤ A) (Q : Obj N ⥤ B) : Prop where
  src : Setting r P X
  dst : Setting s Q Y
  rays : τ.Rays r s
  carries : PMatProbe.Carries P Q F

namespace Sound

variable [IsOrderedAddMonoid W] [IsDirectedOrder W] [IsOrderedAddMonoid V] [IsDirectedOrder V]
variable (ok : S.Sound r s P Q)
include ok


lemma isClosed [P.Additive] [Q.Additive] (ps : List (Cut T)) (qs : List (Cut U)) :
    letI := TowerEnd.rank P X ps
    letI := TowerEnd.rank Q Y qs
    IsClosed {p : TowerEnd X ps × TowerEnd Y qs | S.TowerRel p.1 p.2} :=
  have := ok.carries.add
  S.isClosed_towerRel ps qs ok.src ok.dst ok.rays (fun _ => ok.carries.repr) ok.carries.continues

lemma simulates {d : T} {e : U}
    {a : TowerEnd X ps} {b : TowerEnd Y qs} {f : Sat X X d} {g : Sat Y Y e}
    (ha : Simulates a f) (hb : Simulates b g) (hfg : S.Rel S f g)
    (hi : IsoFee X ps d) :
    S.TowerRel a b :=
  have := ok.carries.right
  towerRel_simulates ok.src ok.dst ok.rays ha hb hfg hi

end Sound
end Txn
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
