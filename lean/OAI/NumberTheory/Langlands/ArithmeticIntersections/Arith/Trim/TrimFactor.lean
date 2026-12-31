module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimIsometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TransformationBasic

/-!
# Factoring maps through a trimming
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open scoped Ac

variable {R T L : Arith}

def fiber (m : R.Map L) : TI (m.cT.seq L.ηT) (R.ηT.seq m.gT) :=
  ⟨⟨m.fiber, fun X Y => (Mor.seq_assoc ..).trans (m.fiber_mul X Y)⟩,
    (Mor.seq_assoc ..).trans m.fiber_unit⟩

def ass {A B C D : Ac} [Tensor A] [Tensor B] [Tensor C] [Tensor D]
    (F : TFun A B) (G : TFun B C) (H : TFun C D) :
    TI ((F.seq G).seq H) (F.seq (G.seq H)) :=
  ⟨⟨AI.refl _, by simp⟩, by simp⟩

variable (m : R.Map L) (s : T.Map L) (F : TFun R.C T.C)

def comparison (i : TI (F.seq s.cT) m.cT) :
    TI ((F.seq T.ηT).seq s.gT) (R.ηT.seq m.gT) :=
  (ass ..).trans ((((fiber s).symm.pre F).trans (ass ..).symm).trans
    ((i.post L.ηT).trans (fiber m)))

lemma app (i : TI (F.seq s.cT) m.cT) (X) :
    (s.fiber.app (F X)).hom ≫ₐ ((comparison m s F i).app X).hom =
      L.η.map (i.app X).hom ≫ₐ (m.fiber.app X).hom := by
  simp [comparison, ass, fiber]

lemma bundle_lift {X} [IsBundle (s.c X)] : IsBundle X := by
  constructor
  intro Y f h
  apply s.faithfulC
  rw [AF.map_zero]
  apply IsBundle.detect
  rw [← (s.fiber.app X).hom_monic.cancel, s.fiber_natural, h]
  simp

lemma cuts_lift [IsDense R] [Coherent T] (H : AF R.C T.G) (h : H.Exact)
    (i : AI (H.seq s.g) (R.η.seq m.g)) {X} (U : Sb (R.η X)) :
    ∃ U' : Sb (H X), (i.app X).hom.push (s.g.sub U') = m.g.sub U := by
  induction U using (R.dense_range_sub X).induction_on with
  | hp =>
    exact (((push_isometry (i.app X)).comp (sub_isometry s (H X))).isClosedEmbedding.isClosed_range).preimage
      (sub_isometry m (R.η X)).continuous
  | ih U =>
    exact ⟨H.sub U, by rw [← h.seq_sub, i.push_sub, R.exact.seq_sub]⟩

/-- A map from a dense trimmed arithmetic factors through any map from a coherent
arithmetic, provided the coherent-object part factors up to isomorphism. -/
public theorem factor [TensorFactorAPI.{0}] [IsDense R] [Trimmed R] [Coherent T]
    (i : TI (F.seq s.cT) m.cT) : ∃ n : R.Map T, Nonempty (MapIso (n.seq s) m) := by
  have exactF : F.Exact := AF.Exact.of_seq (m.exactC.of_iso i.symm.toAI) s.faithfulC
  obtain ⟨g,a,b,eg,h⟩ := TensorFactorAPI.factor
    (F := R.ηT) (Trimmed.subquotDense R) m.exactG s.exactG s.faithfulG (comparison m s F i)
    (cuts_lift m s _ (exactF.seq T.exact) (comparison m s F i).toAI)
  let n : R.Map T :=
    { c := F.toAF
      g := g.toAF
      fiber := a.toAI
      exactC := exactF
      exactG := eg
      isBundle := fun {X} _ => by
        have : IsBundle (s.c (F X)) :=
          @IsBundle.of_iso L _ (m.c X) inferInstance (i.app X)
        exact bundle_lift s
      tc := F.monoidal
      tg := g.monoidal
      fiber_mul := fun X Y => (Mor.seq_assoc ..).symm.trans (a.mul X Y)
      fiber_unit := (Mor.seq_assoc ..).symm.trans a.unit
      rank_eq := fun P => ((s.rank_eq _).symm.trans (L.rank_iso (b.app P))).trans (m.rank_eq _)
      deg_eq := fun X => ((s.deg_eq _).symm.trans (L.deg_iso (i.app X))).trans (m.deg_eq _) }
  refine ⟨n, ⟨⟨i,b,fun X => ?_⟩⟩⟩
  rw [← app m s F, ← h]
  exact (Mor.seq_assoc ..).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
