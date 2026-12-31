module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimIsometry
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Replacing the generic category to obtain a trimming
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open CategoryTheory.Langlands

open scoped Ac

variable {R T L : Arith}

open Cardinal

/-- A trim; coherence and strength follow from equivalence on the coherent part
and coherence of `L`. -/
@[expose] public def HasTrim (L : Arith) : Prop :=
  ∃ (T : Arith) (s : Map T L),
    Function.Bijective s.c.obj ∧ s.c.IsEquiv ∧
    LengthComplete T.G ∧ IsDense T ∧ Trimmed T ∧
    ∀ κ, ℵ₀ ≤ κ → L.SizeLE κ → T.SizeLE κ

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
variable (F : TFun L.C D) (g : TFun D L.G)

lemma dense_sub (eg : g.Exact) (rank : ∀ Y, L.rank (g Y) = len D Y)
    (ef : F.Exact) (i : TI (F.seq g) L.ηT)
    (visible : ∀ {X} (U : Sb (F X)), (i.app X).hom.push (g.sub U) ∈
      closure (Set.range (L.η.sub (X := X)))) (X) :
    DenseRange (F.sub (X := X)) := by
  intro U
  have a := (push_isometry (i.app X)).comp (sub_isometry_of_exact eg rank (F X))
  rw [a.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (visible U)
  rintro _ ⟨V, rfl⟩
  exact ⟨F.sub V, ⟨V, rfl⟩, by rw [Function.comp_apply, ← ef.seq_sub]; exact i.push_sub V⟩

public theorem recast [TensorMeasured D] [LengthComplete D]
    (size : ∀ κ, ℵ₀ ≤ κ → L.SizeLE κ → D.SizeLE κ)
    (dense : F.SubquotDense) (eg : g.Exact) (rank : ∀ Y, L.rank (g Y) = len D Y)
    (i : TI (F.seq g) L.ηT)
    (visible : ∀ {X} (U : Sb (F X)), (i.app X).hom.push (g.sub U) ∈
      closure (Set.range (L.η.sub (X := X)))) :
    HasTrim L := by
  have fg : g.Faithful := eg.faithful_iff.mpr fun Y h =>
    len_faithful D Y ((rank Y).symm.trans (L.rank_eq_zero.mpr h))
  have ef : F.Exact := (L.exact.of_iso i.symm.toAI).of_seq fg
  have zero X : IsZeroA (F X) ↔ IsZeroA (L.η X) :=
    ⟨fun h => (g.map_isZero h).of_iso (i.app X).symm,
      fun h => fg.of_map_isZero (h.of_iso (i.app X))⟩
  have detect X : DetectInto F.toAF X ↔ DetectInto L.η X := by
    unfold DetectInto
    have h {Y} (f : Mor Y X) : F.map f = 0 ↔ L.η.map f = 0 := by
      rw [← fg.map_eq_zero, ← (i.app X).hom_monic.cancel, Mor.zero_seq,
        ← (i.app Y).hom_epic.cancel (g := L.η.map f), Mor.seq_zero]
      exact iff_of_eq (congrArg (· = 0) (i.natural f))
    simp only [h]
  have lenEq X : len D (F X) = L.rank (L.η X) :=
    (rank _).symm.trans (L.rank_iso (i.app X))
  have : QLinear D := ⟨fun Y n pos => by
    apply fg.of_map_isIso
    have : g.map (n • aid Y) = n • g.map (aid Y) := map_nsmul (g.mapHom Y Y) _ _
    rw [this, g.map_aid]
    exact QLinear.isIso_nsmul_aid _ _ pos⟩
  let T : Arith := {
    C := L.C
    G := D
    ηT := F
    exact := ef
    rightExact_left := L.rightExact_left
    exact_leftG := tLeft_exact
    deg := L.deg
    rank := len D
    rank_exact := fun {_ _ _ _ _} h => (len D).add h
    rank_pos := fun {P} h => ((len D).nonneg P).lt_of_ne (fun e => h (len_faithful D P e.symm))
    rank_unit := len_tUnit D
    rank_tensor := len_tObj
    deg_exact := L.deg_exact
    tors_max' := fun X => by simpa only [zero] using L.tors_max' X
    cover' := fun X => by simpa only [detect] using L.cover' X
    unit_bundle' := (detect _).mpr L.unit_bundle'
    deg_pos' := fun X h => L.deg_pos' X ((zero X).mp h)
    exact_left' := fun A h => L.exact_left' A ((detect A).mp h)
    bundle_tensor' := by simpa only [detect] using L.bundle_tensor'
    deg_tensor' := by simpa only [detect, lenEq] using L.deg_tensor' }
  let s : Map T L := {
    c := AF.id _
    g := g.toAF
    fiber := i.symm.toAI
    exactC := fun _ _ _ _ _ h => h
    exactG := eg
    isBundle := fun {_} h => ⟨(detect _).mp h.detectInto⟩
    tc := (TFun.id _).monoidal
    tg := g.monoidal
    fiber_mul := fun X Y => by
      change _ ≫ₐ L.η.map (aid _) ≫ₐ _ = _
      rw [AF.map_aid, Mor.aid_seq]
      exact i.symm.mul X Y
    fiber_unit := by
      change _ ≫ₐ L.η.map (aid _) ≫ₐ _ = _
      rw [AF.map_aid, Mor.aid_seq]
      exact i.symm.unit
    rank_eq := rank
    deg_eq := fun _ => rfl }
  exact ⟨T, s, Function.bijective_id,
    ⟨fun _ _ f => ⟨f,rfl⟩, fun _ _ _ _ h => h, fun X => ⟨X, ⟨IsoA.refl _⟩⟩⟩,
    inferInstanceAs (LengthComplete D),
    T.isDense_iff_denseRange.mpr (dense_sub F g eg rank ef i visible),
    T.trimmed_iff_subquotDense.mpr dense, fun κ p h => ⟨h.c, size κ p h⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
