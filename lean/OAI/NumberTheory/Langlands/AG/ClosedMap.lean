module

public import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Perfection preserves closed immersions -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y}

lemma rootStage_mono (h : Mono f) (n : ℕ) : Mono (f.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (Space.mono_iff_injective _).mpr fun A =>
      (Space.mono_iff_injective _).mp ih (rootAlg p A)

lemma perfection_mono (h : Mono f) : Mono (f.perfection p) :=
  (Space.mono_iff_injective _).mpr fun _ _ _ e => RootSeq.ext (funext fun n =>
    (Space.mono_iff_injective _).mp (rootStage_mono p h n) _ (congrArg (fun t => t.val n) e))

lemma ClosedImm.rootStage (h : ClosedImm f) (n : ℕ) : ClosedImm (f.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let I : QIdeal (Y.rootStage p (n+1)) :=
      ⟨fun {A} y => ih.ideal.val (A := rootAlg p A) y, fun φ y => ih.ideal.naturality (restrictMap (rootTwist p) φ) y⟩
    exact QIdeal.Defines.closedImm (I := I)
      ⟨rootStage_mono p h.defines.mono _, fun y => ih.defines.mem y⟩


lemma ClosedImm.perfection (h : ClosedImm f) : ClosedImm (f.perfection p) := by
  let I : QIdeal (Y.perfection p) :=
    ⟨fun y => ⨆ n, (h.rootStage p n).ideal.val (y.val n),
      fun φ y => by
        rw [Ideal.map_iSup]
        exact iSup_congr (fun n => (h.rootStage p n).ideal.naturality φ (y.val n))⟩
  refine QIdeal.Defines.closedImm (I := I) ⟨perfection_mono p h.defines.mono, ?_⟩
  intro A y
  change _ ↔ (⨆ n, _) = _
  rw [iSup_eq_bot]
  constructor
  · rintro ⟨x,rfl⟩ n
    exact ((h.rootStage p n).defines.mem _).mp ⟨x.val n,rfl⟩
  · intro hy
    choose x e using fun n => ((h.rootStage p n).defines.mem _).mpr (hy n)
    refine ⟨⟨x,?_⟩, RootSeq.ext (funext e)⟩
    intro n
    apply (Space.mono_iff_injective _).mp (rootStage_mono p h.defines.mono n) _
    rw [rootStep_naturality,e,e,y.step]

lemma Separated.perfection (h : Separated f) : Separated (f.perfection p) := by
  have s := (pb.isPullback f f).perfection p
  let i := s.isoIsPullback _ _ (pb.isPullback ..)
  constructor
  convert (ClosedImm.perfection p h.diagonal).comp (ClosedImm.of_isIso i.hom) using 1
  dsimp [i]
  apply pb.hom_ext <;> simp [← Hom.perfection_comp, Space.diagonal]

end OAI.NumberTheory.Langlands.AG
