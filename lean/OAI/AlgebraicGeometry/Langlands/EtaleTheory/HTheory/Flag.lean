module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shears
import OAI.NumberTheory.Langlands.AG.SEPair.Turn
import OAI.NumberTheory.Langlands.AG.QC.BShortScheme
import OAI.NumberTheory.Langlands.GrassDuality
import OAI.NumberTheory.Langlands.AG.Grass.Pre
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.Peak.GeoTip
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Stamp and flag geometry
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

open QIdeal QC

variable {X : Space ℤ} {U V W : QC X}

namespace Triplet

private lemma quotient (v : V.IsBundle) (m : ℕ) :
    BShort (Grass.ι V m) (Grass.q V m) :=
  ⟨Grass.isBundle_K m v, v.pull _,(Grass.hasRank_Q ..).isBundle,
   fun x => sePair_module_iff.mpr
      ⟨Grass.injective_ι x, Grass.exact_ι_q x, Grass.surjective_q _ _ x⟩⟩

private lemma extract (E : Bund X) {m : ℕ} (v : E.obj.HasRank (m+1)) :
    ∃ D : QC X, D.HasRank (m+1) ∧
      ∃ (L : Line (ProjB D)) (W : QC (ProjB D)),
        Triplet L.sheaf ((QC.pull (Grass.π D 1)).obj E.obj) W ∧ W.HasRank m := by
  let f := (Grass.duality E v).inv
  have a : (Grass.K E.obj m).HasRank 1 := by simpa using Grass.hasRank_K m v
  refine ⟨dual E,v.dual, ⟨_, a.pull f⟩, _, ?_, (Grass.hasRank_Q _ m).pull f⟩
  rw [← Grass.duality_inv_π E v]
  exact ⟨_,_,(quotient v.isBundle m).pull f⟩

private lemma empty (v : V.HasRank 0) : IsEmpty (ProjB V).Pt := by
  constructor
  intro t
  have e := (quotient v.isBundle 1).fiberRank t
  rw [(v.pull _).fiberRank,(Grass.hasRank_Q _ 1).fiberRank] at e
  exact Nat.succ_ne_zero _ e.symm

private lemma iso (h : Triplet U V W) (u : U.HasRank 0) :
    Nonempty (V ≅ W) := by
  obtain ⟨_,p,e⟩ := h
  have : IsIso p := (isIso_iff_surjective_rank p e.mid e.right).mpr
    ⟨fun _ x => e.appSEPair.surjective x, fun t => by rw [e.fiberRank,u.fiberRank,zero_add]⟩
  exact ⟨asIso p⟩

private lemma rotate [IsScheme X] {L A : QC X} (h : Triplet U V W) (g : Triplet L U A)
    {m n} (a : A.HasRank m) (w : W.HasRank n) :
    ∃ B : QC X, Triplet L V B ∧ Triplet A B W ∧ B.HasRank (m+n) := by
  obtain ⟨i,p,e⟩ := h
  obtain ⟨j,q,f⟩ := g
  have := e.sePair.mono_f
  have := f.sePair.mono_f
  have c := SEPair.cokernel (j ≫ i)
  obtain ⟨_,_,k⟩ := f.sePair.cokernel_composite e.sePair c
  have s := BShort.of_sePair k f.right e.right
  refine ⟨_, ⟨_,_, BShort.of_sePair c f.left s.mid⟩, ⟨_,_,s⟩, ?_⟩
  exact (s.mid.hasRank_iff _).mpr fun t => by rw [s.fiberRank,a.fiberRank,w.fiberRank]

open Geo.Peak

private lemma stamp {L : Line X} (h : Triplet L.sheaf V W) :
    ∃ (j : ProjB W ⟶ ProjB V) (s : Stamp (ProjB V)),
      j ≫ Grass.π V 1 = Grass.π W 1 ∧
      Pic.pull j (ProjB.O1 V).cls = (ProjB.O1 W).cls ∧
      s.L.cls = Pic.pull (Grass.π V 1) L.cls - (ProjB.O1 V).cls ∧
      s.ideal.Defines j := by
  obtain ⟨i,p,e⟩ := h
  have hp : QC.Surjective p := fun _ x => e.appSEPair.surjective x
  let a : (L.pull (Grass.π V 1)).sheaf ⟶ (ProjB.O1 V).sheaf :=
    (QC.pull (Grass.π V 1)).map i ≫ Grass.q V 1
  refine ⟨Grass.pre 1 hp, ⟨(ProjB.O1 V).dual.mul (L.pull _),test a⟩,
    Grass.pre_π hp, ?_, ?_, ⟨by infer_instance, ?_⟩⟩
  · rw [Pic.pull_cls]
    exact Line.cls_eq (Grass.preIso 1 hp)
  · simp [sub_eq_neg_add]
  · intro A x
    refine (Grass.mem_range_pre hp x).trans ?_
    change _ ↔ (imageIdeal (test a)).val x = ⊥
    rw [test_zero, ← Grass.ker_q x]
    refine ⟨fun r m => r (show i.app x.base m ∈ _ from
      (e.appSEPair.exact x.base _).mpr ⟨m,rfl⟩), ?_⟩
    intro z y hy
    obtain ⟨m,rfl⟩ := (e.appSEPair.exact x.base _).mp hy
    exact z m

end Triplet

theorem shears {K : Type} [Field K] : Shears K where
  empty := Triplet.empty
  iso := Triplet.iso
  rotate {X} s _ _ _ _ _ h g _ _ a w :=
    have : IsScheme X.left := s.smooth.representable.scheme
    Triplet.rotate h g a w
  extract v := Triplet.extract ⟨_,v.isBundle⟩ v
  restrict {X L V W} h := by
    obtain ⟨j,s,e,p,c,d⟩ := Triplet.stamp h
    have w : j ≫ (PB X V).hom = (PB X W).hom :=
      (Category.assoc _ (Grass.π V 1) X.hom).symm.trans (congrArg (· ≫ X.hom) e)
    exact ⟨Over.homMk j w, s, Over.OverMorphism.ext e, p,c,d⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
