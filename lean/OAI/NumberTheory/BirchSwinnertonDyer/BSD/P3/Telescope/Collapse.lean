module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realized
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fast13.DelayedTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Join
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.JoinEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StrictExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Telescope

open SharedCat Stars

variable {C : Type*} [Category* C] [Preadditive C]
variable {ι G : Type} [Group G]
variable {b : Base ι G} {n k r : ℤ}

/-- Retraction certificate through degree k: the tower on J (use schemes
on all subblocks of J) is a retract of a constant bounded complex. -/
@[expose] public def Shortens (T : Sample b.Valid ⥤ HPartial C k)
    (ℓ : ℝ) (bw : ι → ℝ) (J : Finset ι) (r n : ℤ) : Prop :=
  ∃ A : Sample b.Valid, A.block = J ∧ A.test.val.Firm ℓ bw ∧
  ∃ D : CochainComplex C ℤ, (∀ i, i ≤ r ∨ n < i → IsZero (D.X i)) ∧
    ∃ (u : T.obj A ⟶ (HPartial.of k).obj D)
      (v : ∀ B, (HPartial.of k).obj D ⟶ T.obj B),
      (∀ {B B'} (f : B ⟶ B'), v B ≫ T.map f = v B') ∧
      ∀ B, LocalIntertwines T (u ≫ v B)

variable {ℓ : ℝ} {bw : ι → ℝ} {J : Finset ι}

/-- The same after additive realization. -/
public theorem Shortens.map {T : Sample b.Valid ⥤ HPartial C k}
    {E : Type*} [Category* E] [Preadditive E] (F : C ⥤ E) [F.Additive]
    (h : Shortens T ℓ bw J r n) : Shortens (T ⋙ HPartial.map F k) ℓ bw J r n := by
  obtain ⟨A,a,b,D,d,u,v,y,x⟩ := h
  let G := HPartial.map F k
  refine ⟨A,a,b,(F.mapHomologicalComplex _).obj D,
    fun i hi => F.map_isZero (d i hi), G.map u, fun B => G.map (v B), ?_, ?_⟩
  · intro B B' f
    exact (G.map_comp ..).symm.trans (congrArg G.map (y f))
  · intro B
    simpa only [G.map_comp] using! (x B).post G

variable [LinearOrder ι] [FDel C] [HasFastSums C]
variable {X : Subtype (b.Short ℓ) ⥤ C}
variable {Z : Subtype b.Valid ⥤ C} {A B : Sample b.Valid}

attribute [local instance] Abelian.hasFiniteBiproducts HasFastSums.hasFiniteBiproducts

/-- On any strict extension, as provided by `Fast12.strict13`. -/
@[expose] public def Trims (X : Subtype (b.Short ℓ) ⥤ C) (bw : ι → ℝ)
    (J : Finset ι) (r n k : ℤ) : Prop :=
  ∀ Z : Subtype b.Valid ⥤ C, Fast13 Z ℓ bw →
    (restrict (show b.Short ℓ ≤ b.Valid from fun _ h => h.1)).obj Z = X →
    Shortens (Sample.tower r Z ⋙ HPartial.of k) ℓ bw J r n

private lemma bounds (A : Sample b.Valid) (r n : ℤ) (Z : Subtype b.Valid ⥤ C)
    (i : ℤ) (hi : i ≤ r ∨ n < i) :
    IsZero ((((A.cochain r).obj Z).brutalLT (n+1)).X i) := by
  let D := (A.cochain r).obj Z
  by_cases h : i < n+1
  · have z : IsZero (D.X i) := by
      refine (IsZero.iff_id_eq_zero _).mpr (A.π_ext _ _ (fun s e => ?_))
      have := Finset.card_pos.mpr s.property.2
      omega
    exact z.of_iso (D.brutalXIso (· < n+1) i h)
  · exact D.isZero_brutal (· < n+1) i h

private theorem collapse [HasFastSplitting C] {m : Meter C} (T : Summation m)
    (hk : n < k) (h : Fast13 Z ℓ bw)
    (firm : A.test.val.Firm ℓ bw) (more : B.test.val.Firm ℓ bw)
    (size : k - r + 2 ≤ A.block.card) (size' : k - r + 2 ≤ B.block.card)
    (S : Series m n k ((A.cochain r).obj Z) ((B.cochain r).obj Z))
    (loc : LocalIntertwines (Sample.tower r Z ⋙ HPartial.of k)
      (A := A) (B := B) (S.f 0).classOf) :
    Shortens (Sample.tower r Z ⋙ HPartial.of k) ℓ bw A.block r n := by
  obtain ⟨s,rep⟩ := h.split A firm r k size
  obtain ⟨t,_⟩ := h.split B more r k size'
  obtain ⟨f,e⟩ := S.factor hk T _ s.idem (rep A)
  refine ⟨A,rfl,firm,_,bounds A r n Z,
    (HPartial.of k).map (((A.cochain r).obj Z).πBrutalLT (n+1)),
    fun R => (HPartial.of k).map f ≫ t.run R, ?_, ?_⟩
  · intro R R' j
    erw [Category.assoc, t.naturality]
  · intro R
    erw [← Category.assoc, ← (HPartial.of k).map_comp, e,
      s.absorb loc.intertwines, s.absorb (t.intertwines R)]
    exact s.localIntertwines R

/-- On the short system, this is our goal: sparse series, intertwining
at one short join. -/
public structure Curve (m : Meter C) (r n k : ℤ)
    {A B : Sample (b.Short ℓ)} (j : Join A B) (X : Subtype (b.Short ℓ) ⥤ C) where
  series : Series m n k ((A.cochain r).obj X) ((B.cochain r).obj X)
  view : j.View X
  equation :
    (HPartial.of k).map (view.source r) ≫ (series.f 0).classOf =
      (HPartial.of k).map (view.target r)

omit [LinearOrder ι] [Preadditive C] [FDel C] [HasFastSums C] in
private lemma res_iso {p : Aster ι G → Prop} {X : Subtype p ⥤ C} {t}
    (a b : Reading X t) :
    IsIso (a.res b le_rfl) :=
  ⟨_, (a.res_comp b a le_rfl le_rfl).trans a.res_id,
    (b.res_comp a b le_rfl le_rfl).trans b.res_id⟩

public theorem Curve.trims [HasFastSplitting C] {m : Meter C} (T : Summation m)
    {X : Subtype (b.Short ℓ) ⥤ C}
    (pos : 0 < ℓ) (hk : n < k)
    {A B : Sample (b.Short ℓ)} {j : Join A B}
    (firm : A.test.val.Firm ℓ bw) (more : B.test.val.Firm ℓ bw)
    (size : k - r + 2 ≤ A.block.card) (size' : k - r + 2 ≤ B.block.card)
    (S : Curve m r n k j X) :
    Trims X bw A.block r n k := by
  rintro Y y rfl
  have hp := Stage.short b pos
  refine collapse (A := A.relax hp.valid) (B := B.relax hp.valid)
    T hk y firm more size size' S.series ?_
  let V : (j.relax hp.valid).View Y :=
    ⟨fun _ => (Reading.exists_precise (Domain.long b).habitat y.fastPlacid _).choose⟩
  apply V.localIntertwines
  have g : Subdivision Y := y.abs13.toSubdivision
  have h1 : IsIso (S.view.enlarge hp.domain.habitat g hp.valid V) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun _ => res_iso ..
  have h2 : IsIso (S.view.up hp.domain.habitat g hp.valid V r) :=
    ((Mix.cell _ _).offset r).cochainFunctor.map_isIso _
  rw [← cancel_epi ((HPartial.of k).map (S.view.up hp.domain.habitat g hp.valid V r)),
    ← Functor.map_comp_assoc, ← Functor.map_comp,Join.View.up_source,Join.View.up_target]
  exact S.equation

open HomologicalComplex

variable {D : Type*} [Category* D] [Abelian D]
  [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]

private lemma shortens_vanish
    (s : Shortens (Sample.tower r Z ⋙ HPartial.of k) ℓ bw J r n)
    (pos : 0 < ℓ) (h : Fast13 Z ℓ bw)
    (hk : n < k) (size : k - r + 1 ≤ J.card)
    (U : C ⥤ D) [U.Additive] (F : FaceLimit (Z ⋙ U)) :
    IsZero (((faceCochain r J).obj F.diagram).homology k) := by
  obtain ⟨A,rfl,firm,L,bounds,u,v,_,loc⟩ := s
  have hs := (h.abs13.map U).tests13.stable pos
  have mono := (F.mono_real_iff r A k).mpr (F.mono_eval hs A firm r k size)
  obtain ⟨f,rfl⟩ := PMor.class_surjective (X := (A.cochain r).obj Z) u
  specialize loc A
  obtain ⟨g,hg⟩ := PMor.class_surjective (Y := (A.cochain r).obj Z) (v A)
  rw [← hg] at loc
  have z : ((f.comp g).map U).H le_rfl = 0 := by
    refine (PMor.H_congr ?_ le_rfl le_rfl).trans (PMor.H_zero (le_refl k))
    rw [PMor.map_f, PMor.comp_f, (bounds _ (.inr hk)).eq_of_tgt (f.f k) 0,
      zero_comp, U.map_zero]
    rfl
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (homologyMap (F.real r A) k),
    zero_comp, Category.id_comp,
    ← F.real_fixed (f.comp g) loc le_rfl, z, comp_zero]

public theorem Trims.vanish [HasFastSplitting C] (s : Trims X bw J r n k)
    (pos : 0 < ℓ) (h : Fast12 X ℓ bw)
    (hk : n < k) (size : k - r + 1 ≤ J.card)
    (U : C ⥤ D) [U.Additive] (F : FaceLimit (X ⋙ U)) :
    IsZero (((faceCochain r J).obj F.diagram).homology k) := by
  have hp := Stage.short b pos
  obtain ⟨Y,y,rfl⟩ := h.strict13 hp
  let E : Extension ((restrict hp.valid).obj Y ⋙ U) hp.valid :=
    ⟨Y ⋙ U, (y.abs13.map U).tests13.toSubdivision, Iso.refl _⟩
  exact shortens_vanish (s Y y rfl) pos y hk size U (F.wide hp.domain E)

end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
