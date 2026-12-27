module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps

/-!
# Weil restriction and dual abelian variety

Over a finite extension L/K of perfect fields, the adjoint of the
dual of the canonical factor inclusion is a natural isomorphism
`(Res A)∨ ≅ Res (A∨)`. We give split-coordinate formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.AV

open scoped WeilSep

variable {K L : Type} [Field K] [PerfectField K]
  [Field L] [Algebra K L] [FiniteDimensional K L]
variable (A : AV L)

local notation "η" => algebraMap K L

private lemma isIso_decomp {C : Type*} [Category C] [Preadditive C]
    {X Y : C} (t : X ⟶ Y) {ι : Type} [Fintype ι] {Z : ι → C}
    (p : ∀ i, X ⟶ Z i) (q : ∀ i, Z i ⟶ X) (r : ∀ i, Y ⟶ Z i)
    (total : ∑ i, p i ≫ q i = 𝟙 X)
    (diag : ∀ i, q i ≫ p i = 𝟙 _)
    (off : ∀ i j, i ≠ j → q i ≫ p j = 0)
    (ext : ∀ f : Y ⟶ Y, (∀ i, f ≫ r i = r i) → f = 𝟙 Y)
    (comm : ∀ i, t ≫ r i = p i) :
    IsIso t := by
  refine ⟨∑ i, r i ≫ q i, ?_, ext _ fun i => ?_⟩
  · simp only [Preadditive.comp_sum, ← Category.assoc, comm, total]
  · rw [Category.assoc, comm, Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, diag, Category.comp_id]
    · exact fun j _ h => by rw [Category.assoc, off _ _ h, Limits.comp_zero]
    · simp

variable (K) in
abbrev resIncl : A.Hom ((A.res K).bc η) := A.toGS.resIncl K

variable (K) in
def resDualMap : (A.res K).dual.Hom (A.dual.res K) :=
  GS.resLift (Y := (A.res K).dual.toGS)
    (((A.res K).dualBC η).hom ≫ dualHom (A.resIncl K))

lemma resDualMap_resEval :
    (A.resDualMap K).bc η ≫ A.dual.resEval K =
      ((A.res K).dualBC η).hom ≫ dualHom (A.resIncl K) :=
  GS.resLift_resEval _

variable {S : Type} [Field S]

abbrev resIns (f : K →+* S) (i : L →+* S) (h : i.comp η = f) :
    (A.bc i).Hom ((A.res K).bc f) :=
  A.toGS.resIns f i h

abbrev resCoord (f : K →+* S) (i : L →+* S) (h : i.comp η = f) :
    ((A.res K).bc f).Hom (A.bc i) :=
  A.toGS.resCoord f i h

lemma resDualMap_resCoord {f : K →+* S} (i : L →+* S) (h : i.comp η = f) :
    (A.resDualMap K).bc f ≫ A.dual.resCoord f i h ≫ (A.dualBC i).hom =
      ((A.res K).dualBC f).hom ≫ dualHom (A.resIns f i h) := by
  subst f
  rw [resCoord, GS.resCoord_eq, ← Category.assoc]
  change ((A.resDualMap K).bc η ≫ A.dual.resEval K).bc i ≫ _ = _
  rw [resDualMap_resEval]
  change (((A.res K).dualBC η).hom.bc i ≫ (dualHom (A.resIncl K)).bc i) ≫ _ = _
  rw [Category.assoc, ← dualBC_naturality, ← Category.assoc, dualBC_comp]
  rfl

private structure AddSplit {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    {X : GS S} {Z : ι → GS S} (p : ∀ i, Z i ⟶ X) (q : ∀ i, X ⟶ Z i) : Prop where
  total : ∑ i, q i ≫ p i = 𝟙 X
  diag : ∀ i, p i ≫ q i = 𝟙 _
  off : ∀ i j, i ≠ j → p i ≫ q j = 0

private lemma res_addSplit {K L S : Type} [CommRing K] [CommRing L] [CommRing S]
    [Algebra K L] [Algebra.EssFiniteType K L] [Algebra.FormallyUnramified K L]
    (X : GS L) [X.HasRes K] {ι : Type} [Fintype ι] {a : ι → L →+* S} {f : K →+* S}
    (h : RingPushout (algebraMap K L) f (.pi a) (.pi fun _ => .id S)) :
    AddSplit (fun i => X.resIns f _ (h.pi_comm i)) (fun i => X.resCoord f _ (h.pi_comm i)) :=
  ⟨X.sum_resCoord_resIns h, fun _ => GS.resIns_resCoord ..,
   fun _ _ hij => GS.resIns_resCoord_zero _ _ _ (GS.offDiag_eq_one_of_split h hij)⟩

private lemma isIso_dual_decomp {ι : Type} [Fintype ι] {X : AV S} {Y W : GS S}
    {Z : ι → AV S} {T : ι → GS S} (t : W ⟶ Y) (e : W ≅ X.dual.toGS)
    {p : ∀ i, (Z i).Hom X} {q : ∀ i, X.Hom (Z i)}
    (r : ∀ i, Y ⟶ T i) (d : ∀ i, T i ≅ (Z i).dual.toGS)
    (hs : AddSplit p q)
    (ext : ∀ {f g : Y ⟶ Y}, (∀ i, f ≫ r i = g ≫ r i) → f = g)
    (comm : ∀ i, t ≫ r i ≫ (d i).hom = e.hom ≫ dualHom (p i)) :
    IsIso (e.inv ≫ t) := by
  obtain ⟨total,diag,off⟩ := hs
  refine isIso_decomp _ (fun i => dualHom (p i)) (fun i => dualHom (q i))
    (fun i => r i ≫ (d i).hom) ?_ ?_ ?_ ?_ ?_
  · simp only [← dualHom_comp, ← dualHom_sum, total, dualHom_id]
  · intro i
    rw [← dualHom_comp, diag, dualHom_id]
  · intro i j hij
    rw [← dualHom_comp, off _ _ (Ne.symm hij), dualHom_zero]
  · intro f hf
    apply ext
    intro i
    rw [Category.id_comp, ← cancel_mono (d i).hom, Category.assoc]
    exact hf i
  · intro i
    rw [Category.assoc, comm, Iso.inv_hom_id_assoc]

private lemma isIso_resDualMap_split {ι : Type} [Fintype ι] {a : ι → L →+* S}
    {f : K →+* S} (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) :
    IsIso (((A.res K).dualBC f).inv ≫ (A.resDualMap K).bc f) := by
  exact isIso_dual_decomp (Z := fun i => A.bc (a i)) _ _
    (fun i => A.dual.toGS.resCoord f _ (h.pi_comm i))
    (fun i => A.dualBC (a i))
    (res_addSplit A.toGS h)
    (GS.resCoord_ext _ h)
    (fun _ => resDualMap_resCoord ..)

instance : IsIso (A.resDualMap K) := by
  let f := algebraMap K (AlgebraicClosure K)
  have := A.isIso_resDualMap_split (RingPushout.embeddings K L (AlgebraicClosure K))
  have : IsIso ((A.resDualMap K).bc f) :=
    IsIso.of_isIso_comp_left ((A.res K).dualBC f).inv _
  exact GS.isIso_of_bc _ f

variable (K)

/-- Canonical identification of the dual with the restriction of the dual. -/
def resDual : (A.res K).dual.toGS ≅ (A.dual.res K).toGS := asIso (A.resDualMap K)

lemma resDual_resEval :
    (A.resDual K).hom.bc η ≫ A.dual.resEval K =
      ((A.res K).dualBC η).hom ≫ dualHom (A.resIncl K) :=
  resDualMap_resEval A

lemma resPts_resDual (y : (A.res K).dual.pts K) :
    A.dual.resPts K ((A.resDual K).hom.onPts K y) =
      (dualHom (A.resIncl K)).onPts L
        (((A.res K).dualBC η).hom.onPts L
          ((A.res K).dual.toGS.map (g := η) η rfl y)) :=
  GS.resPt_resLift (Y := (A.res K).dual.toGS)
    (((A.res K).dualBC η).hom ≫ dualHom (A.resIncl K)) (i := .id L) η rfl y

/-- On rational points. -/
def resDualPts : (A.res K).dual.pts K ≃+ A.dual.pts L :=
  (GS.isoPt (A.resDual K) (.id K)).trans (A.dual.resPts K)

lemma resDualPts_apply (y : (A.res K).dual.pts K) :
    A.resDualPts K y = A.dual.resPts K ((A.resDual K).hom.onPts K y) := rfl

variable {A} {B : AV L}

lemma resDual_naturality (u : A.Hom B) :
    dualHom (resMap K u) ≫ (A.resDual K).hom =
      (B.resDual K).hom ≫ resMap K (dualHom u) := by
  have he : (resMap K (dualHom u)).bc η ≫ A.dual.resEval K = B.dual.resEval K ≫ dualHom u :=
    GS.resMap_resEval K _
  let v : ((A.res K).bc η).Hom ((B.res K).bc η) := (resMap K u).bc η
  have hi : A.resIncl K ≫ v = u ≫ B.resIncl K :=
    GS.resIncl_resMap _
  apply GS.res_hom_ext
  change ((dualHom (resMap K u)).bc η ≫ (A.resDual K).hom.bc η) ≫ A.dual.resEval K =
    ((B.resDual K).hom.bc η ≫ (resMap K (dualHom u)).bc η) ≫ A.dual.resEval K
  rw [Category.assoc, resDual_resEval, ← dualBC_naturality_assoc, ← dualHom_comp, hi]
  rw [Category.assoc, he, ← Category.assoc, resDual_resEval, Category.assoc, dualHom_comp]

lemma resDualPts_naturality (u : A.Hom B) (y : (B.res K).dual.pts K) :
    A.resDualPts K ((dualHom (resMap K u)).onPts K y) =
      (dualHom u).onPts L (B.resDualPts K y) := by
  change A.dual.resPts K
    ((dualHom (resMap K u) ≫ (A.resDual K).hom).onPts K y) = _
  rw [resDual_naturality]
  exact GS.resPts_resMap (dualHom u) ((B.resDual K).hom.onPts K y)

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
