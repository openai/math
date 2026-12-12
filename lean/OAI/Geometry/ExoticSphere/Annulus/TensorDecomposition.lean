import OAI.Geometry.ExoticSphere.AnnularWords.PerfectHull

/-!
The binary annular operation respects the decomposition of tensor powers into simple summands.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
namespace Annulus.SimpleObjects

variable {S : Morita.BundledCategory} {h : PhaseMode} {obj : Word h → S}

structure TensorDecomposition (v : SimpleDecomposition obj) (mul : S → S → S) : Prop where
  congr {x y x' y'} : S.Isomorphic x x' → S.Isomorphic y y' → S.Isomorphic (mul x y) (mul x' y')
  join (i j) : S.Isomorphic (mul (v.power i) (v.power j)) (v.power (i.join j))
  cancel {x w} (a : S.Retract x (obj w)) (i j) :
    (S.Isomorphic (mul x (v.power j)) (v.power (i.join j)) ∨
    S.Isomorphic (mul (v.power j) x) (v.power (i.join j))) → S.Isomorphic x (v.power i)

open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

variable {r : Representation (fun w => w) obj} {B : Morita.BundledCategory.Binary S S S}

structure TensorCompatibility (r : Representation (fun w => w) obj)
    (B : Morita.BundledCategory.Binary S S S) where
  pair (x y) : S.Iso (B (obj x) (obj y)) (obj (x.append y))
  tensor (x y) (u : S.cohomology (obj x) (obj x)) (v : S.cohomology (obj y) (obj y)) :
    r.map ((pair x y).val ⋄ B.map u v ⋄ (pair x y).inv) =
      wordReindexedKron (r.map u) (r.map v)

namespace TensorCompatibility
variable (a : TensorCompatibility r B)

lemma pair_retract (x y) {p q} (f : S.Retract p (obj x)) (g : S.Retract q (obj y)) :
    r.map ((B.retract f g).trans (a.pair x y).retract).idem =
      wordReindexedKron (r.map f.idem) (r.map g.idem) := by
  rw [← a.tensor x y]
  congr 1
  change ((a.pair x y).val ⋄ B.map f.inl g.inl) ⋄
    B.map f.out g.out ⋄ (a.pair x y).inv = _
  rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (B.map f.inl g.inl),
    ← B.map_comp _ _ _ _ (.inl g.deg_inl)]
  rfl

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {ρ : RationalRep (wordCoordinates h) U} {σ : RationalRep (wordCoordinates h) V}

def realizedSummand {p q} (f : RealizedSummand r p ρ) (g : RealizedSummand r q σ)
    (a : TensorCompatibility r B) :
    RealizedSummand r (B p q) (ρ.tensor σ) where
  w := f.w.append g.w
  b := (f.b.tensor g.b).trans (.ofEquiv (maps_fuse_word _ _))
  retract := (B.retract f.retract g.retract).trans (a.pair f.w g.w).retract
  matchUp := by
    rw [Representation.lin_val, a.pair_retract]
    change _ =
      ((fuse _).toLinearMap ∘ₗ TensorProduct.map f.b.inc g.b.inc) ∘ₗ
      (TensorProduct.map f.b.pr g.b.pr ∘ₗ (fuse _).symm.toLinearMap)
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (g := TensorProduct.map f.b.pr g.b.pr),
      ← TensorProduct.map_comp, ← f.matchUp, ← g.matchUp,
      Representation.lin_val, Representation.lin_val]
    refine LinearMap.ext fun v => ?_
    have e := fuse_matrix (appendEquiv f.w g.w) (appendEquiv f.w g.w)
      (r.map f.retract.idem) (r.map g.retract.idem) ((fuse (appendEquiv f.w g.w)).symm v)
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm

variable {v : SimpleDecomposition obj}

lemma power_iff [FiniteDimensional ℂ U] {x} (f : RealizedSummand r x ρ) (pv : IdentifiesSimples r v)
    (i : SimpleObjects.HighestWeight h) :
    S.Isomorphic x (v.power i) ↔ HasCharacter i ρ := by
  obtain ⟨p⟩ := exists_irreducibleModel i
  obtain ⟨g⟩ := pv.2 i p
  constructor
  · intro e
    obtain ⟨_, m⟩ := f.equiv_of_like g e
    intro z t
    rw [← m.char, p.hasCharacter z t]
  · intro k
    obtain ⟨_, m⟩ := k.equiv p.hasCharacter
    exact f.equivalent_of_iso g m

lemma tensorDecomposition (a : TensorCompatibility r B) (pv : IdentifiesSimples r v) :
    TensorDecomposition v B where
  congr := B.isomorphic
  join i j := by
    obtain ⟨p⟩ := exists_irreducibleModel i
    obtain ⟨q⟩ := exists_irreducibleModel j
    obtain ⟨f⟩ := pv.2 i p
    obtain ⟨g⟩ := pv.2 j q
    exact (power_iff (a.realizedSummand f g) pv _).mpr (p.hasCharacter.tensor q.hasCharacter)
  cancel {x w} e i j k := by
    obtain ⟨T, ρ, ⟨f⟩⟩ := RealizedSummand.exists_realizedSummand r w e
    obtain ⟨p⟩ := exists_irreducibleModel j
    obtain ⟨g⟩ := pv.2 j p
    apply (power_iff f pv _).mpr
    refine HasCharacter.cancel ?_ p.hasCharacter
    rcases k with k|k
    · exact (power_iff (a.realizedSummand f g) pv _).mp k
    · intro z t
      rw [RationalRep.char_tensor, mul_comm, ← RationalRep.char_tensor]
      exact ((power_iff (a.realizedSummand g f) pv _).mp k) z t

end TensorCompatibility

/-- Binaries intertwined up to isomorphism (on endomorphisms). -/
def Across {T : Morita.BundledCategory} (F : S ⥤ₕ T) (B : Morita.BundledCategory.Binary S S S)
    (C : Morita.BundledCategory.Binary T T T) : Prop :=
  ∀ x y, ∃ e : T.Iso (C (F.obj x) (F.obj y)) (F.obj (B x y)),
    ∀ (u : S.cohomology x x) (v : S.cohomology y y),
      e.val ⋄ C.map (F.mapCohomology u) (F.mapCohomology v) = F.mapCohomology (B.map u v) ⋄ e.val

def TensorCompatibility.push {T : Morita.BundledCategory} (a : TensorCompatibility r B) (F : S ⥤ₕ T)
    (ff : F.underlying.FullyFaithful)
    (C : Morita.BundledCategory.Binary T T T) (s : Across F B C) :
    TensorCompatibility (r.push F ff) C where
  pair x y := (s _ _).choose.trans ((a.pair x y).map F.underlying)
  tensor x y f g := by
    obtain ⟨u, rfl⟩ := (ff ..).surjective f
    obtain ⟨v, rfl⟩ := (ff ..).surjective g
    let e := (s (obj x) (obj y)).choose
    change (r.push F ff).map
      ((F.mapCohomology (a.pair x y).val ⋄ e.val) ⋄
        C.map (F.mapCohomology u) (F.mapCohomology v) ⋄ e.inv ⋄ F.mapCohomology (a.pair x y).inv) =
      wordReindexedKron ((r.push F ff).map (F.mapCohomology u)) ((r.push F ff).map (F.mapCohomology v))
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.val, (s _ _).choose_spec,
        Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.val, e.inverse_laws.1,
      Morita.id_cohomComp, ← F.underlying.mapCohomology_mul, ← F.underlying.mapCohomology_mul,
      Representation.push_map, Representation.push_map, Representation.push_map, a.tensor]

end Annulus.SimpleObjects

namespace AnnularWords.AnnularModelAt
open Annulus.SimpleObjects
variable {R : PhasedCategories} {b : CylinderOps} {m : Models} {h : PhaseMode}
  (k : AnnularModelAt R b m h)

abbrev binary (R : PhasedCategories) (b : CylinderOps) (m : Models) (h : PhaseMode) :
    Morita.BundledCategory.Binary (SurfaceCategory R h m.annulus) (SurfaceCategory R h m.annulus)
      (SurfaceCategory R h m.annulus) :=
  ⟨_, R.binaryOp (stackingOperation b m.annulus h)⟩

def tensorComparison : TensorCompatibility k.representation (binary R b m h) where
  pair := k.tensorIso.app
  tensor x y u v := by
    change k.matrices.map (k.tensorIso.tensorHom u v) =
      RepresentationTheory.Algebraic.wordReindexedKron (k.matrices.map u) (k.matrices.map v)
    apply Matrix.ext
    intro i j
    obtain ⟨⟨_, _⟩, rfl⟩ := (RepresentationTheory.Algebraic.appendEquiv x y).surjective i
    obtain ⟨⟨_, _⟩, rfl⟩ := (RepresentationTheory.Algebraic.appendEquiv x y).surjective j
    rw [RepresentationTheory.Algebraic.appendEquiv_apply,
        RepresentationTheory.Algebraic.appendEquiv_apply,
        RepresentationTheory.Algebraic.wordReindexedKron_apply, k.matrices.map_tensor]

lemma tensor_on_simples (H : Morita.PerfectHulls)
    (B : Morita.BundledCategory.Binary (annulusHull H R m h).category
      (annulusHull H R m h).category (annulusHull H R m h).category)
    (a : Across (annulusHull H R m h).inclusionFunctor (binary R b m h) B) :
    TensorDecomposition (k.simpleSystem H) B := by
  have A : TensorCompatibility (k.representationHull H) B := by
    unfold representationHull
    exact k.tensorComparison.push (annulusHull H R m h).inclusionFunctor
      (annulusHull H R m h).fullyFaithful B a
  exact A.tensorDecomposition (k.realizes_simples H)

end AnnularWords.AnnularModelAt

end

end OAI.Geometry.ExoticSphere
