module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Character
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerRoot
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.Classifier

variable {S T V : Scheme.{0}} {n : ℕ}

lemma root_ext (j : V ⟶ T) [Surjective j] (hn : n ≠ 0) (un : IsUnit (n : Γ(T, ⊤)))
    (c d : Γ(T, ⊤)) (pc : c ^ n = 1) (pd : d ^ n = 1) (e : j.appTop c = j.appTop d) :
    c = d := by
  have uc : IsUnit c := (isUnit_pow_iff hn).mp (by rw [pc]; exact isUnit_one)
  apply TopCat.Presheaf.section_ext T.sheaf
  intro x _
  obtain ⟨y,rfl⟩ := j.surjective x
  apply KummerRoot.eq_of_pow_eq_of_map_eq (n := n) (j.stalkMap y).hom
  · simpa using un.map (T.presheaf.germ ⊤ (j y) trivial).hom
  · exact uc.map _
  · erw [← map_pow, ← map_pow, pc,pd]
  · erw [j.germ_stalkMap_apply,j.germ_stalkMap_apply]
    exact congrArg _ e

variable {K : AGp S} (C : Classifier K)

lemma separate [IsAffine T] [IsAffine V]
    (kill : n • 𝟙 K = 0) (hn : n ≠ 0) (un : IsUnit (n : Γ(S, ⊤)))
    (j : V ⟶ T) [Surjective j] (x y : T ⟶ C.X)
    (p : x ≫ C.π = y ≫ C.π) (e : j ≫ x = j ≫ y) :
    x = y := by
  generalize hu : y ≫ C.π = u at p
  let a := K.cart u
  obtain ⟨c,hc,rfl⟩ := C.surj a _ p
  obtain ⟨d,hd,rfl⟩ := C.surj a _ hu
  let H := K.baseChange u
  have k : n • 𝟙 H = 0 := by
    have l := map_nsmul (a.liftHom a) n (𝟙 K)
    rw [kill, map_zero] at l
    simpa using l.symm
  let b := H.cart j
  have : Surjective b.alg.hom :=
    MorphismProperty.of_isPullback b.alg.pb.flip inferInstance
  have : c = d := root_ext b.alg.hom hn
    (by simpa using un.map (H.alg.π ≫ u).appTop.hom) _ _ (hc.pow k) (hd.pow k)
    (C.inj (b.comp a) (h := hc.base b) (k := hd.base b) (by
      rw [← C.natural a _ j rfl b rfl (h := hc) rfl,
        ← C.natural a _ j rfl b rfl (h := hd) rfl]
      exact e))
  subst d; rfl

lemma tangent (kill : n • 𝟙 K = 0) (hn : n ≠ 0) (un : IsUnit (n : Γ(S, ⊤)))
    {k : Type} [Field k] (x : C.X.pt k) :
    Subsingleton (C.π.Tangent x) where
  allEq a b := by
    have : Module.Finite k (DualNumber k) := inferInstanceAs (Module.Finite k (k × k))
    have : IsScalarTower k (DualNumber k) (DualNumber k) :=
      ⟨fun r x y => by
        apply TrivSqZeroExt.ext
        · change (r * x.fst) * y.fst = r * (x.fst * y.fst)
          exact mul_assoc _ _ _
        · change (r * x.fst) * y.snd + (r * x.snd) * y.fst =
            r * (x.fst * y.snd + x.snd * y.fst)
          simp only [mul_add, mul_assoc]⟩
    have := IsArtinianRing.of_finite k (DualNumber k)
    have : Subsingleton (Sp (DualNumber k)) := inferInstanceAs (Subsingleton (PrimeSpectrum _))
    have : Surjective (Sp.map (DualNumber.red k)) := ⟨fun _ => ⟨default,Subsingleton.elim ..⟩⟩
    exact Scheme.Hom.Tangent.dualPt_injective (Scheme.pt.ext
      (C.separate kill hn un (Sp.map (DualNumber.red k)) _ _
        (congrArg Scheme.pt.hom (a.pt_dualPt.trans b.pt_dualPt.symm))
        (congrArg Scheme.pt.hom (a.map_red_dualPt.trans b.map_red_dualPt.symm))))

public lemma unram [LocallyOfFinitePresentation C.π]
    (kill : n • 𝟙 K = 0) (hn : n ≠ 0) (un : IsUnit (n : Γ(S, ⊤))) :
    FormallyUnramified C.π := by
  rw [Scheme.Hom.formallyUnramified_iff_forall_mapOs]
  intro x
  rw [← show (C.X.ptRes x).support = x by simp,
    Scheme.Hom.formallyUnramified_iff_subsingleton_tangent _ (C.π.fpAt _).essFiniteType]
  exact C.tangent kill hn un _

end OAI.NumberTheory.Transcendence.AGp.Classifier
