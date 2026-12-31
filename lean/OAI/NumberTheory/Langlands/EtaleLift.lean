module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.AIC
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Lifting points over strictly local rings
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open AlgebraicGeometry.Langlands.EtaleTheory IsLocalRing _root_.CategoryTheory Space

lemma _root_.OAI.NumberTheory.Langlands.VClosed.strictLocal {R : Type} [CommRing R] [IsLocalRing R]
    (h : VClosed R) : StrictLocal R :=
  StrictLocal.of_hasRoots fun p hp hn =>
    h.root p hp (Polynomial.natDegree_pos_iff_degree_pos.mp hn).ne'

section

variable {k : Type} [CommRing k] {U X Y : Space k}
variable {f : X ⟶ Y} {A B K : CommAlgCat.{0} k}

lemma Locally.etale_injective_local (h : Etale f)
    [IsLocalRing A] [IsLocalRing K] (π : A ⟶ K) [IsLocalHom π.hom.toRingHom]
    {x y : X A} (he : f.app x = f.app y) (he' : X.map π x = X.map π y) : x = y := by
  let z : (pb f f) A := ⟨(x, y), he⟩
  have d : (diagonal f).app (X.map π x) = (pb f f).map π z :=
    Subtype.ext (Prod.ext rfl he')
  have hz : point z (closedPoint A) ∈ Set.range (ptMap (diagonal f)) := by
    refine ⟨point (X.map π x) (closedPoint K), ?_⟩
    have : primeMap π (closedPoint K) = closedPoint A :=
      comap_closedPoint π.hom.toRingHom
    rw [ptMap_point, d, point_map, this]
  obtain ⟨w, hw⟩ := h.etale_diag.exists_lift_localRing z hz
  have : ((w, w) : X A × X A) = (x, y) := congrArg Subtype.val hw
  exact (Prod.mk.inj this).1.symm.trans (Prod.mk.inj this).2

variable [IsLocalRing A] [StrictLocal A]

private lemma lift_algebra (φ : A ⟶ B) (het : φ.hom.toRingHom.Etale)
    (hK : IsField K) (π : A ⟶ K) [hl : IsLocalHom π.hom.toRingHom]
    (x : B ⟶ K) (he : φ ≫ x = π) :
    ∃ s : B ⟶ A, φ ≫ s = 𝟙 _ ∧ s ≫ π = x := by
  let := hK.toField
  let := φ.hom.toAlgebra
  let := π.hom.toAlgebra
  have : IsLocalHom (algebraMap A K) := hl
  have : IsScalarTower k A B :=
    .of_algebraMap_eq fun a => (φ.hom.commutes a).symm
  have : Algebra.Etale A B := het
  let x' : B →ₐ[A] K :=
    ⟨x.hom.toRingHom, fun a => CategoryTheory.congr_fun he a⟩
  obtain ⟨s, hs⟩ := StrictLocal.lift_etale x'
  refine ⟨CommAlgCat.ofHom (s.restrictScalars k), ?_, ?_⟩
  · ext a
    exact s.commutes a
  · ext b
    exact hs b

lemma Locally.etaleLift (h : Etale f)
    (hK : IsField K) (π : A ⟶ K) [IsLocalHom π.hom.toRingHom]
    (x : X K) (y : Y A) (he : f.app x = Y.map π y) :
    ∃! z, f.app z = y ∧ X.map π z = x := by
  let := hK.toField
  apply existsUnique_of_exists_of_unique
  swap
  · intro x₁ x₂ h₁ h₂
    exact h.etale_injective_local π (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  let g := ofPoint y
  let u : (pb f g) K := ⟨(x, π), he⟩
  have : IsScheme (pb f g) := h.representable (pb.isPullback ..)
  obtain ⟨B, v, hv, p, hp⟩ := IsScheme.exists_chart (point u (closedPoint K))
  have him : OpenImm (ofPoint v) := hv
  obtain ⟨t, ht⟩ := him.exists_lift_localRing u
    ⟨(ptSpec B).symm p, by rw [ptMap_ofPoint, Homeomorph.apply_symm_apply]; exact hp⟩
  have het : v.val.2.hom.toRingHom.Etale := h.charts.test g v hv
  obtain ⟨s, hs, ht'⟩ := lift_algebra _ het hK π t
    (congrArg (fun z => (Subtype.val z).2) ht)
  refine ⟨X.map s v.val.1, ?_, ?_⟩
  · rw [f.naturality, v.property]
    show Y.map s (Y.map v.val.2 y) = _
    erw [← Y.map_comp, hs, Y.map_id]
  · rw [← X.map_comp, ht']
    exact congrArg (fun z => (Subtype.val z).1) ht

lemma FpqcSheaf.injective_field [FpqcSheaf X] (hK : IsField K) [Nontrivial B]
    (φ : K ⟶ B) : Function.Injective (X.map φ) := by
  let := hK.toField
  let := φ.hom.toAlgebra
  let c : FlatCover K := {
    I := Unit
    B _ := B
    f _ := φ
    flat _ := inferInstanceAs (Module.Flat K B)
    cover p := ⟨(), Classical.ofNonempty, Subsingleton.elim ..⟩ }
  intro x y he
  exact FpqcSheaf.eq ⟨c, fun _ _ ψ => by
    dsimp only
    rw [X.map_comp, X.map_comp]
    exact congrArg (X.map ψ) he⟩

lemma etaleLift_of_atlas [FpqcSheaf X] {a : U ⟶ X}
    (ha : Etale a) (surj : Function.Surjective (ptMap a))
    (het : Etale (a ≫ f))
    (hK : IsField K) (π : A ⟶ K) [IsLocalHom π.hom.toRingHom]
    (x : X K) (y : Y A) (he : f.app x = Y.map π y) :
    ∃! z, f.app z = y ∧ X.map π z = x := by
  let := hK.toField
  obtain ⟨p, hp⟩ := surj (point x ⊥)
  cases p with
  | point _ w r =>
    rw [ptMap_point, point_eq_iff_field] at hp
    obtain ⟨L, _, _, φ, ψ, _, _, e⟩ := hp
    have : IsLocalHom (π ≫ ψ).hom.toRingHom := by
      change IsLocalHom (ψ.hom.toRingHom.comp π.hom.toRingHom)
      infer_instance
    let u := U.map φ w
    have eu : a.app u = X.map ψ x := (a.naturality ..).trans e
    have hL : IsField (CommAlgCat.of k L) := Field.toIsField L
    obtain ⟨v, ⟨hv, hvu⟩, huv⟩ := het.etaleLift hL (π ≫ ψ) u y (by
      show f.app (a.app u) = _
      rw [eu, f.naturality, he, Y.map_comp])
    refine ⟨a.app v, ⟨hv, FpqcSheaf.injective_field hK ψ ?_⟩, ?_⟩
    · rw [← X.map_comp, ← a.naturality, hvu, eu]
    · rintro z ⟨hz, hzx⟩
      obtain ⟨v', ⟨hv', hvu'⟩, -⟩ := ha.etaleLift hL (π ≫ ψ) u z
        (by rw [eu, X.map_comp, hzx])
      obtain rfl := huv v' ⟨(congrArg f.app hv').trans hz, hvu'⟩
      exact hv'.symm

end

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

lemma Charted.etaleLift (hX : Charted X)
    (h : ∀ {U} (a : U ⟶ X), PQPChart a → Etale (a ≫ f))
    {A K : CommAlgCat.{0} k} [IsLocalRing A] [StrictLocal A]
    (hK : IsField K) (π : A ⟶ K) [IsLocalHom π.hom.toRingHom]
    (x : X K) (y : Y A) (he : f.app x = Y.map π y) :
    ∃! z, f.app z = y ∧ X.map π z = x := by
  have := hX.fpqcSheaf
  obtain ⟨U, a, ha, surj⟩ := hX.atlas
  exact etaleLift_of_atlas ha.etale surj (h a ha) hK π x y he

end OAI.NumberTheory.Langlands.AG
