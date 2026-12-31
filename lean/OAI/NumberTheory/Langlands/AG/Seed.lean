module

public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Spaces built with charts integrally closed in an ambient field -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

namespace Seed

variable {k : Type} [CommRing k] {X U Y Z : Space k}
  {A B K : CommAlgCat.{0} k}

def IC (φ : A ⟶ K) : Prop :=
  letI := φ.hom.toRingHom.toAlgebra
  IsIntegrallyClosedIn A K

lemma IC.dense {φ : A ⟶ K} (h : IC φ) :
    DenseRange (point (X := Spec A) φ) := by
  let := φ.hom.toRingHom.toAlgebra
  have hi : Function.Injective φ.hom := (isIntegrallyClosedIn_iff.mp h).1
  rw [show point (X := Spec A) φ = (ptSpec A).symm ∘ primeMap φ from
    funext fun p => (ptSpec A).injective ((ptSpec_point ..).trans
      ((ptSpec A).apply_symm_apply _).symm)]
  refine (ptSpec A).symm.surjective.denseRange.comp (f := primeMap φ) ?_ (ptSpec A).symm.continuous
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.ker_eq_bot_iff_eq_zero φ.hom.toRingHom).mpr (fun _ hx => hi (hx.trans (map_zero _).symm))]
  exact bot_le

lemma IC.normal {φ : A ⟶ K} (h : IC φ) (hK : IsField K) : NormalP (Spec A) := by
  let := φ.hom.toRingHom.toAlgebra
  let := hK.toField
  have : IsIntegrallyClosedIn A K := h
  have hi := (isIntegrallyClosedIn_iff.mp this).1
  have := hi.isDomain _
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn A K
  exact .spec _

lemma IC.retract {f : A ⟶ B} (hf : f.hom.toRingHom.IsIntegral)
    (ψ : B ⟶ K) (h : IC (f ≫ ψ)) :
    ∃ r, f ≫ r = 𝟙 _ ∧ r ≫ f ≫ ψ = ψ := by
  let := f.hom.toRingHom.toAlgebra
  let := ψ.hom.toRingHom.toAlgebra
  let := (f ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ => (f.hom.commutes _).symm
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp hf
  have : IsIntegrallyClosedIn A K := h
  let r : B →ₐ[A] A := IsIntegralClosure.lift A A K
  refine ⟨CommAlgCat.ofHom (r.restrictScalars k), ?_, ?_⟩
  · ext x; exact r.commutes x
  · ext x; exact IsIntegralClosure.algebraMap_lift A A K x

lemma IC.away {s : A} {ψ : _ ⟶ K} (h : IC (toAway s ≫ ψ)) : IC ψ := by
  let B := Localization.Away s
  let : Algebra B K := ψ.hom.toRingHom.toAlgebra
  let := (toAway s ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hi, hc⟩ := isIntegrallyClosedIn_iff.mp h
  refine (isIntegrallyClosedIn_iff (R := B) (A := K)).mpr ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (Submonoid.powers s) x
    change x * algebraMap A B b.val = algebraMap A B a at e
    obtain rfl : a = 0 := hi (by
      rw [map_zero, IsScalarTower.algebraMap_apply _ B, ← e, map_mul, hx, zero_mul])
    exact (IsLocalization.map_units B b).mul_right_cancel (by rw [e, map_zero, zero_mul])
  · intro x hx
    obtain ⟨b, hb⟩ := hx.exists_multiple_integral_of_isLocalization (Submonoid.powers s) x
    obtain ⟨a, ha⟩ := hc hb
    change algebraMap A K a = b.val • x at ha
    refine ⟨IsLocalization.mk' B a b,
      ((IsLocalization.map_units B b).map (algebraMap B K)).mul_left_cancel ?_⟩
    rw [← map_mul, IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ha, Algebra.smul_def]

/-- Has enough good charts. -/
def Seeds (x : X K) : Prop :=
  ∀ p : X.Pt, ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X) (φ : A ⟶ K),
    OpenImm a ∧ p ∈ Set.range (ptMap a) ∧ a.app φ = x ∧ IC φ

lemma IC.seeds {φ : A ⟶ K} (h : IC φ) : Seeds (X := Spec A) φ :=
  fun p => ⟨_, 𝟙 _, φ, .of_isIso _, ⟨p, ptMap_id ..⟩, rfl, h⟩

namespace Seeds

open Langlands

variable {x : X K}

lemma dense (h : Seeds x) : DenseRange (point x) := by
  intro p
  obtain ⟨_, a, φ, -, ⟨q, rfl⟩, rfl, hc⟩ := h p
  have hm : Set.MapsTo (ptMap a) (Set.range (point (X := Spec _) φ)) (Set.range (point (a.app φ))) :=
    by rintro _ ⟨r, rfl⟩; exact ⟨_, (ptMap_point _ _ r).symm⟩
  exact hm.closure (continuous_ptMap a) (hc.dense q)

lemma normal (h : Seeds x) (hK : IsField K) : NormalP X := by
  refine .local_of fun p => ?_
  obtain ⟨_, a, φ, ha, hp, -, hc⟩ := h p
  exact ⟨_, a, ha.etale, hp, hc.normal hK⟩

lemma unique (h : Seeds x) (hK : IsField K)
    {f : Y ⟶ Z} (hf : IntegralMap f)
    {i j : X ⟶ Y} (e : i ≫ f = j ≫ f) (he : i.app x = j.app x) : i = j := by
  apply hf.affine.separated.ext_dense (h.normal hK).reduced e (ofPoint x)
  · rw [show ptMap (ofPoint x) = point x ∘ ptSpec K from funext (ptMap_ofPoint _)]
    simpa [DenseRange, Set.range_comp, (ptSpec K).surjective.range_eq] using h.dense
  · rw [ofPoint_comp, ofPoint_comp, he]

lemma open_lift (hK : IsField K) (hd : DenseRange (point x))
    {i : U ⟶ X} (hi : OpenImm i) (p : U.Pt) : ∃ u, i.app u = x := by
  let := hK.toField
  obtain ⟨q, hq⟩ := hd.exists_mem_open hi.isOpenMap.isOpen_range ⟨_, p, rfl⟩
  exact hi.exists_lift_localRing x (by rwa [Subsingleton.elim (IsLocalRing.closedPoint K) q])

lemma openImm (hK : IsField K) {i : U ⟶ X} (hi : OpenImm i)
    {u : U K} (h : Seeds (i.app u)) : Seeds u := by
  intro p
  obtain ⟨A, a, φ, ha, ⟨q, hq⟩, e, hc⟩ := h (ptMap i p)
  have : point (a.app (𝟙 A)) (ptSpec A q) = ptMap i p := by
    rw [← ptMap_ofPoint, ofPoint_app_id, hq]
  obtain ⟨s, hs, b, hb⟩ := (hi.near ⟨p, this.symm⟩).exists_away
  have fac : ofPoint b ≫ i = Spec.map (toAway s) ≫ a := by
    rw [ofPoint_comp, hb, ofPoint_map, ofPoint_app_id]
  obtain ⟨r, hr⟩ : q ∈ Set.range (ptMap (Spec.map (toAway s))) := by
    rwa [range_ptMap_Spec_map, range_primeMap_toAway, Set.mem_preimage]
  have := hi.mono
  have hb' : OpenImm (ofPoint b) := .of_comp (g := i)
    (fac.symm ▸ (openImm_toAway s).comp ha)
  obtain ⟨ψ, hψ⟩ := open_lift hK hc.dense (openImm_toAway s) r
  refine ⟨_, _, ψ, hb', ⟨r, hi.injective ?_⟩, app_injective i ?_, .away (s := s) (by rw [← hψ] at hc; exact hc)⟩
  · rwa [← ptMap_comp, fac, ptMap_comp, hr]
  · rwa [← comp_app, fac, comp_app, hψ]

lemma lift (h : Seeds x) (hK : IsField K) {f : Y ⟶ Z} (hf : IntegralMap f)
    (y : Y K) (g : X ⟶ Z) (he : f.app y = g.app x) :
    ∃ i : X ⟶ Y, i ≫ f = g ∧ i.app x = y := by
  choose A a φ ha hp e hc using h
  have hcov : FpqcJoint a := .of_flat_lfp (fun i => (ha i).etale.smooth.flat)
    (fun i => (ha i).etale.smooth.locallyFinitePresentation) (fun p => ⟨p, hp p⟩)
  have lift (i) : ∃ b, b ≫ f = a i ≫ g ∧ b.app (φ i) = y := by
    obtain ⟨B, ψ, j, sq⟩ := hf.affine.exists_sq (a i ≫ g)
    obtain ⟨u, hu, hu'⟩ := sq.exists_app y (φ i) (by erw [comp_app, he, e])
    change ψ ≫ u = φ i at hu'
    obtain ⟨r, hr, hr'⟩ := IC.retract (hf.ring sq) u (hu'.symm ▸ hc i)
    exact ⟨Spec.map r ≫ j, by rw [Category.assoc, sq.w, ← Category.assoc, ← Spec.map_comp,
      hr, Spec.map_id, Category.id_comp], by erw [comp_app, ← hu']; exact (congrArg j.app hr').trans hu⟩
  choose b fac eq using lift
  obtain ⟨t, ht, ht'⟩ := hf.affine.representable.relFpqc.exists_desc hcov b fac (by
    intro i j
    let u : pb (a i) (a j) K := ⟨(φ i, φ j), (e i).trans (e j).symm⟩
    have hs : Seeds u := (hc i).seeds.openImm hK ((ha j).pb_fst (a i)) (u := u)
    refine hs.unique hK hf ?_ ((eq i).trans (eq j).symm)
    rw [Category.assoc, fac, Category.assoc, fac, ← Category.assoc, (pb.isPullback ..).w,
      Category.assoc])
  let := hK.toField
  let i := point x ⊥
  exact ⟨t, ht, by erw [← e i, ← comp_app, ht', eq]⟩

lemma exists_affine (φ : A ⟶ K) :
    ∃ (B : CommAlgCat.{0} k) (g : A ⟶ B) (ψ : B ⟶ K),
      IntegralMap (Spec.map g) ∧ IC ψ ∧ g ≫ ψ = φ := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A K := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  let B := integralClosure A K
  refine ⟨CommAlgCat.of k B, CommAlgCat.ofHom (IsScalarTower.toAlgHom ..),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom ..), (integralMap_spec _).mpr ?_, ?_, rfl⟩
  · exact fun b => integralClosure.isIntegral b
  · exact inferInstanceAs (IsIntegrallyClosedIn B K)

lemma ic {φ : A ⟶ K} (h : Seeds (X := Spec A) φ) (hK : IsField K) : IC φ := by
  obtain ⟨B, g, ψ, hg, hψ, rfl⟩ := exists_affine φ
  obtain ⟨i, e, he⟩ := h.lift hK hg ψ (𝟙 _) rfl
  let r : B ⟶ A := i.app (𝟙 A)
  have hr : g ≫ r = 𝟙 _ := congrArg (·.app (𝟙 A)) e
  have : Spec.map r = i := ofPoint_app_id i
  rw [← this] at he
  change r ≫ g ≫ ψ = ψ at he
  let := g.hom.toRingHom.toAlgebra
  let := ψ.hom.toRingHom.toAlgebra
  let := (g ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun x => rfl
  obtain ⟨hi, hc⟩ := isIntegrallyClosedIn_iff.mp hψ
  refine isIntegrallyClosedIn_iff.mpr ⟨?_, ?_⟩
  · have hri : Function.LeftInverse r.hom g.hom := fun x => congrArg (·.hom x) hr
    exact hi.comp hri.injective
  · intro x hx
    obtain ⟨b, hb⟩ := hc hx.tower_top
    exact ⟨r.hom b, (congrArg (·.hom b) he).trans hb⟩

lemma normalIn (h : Seeds x) (hK : IsField K) : NormalIn x where
  normal := h.normal hK
  dense := h.dense
  closed {A y} hy φ e := by
    apply ic _ hK
    apply openImm hK (i := ofPoint y) hy
    exact (e.symm ▸ h : Seeds (X.map φ y))

end Seeds

end Seed
end OAI.NumberTheory.Langlands.AG
