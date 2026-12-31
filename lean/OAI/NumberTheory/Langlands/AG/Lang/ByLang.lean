module

public import OAI.NumberTheory.Langlands.AG.Lang
import Mathlib.Algebra.Field.ZMod
import OAI.NumberTheory.Langlands.AG.PerfectionBasic
import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Lang

The Lang map is finite étale surjective: étale because f rounds modulo
square-zero; image clopen since even over an auxiliary base its translates
are étale (apply this to the closed locus outside the image); then finite by
descent from the identity fiber. We use it also for GL over Fp with its
Frobenius, and transport a finite étale cover across scalars. Closes both
API classes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Lang

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y G : Space k}
variable {A B : CommAlgCat.{0} k}


open scoped Ideal.Quotient

abbrev reduce (I : Ideal A) : A ⟶ CommAlgCat.of k (A ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)

def Lifts (f : X ⟶ Y) : Prop :=
  ∀ (A : CommAlgCat.{0} k) (I : Ideal A), I^2 = ⊥ → ∀ y x, f.app x = Y.map (reduce I) y →
    ∃! z, X.map (reduce I) z = x ∧ f.app z = y

lemma spec {R S : CommAlgCat.{0} k} (φ : R ⟶ S)
    (hp : LocallyFinitePresentation (Spec.map φ)) (hl : Lifts (Spec.map φ)) :
    Etale (Spec.map φ) := by
  let := φ.hom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq' (by ext; exact (φ.hom.commutes _).symm)
  apply locally_spec.mpr
  change Algebra.Etale R S
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, hp.spec⟩
  intro B _ _ I hI
  let := Algebra.compHom B (algebraMap k R)
  have : IsScalarTower k R B := .of_algebraMap_eq' rfl
  let y : R ⟶ CommAlgCat.of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R B)
  replace hl := hl _ I hI y
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ := hl (CommAlgCat.ofHom (x.restrictScalars k))
    (ConcreteCategory.hom_ext _ _ (fun r => x.commutes r))
  change S ⟶ CommAlgCat.of k B at z
  refine ⟨⟨z.hom.toRingHom, ConcreteCategory.congr_hom hz'⟩,
    AlgHom.ext (ConcreteCategory.congr_hom hz), fun z' hz' => ?_⟩
  dsimp only at hz'
  have c := DFunLike.congr_fun hz'
  exact AlgHom.ext (ConcreteCategory.congr_hom
    (he (CommAlgCat.ofHom (z'.restrictScalars k)) ⟨ConcreteCategory.hom_ext _ _
      c, ConcreteCategory.hom_ext _ _ z'.commutes⟩))

lemma Lifts.iso {f : X ⟶ Y} (hl : Lifts f) {U V : Space k} (e : U ≅ X) (j : V ≅ Y) :
    Lifts (e.hom ≫ f ≫ j.inv) := by
  intro A I hI y x h
  simp only [comp_app] at *
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ := hl A I hI (j.hom.app y) (e.hom.app x)
    (by rw [← j.hom.naturality, ← h, hom_inv_app])
  refine ⟨e.inv.app z, ⟨by rw [← e.inv.naturality, hz, inv_hom_app],
    by rw [hom_inv_app, hz', inv_hom_app]⟩, ?_⟩
  rintro a ⟨ha, rfl⟩
  rw [← he (e.hom.app a) ⟨by rw [← e.hom.naturality, ha], (hom_inv_app ..).symm⟩, inv_hom_app]

lemma Lifts.etale {f : X ⟶ Y} (hl : Lifts f) (hp : LocallyFinitePresentation f)
    (ha : IsAffine X) (hb : IsAffine Y) : Etale f := by
  obtain ⟨S, e⟩ := ha
  obtain ⟨R, j⟩ := hb
  obtain ⟨e⟩ := e
  obtain ⟨j⟩ := j
  have ht : Etale (e.hom ≫ f ≫ j.inv) := by
    obtain ⟨φ, h⟩ : ∃ φ, Spec.map φ = e.hom ≫ f ≫ j.inv :=
      ⟨_, ofPoint_app_id _⟩
    rw [← h]
    apply spec
    · rw [h]; exact ((OpenImm.of_isIso _).locally _).comp (hp.comp ((OpenImm.of_isIso _).locally _))
    · rw [h]; exact hl.iso e j
  simpa using (OpenImm.of_isIso e.inv).etale.comp (ht.comp (OpenImm.of_isIso j.hom).etale)

lemma loc {P : RingProperty} [LocalRingProperty P] (e : Spec A ≅ X) :
    Locally P (toPt X) ↔ P (algebraMap k A) := by
  change _ ↔ P.holds (fromBase A)
  rw [← locally_spec]
  constructor
  · intro h
    convert (((OpenImm.of_isIso e.hom).locally P).comp h).comp
      ((OpenImm.of_isIso (ptIso k).hom).locally P)
    apply ext_spec
    exact (fromBase_unique _).symm.trans (fromBase_unique _)
  · intro h
    convert ((OpenImm.of_isIso e.inv).locally P).comp
      (h.comp ((OpenImm.of_isIso (ptIso k).inv).locally P))
    rfl

lemma lift (ha : IsAffine X) (hs : Smooth (toPt X)) (I : Ideal A) (hI : I^2 = ⊥) :
    Function.Surjective (X.map (reduce I)) := by
  obtain ⟨R, ⟨e⟩⟩ := ha
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.mp ((loc e).mp hs)
  intro x
  obtain ⟨φ, he⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩
    (show R ⟶ CommAlgCat.of k (A ⧸ I) from e.inv.app x).hom
  refine ⟨e.hom.app (CommAlgCat.ofHom φ), ?_⟩
  have h : CommAlgCat.ofHom φ ≫ reduce I = e.inv.app x :=
    ConcreteCategory.hom_ext _ _ (by exact DFunLike.congr_fun he)
  erw [← e.hom.naturality, Spec_map, h, hom_inv_app]

open Gr

variable [Gr G] {f : G ⟶ G}

structure Good (f : G ⟶ G) : Prop where
  aff : IsAffine G
  sm : Smooth (toPt G)
  hom : Gr.IsHom f
  rounds : Rounds f

lemma Good.factor (h : Good f) (I : Ideal A) (hI : I^2 = ⊥)
    (b y : G A) (x) (w : (f.app x)⁻¹ * (G.map (reduce I) b * x) = G.map (reduce I) y) :
    ∃! z, G.map (reduce I) z = x ∧ (f.app z)⁻¹ * (b * z) = y := by
  obtain ⟨a, rfl⟩ := lift h.aff h.sm I hI x
  have he := h.rounds (reduce I) (Ideal.Quotient.mk_surjective)
    (show RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥ by simpa)
  let z := b⁻¹ * (f.app a * y)
  have hz : G.map (reduce I) z = G.map (reduce I) a := by
    dsimp only [z]
    rw [base_mul, base_inv, base_mul, ← f.naturality, ← w, mul_inv_cancel_left,
      inv_mul_cancel_left]
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [he _ _ hz, mul_inv_cancel_left, inv_mul_cancel_left]
  · rintro t ⟨ht, ht'⟩
    dsimp only [z]
    rw [← he _ _ ht, ← ht', mul_inv_cancel_left, inv_mul_cancel_left]

lemma Good.etale (h : Good f) : Etale (Gr.lang f) := by
  refine Lifts.etale ?_ (LocallyFinitePresentation.of_comp (g := toPt G)
    h.sm.locallyFinitePresentation h.sm.locallyFinitePresentation.locallyFiniteType) h.aff h.aff
  intro A I hi y x w
  simpa only [one_mul, Gr.lang] using h.factor I hi 1 y x (by rw [base_one, one_mul]; exact w)

set_option backward.isDefEq.respectTransparency.types false in
def sheet (f : G ⟶ G) (b : X ⟶ G) : X ×ₛ G ⟶ X ×ₛ G where
  app z := ⟨z.1, (f.app z.2)⁻¹ * (b.app z.1 * z.2)⟩
  naturality φ x := Prod.ext rfl (by simp [base_mul, base_inv])

lemma Good.sheet (h : Good f) (b : X ⟶ G) (ha : IsAffine X)
    (hp : LocallyFinitePresentation (toPt X)) : Etale (sheet f b) := by
  have sq := prod.isPullback X G
  have aa := IsAffine.of_pullback sq ha h.aff .pt
  have ap : LocallyFinitePresentation (toPt (X ×ₛ G)) :=
    (hp.base sq).comp h.sm.locallyFinitePresentation
  refine Lifts.etale ?_ (LocallyFinitePresentation.of_comp (g := toPt _)
    ap ap.locallyFiniteType) aa aa
  rintro A I hi ⟨x, y⟩ ⟨x', y'⟩ w
  obtain rfl : x' = X.map (reduce I) x := congrArg Prod.fst w
  obtain ⟨z, ⟨hz, hz'⟩, e⟩ := h.factor I hi (b.app x) y y' (by
    rw [← b.naturality]; exact congrArg Prod.snd w)
  refine ⟨⟨x, z⟩, ⟨Prod.ext rfl hz, Prod.ext rfl hz'⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨a, c⟩
  obtain rfl : u = x := congrArg Prod.fst c
  exact Prod.ext rfl (e _ ⟨congrArg Prod.snd a, congrArg Prod.snd c⟩)

open PrimeSpectrum in
lemma sweep (ha : IsAffine X) (hp : LocallyFinitePresentation (toPt X))
    {s : Set X.Pt} (hs : IsClosed s) :
    ∃ (B : CommAlgCat.{0} k) (b : Spec B ⟶ X),
      LocallyFinitePresentation (toPt (Spec B)) ∧ Set.range (ptMap b) = s := by
  obtain ⟨R, ⟨e⟩⟩ := ha
  let j := (ptSpec R).symm.trans (ptHomeo e)
  let I := vanishingIdeal (j ⁻¹' s)
  let B := CommAlgCat.of k (R ⧸ I)
  refine ⟨B, Spec.map (reduce I) ≫ e.hom, (loc (Iso.refl _)).mpr ?_, ?_⟩
  · have : Algebra.FinitePresentation k R :=
      RingHom.finitePresentation_algebraMap.mp ((loc e).mp hp)
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp (inferInstanceAs (Algebra.FiniteType k (R ⧸ I))))
  · rw [← (ptSpec B).symm.surjective.range_comp]
    have h : Set.range (primeMap (reduce I)) = j ⁻¹' s := by
      change Set.range (comap (Ideal.Quotient.mk I)) = _
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker, zeroLocus_vanishingIdeal_eq_closure,
        (hs.preimage j.continuous).closure_eq]
    rw [show ptMap (Spec.map (reduce I) ≫ e.hom) ∘ (ptSpec B).symm = j ∘ _ from
      funext fun _ => by rw [Function.comp_apply, ptMap_comp, ptMap_ptSpec_symm]; rfl,
      Set.range_comp, h]
    exact Set.image_preimage_eq _ j.surjective

lemma shift (h : Gr.IsHom f) (x y b : G A) :
    (lang f).app (x * y⁻¹) = b ↔ (lang f).app x = (f.app y)⁻¹ * (b * y) := by
  rw [eq_inv_mul_iff_mul_eq]
  simp [lang, h.mul, h.inv, ← mul_assoc, mul_inv_eq_iff_eq_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma other (h : Gr.IsHom f) (b : X ⟶ G)
    (hb : Set.range (ptMap b) = (Set.range (ptMap (lang f)))ᶜ) :
    Set.range (ptMap (sheet f b ≫ prod.snd)) = (Set.range (ptMap (lang f)))ᶜ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩ ⟨q, eq⟩
    obtain ⟨z, -⟩ := (pb.isPullback ..).exists_pt _ _ eq
    cases z with | point A v i =>
    obtain ⟨⟨x, t, y⟩, he⟩ := v
    have hn : ptMap b (point t i) ∈ (Set.range (ptMap (lang f)))ᶜ := hb.subset ⟨_, rfl⟩
    apply hn
    exact ⟨point (x * y⁻¹) i, by rw [ptMap_point, ptMap_point, (shift h _ _ (b.app t)).mpr he]⟩
  · rw [← hb]
    rintro _ ⟨p, rfl⟩
    cases p with | point A x i =>
    refine ⟨point (X := X ×ₛ G) (x, 1) i, ?_⟩
    simp [sheet, h.one]

lemma Good.surj (h : Good f) [PreconnectedSpace G.Pt] :
    Function.Surjective (ptMap (lang f)) := by
  have e := h.etale.smooth
  have ho := (e.flat.isOpenMap e.locallyFinitePresentation).isOpen_range
  obtain ⟨B, b, hp, hb⟩ := sweep h.aff h.sm.locallyFinitePresentation ho.isClosed_compl
  have hc : IsClosed (Set.range (ptMap (lang f))) := by
    rw [← isOpen_compl_iff, ← other h.hom b hb]
    have flat : Flat (toPt (Spec B)) :=
      (loc (Iso.refl _)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have s := (h.sheet b (.spec _) hp).smooth
    have q := prod.isPullback (Spec B) G
    exact ((s.flat.comp (flat.base q)).isOpenMap
      (s.locallyFinitePresentation.comp (hp.base q))).isOpen_range
  let p : G.Pt := point (1 : G (baseAlg k)) ⟨⊥, Ideal.isPrime_bot⟩
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hc, ho⟩ ⟨_, p, rfl⟩)

def unit (G : Space k) [Gr G] : pt k ⟶ G where
  app _ := 1
  naturality _ _ := (base_one ..).symm

lemma change_iff (h : IsHom f) (x y : G A) :
    (lang f).app (x * y⁻¹) = 1 ↔ (lang f).app x = (lang f).app y := by
  rw [shift h, one_mul]; rfl

set_option backward.isDefEq.respectTransparency.types false in
def changeFiber (h : IsHom f) :
    pb (lang f) (lang f) ⟶ pb (lang f) (unit G) where
  app x := ⟨(x.1.1 * x.1.2⁻¹, ()), (change_iff h _ _).mpr x.2⟩
  naturality φ x := Subtype.ext (Prod.ext (by simp [base_mul, base_inv]) rfl)

lemma sq (h : IsHom f) :
    IsPullback (changeFiber h) (pb.snd _ _) (pb.snd _ _) (toPt _) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y he he'
    have hh : x.1.1 * x.1.2⁻¹ = y.1.1 * y.1.2⁻¹ := congrArg (fun z => z.val.1) he
    rw [show x.val.2 = _ from he'] at hh
    exact Subtype.ext (Prod.ext (mul_right_cancel hh) he')
  · rintro A ⟨⟨x, _⟩, he⟩ y -
    exact ⟨⟨(x*y, y), (change_iff h _ _).mp (by rw [mul_inv_cancel_right]; exact he)⟩,
      Subtype.ext (Prod.ext (mul_inv_cancel_right ..) rfl), rfl⟩

lemma fin (ha : IsAffine X) (he : Etale (toPt X)) : FiniteMap (toPt X) := by
  obtain ⟨A, ⟨e⟩⟩ := ha
  have : Algebra.Etale k A := RingHom.etale_algebraMap.mp ((loc e).mp he)
  have h : FiniteMap (Spec.map (fromBase A)) :=
    (finiteMap_spec _).mpr (RingHom.finite_algebraMap.mpr
      (Algebra.FormallyUnramified.finite_of_free k A))
  exact ((FiniteMap.of_isIso e.inv).comp h).comp (.of_isIso (ptIso k).inv)

lemma Good.finite (h : Good f) [PreconnectedSpace G.Pt] : FiniteMap (lang f) := by
  have e := h.etale.smooth
  have hj : FpqcJoint (fun _ : Unit => lang f) :=
    .of_flat_lfp (fun _ => e.flat) (fun _ => e.locallyFinitePresentation)
      (fun p => ⟨(), h.surj p⟩)
  refine FpqcLocal.of_joint FiniteMap h.etale.representable.relFpqc hj (fun _ => ?_)
  have t := pb.isPullback (lang f) (unit G)
  have u : FiniteMap (pb.snd (lang f) (unit G)) :=
    fin (IsAffine.of_pullback t h.aff .pt h.aff) (h.etale.base t)
  exact u.base (sq h.hom)

public theorem byLang (k : Type) [Field k] : LangAPI k where
  lang f ha hs _hc hf hr :=
    let g : Good f := ⟨ha, hs, hf, hr⟩
    ⟨g.finite, g.etale, g.surj⟩


section Mat

variable (k) (n : Type) [DecidableEq n] [Fintype n]

def Mat : Space k where
  obj A := Matrix n n A
  map φ x := x.map φ.hom
  map_id _ := rfl
  map_comp _ _ _ := rfl

abbrev Poly := CommAlgCat.of k (MvPolynomial (n × n) k)

omit [DecidableEq n] [Fintype n] in
lemma mat_iso : Nonempty (Spec (Poly k n) ≅ Mat k n) := by
  let x : Mat k n (Poly k n) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have : IsIso (ofPoint x) := (Space.isIso_iff_bijective _).mpr (fun A => by
    constructor
    · intro φ ψ h
      change Matrix.map x φ.hom = Matrix.map x ψ.hom at h
      apply CommAlgCat.hom_ext
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      exact congrArg (fun z => Matrix.of.symm z i j) h
    · intro y
      change Matrix n n A at y
      refine ⟨CommAlgCat.ofHom (MvPolynomial.aeval (fun ij => y ij.1 ij.2)), ?_⟩
      exact Matrix.ext (fun i j => MvPolynomial.aeval_X _ _))
  exact ⟨asIso (ofPoint x)⟩

def Gl : Space k where
  obj A := (Matrix n n A)ˣ
  map φ x := Units.map φ.hom.toRingHom.mapMatrix.toMonoidHom x
  map_id _ := rfl
  map_comp _ _ _ := rfl

instance : Gr (Gl k n) where
  group A := inferInstanceAs (Group (Matrix n n A)ˣ)
  base_mul φ x y := (Units.map (φ.hom.toRingHom.mapMatrix (m := n)).toMonoidHom).map_mul x y

def forgetGl : Gl k n ⟶ Mat k n where
  app x := x.1
  naturality _ _ := rfl


lemma geom : IsAffine (Gl k n) ∧ Smooth (toPt (Gl k n)) ∧ PreconnectedSpace (Gl k n).Pt := by
  obtain ⟨e⟩ := mat_iso k n
  have ha : IsAffine (Mat k n) := ⟨_, ⟨e⟩⟩
  have : Mono (forgetGl k n) :=
    (Space.mono_iff_injective _).mpr fun _ _ _ he => Units.ext he
  let d {A} (x : Mat k n A) (_ : Unit) := Matrix.det x
  have nat {A B : CommAlgCat.{0} k} (φ : A ⟶ B) x i :
      d ((Mat k n).map φ x) i = φ (d x i) := (φ.hom.toRingHom.map_det _).symm
  have h {A} (x : Mat k n A) : x ∈ Set.range (forgetGl k n).app ↔ ∀ i, IsUnit (d x i) :=
    (Matrix.isUnit_iff_isUnit_det x).trans (iff_of_eq (by simp [d]))
  have o := OpenImm.of_range_units_affine _ d nat h ha
  have sm : Smooth (toPt (Mat k n)) := (loc e).mpr <|
    RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k (MvPolynomial (n × n) k) from {})
  refine ⟨IsAffine.of_range_units _ d nat h ha, o.etale.smooth.comp sm, ?_⟩
  have : PreirreducibleSpace (PrimeSpectrum (Poly k n)) :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (MvPolynomial (n × n) k)))
  have : PreirreducibleSpace (Mat k n).Pt :=
    ((ptHomeo e).symm.trans (ptSpec _)).isOpenEmbedding.preirreducibleSpace
  have := o.pt.preirreducibleSpace
  infer_instance

end Mat

variable (p : ℕ) [Fact p.Prime] (d : ℕ)
variable (n : Type) [DecidableEq n] [Fintype n]

def raised (A : CommAlgCat.{0} (ZMod p)) : A →+* A :=
  (pfrob A p)^d

lemma raised_apply {A : CommAlgCat.{0} (ZMod p)} (x : A) :
    raised p d A x = x ^ p ^ d := by
  induction d with
  | zero => simp [raised]
  | succ d ih =>
    rw [raised, pow_succ', pow_succ, pow_mul, ← ih]
    rfl

def frob : Gl (ZMod p) n ⟶ Gl (ZMod p) n where
  app {A} x := Units.map (raised p d A).mapMatrix.toMonoidHom x
  naturality {A B} φ x := Units.ext (Matrix.ext (fun i j => by
    change raised p d B (φ (x.1 i j)) = φ (raised p d A _)
    simp only [raised_apply, map_pow]))

lemma frobGood (hd : 0 < d) : Good (frob p d n) := by
  obtain ⟨ha, sm, -⟩ := geom (ZMod p) n
  refine ⟨ha, sm, ⟨fun {A} x y =>
    (Units.map ((raised p d A).mapMatrix (m := n)).toMonoidHom).map_mul x y⟩, ?_⟩
  intro A B φ _ hφ x y h
  apply Units.ext (Matrix.ext (fun i j => ?_))
  change raised p d A (x.1 i j) = raised p d A (y.1 i j)
  rw [← sub_eq_zero, ← map_sub, raised_apply]
  have mem : x.1 i j - y.1 i j ∈ RingHom.ker φ.hom :=
    RingHom.mem_ker.mpr (by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun m => m.1 i j) h)
  apply pow_eq_zero_of_le ((Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Nat.ne_zero_of_lt hd) _))
  have m := Ideal.pow_mem_pow mem 2
  rwa [hφ, Ideal.mem_bot] at m

lemma Good.solve (h : Good f) [PreconnectedSpace G.Pt] (g : G A) :
    ∃ (S : CommAlgCat.{0} k) (φ : A ⟶ S) (x : G S),
      FiniteMap (Spec.map φ) ∧ Etale (Spec.map φ) ∧ Function.Surjective (primeMap φ) ∧
      G.map φ g * f.app x = x := by
  obtain ⟨S, φ, i, t⟩ := (h.aff.affine h.aff (lang f)).exists_sq (ofPoint g⁻¹)
  let y := i.app (𝟙 _)
  refine ⟨S, φ, y⁻¹, h.finite.base t, h.etale.base t, ?_, ?_⟩
  · have hs : Function.Surjective (ptMap (Spec.map φ)) := by
      rw [← Set.range_eq_univ, t.flip.range_ptMap, Set.range_eq_univ.mpr h.surj]; rfl
    intro p
    obtain ⟨a, ha⟩ := hs ((ptSpec _).symm p)
    exact ⟨ptSpec _ a, by rw [← ptSpec_ptMap, ha, Homeomorph.apply_symm_apply]⟩
  · have he : (f.app y)⁻¹ * y = (G.map φ g)⁻¹ := by
      refine (t.w_app (𝟙 _)).trans ?_
      rw [Spec.map_app, ofPoint_app, Category.comp_id, base_inv]
    rw [h.hom.inv, ← inv_inv (G.map φ g), ← he, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one]

public theorem byMatrix : LangMatrixAPI where
  trivialize {k} _ {R n} _ _ p d _ hp hd g := by
    let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
    let A := CommAlgCat.of (ZMod p) R
    let G := Gl (ZMod p) n
    have : PreconnectedSpace G.Pt := (geom (ZMod p) n).2.2
    obtain ⟨S, φ, x, hf, he, hs, hx⟩ := (frobGood p d n hd).solve (A := A) g
    let m : R →+* S := φ.hom.toRingHom
    let := (m.comp (algebraMap k R)).toAlgebra
    let ψ : R ⟶ CommAlgCat.of k S := CommAlgCat.ofHom ⟨m, fun _ => rfl⟩
    refine ⟨_, ψ, x, (finiteMap_spec _).mpr ((finiteMap_spec φ).mp hf),
      locally_spec.mpr he.spec, ?_, ?_⟩
    · change Function.Surjective (primeMap ψ) at hs
      intro r
      obtain ⟨s, h⟩ := hs (ptSpec _ r)
      exact ⟨(ptSpec _).symm s, by rw [ptMap_ptSpec_symm, h, Homeomorph.symm_apply_apply]⟩
    · have h : g.val.map m * x.1.map (raised p d S) = x.1 := congrArg (fun m => m.1) hx
      rwa [show (raised p d S : S → S) = _ from funext (raised_apply p d)] at h

end OAI.NumberTheory.Langlands.AG.Lang
