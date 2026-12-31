module

public import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Unramified iff diagonal open (for maps locally of finite type)
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

open TensorProduct in
lemma unram_pair {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra.FiniteType R S]
    [Algebra.FormallyUnramified R S] (g h : S →ₐ[R] A) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ {B : Type} [CommRing B] (φ : A →+* B),
      (∀ x, φ (g x) = φ (h x)) ↔ φ e = 0 := by
  obtain ⟨t, ht, eq⟩ := (Ideal.isIdempotentElem_iff_of_fg _
    (KaehlerDifferential.ideal_fg R S)).mp <|
    (Ideal.cotangent_subsingleton_iff _).mp
      (inferInstanceAs (Subsingleton (KaehlerDifferential R S)))
  let f := Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)
  refine ⟨f t, ht.map _, fun {B} _ φ => ⟨fun hx => ?_, fun he x => ?_⟩⟩
  · let μ := Algebra.TensorProduct.lmul'' R (S := S)
    have H (s : S ⊗[R] S) : φ (f s) = φ (g (μ s)) := by
      induction s with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul x y => simp [μ, Algebra.TensorProduct.lmul'', f, hx]
    have ht' : μ t = 0 := by
      change t ∈ KaehlerDifferential.ideal R S
      rw [eq]
      exact Ideal.subset_span rfl
    rw [H, ht', map_zero, map_zero]
  · have H : KaehlerDifferential.ideal R S ≤ RingHom.ker (φ.comp f.toRingHom) := by
      rw [eq]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)
    have : φ (f (1 ⊗ₜ[R] x - x ⊗ₜ[R] 1)) = 0 :=
      H (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R x)
    symm
    simpa [f, sub_eq_zero] using this

variable {k : Type} [CommRing k] {X Y : Space k} {R S A : CommAlgCat.{0} k}

lemma near_pair (φ : R ⟶ S) (ft : RingHom.FiniteType φ.hom.toRingHom)
    (un : RingHom.FormallyUnramified φ.hom.toRingHom)
    (a b : S ⟶ A) (e : φ ≫ a = φ ≫ b)
    {B : CommAlgCat.{0} k} (ψ : A ⟶ B) (he : a ≫ ψ = b ≫ ψ) (q : PrimeSpectrum B) :
    Near (primeMap ψ q) (fun t => a ≫ t = b ≫ t) := by
  let := φ.hom.toRingHom.toAlgebra
  let := (φ ≫ a).hom.toRingHom.toAlgebra
  have : Algebra.FiniteType R S := ft
  have : Algebra.FormallyUnramified R S := un
  let g : S →ₐ[R] A := { a.hom.toRingHom with commutes' := fun _ => rfl }
  let h : S →ₐ[R] A :=
    { b.hom.toRingHom with commutes' := fun x => congrArg (·.hom x) e.symm }
  obtain ⟨r, hr, test⟩ := unram_pair g h
  have h0 : ψ r = 0 := (test ψ.hom.toRingHom).mp fun x => congrArg (·.hom x) he
  refine ⟨1-r, ?_, fun C t hu => ?_⟩
  · rw [mem_primeMap, map_sub, h0, map_one, sub_zero]
    exact q.isPrime.one_notMem

  · have hz : t r = 0 := hu.mul_right_cancel (by rw [zero_mul, ← map_mul, mul_sub, mul_one,
      hr.eq, sub_self, map_zero])
    ext x
    exact (test t.hom.toRingHom).mpr hz x

lemma pair_near_spec {f : X ⟶ Spec R} (ft : LocallyFiniteType f)
    (un : FormallyUnramified f) (z : pb f f A) (p : PrimeSpectrum A)
    (hit : point z p ∈ Set.range (ptMap (diagonal f))) :
    Near p (fun t => X.map t z.val.1 = X.map t z.val.2) := by
  have := ft.representable.scheme
  obtain ⟨u, hu⟩ := hit
  obtain ⟨S, c, hc, pc⟩ := IsScheme.exists_chart u
  rw [← range_ptMap_ofPoint] at pc
  have h1 : point z.val.1 p = u := (congrArg (ptMap (pb.fst f f)) hu).symm.trans (by cases u; rfl)
  have h2 : point z.val.2 p = u := (congrArg (ptMap (pb.snd f f)) hu).symm.trans (by cases u; rfl)
  have hc' : OpenImm (ofPoint c) := hc
  apply ((hc'.near (h1.symm ▸ pc)).and (hc'.near (h2.symm ▸ pc))).bind
  rintro B t q rfl ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  cases u with
  | _ x p =>
  rw [ptMap_point, ← point_map] at hu
  obtain ⟨C, ψ, _, r, rfl, _, he⟩ := (point_eq_iff ..).mp hu.symm
  have ee : X.map ψ (X.map t z.val.1) = X.map ψ (X.map t z.val.2) :=
    (congrArg (·.val.1) he).trans (congrArg (·.val.2) he).symm
  rw [← ha, ← hb, ← Hom.naturality, ← Hom.naturality] at ee
  let φ := f.app c
  have e : φ ≫ a = φ ≫ b := by
    change (Spec R).map a (f.app c) = (Spec R).map b (f.app c)
    erw [← f.naturality, ← f.naturality, ← ofPoint_app, ha, ← ofPoint_app c, hb,
      f.naturality, f.naturality, z.property]
  apply (near_pair φ (ft.chart hc (isChart_id R) rfl)
    (un.chart hc (isChart_id R) rfl) a b e ψ
    ((Space.mono_iff_injective _).mp hc'.mono _ ee) r).mono
  intro D g eq
  rw [map_comp, map_comp, ← ha, ← hb, ← Hom.naturality, ← Hom.naturality]
  exact congrArg _ eq

lemma unram_diag_spec {f : X ⟶ Spec R} (ft : LocallyFiniteType f)
    (un : FormallyUnramified f) : OpenImm (diagonal f) where
  mono := (Space.mono_iff_injective _).mpr fun _ => diagonal_injective f
  isOpen := (pt_isOpen_iff_near _).mpr fun _ z p hit =>
    (pair_near_spec ft un z p hit).mono fun t e q =>
      ⟨point (X.map t z.val.1) q, congrArg (point · q) (Subtype.ext (Prod.ext rfl e))⟩
  exists_lift_point z hit := by
    have := ft.representable.scheme
    have e : z.val.1 = z.val.2 := LocEq.eq fun p => pair_near_spec ft un z p (hit p)
    exact ⟨z.val.1, Subtype.ext (Prod.ext rfl e)⟩

variable {f : X ⟶ Y}

public lemma Locally.unram_diag (un : FormallyUnramified f)
    (ft : LocallyFiniteType f) : OpenImm (diagonal f) :=
  Diag.zariski OpenImm ft.representable.relZariski fun _ _ => .of_forall fun _ =>
    unram_diag_spec (ft.pb_snd _) (un.pb_snd _)

public lemma Locally.etale_diag (h : Etale f) : OpenImm (diagonal f) :=
  h.formallyUnramified.unram_diag h.smooth.locallyFinitePresentation.locallyFiniteType

public lemma OpenImm.diag_eq (h : OpenImm (diagonal f))
    {x y : X A} (e : f.app x = f.app y)
    {φ : A ⟶ S} (hp : Function.Surjective (primeMap φ)) (he : X.map φ x = X.map φ y) :
    x = y := by
  let z : pb f f A := ⟨(x, y), e⟩
  have hit (p) : point z p ∈ Set.range (ptMap (diagonal f)) := by
    obtain ⟨q, rfl⟩ := hp p
    rw [← point_map]
    exact ⟨point (X.map φ x) q, congrArg (point · q) (Subtype.ext (Prod.ext rfl he))⟩
  obtain ⟨t, ht⟩ := h.exists_lift_point _ hit
  exact (congrArg (·.val.1) ht.symm).trans (congrArg (·.val.2) ht)

lemma unram_of_diag {f : X ⟶ Spec R} (h : OpenImm (diagonal f))
    (x : X S) (hx : IsChart x) :
    RingHom.FormallyUnramified (show R ⟶ S from f.app x).hom.toRingHom := by
  let φ : R ⟶ S := f.app x
  let := φ.hom.toRingHom.toAlgebra
  change Algebra.FormallyUnramified R S
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI a b e
  let := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  let A : CommAlgCat k := CommAlgCat.of k B
  let ψ : A ⟶ CommAlgCat.of k (B ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  have nil : I ≤ nilradical B := by
    intro t ht
    refine ⟨2, ?_⟩
    exact show t^2 ∈ (⊥ : Ideal B) from hI ▸ Ideal.pow_mem_pow ht 2
  have hp : Function.Surjective (primeMap ψ) :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical nil).2
  let toA (a : S →ₐ[R] B) : S ⟶ A := CommAlgCat.ofHom
    { a.toRingHom with commutes' := fun r =>
        (congrArg a (φ.hom.commutes r).symm).trans (a.commutes _) }
  have ha : toA a = toA b := by
    have hx' : OpenImm (ofPoint x) := hx
    apply (Space.mono_iff_injective _).mp hx'.mono A
    apply h.diag_eq _ hp
    · erw [← Hom.naturality, ← Hom.naturality]
      exact congrArg ((ofPoint x).app) (by
        change toA a ≫ ψ = toA b ≫ ψ
        ext s; exact AlgHom.congr_fun e s)
    · rw [ofPoint_app, ofPoint_app, Hom.naturality, Hom.naturality]
      change φ ≫ toA a = φ ≫ toA b
      ext r
      exact (a.commutes r).trans (b.commutes r).symm
  exact AlgHom.ext fun s => congrArg (·.hom s) ha

public lemma OpenImm.formallyUnramified_diag (h : OpenImm (diagonal f))
    (hr : Representable f) : FormallyUnramified f :=
  ⟨hr, fun _ _ _ _ _ sq _ x hx => unram_of_diag (Diag.base OpenImm h sq) x hx⟩

public lemma formallyUnramified_iff_diag (ft : LocallyFiniteType f) :
    FormallyUnramified f ↔ OpenImm (diagonal f) :=
  ⟨(·.unram_diag ft), (·.formallyUnramified_diag ft.representable)⟩

public lemma Locally.etale_cancel {Z : Space k} {g : Y ⟶ Z} (h : Etale (f ≫ g))
    (hg : Etale g) : Etale f :=
  Diag.cancel Etale h hg.etale_diag.etale

public lemma Locally.flat_openImm [Mono f] (h : Flat f) (hp : LocallyFinitePresentation f) :
    OpenImm f where
  mono := inferInstance
  isOpen := (h.isOpenMap hp).isOpen_range
  exists_lift_point {A} y hit := by
    let b := pb.snd f (ofPoint y)
    have sq := pb.isPullback f (ofPoint y)
    have s : FpqcJoint (fun _ : Unit => b) := .of_flat_lfp
      (fun _ => h.base sq) (fun _ => hp.base sq) fun t =>
        ⟨(), by rw [sq.flip.range_ptMap]; simpa [ptMap_ofPoint] using hit (ptSpec A t)⟩
    refine h.representable.relFpqc.exists_lift y ((s (𝟙 A)).mono ?_)
    rintro B φ ⟨_, z, e⟩
    refine ⟨_, z.property.trans ?_⟩
    exact congrArg (ofPoint y).app e

public lemma Locally.etale_openImm [Mono f] (h : Etale f) : OpenImm f :=
  h.smooth.flat.flat_openImm h.smooth.locallyFinitePresentation

end OAI.NumberTheory.Langlands.AG
