module

public import OAI.NumberTheory.Langlands.AG.MorphismsAPI

import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.GammaBase
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.Partition
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Proper morphisms with finite fibers

Proof: étale locally split off a finite open-and-closed piece of the
source through any point of the fiber in question. The corresponding
partition extends to the affinization since forming the affinization
commutes with flat base change. Thus on an étale neighborhood in the
affinization, the map to the affinization is affine.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k} {A B : CommAlgCat.{0} k}

private def small (f : X ⟶ Y) (y : Y.Pt) : Prop :=
  (ptMap f ⁻¹' {y}).Finite

private lemma small.comp {f : X ⟶ Y} {y} (h : small f y) (j : W ⟶ X) [Mono j] :
    small (j ≫ f) y := by
  unfold small
  rw [ptMap_comp', Set.preimage_comp]
  exact h.preimage (injective_ptMap j).injOn

open scoped TensorProduct

private lemma qf {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (q : PrimeSpectrum B)
    (h : (PrimeSpectrum.comap (algebraMap A B) ⁻¹'
      {PrimeSpectrum.comap (algebraMap A B) q}).Finite) :
    Algebra.QuasiFiniteAt A q.asIdeal := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  let e := PrimeSpectrum.preimageHomeomorphFiber A B p
  have := h.to_subtype
  have : Finite (PrimeSpectrum (p.asIdeal.Fiber B)) := Finite.of_surjective e e.surjective
  have : IsJacobsonRing (p.asIdeal.Fiber B) :=
    isJacobsonRing_of_finiteType (A := p.asIdeal.ResidueField)
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q
  rw [← e.isOpen_image]
  exact isOpen_discrete _

private noncomputable def next {R : Type} [CommRing R] (g : A →+* R) :
    CommAlgCat.{0} k :=
  letI := (g.comp (algebraMap k A)).toAlgebra
  CommAlgCat.of k R

private abbrev wrap (f : A →ₐ[k] B) : A ⟶ B := CommAlgCat.ofHom f

private noncomputable abbrev step {R : Type} [CommRing R] (g : A →+* R) :
    A ⟶ next g :=
  wrap (show A →ₐ[k] next g from { g with commutes' := fun _ => rfl })

private lemma split (φ : A ⟶ B) (ht : LocallyFiniteType (Spec.map φ)) (x : (Spec B).Pt)
    (hs : small (Spec.map φ) (ptMap (Spec.map φ) x)) :
    ∃ (R : _) (r : A ⟶ R), Etale (Spec.map r) ∧
      ∃ (Z : Space k) (a : Z ⟶ Spec B) (b : Z ⟶ Spec R),
        IsPullback a b (Spec.map φ) (Spec.map r) ∧
          ∃ (U : Space k) (j : U ⟶ Z), OpenImm j ∧ FiniteMap (j ≫ b) ∧
            x ∈ Set.range (ptMap (j ≫ a)) := by
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType A B := ht.spec
  let q := ptSpec B x
  let p := primeMap φ q
  have : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have : Algebra.QuasiFiniteAt A q.asIdeal := qf q (by
    refine (hs.preimage (ptSpec B).symm.injective.injOn).subset ?_
    intro y h
    change ptMap _ _ = _
    apply (ptSpec A).injective
    rw [ptSpec_ptMap, ptSpec_ptMap, Homeomorph.apply_symm_apply]
    exact h)
  obtain ⟨R, _, _, hr, P, _, _, u, _, Q, hQ, _, hq, hu, _, hfin, _⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p.asIdeal q.asIdeal
  let R' := next (algebraMap A R)
  let r : A ⟶ R' := step _
  let S := next (A := R') (algebraMap R (R ⊗[A] B))
  let i : R' ⟶ S := step _
  let w : B →+* S := Algebra.TensorProduct.includeRight.toRingHom
  let sq := CommRingCat.isPushout_tensorProduct A R B
  let j : B ⟶ S := wrap (show B →ₐ[k] S from
    { w with
      commutes' := fun t => by
        change w (algebraMap k B t) = _
        rw [← φ.hom.commutes]
        exact ConcreteCategory.congr_hom sq.w.symm (algebraMap k A t) })
  have ps : IsPushout φ r j i := isPushout_cr.mpr sq.flip
  let v : S := u
  refine ⟨_, r, locally_spec.mpr (show (algebraMap A R).Etale from RingHom.etale_algebraMap.mpr hr), _, _, _, ps.spec, _, _, openImm_toAway v, ?_, ?_⟩
  · change FiniteMap (Spec.map (i ≫ toAway v))
    rw [finiteMap_spec]
    change ((algebraMap (R ⊗[A] B) (Localization.Away u)).comp
      (algebraMap R (R ⊗[A] B))).Finite
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.finite_algebraMap.mpr hfin
  · have : (⟨Q, hQ⟩ : PrimeSpectrum S) ∈ Set.range (primeMap (toAway v)) := by
      rw [range_primeMap_toAway]
      exact hu
    obtain ⟨y, hy⟩ := this
    refine ⟨(ptSpec _).symm y, (ptSpec B).injective ?_⟩
    rw [ptMap_comp, ptSpec_ptMap, ptSpec_ptMap, Homeomorph.apply_symm_apply, hy]
    exact PrimeSpectrum.ext hq

private lemma through {f : X ⟶ Y} {g : Z ⟶ Y} {j : W ⟶ X} (hj : OpenImm j)
    (ha : Affine (j ≫ f))
    (h : ptMap f ⁻¹' Set.range (ptMap g) ⊆ Set.range (ptMap j)) :
    Affine (pb.snd f g) := by
  let t := pb.isPullback f g
  let s := pb.isPullback j (pb.fst f g)
  let i := pb.snd j (pb.fst f g)
  have : IsIso i := by
    apply (hj.base s).isIso
    intro x
    rw [← t.range_ptMap] at h
    change x ∈ Set.range _
    rw [s.flip.range_ptMap]
    exact h ⟨_, rfl⟩
  have hs : Affine (i ≫ pb.snd f g) := ha.base (s.paste_vert t)
  exact (IsIso.inv_hom_id_assoc i (pb.snd f g)) ▸ ((Affine.of_isIso (inv i)).comp hs)

open OpenPartition

private lemma extendSet {f : X ⟶ Y} (hf : IsAffinization f) {s : Set X.Pt}
    (hs : IsClopen s) : ∃ t, IsOpen t ∧ ptMap f ⁻¹' t = s := by
  let u : Bool → Set X.Pt := fun i => if i then s else sᶜ
  let a := fun i => (X.onSet (u i)).ι
  have ra (i) : Set.range (ptMap (a i)) = u i := range_ptMap_onSet _
  have ua (i x) : ptMap (a i) x ∈ u i := (Set.ext_iff.mp (ra i) _).mp ⟨_, rfl⟩
  have h : OpenPartition a := by
    constructor
    · exact fun i => openImm_onSet (by cases i; exact hs.compl.isOpen; exact hs.isOpen)
    · intro x
      simp_rw [ra]
      by_cases hx : x ∈ s
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
    · intro i j x y e
      have hx : ptMap (a j) y ∈ u i := e ▸ ua i x
      cases i <;> cases j <;> try rfl
      · exact (hx (ua _ y)).elim
      · exact (ua _ y hx).elim
  let B := fun _ : Bool => baseAlg k
  let b := fun i => Spec.map (eval B i)
  obtain ⟨c, hc⟩ := h.exists_desc (fun i => toPt _ ≫ (ptIso k).hom ≫ b i)
  obtain ⟨e, rfl⟩ := (hf.bijective_comp (.spec _)).surjective c
  have ht := ((specPi B).openImm true).isOpen
  refine ⟨_, ht.preimage (continuous_ptMap e), Set.ext fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := h.cover x
  change ptMap e (ptMap f _) ∈ Set.range _ ↔ _
  rw [← ptMap_comp, ← ptMap_comp, hc, ptMap_comp, ptMap_comp]
  constructor
  · rintro ⟨z, hz⟩
    cases (specPi B).uniq hz
    exact ua _ y
  · intro hx
    cases i
    · exact (ua _ y hx).elim
    · exact ⟨_, rfl⟩

private def seen (f : X ⟶ Y) : Set Y.Pt :=
  {y | ∃ (V : Space k) (g : V ⟶ Y), Etale g ∧ Affine (pb.snd f g) ∧
    y ∈ Set.range (ptMap g)}

private lemma open_seen (f : X ⟶ Y) : IsOpen (seen f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨V, g, hg, ha, hy⟩
  exact ⟨_, fun _ hz => ⟨V, g, hg, ha, hz⟩,
    (hg.smooth.flat.isOpenMap hg.smooth.locallyFinitePresentation).isOpen_range, hy⟩

private lemma affine_seen {f : X ⟶ Y} (hz : RelFpqc f)
    {h : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (sq : IsPullback a b f h)
    (hs : ∀ z, ptMap h z ∈ seen f) : Affine b := by
  choose V g he ha hs using hs
  have he' (z) := (he z).pb_snd h
  have joint : FpqcJoint (fun z => pb.snd (g z) h) :=
    .of_flat_lfp (fun z => (he' z).smooth.flat)
      (fun z => (he' z).smooth.locallyFinitePresentation) fun z =>
        ⟨z, by rw [(pb.isPullback ..).flip.range_ptMap]; exact hs z⟩
  exact FpqcLocal.of_joint Affine (hz.base sq) joint fun z =>
    BaseStable.factor Affine (pb.isPullback ..) (ha z)
      ((pb.isPullback ..).paste_horiz sq) _ (pb.isPullback (g z) h).w

private lemma unseen_inside {f : X ⟶ Y} (hf : Proper f) (hy : IsAffine Y) :
    (seen f)ᶜ ⊆ Set.range (ptMap f) := by
  have := hy.scheme
  have := hf.finiteType.locallyFiniteType.representable.scheme
  let B := piAlg (fun _ : Empty => baseAlg k)
  have h (p : (Spec B).Pt) : False := by
    obtain ⟨i, _⟩ := (specPi (fun _ : Empty => baseAlg k)).cover p
    exact i.elim
  obtain ⟨x⟩ := nonempty_of_no_prime X (fun p => h ((ptSpec B).symm p))
  have j := openImm_of_no_pt (ofPoint x) h
  have ho := openImm_onSet hf.universallyClosed.isClosed_range.isOpen_compl
  intro y hn
  by_contra h
  apply hn
  refine ⟨_, _, ho.etale, through j ((IsAffine.spec _).affine hy _) ?_, ?_⟩
  · rw [range_ptMap_onSet]
    exact fun t ht => (ht ⟨t, rfl⟩).elim
  · rwa [range_ptMap_onSet]

private lemma seen_of_piece {f : X ⟶ Y} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback a b f g) (hg : Etale g) (hb : IsAffinization b)
    {U : Space k} {j : U ⟶ W} (ho : OpenImm j) (hc : IsClosed (Set.range (ptMap j)))
    (hu : IsAffine U) (x : U.Pt) :
    ptMap f (ptMap a (ptMap j x)) ∈ seen f := by
  obtain ⟨t, ht, e⟩ := extendSet hb ⟨hc, ho.isOpen⟩
  let i := (Z.onSet t).ι
  have ha : Affine (pb.snd b i) := by
    refine through ho (hu.affine hb.isAffine _) ?_
    rw [show Set.range (ptMap i) = t from range_ptMap_onSet _, e]
  refine ⟨_, i ≫ g, (openImm_onSet ht).etale.comp hg, ?_, ?_⟩
  · exact BaseStable.factor Affine ((pb.isPullback ..).paste_horiz sq) ha
      (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  · have h : ptMap j x ∈ ptMap b ⁻¹' Set.range (ptMap i) := by
      rw [show Set.range (ptMap i) = t from range_ptMap_onSet _, e]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by rw [ptMap_comp, hz, sq.pt_comm]⟩

private lemma seen_of_small {f : X ⟶ Y} {g : Y ⟶ Spec A}
    (hf : IsAffinization f) (hp : Proper (f ≫ g)) (P : ShortPresentation X)
    (x : X.Pt) (hs : small (f ≫ g) (ptMap (f ≫ g) x)) :
    ptMap f x ∈ seen f := by
  have := hp.finiteType.locallyFiniteType.representable.scheme
  obtain ⟨B, c, hc, hx⟩ := IsScheme.exists_chart x
  rw [← range_ptMap_ofPoint] at hx
  obtain ⟨x', rfl⟩ := hx
  have := hc.mono
  have hs' := hs.comp (ofPoint c)
  rw [← ptMap_comp] at hs'
  have ht := (hc.locally _).comp hp.finiteType.locallyFiniteType
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (ofPoint c ≫ f ≫ g)
  rw [← hφ] at ht hs'
  obtain ⟨R, r, he, Z, a, b, sq, U, j, ho, hfin, u, rfl⟩ := split φ ht x' hs'
  rw [hφ] at sq
  let t := pb.isPullback g (Spec.map r)
  let s := pb.isPullback f (pb.fst g (Spec.map r))
  let v := s.paste_vert t
  have step {l} (q : IsPullback a l (ofPoint c) (pb.fst f (pb.fst g (Spec.map r))))
      (e : l ≫ pb.snd f _ ≫ pb.snd g (Spec.map r) = b) :
      ptMap f (ptMap (ofPoint c) (ptMap (j ≫ a) u)) ∈ seen f := by
    have p : Proper (j ≫ l) := Proper.of_comp
      (by rw [Category.assoc, e]; exact hfin.proper)
      (hp.separated.base v)
    rw [ptMap_comp, q.pt_comm, ← ptMap_comp j l]
    exact seen_of_piece s (he.base t.flip) (hf.flat s t he.smooth.flat.spec P)
      (ho.comp (hc.base q)) p.universallyClosed.isClosed_range
      (hfin.affine.isAffine (.spec _)) u
  exact step (sq.of_bot' v) (v.lift_snd _ _ _)

private def NearFinite (f : X ⟶ Y) (y : Y.Pt) : Prop :=
  ∃ (Z : Space k) (i : Z ⟶ Y), OpenImm i ∧ y ∈ Set.range (ptMap i) ∧ FiniteMap (pb.snd f i)

private lemma near_factored {f : X ⟶ Y} {g : Y ⟶ Spec A}
    (hf : IsAffinization f) (hp : Proper (f ≫ g)) (P : ShortPresentation X)
    {z} (hs : small (f ≫ g) z) : NearFinite (f ≫ g) z := by
  have ha := hf.isAffine.affine (.spec _) g
  have p := hp.of_comp ha.separated
  let s := (ptMap (f ≫ g) '' (ptMap f ⁻¹' (seen f)ᶜ))ᶜ
  let i := ((Spec A).onSet s).ι
  have ri : Set.range (ptMap i) = s := range_ptMap_onSet _
  have ho : IsOpen s := (hp.universallyClosed.isClosedMap _
    ((open_seen f).isClosed_compl.preimage (continuous_ptMap f))).isOpen_compl
  refine ⟨_, i, openImm_onSet ho, ?_, (hp.pb_snd _).finiteMap ?_⟩
  · rw [ri]
    rintro ⟨x, hx, rfl⟩
    exact hx (seen_of_small hf hp P x hs)
  let r := pb.isPullback g i
  let t := pb.isPullback f (pb.fst g i)
  refine BaseStable.factor Affine (t.paste_vert r) (Affine.comp
    (affine_seen p.finiteType.locallyFiniteType.representable.relFpqc t ?_) (ha.base r))
    (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  intro u
  by_contra h
  obtain ⟨x, hx⟩ := unseen_inside p hf.isAffine (Set.mem_compl h)
  have hmem : ptMap (f ≫ g) x ∈ s := by
    rw [ptMap_comp, hx, r.pt_comm]
    exact ri.subset ⟨_, rfl⟩
  rw [←hx] at h
  exact hmem ⟨x, h, rfl⟩

private lemma near_spec {f : X ⟶ Spec A} (hf : Proper f)
    {y} (hs : small f y) : NearFinite f y := by
  have := hf.finiteType.locallyFiniteType.representable.scheme
  obtain ⟨P⟩ := shortPresentation_of_qcqs
    (hf.finiteType.quasiCompact.isQuasiCompact (IsAffine.spec _).isQuasiCompact)
    (hf.separated.comp (separated (toPt _))).quasiSeparated
  have := P.sec_small (QC.unit X)
  have hg := X.isAffinization_toGamma
  obtain ⟨g, rfl⟩ := (hg.bijective_comp (.spec _)).surjective f
  exact near_factored hg hf P hs

private lemma near [IsScheme Y] {f : X ⟶ Y} (hf : Proper f)
    {y} (hs : small f y) : NearFinite f y := by
  obtain ⟨A, c, hc, hy⟩ := IsScheme.exists_chart y
  rw [← range_ptMap_ofPoint] at hy
  obtain ⟨y', rfl⟩ := hy
  let t := pb.isPullback f (ofPoint c)
  have := (hc.base t.flip).mono
  have s := hs.comp (pb.fst f (ofPoint c))
  rw [t.w] at s
  have s' : small (pb.snd f (ofPoint c)) y' :=
    s.subset (fun x (hx : _ = y') => by
      show ptMap _ _ = _
      rw [ptMap_comp, hx])
  obtain ⟨Z, i, hi, ⟨z, rfl⟩, ha⟩ := near_spec (hf.pb_snd _) s'
  exact ⟨_, _, hi.comp hc, ⟨z, ptMap_comp ..⟩,
    BaseStable.factor FiniteMap ((pb.isPullback ..).paste_horiz t) ha
      (pb.isPullback ..) (𝟙 _) (Category.id_comp _)⟩

public theorem properFiniteAPI : ProperFiniteAPI k where
  near hf _ hy := by
    obtain ⟨Z, i, hi, hy, ha⟩ := near hf hy
    obtain ⟨j, hj⟩ := hi.exists_lift _ (range_ptMap_onSet _).subset
    exact ⟨_, hi.isOpen, hy, BaseStable.pb_factor FiniteMap ha j hj⟩
  global {X Y _ f} hf h := by
    have n (y) : NearFinite f y := by
      obtain ⟨z, hz, hs⟩ := h y
      obtain ⟨Z, i, hi, hz', ha⟩ := near hf hs
      exact ⟨_, i, hi, hz.mem_open hi.isOpen hz', ha⟩
    choose Z i hi hy ha using n
    exact TargetLocal.of_joint FiniteMap hf.finiteType.locallyFiniteType.representable.relZariski
      (.of_open hi (fun y => ⟨y, hy y⟩)) ha

end OAI.NumberTheory.Langlands.AG
