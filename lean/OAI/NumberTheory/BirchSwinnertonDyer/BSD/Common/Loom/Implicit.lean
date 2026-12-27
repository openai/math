module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Implicit lifting with control over a geometric solution. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Sch

abbrev page (R I : Type) [CommRing R] := affineSpace R I
abbrev pageMap (R I J : Type) [CommRing R] := page R I ⟶ page R J

variable {R k I J K : Type} [CommRing R] [Field k] {f : R →+* k}

def slope (f : R →+* k) (F : pageMap R I J) (x : I → k) :
    (I → k) →ₗ[k] (J → k) :=
  (AffineSpace.tangentEquiv _).toLinearMap ∘ₗ F.tangent (f := f) x ∘ₗ
    (AffineSpace.tangentEquiv _).symm.toLinearMap


lemma slope_app (F : pageMap R I J) (f : R →+* k) (x v : I → k) (j : J) :
    slope f F x v j =
      (F.app ((algebraMap k (TrivSqZeroExt k k)).comp f) (fun i => ⟨x i,v i⟩) j).snd := rfl

open Function

lemma slope_bij (F : pageMap R I J) (f : R →+* k) (x : I → k) :
    Bijective (slope f F x) ↔ Bijective (F.tangent (f := f) x) :=
  ((AffineSpace.tangentEquiv _).bijective.of_comp_iff' _).trans
    (Bijective.of_comp_iff (F.tangent (f := f) x) (AffineSpace.tangentEquiv _).symm.bijective)

lemma freeze [Finite I] [Finite J] (F : pageMap R I J) (c : J → R) (x : I → k)
    (he : F.app f x = f ∘ c) (h : Bijective (slope f F x)) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k),
      b.comp a = f ∧ Etale (spMap a) ∧
      ∃ y : I → T, F.app a y = a ∘ c ∧ b ∘ y = x := by
  let U := F.tangentLocus
  let V := U.ι ≫ F
  let p : Sch.trivial R ⟶ page R J := {
    app a _ := a ∘ c
    naturality := by rintro S T _ _ _ _ _ rfl _; rfl }
  let Z := fiberProd V p
  have : Etale (fiberSnd V p).scheme.left :=
    MorphismProperty.of_isPullback (P := @Etale) (fiberSquare V p).scheme F.etale_tangentLocus
  have : Etale Z.scheme.hom := by
    have := trivial_isIso (R := R)
    rw [← Over.w (fiberSnd V p).scheme]
    infer_instance
  let z : Z.pt f :=
    ⟨(⟨x,(F.tangentLocus_contains x).mpr ((slope_bij ..).mp h)⟩,()), he⟩
  obtain ⟨d,hd⟩ := Z.exists_affChart_contains z
  obtain ⟨b,e,hb⟩ := d.exists_lift hd
  exact ⟨_,_,_,_,e, by rw [← probe_over d.pt]; infer_instance, _, d.pt.2,
    congrArg (fun z => z.1.1.1) hb⟩

def pearl (x : k) : Prop := ∃ n : ℕ, (n:k) ≠ 0 ∧ x ^ n = 1

open Polynomial in
lemma pearls [IsAlgClosed k] : Set.Infinite {x : k | pearl x} := by
  classical
  intro hfin
  let a := hfin.toFinset.card
  obtain ⟨n,gt,nz⟩ : ∃ n : ℕ, a < n ∧ (n:k) ≠ 0 := by
    by_cases h : ((a+1 : ℕ) : k) = 0
    · exact ⟨a+1+1,by omega, by rw [Nat.cast_add,h]; simp⟩
    · exact ⟨a+1,by omega,h⟩
  let p := Polynomial.X ^ n - C (1:k)
  have c : p.roots.toFinset.card = n :=
    (Multiset.toFinset_card_of_nodup
      (nodup_roots (separable_X_pow_sub_C 1 nz one_ne_zero))).trans
      ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C)
  rw [← c] at gt
  refine (not_le.mpr gt) (Finset.card_le_card fun x hx => hfin.mem_toFinset.mpr ⟨n,nz,?_⟩)
  simpa [p,IsRoot.def,sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)

lemma grid [IsAlgClosed k] (U : (page k I).scheme.left.Opens)
    (x : I → k) (hx : (page k I).support (f := .id k) x ∈ U) :
    ∃ y : I → k, (page k I).support (f := .id k) y ∈ U ∧ ∀ i, pearl (y i) := by
  let m := (page k I).probe (AffineSpace.generic k I)
  let point (y : I → k) := spMap (MvPolynomial.eval y) (IsLocalRing.closedPoint k)
  have spot (y : I → k) : (page k I).support (f := .id k) y = m (point y) := by
    rw [Sch.support,AffineSpace.probe_eq]; rfl
  rw [spot] at hx
  obtain ⟨_,⟨p,rfl⟩,hp,h⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show point x ∈ m ⁻¹ᵁ U from hx) (m ⁻¹ᵁ U).isOpen
  have look (y : I → k) : point y ∈ PrimeSpectrum.basicOpen p ↔ MvPolynomial.eval y p ≠ 0 := by
    change _ ∉ IsLocalRing.maximalIdeal k ↔ _
    simp
  by_contra ne
  suffices p = 0 from ((look x).mp hp) (by simp [this])
  refine MvPolynomial.funext_set (fun _ => {z | pearl z}) (fun _ => pearls) fun y hy => ?_
  rw [map_zero]
  by_contra nz
  exact ne ⟨y,by rw [spot]; exact h ((look y).mpr nz),fun i => hy i trivial⟩

lemma sprinkle [IsAlgClosed k] [Finite I] {Z : Sch k} [Smooth Z.scheme.hom]
    (u : Z ⟶ page k I) (z : Z.pt (.id k)) (h : Function.Surjective (u.tangent z)) :
    ∃ z' : Z.pt (.id k), ∀ i, pearl (u.app _ z' i) := by
  obtain ⟨W,j,⟨y,rfl⟩,-,_⟩ := u.exists_smooth_open z h
  let v := j ≫ u
  have hu : IsOpen (Set.range v.scheme.left) := v.scheme.left.isOpenMap.isOpen_range
  obtain ⟨t,ht,r⟩ := grid ⟨_,hu⟩ (v.app _ y) (by rw [support_app]; exact ⟨_,rfl⟩)
  obtain ⟨a,rfl⟩ := (range_app_ac v t).mpr ht
  exact ⟨j.app _ a,r⟩

def cap (F : pageMap R I J) (G : pageMap R I K) : pageMap R I (J ⊕ K) where
  app a x := Sum.elim (F.app a x) (G.app a x)
  naturality := by
    intros
    rw [F.naturality,G.naturality]
    funext i; cases i <;> rfl

lemma cap_bij (F : pageMap R I J) (G : pageMap R I K) (x : I → k) :
    Bijective (slope f (cap F G) x) ↔
      Bijective (fun v => (slope f F x v, slope f G x v)) :=
  ((Equiv.sumArrowEquivProdArrow ..).bijective.of_comp_iff' _).symm

def nail (t : K → I) (n : K → ℕ) : pageMap R I K where
  app _ x i := x (t i) ^ n i
  naturality _ _ _ := funext fun _ => (map_pow ..).symm

lemma slope_nail (t : K → I) (n : K → ℕ) (x v : I → k) (i : K) :
    slope f (nail t n) x v i = (n i * x (t i) ^ (n i).pred : k) * v (t i) := by
  let z : TrivSqZeroExt k k := ⟨x (t i), v (t i)⟩
  change (z ^ n i).snd = _
  rw [TrivSqZeroExt.snd_pow,nsmul_eq_mul,mul_assoc]
  rfl

lemma freeze_pearl [Finite I] [Finite J] [Finite K]
    (F : pageMap R I J) (x : I → k)
    (t : K → I) (h : Bijective (slope f (cap F (affineCoord t)) x))
    (s : ∀ i, pearl (x (t i))) (he : F.app f x = (fun _ => 0)) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k),
      b.comp a = f ∧ Etale (spMap a) ∧
      ∃ y : I → T, F.app a y = (fun _ => 0) ∧ b ∘ y = x := by
  choose n nz pow using s
  let d (i) := (n i : k) * x (t i) ^ (n i).pred
  have ok (i) : d i ≠ 0 := by
    have pos : n i ≠ 0 := fun e => nz i (by simp [e])
    have xi : x (t i) ≠ 0 := by intro e; simpa [e,pos] using pow i
    exact mul_ne_zero (nz i) (pow_ne_zero _ xi)
  let E : (K → k) ≃ (K → k) :=
    { toFun := fun z i => d i * z i
      invFun := fun z i => (d i)⁻¹ * z i
      left_inv _ := funext fun _ => inv_mul_cancel_left₀ (ok _) _
      right_inv _ := funext fun _ => mul_inv_cancel_left₀ (ok _) _ }

  have h' : Bijective (slope f (cap F (nail t n)) x) := by
    rw [cap_bij] at h ⊢
    convert! ((Equiv.refl _).prodCongr E).bijective.comp h using 1
    exact funext fun v => Prod.ext rfl (funext fun i => slope_nail ..)
  obtain ⟨T,_,a,b,e,et,y,w,j⟩ := freeze (f := f) (cap F (nail t n)) (Sum.elim (fun _ => 0) (fun _ => 1)) x
    (funext (fun | .inl i => (congrFun he i).trans (map_zero f).symm
                 | .inr i => (pow i).trans (map_one f).symm)) h'
  exact ⟨T,_,a,b,e,et,y,funext fun i => (congrFun w (.inl i)).trans (map_zero a),j⟩

lemma cap_add [Finite I] [Finite J]
    (F : pageMap R I J) (x : I → k) (h : Function.Surjective (slope f F x)) :
    ∃ (m : ℕ) (t : Fin m → I), Bijective (slope f (cap F (affineCoord t)) x) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (LinearMap.finrank_le_finrank_of_surjective h)
  obtain ⟨t,ht⟩ := augment_coordinates _ (fun i => LinearMap.proj i) h
    (fun _ => funext) e.symm
  exact ⟨m,t,(cap_bij ..).mpr ht⟩

/-- Let a family over k parametrize solutions in the special fiber of the system F.
Suppose that at z, dF is surjective and the parameters account for all solutions
of the linearized system. Then after moving within the family, we can lift a
solution after étale base change; and dF is still surjective.

The statement would need some care if asking to lift the exact given special
solution: the field k may, for example, have transcendentals over the residue field. -/
lemma cast_off [Finite I] [Finite J] [Finite K] [IsAlgClosed k]
    (F : pageMap R I J) (G : pageMap k K I) (z : K → k)
    (e : ∀ t, F.app f (G.app (.id k) t) = (fun _ => 0))
    (h : Function.Surjective (slope f F (G.app (.id k) z)))
    (exactness : ∀ v, slope f F (G.app (.id k) z) v = 0 →
      ∃ w, slope (.id k) G z w = v) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k),
      b.comp a = f ∧ Etale (spMap a) ∧
      ∃ (y : I → T) (t : K → k),
        F.app a y = (fun _ => 0) ∧ b ∘ y = G.app (.id k) t ∧
        Function.Surjective (slope f F (G.app (.id k) t)) := by
  obtain ⟨m,p,hp⟩ := cap_add F _ h
  let L := cap F (affineCoord p)
  let U := (L.tangentLocus.bc f).pull G
  have lies t : U.contains (a := .id k) t ↔ Bijective (slope f L (G.app (.id k) t)) :=
    (L.tangentLocus_contains _).trans (slope_bij ..).symm
  let x : U.obj.pt (.id k) := ⟨z,(lies z).mpr hp⟩
  have : Smooth U.obj.scheme.hom := by rw [← Over.w U.ι.scheme]; infer_instance
  let u := U.ι ≫ G ≫ affineCoord p

  have s : Function.Surjective (u.tangent x) := by
    intro d
    obtain ⟨v,hv⟩ := ((cap_bij ..).mp hp).surjective (0,AffineSpace.tangentEquiv _ d)
    obtain ⟨w,rfl⟩ := exactness v (congrArg Prod.fst hv)
    obtain ⟨r,hr⟩ := (U.ι.bijective_tangent x).surjective ((AffineSpace.tangentEquiv _).symm w)
    refine ⟨r, (AffineSpace.tangentEquiv _).injective ?_⟩
    change AffineSpace.tangentEquiv _ (((G ≫ affineCoord p).tangent (f := .id k) z) ((U.ι.tangent x) r)) = _
    rw [hr]
    exact congrArg Prod.snd hv

  obtain ⟨t,ht⟩ := sprinkle u x s
  have good := (lies _).mp t.2
  obtain ⟨T,_,a,b,bf,et,y,j,w⟩ := freeze_pearl F _ p good ht (e _)
  refine ⟨T,_,a,b,bf,et,y,t.1,j,w,fun v => ?_⟩
  obtain ⟨r,hr⟩ := ((cap_bij ..).mp good).surjective (v,0)
  exact ⟨r,congrArg Prod.fst hr⟩

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
