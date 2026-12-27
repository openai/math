module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothen.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts

/-!
# Smoothening generic points

We apply the resolution by dilatations to charts of our generic scheme,
getting smooth charts at valued points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open MvPolynomial TrivSqZeroExt IsLocalRing

variable {R P B A S σ ι : Type} [CommRing R] [CommRing P] [CommRing B] [CommRing S] [CommRing A]
    [Algebra R P] [Algebra R B] [Algebra R S] [Algebra R A]

namespace Smoothen

private lemma deriv_presentation [Finite σ] [DecidableEq σ]
    (C : Algebra.SubmersivePresentation R B ι σ) (h : B →ₐ[R] A) (j : σ) :
    ∃ D : MvPolynomial ι R →ₐ[R] DualNumber A,
      (∀ p, (D p).fst = h (aeval C.val p)) ∧
      (∀ i, (D (C.relation i)).snd = if i = j then 1 else 0) := by
  let e : MvPolynomial ι R →ₐ[R] B := aeval C.val
  let d p k := e (pderiv (C.map k) p)
  let l := C.basisDeriv.coord j
  refine ⟨{
    toFun := fun p => ⟨h (e p), h (l (d p))⟩
    map_zero' := ?_
    map_add' := ?_
    map_one' := ?_
    map_mul' := ?_
    commutes' := ?_ },fun _ => rfl,?_⟩
  · have hd : d 1 = 0 := by funext; simp [d]
    ext <;> simp [hd]
  · intro p q
    have hd : d (p*q) = e p • d q + e q • d p := by
      funext
      simp [d,Derivation.leibniz]
    ext <;> simp [hd,mul_comm]

  · have hd : d 0 = 0 := by funext; simp [d]
    ext <;> simp [hd]
  · intro p q
    have hd : d (p+q) = d p + d q := by funext; simp [d]
    ext <;> simp [hd]
  · intro r
    have hd : d (MvPolynomial.C r) = 0 := by funext; simp [d]
    ext <;> simp [hd,algebraMap_eq_inl']
  · intro i
    change h (l (d (C.relation i))) = _
    have : d (C.relation i) = C.basisDeriv i :=
      funext (fun _ => (C.basisDeriv_apply _ _).symm)
    rw [this]
    simp [l,Finsupp.single_apply]

variable [IsDomain R] [IsDiscreteValuationRing R]

structure Along (h : B →ₐ[R] FF R S) where
  P : Type
  [ring : CommRing P]
  [algebra : Algebra R P]
  F : Set P
  v : P →ₐ[R] B
  kv : ∀ f ∈ F, v f = 0
  lift : ∀ {A : Type} [CommRing A] [Algebra R A], IsUnit (varpi R A) →
    ∀ g : P →ₐ[R] A, (∀ f ∈ F, g f = 0) → ∃ k : B →ₐ[R] A, k.comp v = g
  epi : ∀ {A : Type} [CommRing A] [Algebra R A], IsUnit (varpi R A) →
    ∀ {g k : B →ₐ[R] A}, g.comp v = k.comp v → g = k
  s : P →ₐ[R] S
  sec : h.comp v = (toFF R S).comp s
  U : Resolution s F

attribute [instance] Along.ring Along.algebra

private def shrink (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ι : Type) (m : ℕ) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (fun i => varpi R _ ^ m * X i)

private lemma shrink_rel (m : ℕ) (p : MvPolynomial ι R) :
    ∃ (f : MvPolynomial ι R) (n : ℕ), shrink R ι m f = varpi R _ ^ n * p := by
  let a := varpi R (MvPolynomial ι R)
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨C r,0,by simp [shrink]⟩
  | add p q hp hq =>
    obtain ⟨f,n,hn⟩ := hp
    obtain ⟨g,l,hl⟩ := hq
    refine ⟨a^l*f + a^n*g,n+l,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,show _ = a from map_varpi (shrink R ι m),
      hn,hl,pow_add]
    unfold a; ring
  | mul_X p i hp =>
    obtain ⟨f,n,hn⟩ := hp
    exact ⟨f * X i,n+m,by rw [map_mul,hn,pow_add,shrink,aeval_X]; ring⟩

private lemma shrink_bij (m : ℕ) (ha : IsUnit (varpi R A)) :
    Function.Bijective (fun f : MvPolynomial ι R →ₐ[R] A => f.comp (shrink R ι m)) := by
  have e f i : AlgHom.comp f (shrink R ι m) (X i) = varpi R A ^ m * f (X i) := by
    simp [shrink]
  constructor
  · intro f g h
    refine MvPolynomial.algHom_ext (fun i => (ha.pow m).mul_right_inj.mp ?_)
    dsimp only at h
    rw [← e,← e,h]
  intro f
  choose y hy using (fun i => (ha.pow m).dvd (a := f (X i)))
  exact ⟨aeval y,MvPolynomial.algHom_ext (fun i => by rw [e,aeval_X]; exact (hy i).symm)⟩

private def dualMap (u : S →ₐ[R] A) : DualNumber S →ₐ[R] DualNumber A where
  toFun x := ⟨u x.fst,u x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp [algebraMap_eq_inl']

private lemma shrink_dual [Finite ι] [Finite σ]
    (t : MvPolynomial ι R →ₐ[R] FF R S)
    (D : σ → MvPolynomial ι R →ₐ[R] DualNumber (FF R S))
    (hD : ∀ j p, (D j p).fst = t p) :
    ∃ (m : ℕ) (s : MvPolynomial ι R →ₐ[R] S)
      (d : σ → MvPolynomial ι R →ₐ[R] DualNumber S),
      t.comp (shrink R ι m) = (toFF R S).comp s ∧
      (∀ j p, (d j p).fst = s p) ∧
      (∀ j p, toFF R S (d j p).snd = (D j (shrink R ι m p)).snd) := by
  let z : ι ⊕ (σ × ι) → FF R S := Sum.elim (fun i => t (X i))
    (fun u => (D u.1 (X u.2)).snd)
  obtain ⟨⟨_,m,rfl⟩,hz⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (varpi R S)) z
  have h u : ∃ a, toFF R S a = varpi R (FF R S) ^ m * z u := by
    obtain ⟨a,ha⟩ := hz u
    refine ⟨a,ha.trans ?_⟩
    change varpi R S ^ m • _ = _
    rw [Algebra.smul_def,map_pow,algebraMap_varpi]
  choose w hw using h
  let s := aeval (R := R) (fun i => w (.inl i))
  let d j : MvPolynomial ι R →ₐ[R] DualNumber S :=
    aeval (fun i => ⟨w (.inl i),w (.inr (j,i))⟩)
  refine ⟨m,s,d,MvPolynomial.algHom_ext (fun i => ?_),fun j => ?_,fun j => ?_⟩
  · simp [s,shrink]
    exact (hw (.inl i)).symm
  · have : (fstHom R S S).comp (d j) = s :=
      MvPolynomial.algHom_ext (fun i => by simp [d,s])
    exact fun p => DFunLike.congr_fun this p
  · have : (dualMap (toFF R S)).comp (d j) = (D j).comp (shrink R ι m) := by
      refine MvPolynomial.algHom_ext (fun i => ?_)
      simp only [d,shrink,AlgHom.comp_apply,aeval_X]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [hD,map_mul,map_pow,map_varpi]
        exact hw (.inl i)
      · rw [snd_scale_pow]
        exact hw (.inr (j,i))
    exact fun p => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun this p)

lemma Along.exists [PerfectField (ResidueField R)] [IsLocalRing S]
    [Module.IsTorsionFree R S] [hb : Algebra.IsStandardSmooth R B]
    (hm : maximalIdeal S = Ideal.span {varpi R S}) (h : B →ₐ[R] FF R S) :
    Nonempty (Along h) := by
  classical
  obtain ⟨ι,σ,_,_,⟨C⟩⟩ := hb.out
  let := Fintype.ofFinite σ
  let P := MvPolynomial ι R
  let e : P →ₐ[R] B := aeval C.val
  have he : Function.Surjective e := C.aeval_val_surjective
  have hk : RingHom.ker e.toRingHom = Ideal.span (Set.range C.relation) :=
    (C.span_range_relation_eq_ker.trans C.ker_eq_ker_aeval_val).symm
  choose D hD heD using deriv_presentation C h
  obtain ⟨m,s,d,hs,hd,hds⟩ := shrink_dual (h.comp e) D hD
  let v := e.comp (shrink R ι m)
  have sec : h.comp v = (toFF R S).comp s := hs
  choose f n hf using fun i => shrink_rel m (C.relation i)
  have hv i : v (f i) = 0 := by
    have hz : e (C.relation i) = 0 :=
      (hk.ge (Ideal.subset_span ⟨i,rfl⟩))
    unfold v
    rw [AlgHom.comp_apply,hf,map_mul,hz,mul_zero]
  have hs0 i : s (f i) = 0 := by
    apply toFF_injective (R := R)
    rw [← AlgHom.comp_apply,← sec,AlgHom.comp_apply,hv,map_zero,map_zero]
  have hd0 j i : toFF R S (d j (f i)).snd =
      varpi R (FF R S) ^ n i * (if i = j then 1 else 0) := by
    rw [hds,hf,snd_scale_pow,heD]
  have : Algebra.Smooth R (MvPolynomial ι R) := {}
  have : Nonempty (Resolution s (Set.range f)) := by
    rw [← Set.image_univ,← Finset.coe_univ]
    refine equations hm _ _ (fun i _ => hs0 i) (fun i _ =>
      ⟨d i,n i,hd i,toFF_injective (R := R) ?_,fun j _ hj => toFF_injective (R := R) ?_⟩)
    · rw [hd0,_root_.ite_eq_left rfl,mul_one,map_pow,map_varpi]
    · rw [hd0,_root_.ite_eq_right hj,mul_zero,map_zero]
  obtain ⟨U⟩ := this
  refine ⟨⟨P,Set.range f,v,by rintro _ ⟨i,rfl⟩; exact hv i,?_,?_,s,sec,U⟩⟩
  · intro A _ _ ha g hg
    obtain ⟨g,rfl⟩ := (shrink_bij m ha).surjective g
    have hl : RingHom.ker e.toRingHom ≤ RingHom.ker g.toRingHom := by
      rw [hk]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      have hz : g (shrink R ι m (f i)) = 0 := hg _ ⟨i,rfl⟩
      rw [hf,map_mul,map_pow,map_varpi] at hz
      exact (ha.pow _).mul_right_eq_zero.mp hz
    exact ⟨e.liftOfSurjective he g hl,
      (AlgHom.comp_assoc ..).symm.trans (by rw [AlgHom.liftOfSurjective_comp])⟩
  · intro A _ _ ha g k hg
    exact (AlgHom.cancel_right he).mp ((shrink_bij m ha).injective hg)

end Smoothen

variable {K : Type} [Field K] [Algebra R K] {G : GS K}

def HitsMax (f : B →ₐ[R] A) : Prop :=
  ∀ m : Ideal B, m.IsMaximal → ∃ q : Ideal A, q.IsPrime ∧ q.comap f.toRingHom = m

lemma HitsMax.localHom {f : B →ₐ[R] A} (h : HitsMax f) : IsLocalHom f := by
  constructor
  intro x hx
  rw [← Ideal.span_singleton_eq_top]
  by_contra e
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ e
  obtain ⟨q,hq,rfl⟩ := h m hm
  exact q.notMem_of_isUnit hx (hle (Ideal.mem_span_singleton_self _))

lemma hitsMax_local [IsLocalRing A] [IsLocalRing B] (f : B →ₐ[R] A) [IsLocalHom f] :
    HitsMax f := by
  intro m hm
  refine ⟨maximalIdeal A,inferInstance,?_⟩
  have : m = maximalIdeal B := eq_maximalIdeal hm
  rw [this]
  ext x
  exact not_congr (isUnit_map_iff f x)

lemma hitsMax_dual : HitsMax (fstHom R A A) := by
  intro m hm
  let i := inlAlgHom R A A
  refine ⟨m.comap i.toRingHom,inferInstance,?_⟩
  ext x
  change i x.fst ∈ m ↔ _
  have : i x.fst - x ∈ m := by
    apply hm.isPrime.mem_of_pow_mem (n := 2)
    have : (i x.fst - x)^2 = 0 := by ext <;> simp [sq,i]
    rw [this]
    exact zero_mem _
  exact ⟨fun h => by simpa using m.sub_mem h this, fun h => by simpa using m.add_mem this h⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma unit_ff : IsUnit (varpi R (FF R A)) := by
  rw [← algebraMap_varpi (A := A)]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma exists_factor (ha : IsUnit (varpi R A)) (f : B →ₐ[R] A) :
    ∃ g : FF R B →ₐ[R] A, g.comp (toFF R B) = f := by
  have h (x : Submonoid.powers (varpi R B)) : IsUnit (f x) := by
    obtain ⟨_,n,rfl⟩ := x
    change IsUnit (f (varpi R B ^ n))
    rw [map_pow,map_varpi]
    exact ha.pow _
  exact ⟨IsLocalization.liftAlgHom h, AlgHom.ext (IsLocalization.lift_eq (S := FF R B) h)⟩

lemma unit_of_map (f : B →ₐ[R] A) (h : IsUnit (varpi R B)) :
    IsUnit (varpi R A) := (map_varpi f) ▸ h.map f

namespace J

/-- The probe is an open chart on the generic fibre (pointwise criterion). -/
structure Open (x : J R G B) : Prop where
  mono : ∀ {A} [CommRing A] [Algebra R A], IsUnit (varpi R A) →
    ∀ {f g : B →ₐ[R] A}, map f x = map g x → f = g
  reflects : ∀ {A T} [CommRing A] [CommRing T] [Algebra R A] [Algebra R T],
    IsUnit (varpi R A) → ∀ i : A →ₐ[R] T, HitsMax i → ∀ y : J R G A,
    (map i y).Fits x → y.Fits x

variable {x : J R G B}

lemma Open.thin (h : x.Open) : x.Thin := by
  intro T _ _ _ f g he
  have hv : (toFF R T).comp f = (toFF R T).comp g :=
    h.mono unit_ff (by rw [map_comp,map_comp,he])
  exact AlgHom.ext (fun b => toFF_injective (DFunLike.congr_fun hv b))

lemma Open.generic (h : x.Open) : x.GenericSticky := by
  intro A _ _ _ ha T _ _ _ i _
  exact h.reflects ha i (hitsMax_local i)

/-- Open restriction along an affine map, generically. -/
lemma Open.map (h : x.Open) (k : B →ₐ[R] A)
    (epi : ∀ {T} [CommRing T] [Algebra R T], IsUnit (varpi R T) →
      ∀ {f g : A →ₐ[R] T}, f.comp k = g.comp k → f = g)
    (split : ∀ {C T} [CommRing C] [CommRing T] [Algebra R C] [Algebra R T],
      IsUnit (varpi R C) → ∀ i : C →ₐ[R] T, HitsMax i →
      ∀ (f : B →ₐ[R] C) (g : A →ₐ[R] T), i.comp f = g.comp k → ∃ u : A →ₐ[R] C, u.comp k = f) :
    (map k x).Open := by
  refine ⟨fun ha _ _ e => epi ha (h.mono ha e), ?_⟩
  rintro C T _ _ _ _ ha i hi y ⟨g,hg⟩
  obtain ⟨f,rfl⟩ := h.reflects ha i hi y ⟨g.comp k,hg⟩
  obtain ⟨u,rfl⟩ := split ha i hi f g (h.mono (unit_of_map i ha) hg.symm)
  exact ⟨u,rfl⟩

lemma Open.localize (h : x.Open) (M : Submonoid B) [Algebra B A] [IsScalarTower R B A]
    [IsLocalization M A] : (x.extend A).Open := by
  refine h.map _ (fun _ _ _ => IsLocalization.algHom_ext M) ?_
  intro C T _ _ _ _ _ i hi f g he
  have := hi.localHom
  have hu (b : M) : IsUnit (f b) := IsUnit.of_map i _ (by
    rw [← AlgHom.comp_apply,he]
    exact (IsLocalization.map_units A b).map g)
  exact ⟨IsLocalization.liftAlgHom hu, AlgHom.ext (IsLocalization.lift_eq (S := A) hu)⟩

lemma open_of_base (h : (x.extend (FF R B)).Open) : x.Open := by
  constructor
  · intro A _ _ ha f g he
    obtain ⟨f,rfl⟩ := exists_factor ha f
    obtain ⟨g,rfl⟩ := exists_factor ha g
    have : f = g := h.mono ha he
    rw [this]
  · rintro C T _ _ _ _ ha i hi y ⟨g,hg⟩
    obtain ⟨g,rfl⟩ := exists_factor (unit_of_map i ha) g
    obtain ⟨f,rfl⟩ := h.reflects ha i hi y ⟨g,hg⟩
    exact ⟨f.comp (toFF R B),rfl⟩

lemma open_resolution [IsFractionRing R K] (ho : x.Open) {h : B →ₐ[R] FF R S}
    (E : Smoothen.Along h) {y : J R G S} (hy : map h x = y.extend (FF R S)) :
    ∃ w : J R G E.U.Q, w.Open ∧ y.Fits w := by
  let f := toFF R E.U.Q
  obtain ⟨k,hk⟩ := E.lift unit_ff (f.comp E.U.l) (fun a ha => by
    rw [AlgHom.comp_apply,E.U.kill _ ha,map_zero])
  obtain ⟨w,hw⟩ := (J.map_loc (A := E.U.Q)).surjective (map k x)
  refine ⟨w,open_of_base ?_,⟨E.U.t, ?_⟩⟩
  · rw [extend,hw]
    refine ho.map k ?_ ?_
    · intro T _ _ ha g g' he
      refine IsLocalization.algHom_ext (den R E.U.Q) (E.U.mono ha.isRegular ?_)
      change (g.comp f).comp _ = (g'.comp f).comp _
      rw [AlgHom.comp_assoc,AlgHom.comp_assoc,← hk,
        ← AlgHom.comp_assoc,← AlgHom.comp_assoc,he]
    · intro C T _ _ _ _ ha i hi a b he
      have := hi.localHom
      obtain ⟨u,hu⟩ := E.U.split ha i (a.comp E.v) (b.comp f)
        (fun g hg => by rw [AlgHom.comp_apply,E.kv _ hg,map_zero])
        (by rw [← AlgHom.comp_assoc,he,AlgHom.comp_assoc,hk,AlgHom.comp_assoc])
      obtain ⟨u,rfl⟩ := exists_factor ha u
      exact ⟨u,E.epi ha (by rw [AlgHom.comp_assoc,hk]; exact hu)⟩
  · obtain ⟨a,ha⟩ := exists_factor unit_ff ((toFF R S).comp E.U.t)
    have he : a.comp k = h := E.epi unit_ff (by
      rw [AlgHom.comp_assoc,hk,← AlgHom.comp_assoc]
      change (a.comp (toFF R _)).comp _ = _
      rw [ha,E.sec,AlgHom.comp_assoc,E.U.sec])
    apply (J.map_loc (B := FF R S)).injective
    change map ((toFF R S).comp E.U.t) w = y.extend (FF R S)
    rw [← ha,map_comp,hw,← map_comp,he,hy]

end J

/-- An algebra structure on A for the generic fibre, as a ring map. -/
structure GBase (R K A : Type) [CommRing R] [Field K] [CommRing A]
    [Algebra R K] [Algebra R A] where
  a : K →+* A
  eq : a.comp (algebraMap R K) = algebraMap R A

variable [IsFractionRing R K]

namespace GBase

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma comp (k : GBase R K A) (u : GBase R K B) (f : A →ₐ[R] B) :
    f.toRingHom.comp k.a = u.a := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors R)
  rw [RingHom.comp_assoc,k.eq,u.eq]
  exact RingHom.ext f.commutes

lemma unit (k : GBase R K A) : IsUnit (varpi R A) := by
  rw [varpi,← k.eq]
  exact generic_unit k.a (uniformizer_mem R)

variable (K) in
lemma of_unit (ha : IsUnit (varpi R A)) : Nonempty (GBase R K A) := by
  have := loc_uniformizer R K
  exact ⟨⟨IsLocalization.Away.lift (uniformizer R) ha,
    RingHom.ext (IsLocalization.Away.lift_eq _ ha)⟩⟩

variable (k : GBase R K A)

def value : J R G A ≃+ G.pt k.a :=
  AddEquiv.ofBijective _ (J.eval_self k.a k.eq)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma value_map (u : GBase R K B) (f : A →ₐ[R] B) (x : J R G A) :
    u.value (J.map f x) = G.map _ (k.comp u f) (k.value x) :=
  (J.naturality x (.id A) k.eq.symm _ (k.comp u f)).symm

end GBase

section Aff

-- Use this via local `letI` declarations.
abbrev affAlg (R : Type) [CommRing R] [Algebra R K] (c : G.space.AffChart) :
    Algebra R c.S :=
  (c.a.comp (algebraMap R K)).toAlgebra

variable (R) in
def affBase (c : G.space.AffChart) :
    letI := affAlg R c; GBase R K c.S :=
  letI := affAlg R c
  ⟨c.a,rfl⟩

variable (R) in
/-- The probe on an affine chart of the generic fibre. -/
def aff (c : G.space.AffChart) :
    letI := affAlg R c; J R G c.S :=
  letI := affAlg R c
  (affBase R c).value.symm c.pt

variable (c : G.space.AffChart)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma aff_map (k : GBase R K A) :
    letI := affAlg R c
    ∀ f : c.S →ₐ[R] A, k.value (J.map f (aff R c)) =
      G.space.map _ (show f.toRingHom.comp c.a = k.a from (affBase R c).comp k f) c.pt := by
  let := affAlg R c
  intro f
  rw [aff,GBase.value_map (affBase R c), AddEquiv.apply_symm_apply]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma fits_aff (k : GBase R K A) (x : J R G A) :
    letI := affAlg R c
    x.Fits (aff R c) ↔ c.contains (k.value x) := by
  let := affAlg R c
  constructor
  · rintro ⟨f,rfl⟩
    rw [aff_map]
    exact c.contains_map_pt ..
  intro h
  obtain ⟨f,hf,he⟩ := c.exists_lift h
  let f' : c.S →ₐ[R] A := { f with
    commutes' := RingHom.congr_fun (show (f.comp c.a).comp (algebraMap R K) = _ from by
      rw [hf,k.eq]) }
  exact ⟨f',k.value.injective ((aff_map c k f').trans he)⟩

variable (R)

lemma open_aff : letI := affAlg R c; (aff R c).Open := by
  let := affAlg R c
  constructor
  · intro A _ _ ha f g he
    obtain ⟨k⟩ := GBase.of_unit K ha
    exact AlgHom.coe_ringHom_injective (c.map_inj
      (((aff_map c k f).symm.trans (congrArg k.value he)).trans (aff_map c k g)))
  intro A T _ _ _ _ ha i hi y h
  obtain ⟨k⟩ := GBase.of_unit K ha
  obtain ⟨u⟩ := GBase.of_unit K (unit_of_map i ha)
  rw [fits_aff c u,k.value_map] at h
  rw [fits_aff c k]
  change c.contains (G.space.map _ (k.comp u i) (k.value y)) at h
  rw [Sch.AffChart.contains, Sch.probe_map] at h
  rintro _ ⟨p,rfl⟩
  change PrimeSpectrum A at p
  obtain ⟨m,hm,hp⟩ := Ideal.exists_le_maximal _ p.2.ne_top
  obtain ⟨q,hq,rfl⟩ := hi m hm
  let Q : PrimeSpectrum T := ⟨q,hq⟩
  have sp := (PrimeSpectrum.le_iff_specializes p
    (PrimeSpectrum.comap i.toRingHom Q)).mp hp
  exact (sp.map (G.space.probe (k.value y)).continuous).mem_open c.opens.isOpen
    (h ⟨Q,rfl⟩)

lemma smooth_aff [AlgebraicGeometry.Smooth G.space.scheme.hom] :
    letI := affAlg R c; Algebra.Smooth R c.S := by
  let := affAlg R c
  let := c.a.toAlgebra
  have : IsScalarTower R K c.S := .of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Smooth K c.S := c.smooth
  have := smooth_fraction R K
  exact .comp R K _

end Aff

lemma exists_aff (ha : IsUnit (varpi R A)) [IsLocalRing A] (x : J R G A) :
    ∃ c : G.space.AffChart, letI := affAlg R c; x.Fits (aff R c) := by
  obtain ⟨k⟩ := GBase.of_unit K ha
  obtain ⟨c,hc⟩ := G.space.exists_affChart (G.space.support (k.value x))
  exact ⟨c,(fits_aff c k _).mpr ((c.contains_iff _).mpr hc)⟩

/-- Smoothening: given a generic point on a test section, there is a
smooth open chart (open on the generic fibre) through which it factors. -/
lemma smoothen [PerfectField (ResidueField R)] [AlgebraicGeometry.Smooth G.space.scheme.hom]
    [IsLocalRing S] [Module.IsTorsionFree R S] [IsLocalRing (FF R S)]
    (hm : maximalIdeal S = Ideal.span {varpi R S}) (x : J R G S) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra R W) (w : J R G W),
      Algebra.Smooth R W ∧ w.Open ∧ x.Fits w := by
  obtain ⟨c,hc⟩ := exists_aff unit_ff (x.extend (FF R S))
  let := affAlg R c
  obtain ⟨f,hf⟩ := hc
  have := smooth_aff R c
  obtain ⟨r,hr,h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (center f)
  let L := Localization.Away r
  have hu (a : Submonoid.powers r) : IsUnit (f a) := by
    obtain ⟨_,n,rfl⟩ := a
    change IsUnit (f (r^n))
    rw [map_pow]
    exact (show IsUnit (f r) from not_not.mp hr).pow _
  let g : L →ₐ[R] FF R S := IsLocalization.liftAlgHom hu
  have hg : g.comp (alg _ _ _) = f := AlgHom.ext (IsLocalization.lift_eq (S := L) hu)
  rw [← hg,J.map_comp] at hf
  obtain ⟨E⟩ := Smoothen.Along.exists hm g
  obtain ⟨w,hw⟩ := J.open_resolution
    ((open_aff R c).localize (Submonoid.powers r)) E hf
  exact ⟨_,_,_,w,E.U.smooth,hw⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
