module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.DVR

/-!
# Vertical unit factors on a smooth model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace BowModel
open CategoryTheory AlgebraicGeometry IsLocalRing

variable {R : Type} [CommRing R] {G : GS R} {n : ℕ}
variable {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}

def Avoid (n : ℕ) (x : G.pt f) : Prop :=
  ∀ {k : Type} [Field k] (i : S →+* k), n • G.map i rfl x ≠ 0

theorem Avoid.map {x : G.pt f} (hx : Avoid n x) (i : S →+* T) (hi : i.comp f = g) :
    Avoid n (G.map i hi x) := by
  subst g
  intro k _ j
  simpa only [GS.map_map] using! hx (j.comp i)

theorem avoid_of_residue [IsLocalRing S] [IsLocalRing T] {x : G.pt f} [G.Separated]
    (i : S →+* T) [IsLocalHom i]
    {b} {hi : ((residue T).comp i).comp f = b}
    (h : n • G.map ((residue T).comp i) hi x ≠ 0) :
    Avoid n x := by
  subst b
  intro k _ j hj
  let m := RingHom.ker j
  let q := Ideal.Quotient.mk m
  have : n • G.map q rfl x = 0 := by
    apply G.map_injective_sep (RingHom.kerLift_injective j) rfl
    rw [map_nsmul, GS.map_map, map_zero]
    exact hj
  let r := Ideal.Quotient.lift m ((residue T).comp i) fun a ha => (residue_eq_zero_iff _).mpr
    (show ¬ IsUnit (i a) from (isUnit_map_iff i a).not.mpr
      (le_maximalIdeal (RingHom.ker_isPrime j).ne_top ha))
  apply h
  change n • G.map (r.comp q) rfl x = 0
  have hr := congrArg (G.map r rfl) this
  rw [map_nsmul, GS.map_map, map_zero] at hr
  exact hr

variable [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K]

structure GenericUnit (G : GS R) (n : ℕ) where
  val {S : Type} [CommRing S] (f : K →+* S) (x : G.pt (f.comp (algebraMap R K)))
    (hx : Avoid n x) : Sˣ
  nat {S T : Type} [CommRing S] [CommRing T]
    (f : K →+* S) (x) (hx : Avoid n x) (i : S →+* T)
    {g} (hi : i.comp f = g) :
    i (val f x hx) = val g (G.map i (by rw [← hi]; rfl) x) (hx.map _ _)

namespace GenericUnit
open Neron
variable {K} [IsFractionRing R K] (u : GenericUnit K G n)
private abbrev stalkVal (A : Type) [CommRing A] [Algebra R A]
    (x : G.pts A) (hx : Avoid n x) :=
  u.val (FF.base R K A) (G.map _ FF.base_sq x) (hx.map _ _)

variable (R K) in
private def primeK : Kˣ := (IsLocalization.map_units K ⟨_,uniformizer_mem R⟩).unit

private lemma specialize (A : Type) [CommRing A] [Algebra R A]
    (x : G.pts A) (hx : Avoid n x) (f : K →+* T) (i : A →+* T)
    (hi : i.comp (algebraMap R A) = f.comp (algebraMap R K))
    (k : ℤ) (v : Aˣ)
    (hu : u.stalkVal A x hx = FF.integral R A v * FF.scale R A ^ k) :
    u.val f (G.map i hi x) (hx.map _ _) = Units.map i.toMonoidHom v *
      Units.map f.toMonoidHom (primeK R K) ^ k := by
  let j : FF R A →+* T := IsLocalization.lift (generic_units f i hi)
  have j1 : j.comp (algebraMap A _) = i := IsLocalization.lift_comp _
  have j2 : j.comp (FF.base R K A) = f :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (by
      rw [RingHom.comp_assoc, ← FF.base_sq, ← RingHom.comp_assoc, j1, hi])
  have e := u.nat (FF.base R K A) (G.map _ FF.base_sq x) (hx.map _ _) j j2

  have e1 : u.val f (G.map i hi x) (hx.map _ _) =
      Units.map j.toMonoidHom (u.stalkVal A x hx) := by
    simp only [G.map_map_eq (hij := hi) j1] at e
    exact Units.ext e.symm
  have e2 : Units.map j.toMonoidHom (FF.scale R A) = Units.map f.toMonoidHom (primeK R K) :=
    Units.ext ((RingHom.congr_fun j1 (varpi R A)).trans (RingHom.congr_fun hi _))
  rw [e1, hu, map_mul, map_zpow, e2]
  exact congrArg (· * _) (Units.ext (RingHom.congr_fun j1 _))

variable [G.IsSmooth]

private lemma reg (x : G.space.scheme.left) :
    Module.IsTorsionFree R (G.space.stalk x) ∧
    (¬ IsUnit (varpi R (G.space.stalk x)) → Prime (varpi R (G.space.stalk x))) := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart x
  let L := G.space.stalk x
  let := c.a.toAlgebra
  let := (c.germ hc).toAlgebra
  have : IsScalarTower R c.S L := .of_algebraMap_eq' (c.germ_a hc).symm
  let M := (c.prime hc).asIdeal.primeCompl
  have : IsLocalization M L := c.stalk_isLocalization hc
  have : Algebra.Smooth R c.S := c.smooth
  have : Algebra.FormallySmooth c.S L := .of_isLocalization M
  have : Algebra.EssFiniteType c.S L := .of_isLocalization L M
  have : Module.Flat c.S L := IsLocalization.flat L M
  have := Module.Flat.trans R c.S L
  have := Algebra.FormallySmooth.comp R c.S L
  have := Algebra.EssFiniteType.comp R c.S L
  exact ⟨inferInstance, prime_varpi R _⟩

private lemma genericPt (R : Type) [CommRing R] [IsLocalRing R] (X : Sch R)
    [IrreducibleSpace (X.bc (residue R)).scheme.left] :
    ∃ y : X.scheme.left, X.scheme.hom y = closedPoint R ∧
      ∀ x, X.scheme.hom x = closedPoint R → y ⤳ x := by
  have pb := X.isPullback_bc (residue R)
  refine ⟨X.bcProj (residue R) (genericPoint _), ?_, fun x hx => ?_⟩
  · rw [← Scheme.Hom.comp_apply,pb.w,Scheme.Hom.comp_apply]
    exact (congrArg (spMap (residue R)) (Subsingleton.elim ..)).trans (comap_closedPoint (residue R))
  · have e := Scheme.image_preimage_eq_of_isPullback pb.flip Set.univ
    have : x ∈ Set.range (X.bcProj (residue R)) := by
      simp only [Set.preimage_univ, Set.image_univ] at e
      rw [e]
      exact ⟨_, (comap_closedPoint (residue R)).trans hx.symm⟩
    obtain ⟨y,rfl⟩ := this
    exact (genericPoint_specializes y).map (X.bcProj (residue R)).continuous

private abbrev pnt (x : G.space.scheme.left) : G.pts (G.space.stalk x) :=
  G.space.localPt x

private abbrev Factors [Algebra R S] (x : G.pts S) (k : ℤ) :=
  ∃ h v, u.stalkVal S x h = FF.integral R _ v * FF.scale R _ ^ k

omit [G.IsSmooth] in
private lemma map [Algebra R S] [Algebra R T] {x : G.pts S} {k}
    (h : u.Factors x k) (r : S →ₐ[R] T) :
    u.Factors (G.map _ r.comp_algebraMap x) k := by
  obtain ⟨hx,v,hv⟩ := h
  refine ⟨hx.map _ _, Units.map r.toMonoidHom v, ?_⟩
  let φ := FF.map r
  have e := u.nat (FF.base R K S) (G.map _ FF.base_sq x) (hx.map _ _)
    _ (FF.map_base r)
  have ef : φ.toRingHom.comp (algebraMap S _) =
      (algebraMap T _).comp ↑r := RingHom.ext (FF.map_toFF r)
  suffices u.stalkVal _ _ (hx.map _ r.comp_algebraMap) =
      FF.mapUnit R r (u.stalkVal _ _ hx) by
    rw [this, hv, map_mul, map_zpow, FF.map_integral, FF.map_scale]
    rfl
  apply Units.ext
  have he : φ.toRingHom.comp ((FF.base R K S).comp (algebraMap R K)) =
      (FF.base R K T).comp (algebraMap R K) :=
    (RingHom.comp_assoc ..).symm.trans (congrArg (·.comp (algebraMap R K)) (FF.map_base r))
  have eq : G.map _ he (G.map _ FF.base_sq x) =
      G.map _ (FF.base_sq (K := K)) (G.map _ r.comp_algebraMap x) :=
    Eq.trans (G.map_map_eq ef x) (G.map_map _ r.comp_algebraMap _ FF.base_sq x).symm
  refine Eq.trans ?_ e.symm
  unfold stalkVal
  congr 2
  exact eq.symm

omit [G.IsSmooth] in
private lemma unique [Algebra R S] [Module.IsTorsionFree R S] {x : G.pts S} {k l}
    (hp : ¬ IsUnit (varpi R S)) (h : u.Factors x k) (h' : u.Factors x l) : k = l := by
  obtain ⟨hx,v,e⟩ := h
  obtain ⟨_,v',e'⟩ := h'
  apply sub_eq_zero.mp
  refine FF.scale_zpow hp (k - l) (v⁻¹ * v') ?_
  have e'' := e.symm.trans e'
  rw [zpow_sub, map_mul, map_inv]
  apply (mul_right_inj (a := FF.integral R S v)).mp
  rw [← mul_assoc, e'', mul_inv_cancel_right, mul_inv_cancel_left]

variable [IrreducibleSpace (G.space.bc (residue R)).scheme.left]

private lemma uniformOrd :
    ∃ k, ∀ x, G.space.scheme.hom x = closedPoint R →
      Avoid n (pnt x) → u.Factors (pnt x) k := by
  obtain ⟨y,hy,gen⟩ := genericPt R G.space
  have pp : ¬ IsUnit (varpi R (G.space.stalk y)) := by
    have : IsLocalHom (algebraMap R (G.space.stalk y)) := by
      rw [isLocalHom_iff_comap_closedPoint]
      change spMap (algebraMap R (G.space.stalk y)) _ = _
      rw [← G.space.probe_over (pnt y), Scheme.Hom.comp_apply]
      exact (congrArg _ (G.space.support_localPt y)).trans hy
    exact (isUnit_map_iff _ _).not.mpr (irreducible_uniformizer R).not_isUnit
  have : ∃ k, ∀ l, u.Factors (pnt y) l → k = l := by
    by_cases h : ∃ k, u.Factors (pnt y) k
    · obtain ⟨k,hk⟩ := h
      have := (reg y).1
      exact ⟨k,fun _ => u.unique pp hk⟩
    · exact ⟨0,fun l hl => (h ⟨l,hl⟩).elim⟩
  obtain ⟨k,hk⟩ := this
  refine ⟨k,fun x hx ha => ?_⟩
  obtain ⟨h1,h2⟩ := reg x
  obtain ⟨l,v,hv⟩ := FF.factor h2 (u.stalkVal _ _ ha)
  have h : u.Factors (pnt x) l := ⟨ha,v,hv⟩
  rwa [hk l]
  rw [show pnt y = _ from (Sch.map_stalkRes (gen x hx)).symm]
  exact u.map h _

variable [G.Separated]

/-- After a uniform scalar, generic-fiber values are units. -/
def Reads (c : Kˣ) {a : R →+* S} (x : G.pt a) (v : Sˣ) : Prop :=
  ∃ hx : Avoid n x, ∀ {T : Type} [CommRing T] (f : K →+* T) (i : S →+* T)
    (hi : i.comp a = f.comp (algebraMap R K)),
      ↑(u.val f (G.map i hi x) (hx.map _ _)) = i v * f c

/-- Values agree mod any test ring to which the points agree. -/
theorem uniform (a : R →+* S) [IsLocalRing S] [IsLocalHom a] :
    ∃ c, ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (i : S →+* T) [IsLocalHom i] (x y : G.pt a),
      n • G.map (residue S) rfl x ≠ 0 →
      G.map i rfl x = G.map i rfl y →
      ∃ v w, u.Reads c x v ∧ u.Reads c y w ∧ i v = i w := by
  obtain ⟨k,hk⟩ := u.uniformOrd
  refine ⟨primeK R K ^ k, ?_⟩
  intro T _ _ i _ x y hx hi
  let p := G.space.support x
  have hp : G.space.scheme.hom p = closedPoint R := by
    rw [show p = G.space.support x from rfl, Sch.support, ← Scheme.Hom.comp_apply, Sch.probe_over]
    exact comap_closedPoint a
  have hs : G.space.support y = p := by
    rw [← G.space.support_map i rfl y]
    change G.space.support (G.map i _ y) = _
    rw [← hi]
    exact G.space.support_map ..

  obtain ⟨r,hr,hxr,lr⟩ := Sch.exists_map_localPt_of_eq (show G.space.support x = p from rfl)
  obtain ⟨s,hsp,hys,-⟩ := Sch.exists_map_localPt_of_eq hs
  change G.map r hr (pnt p) = x at hxr
  change G.map s hsp (pnt p) = y at hys
  rw [← hxr] at hx
  rw [← hxr, ← hys] at hi ⊢
  rw [G.map_map] at hx
  obtain ⟨ha,v,hv⟩ := hk p hp (avoid_of_residue r hx)
  have aux (t : _ →+* S) (ht) : u.Reads (primeK R K ^ k)
      (G.map t ht (pnt p) : G.pt a) (Units.map t.toMonoidHom v) := by
    refine ⟨ha.map _ _, fun f j hj => ?_⟩
    simp only [G.map_map]
    rw [u.specialize _ _ ha _ _ _ k v hv]
    rw [← map_zpow]
    rfl
  rw [G.map_map, G.map_map] at hi
  exact ⟨_,_,aux r hr, aux s hsp,
    RingHom.congr_fun (G.space.localPt_inj _ hi) v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.GenericUnit
