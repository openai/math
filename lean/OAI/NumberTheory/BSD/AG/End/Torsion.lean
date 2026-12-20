module

public import OAI.NumberTheory.BSD.AG.End.Isogeny
import OAI.NumberTheory.BSD.AG.Space.Affine
import OAI.NumberTheory.BSD.AG.Space.Cart
import Mathlib.RingTheory.Unramified.Field
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Torsion points

The torsion kernel is represented by a finite algebra by the
isogeny theorem. For invertible n, the algebra is formally
unramified: points reducing to zero modulo a square-zero ideal
have addition given by linear operations, hence cannot have n-torsion.
Over an algebraically closed field, the kernel is thus constant,
and the degree counts points.

A degree lemma for any constant kernel is also used for Frobenius.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)
open Function

variable {K : Type} [Field K] {E : Geo}
variable {f : Hom (Curve.over E (Spec K)) (Curve E)}

namespace Fiber

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] {d : ℕ}
  {x : Hom (Spec A) (Curve E)}

/-! ## Kernel represented by a finite algebra -/

abbrev Represents (f : Hom (Curve.over E (Spec K)) (Curve E))
    (x : Hom (Spec A) (Curve E)) : Prop :=
  Cart (Spec.map (algebraMap K A)) ((Spec.map (algebraMap K A)).pair x)
    (origin E (Spec K)) ((Hom.fst _ _).pair f)

theorem exists_represents {P : Space} {a : Hom P (Spec K)}
    {b : Hom P (Curve.over E (Spec K))}
    (h : Cart a b (origin E (Spec K)) ((Hom.fst _ _).pair f))
    [hp : Affine P] (ha : (fromSpec a).FLF d) :
    ∃ A : Type, ∃ _ : CommRing A, ∃ _ : Algebra K A, FLF K A d ∧
      ∃ x : Hom (Spec A) (Curve E), Represents f x := by
  obtain ⟨A,_,i,hi⟩ := hp.witness
  let := (a.comp i).ring.toAlgebra
  have ea : Spec.map (algebraMap K A) = a.comp i := Spec.map_ring _
  refine ⟨A, inferInstance, inferInstance, ?_, (Hom.snd _ _).comp (b.comp i), ?_⟩
  · apply RingHom.flf_algebraMap_iff.mp
    apply (RingHom.flf_comp_left_iff (Spec.scalar_bijective (A := A))).mp
    change (fromSpec (Spec.map (algebraMap K A))).FLF d
    rw [ea]
    exact ha.of_bijective_comp hi.bijective_reg
  · have eb : (a.comp i).pair ((Hom.snd _ _).comp (b.comp i)) = b.comp i :=
      Hom.ext _ _ fun p => by
        have := congrArg Prod.fst (h.comm_apply (i p))
        exact Prod.ext this rfl
    rw [Represents, ea, eb]
    exact h.precompose hi

theorem scalar_comp_spec (g : A →ₐ[K] B) :
    (Spec.map (algebraMap K A)).comp (Spec.map g.toRingHom) =
      Spec.map (algebraMap K B) :=
  congrArg Spec.map (RingHom.ext g.commutes : g.toRingHom.comp _ = _)

theorem ext (h : Represents f x) {g g' : A →ₐ[K] B}
    (e : x.comp (Spec.map g.toRingHom) = x.comp (Spec.map g'.toRingHom)) :
    g = g' := by
  have ea := (scalar_comp_spec g).trans (scalar_comp_spec g').symm
  have ep := congr (congrArg Hom.pair ea) e
  exact AlgHom.coe_ringHom_injective (Spec.map_injective
    (h.hom_ext ea ep))

theorem lift (h : Represents f x) {y : Hom (Spec B) (Curve E)}
    (hy : f.comp ((Spec.map (algebraMap K B)).pair y) = 0) :
    ∃ g : A →ₐ[K] B, x.comp (Spec.map g.toRingHom) = y := by
  obtain ⟨v,e,e'⟩ := h.exists_lift (Spec.map (algebraMap K B))
    ((Spec.map (algebraMap K B)).pair y) (congrArg (Hom.pair (Spec.map (algebraMap K B))) hy.symm)
  have he : v.ring.comp (algebraMap K A) = algebraMap K B := by
    apply Spec.map_injective
    rwa [Spec.map_comp, Spec.map_ring]
  refine ⟨⟨v.ring, DFunLike.congr_fun he⟩, ?_⟩
  change x.comp (Spec.map v.ring) = y
  rw [Spec.map_ring]
  exact Hom.congr_left e' (Hom.snd _ _)

variable {R : LR}

theorem val (h : Represents f x) (g : A →+* R) :
    f (g.comp (algebraMap K A), x g) = 0 :=
  congrArg Prod.snd (h.comm_apply g).symm

theorem val_K (h : Represents f x) (g : A →ₐ[K] K) :
    f (R := .of K) (.id _, x g.toRingHom) = 0 := by
  rw [← show g.toRingHom.comp (algebraMap K A) = .id _ from RingHom.ext g.commutes]
  exact val h (R := .of K) g.toRingHom

theorem point (h : Represents f x) (i : K →+* R) {y : Curve E R} (hy : f (i,y) = 0) :
    ∃ g : A →+* R, g.comp (algebraMap K A) = i ∧ x g = y := by
  obtain ⟨g,e,e'⟩ := h.point_lift i (i,y) (Prod.ext rfl hy.symm)
  exact ⟨g,e,congrArg Prod.snd e'⟩

theorem point_K (h : Represents f x) {y : Curve E (.of K)}
    (hy : f (.id _, y) = 0) :
    ∃ g : A →ₐ[K] K, x g.toRingHom = y := by
  obtain ⟨g,e,e'⟩ := point h (R := .of K) (.id _) hy
  exact ⟨⟨g, DFunLike.congr_fun e⟩, e'⟩

theorem point_ext (h : Represents f x) {g g' : A →+* R}
    (e : g.comp (algebraMap K A) = g'.comp (algebraMap K A))
    (e' : x g = x g') : g = g' :=
  h.point_ext e (Prod.ext e e')

/-! ## Counting constant kernels -/

def Constant (f : Hom (Curve.over E (Spec K)) (Curve E)) : Prop :=
  ∀ {R : LR} (i : K →+* R) (p : Curve E R), f (i,p) = 0 →
    ∃ q : Curve E (.of K), f (.id _,q) = 0 ∧ (Curve E).map i q = p

theorem factor (h : Represents f x) (hc : Constant f) (g : A →+* R) :
    ∃ e : A →ₐ[K] K, (g.comp (algebraMap K A)).comp e.toRingHom = g := by
  let i := g.comp (algebraMap K A)
  obtain ⟨q,hq,eq⟩ := hc i _ (val h g)
  obtain ⟨e,rfl⟩ := point_K h hq
  refine ⟨e, point_ext h ?_ (((Curve E).map_plot (R := .of K) (S := R) x.isPlot _ i).symm.trans eq)⟩
  exact RingHom.ext fun a => show i (e (algebraMap K A a)) = _ by rw [e.commutes]; rfl

theorem card (h : Represents f x) (hd : FLF K A d) (hc : Constant f) :
    Nat.card {q : Curve E (.of K) // f (.id _,q) = 0} = d := by
  let p : (A →ₐ[K] K) → {q : Curve E (.of K) // f (.id _,q) = 0} :=
    fun g => ⟨_, val_K h g⟩
  have hp : Bijective p := by
    refine ⟨fun g g' e => AlgHom.coe_ringHom_injective
      (point_ext (R := .of K) h ?_ (congrArg Subtype.val e)), fun q => ?_⟩
    · exact RingHom.ext fun a => (g.commutes a).trans (g'.commutes a).symm
    · obtain ⟨g,e⟩ := point_K h q.property
      exact ⟨g, Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective p hp), ← hd.finrank]
  have := hd.finite
  refine le_antisymm (card_algHom_le_finrank K A K) ?_
  let l : A →ₗ[K] ((A →ₐ[K] K) → K) := LinearMap.pi fun g => g.toLinearMap
  have hi : Injective l := by
    intro a b e
    refine eq_of_lr fun R g => ?_
    obtain ⟨q,hq⟩ := factor h hc g
    rw [← hq]
    exact congrArg (g.comp (algebraMap K A)) (congrFun e q)
  let := Fintype.ofFinite (A →ₐ[K] K)
  rw [Nat.card_eq_fintype_card, ← Module.finrank_pi K]
  exact LinearMap.finrank_le_finrank_of_injective hi

end Fiber

/-- For a kernel given by finite zero-locus of degree d on the curve,
if it is constant even on nonreduced test points then there are d
geometric points. -/
public theorem card_kernel {P : Space} {a : Hom P (Spec K)}
    {b : Hom P (Curve.over E (Spec K))} {d : ℕ}
    (h : Cart a b (origin E (Spec K)) ((Hom.fst _ _).pair f))
    [Affine P] (ha : (fromSpec a).FLF d)
    (hc : ∀ {R : LR} (i : K →+* R) (p : Curve E R), f (i,p) = 0 →
      ∃ q : Curve E (.of K), f (.id _,q) = 0 ∧ (Curve E).map i q = p) :
    Nat.card {q : Curve E (.of K) // f (.id _,q) = 0} = d := by
  obtain ⟨_,_,_,hd,_,hx⟩ := Fiber.exists_represents h ha
  exact Fiber.card hx hd hc

namespace Fiber

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {x : Hom (Spec A) (Curve E)}

theorem descends [Module.Finite K A] [Algebra.FormallyUnramified K A]
    [IsAlgClosed K] [IsLocalRing B] (g : A →ₐ[K] B) :
    ∃ q : A →ₐ[K] K, (algebraMap K B).comp q.toRingHom = g.toRingHom := by
  let p := (IsLocalRing.maximalIdeal B).comap g
  have hp (s : p.primeCompl) : IsUnit (g s) :=
    IsLocalRing.notMem_maximalIdeal.mp s.property
  let C := Localization.AtPrime p
  let j : A →ₐ[K] C := IsScalarTower.toAlgHom K A C
  let r : C →ₐ[K] B := IsLocalization.liftAlgHom hp
  have : Algebra.FormallyUnramified A C :=
    .of_isLocalization p.primeCompl
  have := Algebra.FormallyUnramified.comp K A C
  have := Algebra.EssFiniteType.of_isLocalization C p.primeCompl
  have := Algebra.EssFiniteType.comp K A C
  let e : K ≃ₐ[K] C := AlgEquiv.ofBijective (Algebra.ofId _ _)
    (Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing K C)
  refine ⟨e.symm.toAlgHom.comp j, RingHom.ext fun a => ?_⟩
  change algebraMap K B (e.symm (j a)) = g a
  rw [← r.commutes]
  change r (e (e.symm (j a))) = _
  rw [e.apply_symm_apply]
  exact IsLocalization.lift_eq hp a

theorem constant [Module.Finite K A] [Algebra.FormallyUnramified K A]
    [IsAlgClosed K] (h : Represents f x) :
    Constant f := by
  intro R i p hp
  obtain ⟨g,hg,rfl⟩ := point h i hp
  let := i.toAlgebra
  obtain ⟨q,e⟩ := descends (⟨g, DFunLike.congr_fun hg⟩ : A →ₐ[K] R)
  refine ⟨_, val_K h q, ?_⟩
  apply ((Curve E).map_plot (R := .of K) (S := R) x.isPlot _ i).trans
  exact congrArg x.app e

/-! ## Specialize to torsion; square-zero displacement -/

open scoped TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight
  productMap_apply_tmul productMap_left productMap_right)

lemma displacement (I : Ideal B) (hI : I ^ 2 = ⊥) {p q e : A →ₐ[K] B}
    (hp : (Ideal.Quotient.mkₐ K I).comp p = (Ideal.Quotient.mkₐ K I).comp e)
    (hq : (Ideal.Quotient.mkₐ K I).comp q = (Ideal.Quotient.mkₐ K I).comp e)
    (z : A ⊗[K] A) :
    productMap p q z + productMap e e z =
      productMap p e z + productMap e q z := by
  induction z with
  | add z w ih ih' =>
    simp only [map_add]
    exact (add_add_add_comm ..).trans ((congrArg₂ (·+·) ih ih').trans (add_add_add_comm ..))
  | tmul a b =>
    have h1 : p a - e a ∈ I :=
      Ideal.Quotient.eq.mp (DFunLike.congr_fun hp a)
    have h2 : q b - e b ∈ I :=
      Ideal.Quotient.eq.mp (DFunLike.congr_fun hq b)
    have h := Ideal.mul_mem_mul h1 h2
    rw [← sq, hI, Ideal.mem_bot] at h
    simp only [productMap_apply_tmul]
    rw [sub_mul, mul_sub, mul_sub, sub_eq_zero, sub_eq_sub_iff_add_eq_add] at h
    rw [h, add_comm]

variable {n : ℕ}

abbrev act (x : Hom (Spec A) (Curve E)) (p : A →ₐ[K] B) :=
  x.comp (Spec.map p.toRingHom)

lemma act_comp {C : Type} [CommRing C] [Algebra K C]
    (x : Hom (Spec A) (Curve E)) (p : A →ₐ[K] B) (q : B →ₐ[K] C) :
    act x (q.comp p) = (act x p).comp (Spec.map q.toRingHom) := by rfl

variable (h : Represents (n • Hom.snd (Spec K) _) x)
include h

theorem act_torsion (g : A →ₐ[K] B) : n • act x g = 0 :=
  Hom.ext _ _ fun i => val h (i.comp g.toRingHom)

theorem lift_torsion (y : Hom (Spec B) (Curve E)) (hy : n • y = 0) :
    ∃ g : A →ₐ[K] B, act x g = y := lift h hy

theorem delta : ∃ δ : A →ₐ[K] (A ⊗[K] A), ∀ p q : A →ₐ[K] B,
    act x ((productMap p q).comp δ) = act x p + act x q := by
  let l : A →ₐ[K] (A ⊗[K] A) := includeLeft
  let r : A →ₐ[K] (A ⊗[K] A) := includeRight
  obtain ⟨δ,e⟩ := lift_torsion h (act x l + act x r)
    (by rw [smul_add, act_torsion h, act_torsion h, add_zero])
  refine ⟨δ, fun p q => ?_⟩
  rw [act_comp, e]
  change act x ((productMap p q).comp includeLeft) + act x ((productMap p q).comp includeRight) = _
  rw [productMap_left, productMap_right]

theorem no_infinitesimal (hn : (n : K) ≠ 0)
    (I : Ideal B) (hI : I ^ 2 = ⊥) {y : Hom (Spec B) (Curve E)}
    (hy : n • y = 0) (hz : y.comp (Spec.map (Ideal.Quotient.mk I)) = 0) :
    y = 0 := by
  choose g he using fun j : ℕ => lift_torsion h (j • y) (by rw [smul_comm, hy, smul_zero])
  obtain ⟨δ,hd⟩ := delta (B := B) h
  have he0 : act x (g 0) = 0 := by rw [he, zero_smul]
  have hn0 : g n = g 0 := ext h (show act _ _ = act _ _ by rw [he, hy, he0])
  let q := Ideal.Quotient.mkₐ K I
  have red (j : ℕ) : q.comp (g j) = q.comp (g 0) := by
    apply ext h
    change act x _ = act x _
    rw [act_comp, he, act_comp, he0]
    change j • y.comp (Spec.map (Ideal.Quotient.mk I)) = 0
    rw [hz, smul_zero]
  have add (i j : ℕ) : (productMap (g i) (g j)).comp δ = g (i+j) := by
    apply ext h
    change act x _ = act x _
    rw [hd, he, he, he, add_smul]
  have eq : g 1 = g 0 := by
    refine AlgHom.ext fun a => ?_
    have diff (j : ℕ) : g j a - g 0 a = j • (g 1 a - g 0 a) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e : g (j+1) a + g (0+0) a = g (j+0) a + g (0+1) a := by
          have aux (i k : ℕ) : productMap (g i) (g k) (δ a) = g (i+k) a :=
            DFunLike.congr_fun (add i k) a
          have hh := displacement I hI (red j) (red 1) (δ a)
          rwa [aux, aux, aux, aux] at hh
        rw [add_zero, add_zero, zero_add] at e
        rw [succ_nsmul, ← ih, sub_add_sub_comm, ← e]
        abel
    have := diff n
    rw [hn0, sub_self, ← Nat.cast_smul_eq_nsmul K n, eq_comm, smul_eq_zero] at this
    exact sub_eq_zero.mp (this.resolve_left hn)
  rw [← one_smul ℕ y, ← he, eq, he0]

theorem unramified (hn : (n : K) ≠ 0) : Algebra.FormallyUnramified K A := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI p q e
  apply ext h
  change act x p = act x q
  apply sub_eq_zero.mp
  apply no_infinitesimal h hn I hI _ _
  · rw [smul_sub, act_torsion h, act_torsion h, sub_self]
  · change act x ((Ideal.Quotient.mkₐ K I).comp p) - act x ((Ideal.Quotient.mkₐ K I).comp q) = _
    rw [e, sub_self]

end Fiber

/-! ## Torsion counts -/

theorem torsion_result [IsogenyAPI] [IsAlgClosed K] [Smooth E K]
    (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (torsion E (.of K) n) = n ^ 2 ∧
    Fiber.Constant (n • Hom.snd (Spec K) (Curve E)) := by
  let o := origin E (Spec K)
  let f := n • Hom.snd (Spec K) (Curve E)
  let m := (Hom.fst _ _).pair f
  have hm : m.FLF (n^2) := by
    have hn' : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
    have e : m = mul E (Spec K) n := Hom.ext _ _ fun p => Prod.ext rfl (natCast_zsmul p.2 n).symm
    rw [e]
    exact flf_mul_nat (good_spec E K) n hn'
  have c := FP.cart o m
  obtain ⟨hp,h⟩ := hm c inferInstance
  obtain ⟨A,_,_,hd,x,hx⟩ := Fiber.exists_represents c
    (h.comp_of_bijective Spec.scalar_bijective)
  have := hd.finite
  have := Fiber.unramified hx hn
  have hc : Fiber.Constant f := Fiber.constant hx
  exact ⟨Fiber.card hx hd hc, hc⟩

public theorem torsionWitness [IsogenyAPI] : TorsionAPI where
  card_torsion _ _ _ _ _ n hn := (torsion_result n hn).1
  constant_torsion {E _ _ _ _ _} i {_} hn {x} hx := (torsion_result (E := E) _ hn).2 i x hx

end OAI.NumberTheory.BSD.AG.Curve
