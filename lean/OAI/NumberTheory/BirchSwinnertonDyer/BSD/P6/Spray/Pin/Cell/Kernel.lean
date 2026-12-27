module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.FuncDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale

/-!
# A kernel with simple pole on the diagonal
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

namespace Cell
open AlgebraicGeometry Sch QP

variable {S : Type} [CommRing S] {a : k →+* S} {j : Y ⟶ ga k}
def fn (j : Y ⟶ ga k) : Y.space.Func :=
  Y.space.mkFunc (fun x => val j x) fun i w x => j.hom.naturality i w x

@[simp] lemma eval_fn (j : Y ⟶ ga k) (x : Y.space.pt a) :
    Y.space.eval x (fn j) = val j x := by simp [fn]

@[simp] lemma deval_fn (j : Y ⟶ ga k) (x : Y.space.pt a) (t : Y.space.Tangent x) :
    Y.space.deval x (fn j) t = dval j x t := by simp [deval_apply,dval]

lemma aff (fin : IsFinite j.hom.scheme.left) : Y.space.Aff :=
  ⟨isAffine_of_isAffineHom j.hom.scheme.left⟩

lemma eq_of_local [IsLocalRing S]
    (x y : Y.space.pt a) (hj : val j x = val j y)
    (i : S →+* k) [IsLocalHom i] (w : i.comp a = RingHom.id k)
    {c : Y.space.pt (.id k)} (hc : Function.Bijective (j.hom.tangent c))
    (hx : Y.space.map i w x = c) (hy : Y.space.map i w y = c) :
    x = y := by
  rw [← NatHom.tangentLocus_contains, OpenSub.contains_local] at hc
  have hc' (z : Y.space.pt a) (hz : Y.space.map i w z = c) :
      j.hom.tangentLocus.contains z := by
    rwa [OpenSub.contains_local, ← support_map i w, hz]
  have := j.hom.etale_tangentLocus
  exact congrArg Subtype.val ((j.hom.tangentLocus.ι ≫ j.hom).ext_local i w
    (x := ⟨x,hc' x hx⟩) (y := ⟨y,hc' y hy⟩) (Subtype.ext (hx.trans hy.symm)) hj)


lemma exists_local {R : Type} [CommRing R] [IsNoetherianRing R] (p : R →+* k) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A)
      (u : R →+* A) (i : A →+* k) (_ : IsLocalHom i),
      i.comp u = p ∧ ∃ h, p h ≠ 0 ∧ ∀ g, u g = 0 → h * g = 0 := by
  let I := RingHom.ker p
  have : I.IsPrime := RingHom.ker_isPrime p
  let A := Localization.AtPrime I
  have units (x : I.primeCompl) : IsUnit (p x) := isUnit_iff_ne_zero.mpr x.property
  let u := algebraMap R A
  let i : A →+* k := IsLocalization.lift units
  have comp (x) : i (u x) = p x := IsLocalization.lift_eq units _
  refine ⟨A, inferInstance, inferInstance, u, i, ⟨fun x hx => ?_⟩, RingHom.ext comp, ?_⟩
  · obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj I.primeCompl x
    apply isUnit_of_mul_isUnit_left (y := u s)
    rw [e, IsLocalization.AtPrime.isUnit_to_map_iff _ I]
    change p r ≠ 0
    rw [← comp, ← e, map_mul, comp]
    exact (hx.mul (units s)).ne_zero
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (RingHom.ker u)

  have (g : s) : ∃ h, p h ≠ 0 ∧ h * g.val = 0 := by
    have : g.val ∈ RingHom.ker u := hs ▸ Submodule.subset_span g.property
    obtain ⟨h,e⟩ := (IsLocalization.eq_iff_exists I.primeCompl A).mp
      ((RingHom.mem_ker.mp this).trans (map_zero u).symm)
    exact ⟨h,h.property,e.trans (mul_zero _)⟩
  choose h ne kill using this
  refine ⟨∏ g, h g, by rw [map_prod,Finset.prod_ne_zero_iff]; exact fun g _ => ne g, ?_⟩
  intro g hg
  change g ∈ RingHom.ker u at hg
  rw [← hs] at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,e⟩ := Finset.dvd_prod_of_mem h (Finset.mem_univ ⟨g,hg⟩)
    rw [e, mul_right_comm, kill, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,hx,hy,add_zero]
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]


lemma exists_div {R : Type} [CommRing R] [IsNoetherianRing R] (p : R →+* k) (d : R)
    (hd : p d = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A)
      (u : R →+* A) (i : A →+* k) (_ : IsLocalHom i),
      i.comp u = p ∧ u d = 0 ∧ ∃ h, p h ≠ 0 ∧ ∀ g, u g = 0 → d ∣ h * g := by
  let I := Ideal.span {d}
  let p' := Ideal.Quotient.lift I p (show I ≤ RingHom.ker p from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd))
  obtain ⟨A,_,_,v,i,_,e,h,ne,kill⟩ := exists_local p'
  obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective h
  refine ⟨A, _, inferInstance, v.comp (Ideal.Quotient.mk I), i, inferInstance,
    by rw [← RingHom.comp_assoc,e]; rfl, ?_, h, ne, fun g hg => ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self d), map_zero]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact kill _ hg


lemma func_noeth [Y.space.Aff] : IsNoetherianRing Y.space.Func := by
  have := HasRingHomProperty.Spec_iff.mp
    ((Y.space.prop_func @LocallyOfFiniteType).mp inferInstance)
  have := RingHom.finiteType_algebraMap.mp this
  exact Algebra.FiniteType.isNoetherianRing k _


def diff (g : Y.space.Func) : (Y.space.prod Y.space).Func :=
  (Sch.prodFst _ _).pullFun g - (Sch.prodSnd _ _).pullFun g

@[simp] lemma eval_diff (g : Y.space.Func) (x : (Y.space.prod Y.space).pt a) :
    (Y.space.prod Y.space).eval x (diff g) = Y.space.eval x.1 g - Y.space.eval x.2 g := by
  simp [diff]; rfl

lemma exists_kernel [Y.space.Aff] (c : Y.space.pt (.id k))
    (hc : Function.Bijective (j.hom.tangent c)) :
    ∃ H : (Y.space.prod Y.space).Func,
      (Y.space.prod Y.space).eval (f := .id k) (c,c) H ≠ 0 ∧
      ∀ g, diff (fn j) ∣ H * diff g := by
  let P := Y.space.prod Y.space
  have : (Y.prod Y).space.Aff := inferInstanceAs P.Aff
  have : IsNoetherianRing P.Func := func_noeth (Y := Y.prod Y)
  obtain ⟨A,_,_,u,i,_,e,kill,H,ne,dvd⟩ :=
    exists_div (P.eval (f := .id k) (c,c)) (diff (fn j)) (by simp [P])
  refine ⟨H,ne,fun g => dvd _ ?_⟩
  obtain ⟨x,hx⟩ := P.eval_surj (u := u) rfl
  have w : i.comp (u.comp (algebraMap k _)) = RingHom.id k := by
    rw [← RingHom.comp_assoc,e,eval_over]
  have h : P.map i w x = (c,c) :=
    eval_injective (by rw [eval_map,hx,e])

  have kill' : P.eval x (diff (fn j)) = 0 := by rw [hx]; exact kill
  simp [P,sub_eq_zero] at kill'
  have eq := eq_of_local x.1 x.2 kill' i w hc (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : P.eval x (diff g) = 0 := by simp [P,eq]
  rwa [hx] at this


def diag : (Y.space.prod Y.space).Func →ₐ[k] Y.space.Func :=
  (Sch.prodLift (𝟙 _) (𝟙 _)).pullFun

@[simp] lemma eval_diag (H) (x : Y.space.pt a) :
    Y.space.eval x (diag H) = (Y.space.prod Y.space).eval (f := a) (x,x) H :=
  eval_pullFun _ _ _

def slotMap (z : Y.space.pt (.id k)) : Y.space ⟶ (Y.space.prod Y.space) where
  app b x := (x, Y.space.map b rfl z)
  naturality := by
    intro _ _ _ _ a b i w x
    refine Prod.ext rfl ?_
    subst b
    exact (Y.space.map_map a rfl i rfl z).symm

def slot (z : Y.space.pt (.id k)) : (Y.space.prod Y.space).Func →ₐ[k] Y.space.Func :=
  (slotMap z).pullFun

@[simp] lemma eval_slot (H) (z : Y.space.pt (.id k)) (x : Y.space.pt a) :
    Y.space.eval x (slot z H) =
      (Y.space.prod Y.space).eval (f := a) (x,Y.space.map a rfl z) H :=
  eval_pullFun _ _ _


def subAt (z : Y.space.pt (.id k)) (g : Y.space.Func) : Y.space.Func :=
  g + -algebraMap k _ (Y.space.eval z g)

@[simp] lemma slot_diff (z : Y.space.pt (.id k)) (g : Y.space.Func) :
    slot z (diff g) = subAt z g :=
  func_ext fun x => by simp [subAt, sub_eq_add_neg]

@[simp] lemma eval_subAt (z : Y.space.pt (.id k)) (g : Y.space.Func) (x : Y.space.pt a) :
    Y.space.eval x (subAt z g) = Y.space.eval x g - a (Y.space.eval z g) := by
  simp [subAt, sub_eq_add_neg]

@[simp] lemma deval_subAt (z : Y.space.pt (.id k)) (g : Y.space.Func) (x : Y.space.pt a) :
    Y.space.deval x (subAt z g) = Y.space.deval x g := by
  simp [subAt]

lemma subAt_self (z : Y.space.pt (.id k)) (g : Y.space.Func) (hg : Y.space.eval z g = 0) :
    subAt z g = g := by simp [subAt,hg]


structure Kernel (j : Y ⟶ ga k) where
  H : (Y.space.prod Y.space).Func
  q : Y.space.pt (.id k) → Y.space.Func → Y.space.Func
  pole (z g) : subAt z (fn j) * q z g = slot z H * subAt z g
  cross (z g h) : subAt z g * q z h = subAt z h * q z g


theorem exists_good_kernel [Y.space.Aff] (c : Y.space.pt (.id k))
    (hc : Function.Bijective (j.hom.tangent c)) :
    ∃ D : Kernel j, Y.space.eval c (diag D.H) ≠ 0 := by
  obtain ⟨H,ne,kern⟩ := exists_kernel c hc
  choose q eq using kern
  refine ⟨⟨H*H, fun z g => slot z (H*q g), ?_, ?_⟩, ?_⟩
  · intro z g
    rw [← slot_diff, ← slot_diff, ← map_mul, ← map_mul,
      mul_left_comm, ← eq, mul_assoc]
  · intro z g h
    rw [← slot_diff, ← slot_diff, ← map_mul, ← map_mul]
    congr 1
    rw [← mul_assoc, mul_comm _ H, eq,
      show diff h * (H * q g) = H * diff h * q g by ring, eq]
    ring
  · change Y.space.eval c (diag (H*H)) ≠ 0
    rw [eval_diag,map_mul]
    exact mul_ne_zero ne ne


namespace Kernel

variable (D : Kernel j) (z : Y.space.pt (.id k))

def residue := Y.space.eval z (diag D.H)

lemma eval_slot_self : Y.space.eval z (slot z D.H) = D.residue z := by
  simp [residue]

lemma derivative (g : Y.space.Func) (t : Y.space.Tangent z) :
    Y.space.eval z (D.q z g) * dval j z t = D.residue z * Y.space.deval z g t := by
  have h := congrArg (fun f => Y.space.deval z f t) (D.pole z g)
  simpa [deval_mul,← eval_slot_self, -eval_slot] using h


lemma injective [Y.space.Aff] (ne : D.residue z ≠ 0) :
    Function.Injective (dval j z) := by
  intro t t' h
  apply tangent_ext
  intro g
  apply mul_left_cancel₀ ne
  rw [← D.derivative, ← D.derivative, h]

lemma bijective [Y.space.Aff] (ne : D.residue z ≠ 0) (hy : Y.Dim 1) :
    Function.Bijective (j.hom.tangent z) := by
  have := ga_dim k
  apply (j.hom.injective_tangent_iff_bijective 1 z).mp
  intro t t' h
  apply D.injective z ne
  exact congrArg (fun t => TrivSqZeroExt.snd (Split.val t : TrivSqZeroExt k k)) h

end Kernel

variable [Y.space.Aff]

lemma separate (x : Y.space.pt a) (z : Y.space.pt (.id k))
    (ne : x ≠ Y.space.map a rfl z) :
    ∃ g, Y.space.eval z g = 0 ∧ Y.space.eval x g ≠ 0 := by
  by_contra! h
  apply ne
  apply eval_injective
  ext g
  simpa [sub_eq_zero] using h (subAt z g) (by simp)

lemma separate_finite [IsDomain S] (x : Y.space.pt a) (s : Finset (Y.space.pt (.id k)))
    (ne : ∀ z ∈ s, x ≠ Y.space.map a rfl z) :
    ∃ g, (∀ z ∈ s, Y.space.eval z g = 0) ∧ Y.space.eval x g ≠ 0 := by
  choose g van nz using fun z : s => separate x z (ne z z.property)
  refine ⟨∏ z, g z, ?_, by rw [map_prod, Finset.prod_ne_zero_iff]; exact fun z _ => nz z⟩
  intro z hz
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ _) (van ⟨z,hz⟩)


lemma separate_derivative (hy : Y.Dim 1) (z : Y.space.pt (.id k))
    (s : Finset (Y.space.pt (.id k))) :
    ∃ g, (∀ w ∈ s, Y.space.eval w g = 0) ∧ ∃ t, Y.space.deval z g t ≠ 0 := by
  classical
  obtain ⟨h,van,nz⟩ := separate_finite z (s.erase z) (fun w hw => by
    simpa using (Finset.mem_erase.mp hw).1.symm)
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (Y.space.Tangent z) by
    rw [Y.space.finrank_tangent 1]; decide)
  obtain ⟨t,ht⟩ := exists_ne (0 : Y.space.Tangent z)
  obtain ⟨g,hg⟩ : ∃ g, Y.space.deval z g t ≠ 0 := by
    by_contra! h'
    exact ht (tangent_ext fun g => by simp [h'])
  refine ⟨h * subAt z g, ?_, t, by simp [deval_mul,nz,hg]⟩
  intro w hw
  by_cases he : w = z
  · subst w; simp
  simp [van w (Finset.mem_erase.mpr ⟨he,hw⟩)]

lemma Kernel.off (D : Kernel j) (x z : Y.space.pt (.id k)) (ne : x ≠ z)
    (g : Y.space.Func) (hx : Y.space.eval x g = 0) (hz : Y.space.eval z g = 0) :
    Y.space.eval x (D.q z g) = 0 := by
  obtain ⟨h,van,nz⟩ := separate x z (by simpa)
  simpa [van,nz,hx,hz] using congrArg (Y.space.eval x) (D.cross z h g)

end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
