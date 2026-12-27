module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Square-zero liftings

* lifts form a torsor (when nonempty) under tangent vectors with coefficients
* smooth morphisms lift Zariski locally
* étale morphisms lift uniquely and induce bijections on tangents
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {p : A →+* B} {f : R →+* A} {g : R →+* B}
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- Surjection with square-zero kernel. -/
structure SqZero (p : A →+* B) : Prop where
  surj : Function.Surjective p
  sq {x y} : p x = 0 → p y = 0 → x * y = 0

namespace SqZero

lemma nilSurj (h : SqZero p) : NilSurj p where
  surj := h.surj
  nil hx := ⟨2, (pow_two _).trans (h.sq hx hx)⟩

lemma ker_sq (h : SqZero p) : RingHom.ker p ^ 2 = ⊥ := by
  rw [pow_two, ← le_bot_iff, Ideal.mul_le]
  exact fun _ hx _ hy => h.sq hx hy

lemma quotient (I : Ideal A) (hI : I^2 = ⊥) : SqZero (Ideal.Quotient.mk I) where
  surj := Ideal.Quotient.mk_surjective
  sq {x y} hx hy := by
    rw [← Ideal.mem_bot, ← hI, pow_two]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)

variable (A M) in
lemma proj : SqZero (SplitSq.proj A M) :=
  ⟨(SplitSq.nilSurj_proj _ _).surj, SplitSq.sq_proj⟩


open BasicLoc

lemma locMap (h : SqZero p) {s : A} {t : B} (e : p s = t) : SqZero (map p e) := by
  refine ⟨(BasicLoc.nilSurj h.nilSurj e).surj, ?_⟩
  have aux {x} (hx : map p e x = 0) :
      ∃ n : ℕ, ∃ a, loc s a = x * loc s s ^ n ∧ p a = 0 := by
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s x
    have : loc t (p a) = loc t 0 := by
      rw [← map_loc e, ← ha, map_mul, hx, zero_mul, map_zero]
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq t this
    exact ⟨n+m,s^m*a,
      by rw [pow_add, ← mul_assoc, ha, map_mul, map_pow, mul_comm],
      by rw [map_mul, map_pow, e, hm, mul_zero]⟩
  intro x y hx hy
  obtain ⟨n,a,ha,ha'⟩ := aux hx
  obtain ⟨m,b,hb,hb'⟩ := aux hy
  apply ((unit s).pow (n+m)).mul_left_eq_zero.mp
  rw [pow_add, mul_mul_mul_comm, ← ha, ← hb, ← map_mul, h.sq ha' hb', map_zero]

end SqZero

namespace SplitSq

variable {I : Ideal A}

/-- Realize infinitesimal perturbations in a square-zero ideal. -/
def realize (hI : I^2 = ⊥) : TrivSqZeroExt A I →+* A where
  toFun x := x.fst + (x.snd : A)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp; abel
  map_mul' x y := by
    have h : (x.snd : A) * y.snd = 0 := by
      rw [← Ideal.mem_bot, ← hI, pow_two]
      exact Ideal.mul_mem_mul x.snd.property y.snd.property
    simp [op_smul_eq_smul, add_mul, mul_add, h]
    ring

lemma realize_apply (hI : I^2 = ⊥) (x) :
    realize hI x = x.fst + (x.snd : A) := rfl

lemma realize_incl (hI : I^2 = ⊥) (f : R →+* A) :
    (realize hI).comp ((incl A I).comp f) = f :=
  RingHom.ext fun _ => add_zero _

lemma setPullback_realize (hI : I^2 = ⊥) (h : RingHom.ker p = I) :
    SetPullback (proj A I) (realize hI) p p := by
  subst I
  constructor
  · intro x
    rw [realize_apply, map_add, show p x.snd = 0 from x.snd.property, add_zero]
    rfl
  · intro x y e k
    change x.fst = y.fst at e
    rw [realize_apply, realize_apply, e] at k
    exact TrivSqZeroExt.ext e (Subtype.ext (add_left_cancel k))
  · intro x y e
    exact ⟨⟨x, y-x, by rw [RingHom.mem_ker, map_sub, e, sub_self]⟩, rfl, add_sub_cancel ..⟩

end SplitSq

namespace Sch

variable {X Y : Sch R}

namespace Split

variable {I : Ideal A} {x : X.pt f}

/-- Add an infinitesimal perturbation to `x`. -/
def realize (hI : I^2 = ⊥) (v : X.Split x I) : X.pt f :=
  X.map _ (SplitSq.realize_incl hI f) v.val

@[simp]
lemma realize_zero (hI : I^2 = ⊥) :
    realize hI (0 : X.Split x I) = x := by
  rw [realize, zero_val]
  exact (X.map_map_eq (hij := show (RingHom.id A).comp f = f from rfl)
    (SplitSq.realize_incl hI (.id A)) _).trans (X.map_id _)

lemma app_realize (hI : I^2 = ⊥) (u : X ⟶ Y)
    {y : Y.pt f} (e : u.app f x = y) (v : X.Split x I) :
    u.app f (realize hI v) = realize hI (u.splitTo e I v) :=
  u.naturality _ (SplitSq.realize_incl hI f) _

lemma realize_injective (hI : I^2 = ⊥) : Function.Injective (realize (x := x) hI) := by
  have sq := Sch.setPullback (X := X) (SplitSq.setPullback_realize hI
    (Ideal.mk_ker ..)) (SqZero.quotient I hI).nilSurj
    (a := f) rfl (SplitSq.realize_incl hI f) rfl rfl
  exact fun v w e => ext (sq.ext (v.reduce.trans w.reduce.symm) e)

lemma range_realize (hI : I^2 = ⊥) (h : SqZero p) (h' : RingHom.ker p = I)
    (hp : p.comp f = g) (y : X.pt f) :
    y ∈ Set.range (realize (x := x) hI) ↔ X.map p hp y = X.map p hp x := by
  have sq := Sch.setPullback (X := X) (SplitSq.setPullback_realize hI h')
    h.nilSurj (a := f) rfl (SplitSq.realize_incl hI f) hp hp
  constructor
  · rintro ⟨v,rfl⟩
    have e := sq.comm v.val
    rw [v.reduce] at e
    exact e.symm
  · intro e
    obtain ⟨v,hv,k⟩ := sq.lift x y e.symm
    exact ⟨⟨v,hv⟩,k⟩

lemma reduce_realize (hI : I^2 = ⊥) (h : SqZero p) (h' : RingHom.ker p = I)
    (hp : p.comp f = g) (v : X.Split x I) :
    X.map p hp (realize hI v) = X.map p hp x :=
  (range_realize hI h h' hp _).mp ⟨v,rfl⟩

lemma map_realize (hI : I^2 = ⊥) {J : Ideal B} (hJ : J^2 = ⊥)
    (i : A →+* B) (hi : i.comp f = g)
    {y : X.pt g} (h : X.map i hi x = y) (L : I →ₛₗ[i] J)
    (hL : ∀ m, (L m : B) = i m) (v : X.Split x I) :
    X.map i hi (realize hI v) = realize hJ (map i hi h L v) := by
  rw [realize, realize, map_val, X.map_map, X.map_map]
  apply X.map_congr
  ext
  simp [SplitSq.realize_apply, hL]

end Split

end Sch

lemma SqZero.smooth_lift (h : SqZero p) {r : R →+* C} (hr : r.Smooth)
    (f : R →+* A) (k : C →+* B) (e : k.comp r = p.comp f) :
    ∃ l : C →+* A, l.comp r = f ∧ p.comp l = k := by
  let := r.toAlgebra
  let := f.toAlgebra
  let := (p.comp f).toAlgebra
  have : Algebra.Smooth R C := hr
  let k' : C →ₐ[R] B := ⟨k,RingHom.congr_fun e⟩
  let p' : A →ₐ[R] B := ⟨p,fun _ => rfl⟩
  let l := Algebra.FormallySmooth.liftOfSurjective k' p' h.surj ⟨2,h.ker_sq⟩
  exact ⟨l.toRingHom,l.comp_algebraMap,
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply k' p' h.surj ⟨2,h.ker_sq⟩)⟩

namespace Sch

variable {X Y : Sch R} {u : X ⟶ Y}

namespace AffChart

lemma exists_lift_sq (c : X.AffChart) (hc : c.a.Smooth)
    (h : SqZero p) (hp : p.comp f = g)
    (x : X.pt g) (hx : c.contains x) :
    ∃ z : X.pt f, X.map p hp z = x := by
  obtain ⟨k,hk,rfl⟩ := c.exists_lift hx
  obtain ⟨l,hl,e⟩ := h.smooth_lift hc f k (hk.trans hp.symm)
  exact ⟨X.map l hl c.pt, X.map_map_eq e _⟩

lemma MapsTo.exists_lift_sq {c : X.AffChart} {d : Y.AffChart}
    (hcd : c.MapsTo u d) (hs : hcd.map.Smooth)
    (h : SqZero p) (hp : p.comp f = g)
    (x : X.pt g) (y : Y.pt f) (hx : c.contains x) (e : u.app g x = Y.map p hp y) :
    ∃ z : X.pt f, X.map p hp z = x ∧ u.app f z = y := by
  have hy := d.contains_of_nilSurj h.nilSurj hp y (e ▸ hcd.contains hx)
  obtain ⟨k,hk,rfl⟩ := c.exists_lift hx
  obtain ⟨i,hi,rfl⟩ := d.exists_lift hy
  rw [u.naturality, ← hcd.app_pt, Y.map_map, Y.map_map] at e
  obtain ⟨l,hl,eq⟩ := h.smooth_lift hs i k (d.map_inj e)
  have he : l.comp c.a = f := by rw [← hcd.triangle, ← RingHom.comp_assoc, hl, hi]
  refine ⟨X.map l he c.pt, X.map_map_eq eq _, ?_⟩
  rw [u.naturality, ← hcd.app_pt]
  exact Y.map_map_eq hl _

end AffChart

lemma exists_pair_charts (u : X ⟶ Y) (x : X.scheme.left) :
    ∃ (c : X.AffChart) (d : Y.AffChart), x ∈ c.opens ∧ c.MapsTo u d := by
  obtain ⟨d,hd⟩ := Y.exists_affChart (u.scheme.left x)
  obtain ⟨c,hc,h⟩ := exists_affChart_le (p := x) (V := u.scheme.left ⁻¹ᵁ d.opens) hd
  exact ⟨c,d,hc,(c.mapsTo_iff u d).mpr h⟩

open BasicLoc

lemma exists_affChart_nilSurj (h : NilSurj p) (x : X.pt g)
    (P : X.AffChart → Prop) (hP : ∀ x : X.scheme.left, ∃ c, x ∈ c.opens ∧ P c)
    (m : PrimeSpectrum A) :
    ∃ s, s ∉ m.asIdeal ∧ ∃ c : X.AffChart, c.contains (X.atLoc (p s) x) ∧ P c := by
  obtain ⟨m,rfl⟩ := h.spec m
  obtain ⟨c,hm,hc⟩ := hP (X.probe x m)
  obtain ⟨t,ht,hx⟩ := c.exists_contains_atLoc x m hm
  obtain ⟨s,rfl⟩ := h.surj t
  exact ⟨s,ht,c,hx,hc⟩

lemma exists_local_lift_sq [Smooth X.scheme.hom]
    (h : SqZero p) (hp : p.comp f = g) (x : X.pt g) (m : PrimeSpectrum A) :
    ∃ s, s ∉ m.asIdeal ∧ ∃ z : X.pt ((loc s).comp f),
      X.map _ (mapBase_loc rfl hp) z = X.atLoc (p s) x := by
  obtain ⟨s,hs,c,hc,-⟩ := exists_affChart_nilSurj h.nilSurj x (fun _ => True)
    (by simpa using X.exists_affChart) m
  exact ⟨s,hs,c.exists_lift_sq c.smooth (h.locMap rfl) (mapBase_loc rfl hp) _ hc⟩

namespace NatHom

variable (u)

lemma exists_local_lift_sq [hu : Smooth u.scheme.left]
    (h : SqZero p) (hp : p.comp f = g)
    (x : X.pt g) (y : Y.pt f) (e : u.app g x = Y.map p hp y)
    (m : PrimeSpectrum A) :
    ∃ (s : A) (_ : s ∉ m.asIdeal) (z : X.pt ((loc s).comp f)),
      X.map _ (mapBase_loc rfl hp) z = X.atLoc (p s) x ∧ u.app _ z = Y.atLoc s y := by
  obtain ⟨s,hs,c,hc,d,hcd⟩ := exists_affChart_nilSurj h.nilSurj x (fun c => ∃ d, c.MapsTo u d)
    (by simpa only [exists_and_left] using exists_pair_charts u) m
  refine ⟨s,hs,hcd.exists_lift_sq (hcd.ringProp (@Smooth) hu) (h.locMap rfl)
    (mapBase_loc rfl hp) _ _ hc ?_⟩
  rw [map_atLoc _ hp, ← e]
  exact u.naturality _ _ _

set_option backward.isDefEq.respectTransparency false in
open Limits in
lemma ext_nilSurj [FormallyUnramified u.scheme.left] [LocallyOfFiniteType u.scheme.left]
    (h : NilSurj p) (hp : p.comp f = g) {x x' : X.pt f}
    (h₁ : X.map p hp x = X.map p hp x') (h₂ : u.app f x = u.app f x') : x = x' := by
  let d := pullback.diagonal u.scheme.left
  have : IsOpenImmersion d := by unfold d; infer_instance
  have e : X.probe x ≫ u.scheme.left = X.probe x' ≫ u.scheme.left := by
    rw [← probe_app, ← probe_app, h₂]
  let k := pullback.lift _ _ e
  have he : spMap p ≫ k = X.probe (X.map p hp x) ≫ d := by
    apply pullback.hom_ext
    · simp [k, d, probe_map]
    · rw [h₁]; simp [k, d, probe_map]
  have hh : Set.range k ⊆ Set.range d := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := h.spec a
    change k (spMap p a) ∈ _
    rw [← Scheme.Hom.comp_apply, he]
    exact ⟨_,rfl⟩
  apply X.probe_injective
  refine (pullback.lift_fst _ _ e).symm.trans (Eq.trans ?_ (pullback.lift_snd _ _ e))
  change k ≫ pullback.fst _ _ = k ≫ pullback.snd _ _
  rw [← IsOpenImmersion.lift_fac d k hh, Category.assoc, Category.assoc]
  unfold d
  rw [pullback.diagonal_fst, pullback.diagonal_snd]

lemma etale_setPullback [Etale u.scheme.left]
    (h : SqZero p) (hp : p.comp f = g) :
    SetPullback (X.map p hp) (u.app f) (u.app g) (Y.map p hp) where
  comm := u.naturality _ _
  ext := u.ext_nilSurj h.nilSurj hp
  lift x y e := by
    choose s hs z hz using u.exists_local_lift_sq h hp x y e
    have cov : BasicCover s := fun m => ⟨m,hs m⟩
    obtain ⟨z',hz'⟩ := glue_loc cov z (by
      intro m n
      apply u.ext_nilSurj (h.locMap rfl).nilSurj (mapBase_loc rfl hp)
      · rw [map_res_loc rfl _ _ (map_dvd p (dvd_mul_right _ _)) hp,
          map_res_loc rfl _ _ (map_dvd p (dvd_mul_left _ _)) hp,
          (hz m).1, (hz n).1, res_atLoc, res_atLoc]
      · rw [u.naturality, u.naturality, (hz m).2, (hz n).2, res_atLoc, res_atLoc])
    refine ⟨z', ext_loc (cov.map p) (fun m => ?_), ext_loc cov (fun m => ?_)⟩
    · rw [← map_atLoc rfl, hz', (hz m).1]
    · exact (u.naturality (loc (s m)) rfl z').symm.trans
        ((congrArg _ (hz' m)).trans (hz m).2)

variable (M) in
lemma bijective_splitTo [Etale u.scheme.left] {x : X.pt f} {y : Y.pt f}
    (e : u.app f x = y) : Function.Bijective (u.splitTo e M) := by
  have sq := u.etale_setPullback (f := (SplitSq.incl A M).comp f) (g := f) (SqZero.proj A M) rfl
  constructor
  · intro v w k
    have t := congrArg Split.val k
    exact Split.ext (sq.ext (v.reduce.trans w.reduce.symm) t)
  · intro v
    obtain ⟨z,h,k⟩ := sq.lift x v.val (e.trans v.reduce.symm)
    exact ⟨⟨z,h⟩, Split.ext k⟩

variable (M) in
lemma bijective_split [Etale u.scheme.left] (x : X.pt f) : Function.Bijective (u.split x M) :=
  u.bijective_splitTo M rfl

lemma bijective_tangent [Etale u.scheme.left] (x : X.pt f) :
    Function.Bijective (u.tangent x) :=
  u.bijective_split A x

end NatHom
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
