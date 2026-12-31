module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Seed.Seed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Special
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BLaurent
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Integral

/-! # Applying Laurent gluing to sheets -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

open CategoryTheory NumberTheory.Langlands.AG Space Polynomial IsLocalRing

variable {U : Spc} {K : Type} [Field K] {p : spec K ⟶ U}
  {R : Type} [CommRing R] {f : U ⟶ spec R}

/-- Conclusions on the special-fiber rings. -/
public structure Fitting {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (i : A →+* C) (j : B →+* C) (n : ℕ) : Prop where
  connected (x y) : x^2 = x → y^2 = y → i x = j y →
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)
  split (z) : z^n = 1 → ∃ x y, x^n = 1 ∧ y^n = 1 ∧ i x * j y = z

private lemma int_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (a : A →+* B) (b : B →+* C) (ha : a.IsIntegral) (x : C) :
    (b.comp a).IsIntegralElem x ↔ b.IsIntegralElem x := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := (b.comp a).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp ha
  exact ⟨RingHom.IsIntegralElem.of_comp, isIntegral_trans (A := B) x⟩

private lemma int_poly [Algebra R K] (x k : K) :
    IsIntegral (Algebra.adjoin R ({x} : Set K)) k ↔
      (eval₂RingHom (algebraMap R K) x).IsIntegralElem k := by
  let g : R[X] →ₐ[R] K := aeval x
  suffices ∀ S : Subalgebra R K, S = g.range → (IsIntegral S k ↔ _) from
    this _ (Algebra.adjoin_singleton_eq_range_aeval _ _)
  rintro _ rfl
  exact (int_comp g.rangeRestrict.toRingHom g.range.val.toRingHom
    (RingHom.isIntegral_of_surjective _ g.rangeRestrict_surjective) k).symm

variable {s t w : Sheet U} [IsLocalRing R]

section Shadow
variable [Algebra R K]

private structure Shadow (f : U ⟶ spec R) {s : Sheet U}
    (a : s.A →+* K) (A : Subalgebra R K) : Prop where
  mem (k) : k ∈ A ↔ ∃ z, a z = k
  zero (z) : a z ∈ vanishesOnFiber A ↔ s.red f z = 0
  int (x) : (s.eval f x).IsIntegral → ∀ k, k ∈ A ↔
    IsIntegral (Algebra.adjoin R ({a x} : Set K)) k

private lemma shadow (h : Seed p)
    (e : p ≫ f = sp (algebraMap R K)) (a : s.A →+* K) (r : sp a ≫ s.u = p) :
    ∃ A, Shadow f a A := by
  let := (s.base f).toAlgebra
  have eq : a.comp (s.base f) = algebraMap R K := by
    apply sp_injective'
    rw [sp_comp,sp_base,← Category.assoc,r,e]
  let b : s.A →ₐ[R] K := ⟨a, DFunLike.congr_fun eq⟩
  refine ⟨b.range,fun _ => Iff.rfl,fun z => ?_,?_⟩
  · let I := maximalIdeal R • (⊤ : Submodule R s.A)
    have v : vanishesOnFiber b.range = I.map b.toLinearMap := by
      unfold I
      rw [Submodule.map_smul'', Submodule.map_top]
      rfl
    rw [v]
    unfold I
    rw [Ideal.smul_top_eq_map]
    constructor
    · rintro ⟨y,m,c⟩
      obtain rfl := h.inj _ _ r c
      exact Ideal.Quotient.eq_zero_iff_mem.mpr m
    · intro hz
      exact ⟨z, show z ∈ s.ideal f from Ideal.Quotient.eq_zero_iff_mem.mp hz,rfl⟩
  · intro x hx k
    have c : eval₂RingHom (algebraMap R K) (a x) = a.comp (s.eval f x) := by
      apply RingHom.ext
      intro g
      rw [← eq]
      exact (hom_eval₂ ..).symm
    rw [int_poly,c,int_comp _ _ hx]
    refine ⟨?_, h.closed _ _ r _⟩
    rintro ⟨y,rfl⟩
    exact ⟨X-C y,monic_X_sub_C _,by rw [eval₂_sub,eval₂_X,eval₂_C];exact sub_self _⟩

private lemma joint {x : s.A} (h : Basic s w x) (i : Link s w) {c : w.A →+* K}
    {A C} (ha : Shadow f (c.comp i.hom) A) (hc : Shadow f c C) :
    A ≤ C ∧ (∀ k ∈ C, ∃ n : ℕ, (c.comp i.hom) x ^ n * k ∈ A) := by
  constructor
  · intro k z
    obtain ⟨_,rfl⟩ := (ha.mem _).mp z
    exact (hc.mem _).mpr ⟨_,rfl⟩
  · intro k z
    obtain ⟨u,rfl⟩ := (hc.mem _).mp z
    obtain ⟨n,a,e⟩ := h.denom i u
    exact ⟨n,(ha.mem _).mpr ⟨a,by
      rw [RingHom.comp_apply,← e,_root_.map_mul,_root_.map_pow,mul_comm]; rfl⟩⟩

private lemma laurent (h : Seed p)
    (e : p ≫ f = sp (algebraMap R K)) {x : s.A} {y : t.A}
    (b : Biar s t x y)
    (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral)
    {i : Link s w} {j : Link t w} (o : Overlap i j)
    (c : w.A →+* K) (rc : sp c ≫ w.u = p) :
    ∃ l : LaurentData R K,
      Shadow f (c.comp i.hom) l.A ∧ Shadow f (c.comp j.hom) l.B ∧ Shadow f c l.C := by
  have r1 := (i.field c).trans rc
  have r2 := (j.field c).trans rc
  obtain ⟨A,ha⟩ := shadow h e _ r1
  obtain ⟨B,hb⟩ := shadow h e _ r2
  obtain ⟨C,hc⟩ := shadow h e _ rc
  obtain ⟨ac,u⟩ := joint (o.basic b.basic) i ha hc
  obtain ⟨bc,v⟩ := joint (o.swap.basic b.swap.basic) j hb hc
  have z := b.inv _ _ (r1.trans r2.symm)
  refine ⟨⟨_,left_ne_zero_of_mul_eq_one z,A,B,C,ha.int _ sx,?_,ac,bc,u,?_⟩,ha,hb,hc⟩
  · rw [inv_eq_of_mul_eq_one_right z]
    exact hb.int _ ty
  · rwa [inv_eq_of_mul_eq_one_right z]

section
variable {a : s.A →+* K} {A} (ha : Shadow f a A)
include ha

private lemma Shadow.contains (x) : a x ∈ A := (ha.mem _).mpr ⟨_,rfl⟩

private lemma Shadow.eq (x y) :
    a x - a y ∈ vanishesOnFiber A ↔ s.red f x = s.red f y := by
  rw [← _root_.map_sub,ha.zero,_root_.map_sub,sub_eq_zero]

private lemma Shadow.idem (x) :
    a x ^ 2 - a x ∈ vanishesOnFiber A ↔ s.red f x ^ 2 = s.red f x := by
  rw [← _root_.map_pow,ha.eq,_root_.map_pow]

private lemma Shadow.one (x) :
    a x - 1 ∈ vanishesOnFiber A ↔ s.red f x = 1 := by
  simpa only [map_one] using ha.eq x 1

private lemma Shadow.root (x) (n : ℕ) :
    a x ^ n - 1 ∈ vanishesOnFiber A ↔ s.red f x ^ n = 1 := by
  rw [← _root_.map_pow,ha.one,_root_.map_pow]

end

private lemma fitting_laurent [LaurentGluing] [StrictLocal R] [IsAlgClosed K]
    (l : LaurentData R K)
    {i : Link s w} {j : Link t w} {c : w.A →+* K}
    (ha : Shadow f (c.comp i.hom) l.A)
    (hb : Shadow f (c.comp j.hom) l.B)
    (hc : Shadow f c l.C)
    {u : s.residueRing f →+* w.residueRing f}
    {v : t.residueRing f →+* w.residueRing f}
    (eu : ∀ x, u (s.red f x) = w.red f (i.hom x))
    (ev : ∀ y, v (t.red f y) = w.red f (j.hom y))
    (n : ℕ) (unit : IsUnit (n : R)) :
    Fitting u v n := by
  have sur (s : Sheet U) : Function.Surjective (s.red f) :=
    Ideal.Quotient.mk_surjective
  constructor
  · intro x' y' hx hy e
    obtain ⟨x,rfl⟩ := sur s x'
    obtain ⟨y,rfl⟩ := sur t y'
    rw [eu,ev,← hc.eq] at e
    have law := LaurentGluing.connected l _ _ (ha.contains x) (hb.contains y)
      ((ha.idem _).mpr hx) ((hb.idem _).mpr hy) e
    rwa [ha.zero,hb.zero,ha.one,hb.one] at law
  · intro z' hz
    obtain ⟨z,rfl⟩ := sur w z'
    obtain ⟨a,ma,g,mg,ra,rg,e⟩ := LaurentGluing.split l n unit _ (hc.contains z)
      ((hc.root _ _).mpr hz)
    obtain ⟨x,rfl⟩ := (ha.mem _).mp ma
    obtain ⟨y,rfl⟩ := (hb.mem _).mp mg
    refine ⟨_,_,(ha.root _ _).mp ra,(hb.root _ _).mp rg,?_⟩
    rw [eu,ev,← _root_.map_mul,← hc.eq,_root_.map_mul]
    exact e

end Shadow

variable [StrictLocal R] {x : s.A} {y : t.A}
  {u : s.residueRing f →+* w.residueRing f}
  {v : t.residueRing f →+* w.residueRing f}

private lemma mono_idem (h : Seed p) (z : s.Through p) (m : ¬ t.Through p)
    (b : Basic s t x) (int : (s.eval f x).IsIntegral)
    (a : s.residueRing f) (ha : a ^ 2 = a) : a = 0 ∨ a = 1 := by
  obtain ⟨g,rfl⟩ := z
  obtain rfl : x = 0 := h.inj s g rfl (by rw [map_zero]; exact by_contra fun n => m ((b g).mpr n))
  let := (s.base f).toAlgebra
  have e : s.eval f 0 = (s.base f).comp (evalRingHom 0) := by
    ext <;> simp [eval]
  rw [e] at int
  have : Algebra.IsIntegral R s.A :=
    algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.tower_top _ _ int)
  have := Function.Injective.isDomain g (h.inj _ _ rfl)
  have := StrictLocal.domain_local R s.A
  have q : a * (1 - a) = 0 := by rw [mul_sub,mul_one,← sq,ha,sub_self]
  obtain ⟨t',rfl⟩ := Ideal.Quotient.mk_surjective a
  rcases isUnit_or_isUnit_one_sub_self t' with l|l
  · exact .inr (sub_eq_zero.mp ((l.map (s.red f)).mul_right_eq_zero.mp q)).symm
  · have v := l.map (s.red f)
    rw [_root_.map_sub,map_one] at v
    exact .inl (v.mul_left_eq_zero.mp q)

private lemma Fitting.swap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {i : A →+* C} {j : B →+* C} {n} (h : Fitting i j n) : Fitting j i n where
  connected _ _ hx hy e := (h.connected _ _ hy hx e.symm).imp And.symm And.symm
  split c hc := by
    obtain ⟨_,_,hx,hy,e⟩ := h.split c hc
    exact ⟨_,_,hy,hx,(mul_comm ..).trans e⟩

omit [StrictLocal R] in
private lemma sub (h : Seed p) (m : ¬ s.Through p) : Subsingleton (s.residueRing f) := by
  have := h.miss m
  exact Ideal.Quotient.mk_surjective.subsingleton

private lemma fitting_miss (h : Seed p) (m : ¬ t.Through p)
    (b : Biar s t x y) (int : (s.eval f x).IsIntegral) (j : Link t w) (n) :
    Fitting u v n := by
  constructor
  · intro a d ha _ _
    have := sub (f := f) h m
    rcases mono_idem h ((b.cover p).resolve_right m) m b.basic int a ha with e|e
    · exact .inl ⟨e, Subsingleton.elim ..⟩
    · exact .inr ⟨e, Subsingleton.elim ..⟩
  · intro _ _
    exact ⟨1,1,one_pow _,one_pow _,(sub h (m ∘ j.through)).allEq _ _⟩

private lemma fitting [LaurentGluing] [IsAlgClosed K]
    (h : Seed p) (b : Biar s t x y)
    (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral)
    {i : Link s w} {j : Link t w} (o : Overlap i j)
    (eu : ∀ z, u (s.red f z) = w.red f (i.hom z))
    (ev : ∀ z, v (t.red f z) = w.red f (j.hom z))
    (n : ℕ) (unit : IsUnit (n : R)) :
    Fitting u v n := by
  by_cases r : t.Through p
  swap; exact fitting_miss h r b sx j n
  by_cases l : s.Through p
  swap; exact (fitting_miss h l b.swap ty i n).swap
  obtain ⟨c,e⟩ := o.both l r
  let := (ringOfSpec (p ≫ f)).toAlgebra
  obtain ⟨l,ha,hb,hc⟩ := laurent h (sp_ringOfSpec _).symm b sx ty o c e
  exact fitting_laurent l ha hb hc eu ev n unit

public theorem Biar.fitting_special [LaurentGluing] [IsAlgClosed K]
    (b : Biar s t x y) (D : Special f) (h : Seed p)
    (sx : (s.eval f x).IsIntegral) (ty : (t.eval f y).IsIntegral)
    (n : ℕ) (unit : IsUnit (n : R)) :
    ∃ w, ∃ i : Link (s.special D) w, ∃ j : Link (t.special D) w,
      Overlap i j ∧ Fitting i.hom j.hom n := by
  obtain ⟨w,i,j,o⟩ := Basic.overlap b.basic
  obtain ⟨u,eu⟩ := i.lift_red D
  obtain ⟨v,ev⟩ := j.lift_red D
  exact ⟨_,u,v,o.special D u v,
    fitting h b sx ty o (DFunLike.congr_fun eu) (DFunLike.congr_fun ev) n unit⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
