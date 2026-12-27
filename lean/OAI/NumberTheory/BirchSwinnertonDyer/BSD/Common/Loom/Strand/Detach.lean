module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Strand.Strand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass

/-! Detaching a root from a triple. This step is fpqc bookkeeping. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom.Strand

variable {R : Type} [CommRing R] {n : ℕ}

open PrimeSpectrum

lemma pair_ff {a b : R} (h : IsCoprime a b) :
    (algebraMap R (Localization.Away a × Localization.Away b)).FaithfullyFlat := by
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  let S := fun i => Localization.Away (![a,b] i)
  have (i : Fin 2) : Module.Flat R (S i) := IsLocalization.flat _ (Submonoid.powers (![a,b] i))
  have : Module.Flat R (Localization.Away a × Localization.Away b) :=
    .of_linearEquiv (((DirectSum.linearEquivFunOnFintype R _ S).trans (LinearEquiv.piFinTwo R S)).symm)
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  have ha : a ∉ p.asIdeal ∨ b ∉ p.asIdeal := by
    by_contra! f
    obtain ⟨u,v,eq⟩ := h
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (eq ▸ p.asIdeal.add_mem (Ideal.mul_mem_left _ _ f.1) (Ideal.mul_mem_left _ _ f.2)))
  have l (x : R) (hx : x ∉ p.asIdeal) : p ∈ Set.range (comap (algebraMap R (Localization.Away x))) :=
    by rw [localization_away_comap_range _ x]; exact hx
  cases ha with
  | inl na =>
    obtain ⟨q,rfl⟩ := l a na
    exact ⟨comap (RingHom.fst ..) q,rfl⟩
  | inr nb =>
    obtain ⟨q,rfl⟩ := l b nb
    exact ⟨comap (RingHom.snd ..) q,rfl⟩

open Polynomial in
lemma adjoining (a : R) (n : ℕ) :
    ∃ (T : Type) (_ : CommRing T) (f : R →+* T), f.FaithfullyFlat ∧ ∃ x, x^(n+1) = f a := by
  cases subsingleton_or_nontrivial R
  · exact ⟨R,_,_, ff_id R, 0, Subsingleton.elim ..⟩

  let p := X^(n+1) - C a
  let b := AdjoinRoot.powerBasis' (show p.Monic from monic_X_pow_sub_C _ (by omega))
  have : Nonempty (Fin b.dim) := ⟨⟨0,show 0 < p.natDegree by rw [natDegree_X_pow_sub_C]; omega⟩⟩
  refine ⟨AdjoinRoot p,_,algebraMap R _,RingHom.faithfullyFlat_algebraMap_iff.mpr
    (.of_linearEquiv _ _ b.basis.repr), AdjoinRoot.root p, ?_⟩
  simpa [p,sub_eq_zero] using AdjoinRoot.eval₂_root p

variable {a b c : R}

lemma half {s} (ha : s^(n+1) = a) (h : a*b = c^(n+1)) :
    ∃ x y : Localization.Away a, x^(n+1) = algebraMap R _ a ∧
      y^(n+1) = algebraMap R _ b ∧ x*y = algebraMap R _ c := by
  let f := algebraMap R (Localization.Away a)
  have u : IsUnit (f a) := IsLocalization.Away.algebraMap_isUnit a
  have e : (f s)^(n+1) = f a := by rw [← map_pow,ha]
  have v : IsUnit (f s) := (isUnit_pow_iff (Nat.succ_ne_zero n)).mp (e.symm ▸ u)
  let t := (v.unit⁻¹: (Localization.Away a)ˣ).val * f c
  have d : f s * t = f c := by rw [← mul_assoc,v.mul_val_inv,one_mul]
  refine ⟨_,_,e,u.mul_left_cancel ?_,d⟩
  change _ = _ * f b
  rw [← map_mul,h,map_pow,← e, ← mul_pow,d]

lemma local_pair' (u : IsCoprime a b) (h : a*b = c^(n+1))
    {s t} (ha : s^(n+1) = a) (hb : t^(n+1) = b) :
    ∃ (T : Type) (_ : CommRing T) (f : R →+* T), f.FaithfullyFlat ∧ ∃ x y,
      x^(n+1) = f a ∧ y^(n+1) = f b ∧ x*y = f c := by
  obtain ⟨p,q,x,y,e⟩ := half ha h
  obtain ⟨r,s,m,n,d⟩ := half hb ((mul_comm ..).trans h)
  exact ⟨_,_,_,pair_ff u,(p,s),(q,r),Prod.ext x n,Prod.ext y m,Prod.ext e ((mul_comm ..).trans d)⟩

lemma local_pair (u : IsCoprime a b) (h : a*b = c^(n+1)) :
    ∃ (T : Type) (_ : CommRing T) (f : R →+* T), f.FaithfullyFlat ∧ ∃ x y,
      x^(n+1) = f a ∧ y^(n+1) = f b ∧ x*y = f c := by
  obtain ⟨_,_,i,hi,s,hs⟩ := adjoining a n
  obtain ⟨_,_,j,hj,t,ht⟩ := adjoining (i b) n
  let f := j.comp i
  obtain ⟨T,_,k,hk,z⟩ := local_pair' (u.map f) (c := f c)
    (by rw [← map_mul,h,map_pow]) ((map_pow j s _).symm.trans (congrArg j hs)) ht
  exact ⟨_,_,_, ff_comp (ff_comp hi hj) hk,z⟩

lemma scale_pair {s t x y : R} (c : IsCoprime s t) (e : x*t = s*y) :
    ∃ z, z*s=x ∧ z*t=y := by
  obtain ⟨a,b,h⟩ := c
  refine ⟨a*x + b*y, ?_,?_⟩
  · linear_combination x*h - b*e
  · linear_combination y*h + a*e

lemma test_pair {s t x y : R} (c : IsCoprime s t)
    (e : x*s=y*s) (h : x*t=y*t) : x = y := by
  obtain ⟨a,b,d⟩ := c
  linear_combination a*e + b*h - (x-y)*d

open Ctx

variable {X : Sch R} {C : Ctx X}

structure Paid (n : ℕ) (V : Three C.Code) (y : Three C.Palette) : Prop extends Triple V y where
  match_codes : V.1 * V.2.1 = V.2.2 ^ (n+1)
  eq : y.1 * y.2.1 = y.2.2 ^ (n+1)
  cuts : Cuts y.1 y.2.1

namespace Paid

variable {V : Three C.Code} {y : Three C.Palette}
variable (h : Paid n V y)

@[ext] structure Node (_h : Paid n V y) (p : X.Arg) where
  k : C p
  s : p
  t : p
  l : s^(n+1) = Ctx.read k y.1
  r : t^(n+1) = Ctx.read k y.2.1
  c : s*t = Ctx.read k y.2.2

variable {p : X.Arg}

@[instance_reducible] def refine : Ctx X where
  obj := h.Node
  map i u := {
    k := C.map i u.k
    s := i.φ u.s
    t := i.φ u.t
    l := by rw [← map_pow,u.l,y.1.natural]
    r := by rw [← map_pow,u.r,y.2.1.natural]
    c := by rw [← map_mul,u.c,y.2.2.natural] }
  map_id u := Node.ext (C.map_id u.k) rfl rfl
  map_map i j u := Node.ext (C.map_map i j u.k) rfl rfl
  cover p := by
    obtain ⟨q,i,hi,⟨k⟩⟩ := C.cover p
    have E := congrArg (Ctx.read k) h.eq
    rw [map_mul,map_pow] at E
    obtain ⟨_,_,f,hf,s,t,l,r,c⟩ := local_pair (h.cuts.coprime k) E
    let j := q.to (.of f)
    exact ⟨_,i ≫ j,ff_comp hi hf,⟨C.map j k,s,t,l.trans (y.1.natural j k),
      r.trans (y.2.1.natural j k),c.trans (y.2.2.natural j k)⟩⟩

def forget : h.refine ⟶ C := ⟨Node.k,fun _ _ => rfl⟩

variable (u v : h.Node p)

lemma test_pow : IsCoprime (u.s^(n+1)) (v.t^(n+1)) := by
  rw [u.l,v.r,h.right.paint u.k v.k,isCoprime_mul_unit_left_right (Units.isUnit _)]
  exact h.cuts.coprime u.k

lemma test : IsCoprime u.s v.t :=
  ((h.test_pow u v).of_isCoprime_of_dvd_left (dvd_pow_self _ (by omega))).of_isCoprime_of_dvd_right
    (dvd_pow_self _ (by omega))

lemma exists_shift :
    ∃ z : pˣ, z^(n+1) = V.1.app u.k v.k ∧
      z.val * u.s = v.s ∧ z.val * v.t = (V.2.2.app u.k v.k).val * u.t := by
  obtain ⟨z,l,r⟩ := scale_pair (h.test u v)
    (show v.s*v.t = u.s * ((V.2.2.app u.k v.k).val * u.t) from by
      rw [v.c,mul_left_comm,u.c,h.cross.paint u.k v.k])
  have e := congrArg (fun w => (w.app u.k v.k).val) h.match_codes
  simp only [Code.mul_app,Code.pow_app,Units.val_mul,Units.val_pow_eq_pow_val] at e
  have ez : z^(n+1) = (V.1.app u.k v.k).val := by
    apply test_pair (h.test_pow u v)
    · rw [← mul_pow,l,v.l,u.l,h.left.paint u.k v.k]
    · rw [← mul_pow,r,mul_pow, ← e,v.r,u.r,h.right.paint u.k v.k,mul_assoc]
  have uz : IsUnit z := (isUnit_pow_iff (Nat.succ_ne_zero n)).mp (ez.symm ▸ Units.isUnit _)
  exact ⟨uz.unit,Units.ext ez,l,r⟩

def shift : pˣ := (h.exists_shift u v).choose

lemma L : (h.shift u v).val * u.s = v.s :=
  (h.exists_shift u v).choose_spec.2.1
lemma R' : (h.shift u v).val * v.t = (V.2.2.app u.k v.k).val * u.t :=
  (h.exists_shift u v).choose_spec.2.2

lemma uniq (z : pˣ) (l : z.val * u.s = v.s)
    (r : z.val * v.t = (V.2.2.app u.k v.k).val * u.t) : h.shift u v = z :=
  Units.ext (test_pair (h.test u v) ((h.L u v).trans l.symm) ((h.R' u v).trans r.symm))

def thread : h.refine.Code where
  app := h.shift
  cocycle a b c := by
    refine (h.uniq a c _ ?_ ?_).symm
    · rw [Units.val_mul,mul_comm _ (h.shift b c).val,mul_assoc,L,L]
    · rw [Units.val_mul,mul_assoc,R',mul_left_comm,R', ← mul_assoc,mul_comm (V.2.2.app b.k c.k).val,
        ← Units.val_mul,Code.cocycle]
  naturality i a b := by
    apply uniq
    · change i.φ _ * i.φ a.s = i.φ b.s
      rw [← map_mul,L]
    · change i.φ _ * i.φ b.t = (V.2.2.app (C.map i a.k) (C.map i b.k)).val * i.φ a.t
      rw [← map_mul,R',map_mul,V.2.2.naturality]
      rfl

lemma thread_pow : h.thread^(n+1) = Code.restrict h.forget V.1 :=
  Code.ext fun _ a b => (Code.pow_app ..).trans (h.exists_shift a b).choose_spec.1

variable {k : Type} [Field k]
variable {f : R →+* k} {D : Ctx (X.bc f)}
variable (i : D ⟶ C.bc f)
variable {U : Two D.Code} {x : Two D.Palette}

def onFiber (w : tri (dawn i).glaze y = claim n x) : D ⟶ h.refine.bc f where
  app d := {
    k := i.app d
    s := Ctx.read d x.1
    t := Ctx.read d x.2
    l := (map_pow _ _ _).symm.trans (congrArg (fun z => Ctx.read d z.1) w.symm)
    r := (map_pow _ _ _).symm.trans (congrArg (fun z => Ctx.read d z.2.1) w.symm)
    c := (map_mul _ _ _).symm.trans (congrArg (fun z => Ctx.read d z.2.2) w.symm) }
  naturality j d := Node.ext (i.naturality j d) (x.1.natural j d).symm (x.2.natural j d).symm

lemma fiber_thread (hx : Pair U x) (w : tri (dawn i).glaze y = claim n x)
    (hU : sun i V.2.2 = U.1 * U.2) :
    sun (h.onFiber i w) h.thread = U.1 := by
  refine Code.ext fun p s t => h.uniq (p := p.unbc f)
    ((h.onFiber i w).app s) ((h.onFiber i w).app t) _ (hx.left.paint s t).symm ?_
  change (U.1.app s t).val * Ctx.read t x.2 =
      ((sun i V.2.2).app s t).val * Ctx.read s x.2
  rw [hx.right.paint s t,hU,Code.mul_app,Units.val_mul,mul_assoc]

end Paid

lemma pow_cl (w : C.Code) (m : ℕ) : (w^m).cl = m • w.cl := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,Code.cl_mul,ih,succ_nsmul]

variable {k : Type} [Field k] {f : R →+* k} {D : Ctx (X.bc f)}

lemma sun_cl (i : D ⟶ C.bc f) (w : C.Code) : (sun i w).cl = X.bcCls f w.cl :=
  (Code.cl_restrict ..).trans (Code.cl_bc ..)

lemma detach (i : D ⟶ C.bc f) {V : Three C.Code} {y : Three C.Palette} (h : Paid n V y)
    {U : Two D.Code} {x} (hx : Pair U x) (w : tri (dawn i).glaze y = claim n x)
    (e : tri (sun i) V = claim n U) :
    ∃ M : X.Pics, (n+1) • M = V.1.cl ∧ X.bcCls f M = U.1.cl :=
  ⟨h.thread.cl, by rw [← pow_cl,h.thread_pow,Code.cl_restrict],
   (sun_cl ..).symm.trans (congrArg _ (h.fiber_thread i hx w (congrArg (fun z => z.2.2) e)))⟩

end BSD.Common.Loom.Strand

end OAI.NumberTheory.BirchSwinnertonDyer
