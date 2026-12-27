module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Basis

/-!
# Reading a finite group scheme portrait

One monic polynomial per Henselian factor. Its roots encode points
over any local ring.

See [Results](../../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Portrait

open scoped Classical
open Polynomial

variable {R k : Type} [CommRing R] [Field k] [IsAlgClosed k]
  {ρ : R →+* k} [Closed ρ] {G : GS R} [G.FiniteFree]
  (p : Portrait ρ G) (P : G.pt ρ)

lemma card_mul_d : Nat.card (G.pt ρ) * p.d = G.finOrder := by
  have := ρ.domain_nontrivial
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  exact (Module.finrank_eq_card_basis p.basis).trans (by simp [Nat.card_eq_fintype_card]) |>.symm

def rep (x : G.Func) : R[X] :=
  ∑ i : Fin p.d, C (p.basis.repr x (P,i)) * X^i.val

def F : R[X] := X^p.d - p.rep P (idem P * p.z^p.d)

private lemma sum_eval (f : Fin p.d → R) :
    idem P * aeval p.z (∑ i, C (f i) * X^i.val) = ∑ i, f i • p.basis (P,i) := by
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,aeval_C,map_pow,aeval_X,p.basis_apply, Algebra.smul_def,mul_left_comm]

lemma rep_eval (x : G.Func) :
    idem P * aeval p.z (p.rep P x) = idem P * x := by
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  have h := congrArg (idem P * ·) (p.basis.sum_repr x)
  rw [rep,sum_eval,← h,Fintype.sum_prod_type,Finset.mul_sum,
    Finset.sum_eq_single P _ (by simp)]
  · simp [Finset.mul_sum, basis_apply, ← mul_assoc,idem_mul]
  · intro Q _ hQ
    simp [Finset.mul_sum, basis_apply, ← mul_assoc,idem_mul, Ne.symm hQ]

lemma F_eval : idem P * aeval p.z (p.F P) = 0 := by
  rw [F,map_sub,map_pow,aeval_X,mul_sub,rep_eval,← mul_assoc,(idem_sq _).eq,sub_self]

lemma rep_degree (x : G.Func) : (p.rep P x).degree < p.d := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [rep, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul_X_pow, _root_.ite_eq_right]
  exact ne_of_gt (lt_of_lt_of_le i.isLt (by exact_mod_cast hn))

lemma monic : (p.F P).Monic := monic_X_pow_sub (p.rep_degree P _)

lemma degree : (p.F P).degree = p.d := by
  have := ρ.domain_nontrivial
  rw [F,degree_sub_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact p.rep_degree P _

lemma natDegree : (p.F P).natDegree = p.d := natDegree_eq_of_degree_eq_some (p.degree P)

lemma reduction : (p.F P).map ρ = X^p.d := by
  have := finite_pts ρ G
  let := Fintype.ofFinite (G.pt ρ)
  simp [F,rep,Polynomial.map_sum, repr_vanish ρ G p.basis (p.vanishes P)]

lemma small_zero {f : R[X]} (hd : f.degree < (p.F P).degree)
    (h : idem P * aeval p.z f = 0) : f = 0 := by
  by_contra hn
  have hf := (natDegree_lt_natDegree_iff hn).mpr hd
  rw [natDegree] at hf
  have hs := f.as_sum_range_C_mul_X_pow' hf
  rw [← Fin.sum_univ_eq_sum_range] at hs
  rw [hs,p.sum_eval] at h
  have hi := p.basis.linearIndependent.comp (Prod.mk P) (by intro _ _; simp)
  have hc := Fintype.linearIndependent_iff.mp hi (fun i => f.coeff i.val) h
  exact hn (hs.trans (Finset.sum_eq_zero fun i _ => by rw [hc,map_zero,zero_mul]))

lemma dvd {f : R[X]} (h : idem P * aeval p.z f = 0) : p.F P ∣ f := by
  have := ρ.domain_nontrivial
  apply (modByMonic_eq_zero_iff_dvd (p.monic P)).mp
  apply p.small_zero P (degree_modByMonic_lt _ (p.monic P))
  rw [modByMonic_eq_sub_mul_div,map_sub,mul_sub,map_mul,← mul_assoc,F_eval,h,zero_mul,sub_self]

variable {S T : Type} [CommRing S] [CommRing T]
  {a : R →+* S} {b : R →+* T}

/-- The readout coordinate. -/
@[expose] def coord (x : G.pt a) : S := G.eval x p.z

@[simp] lemma coord_map (f : S →+* T) (hf : f.comp a = b) (x : G.pt a) :
    p.coord (G.map f hf x) = f (p.coord x) := G.eval_map_apply ..

@[simp] lemma coord_zero : p.coord (0 : G.pt a) = 0 := by
  unfold coord
  rw [← map_zero (G.map a (show a.comp (.id R) = a from rfl)),
    GS.eval_map_apply,p.origin,map_zero]

lemma eval_aeval (x : G.pt a) (f : R[X]) :
    G.eval x (aeval p.z f) = f.eval₂ a (p.coord x) := by
  have : (G.eval x).comp (aeval p.z).toRingHom = eval₂RingHom a (p.coord x) :=
    ringHom_ext (fun r => by simp) (by simp [coord])
  exact DFunLike.congr_fun this f

variable [IsLocalRing S]

lemma root (x : G.pt a) :
    (p.F (label ρ G x)).eval₂ a (p.coord x) = 0 := by
  have h := congrArg (G.eval x) (p.F_eval (label ρ G x))
  rwa [map_mul,eval_label,one_mul,p.eval_aeval,map_zero] at h

lemma value (x : G.pt a) (f : G.Func) :
    G.eval x f = (p.rep (label ρ G x) f).eval₂ a (p.coord x) := by
  have h := congrArg (G.eval x) (p.rep_eval (label ρ G x) f)
  rw [map_mul,map_mul,eval_label,one_mul,one_mul,p.eval_aeval] at h
  exact h.symm

lemma ext {x y : G.pt a} (e : label ρ G x = label ρ G y)
    (h : p.coord x = p.coord y) : x = y :=
  GS.eval_injective (RingHom.ext fun f => by rw [p.value x,p.value y,e,h])

lemma point {u : S} (h : (p.F P).eval₂ a u = 0) :
    ∃ x : G.pt a, label ρ G x = P ∧ p.coord x = u := by
  let r := eval₂RingHom a u
  have hc (x : G.Func) (f : R[X]) (hf : idem P * x = idem P * aeval p.z f) :
      r (p.rep P x) = r f := by
    obtain ⟨d,hd⟩ := p.dvd P (f := p.rep P x - f) (by rw [map_sub,mul_sub,rep_eval,hf,sub_self])
    rw [← sub_eq_zero, ← map_sub,hd,map_mul, show r _ = 0 from h,zero_mul]
  let v : G.Func →+* S := {
    toFun x := r (p.rep P x)
    map_zero' := (hc 0 0 (by rw [map_zero])).trans (map_zero _)
    map_one' := (hc 1 1 (by rw [map_one])).trans (map_one _)
    map_add' x y := by
      rw [← map_add]
      apply hc
      rw [map_add,mul_add,mul_add,rep_eval,rep_eval]
    map_mul' x y := by
      rw [← map_mul]
      apply hc
      rw [map_mul, ← mul_assoc, ← p.rep_eval P x,mul_assoc,mul_left_comm,← p.rep_eval P y,
        mul_left_comm] }
  have hv : v.comp (algebraMap R G.Func) = a :=
    RingHom.ext fun x => (hc _ (C x) (by rw [aeval_C])).trans (eval₂_C ..)
  obtain ⟨x,hx⟩ := GS.eval_surj hv
  refine ⟨x, label_eq _ _ _ _ ?_, ?_⟩
  · rw [hx]
    exact (hc (idem P) 1 (by rw [map_one,mul_one]; exact idem_sq _)).trans (map_one _)
  · rw [coord,hx]
    exact (hc p.z X (by rw [aeval_X])).trans (eval₂_X ..)

lemma constant_zero [IsLocalRing R] : (p.F 0).coeff 0 = 0 := by
  have h := p.root (0 : G.pt (.id R))
  rw [map_zero,coord_zero,eval₂_at_zero] at h
  exact h

lemma label_bijective (hd : p.d = 1) :
    Function.Bijective (label ρ G (a := a)) := by
  have he (P) (u : S) :
      (p.F P).eval₂ a u = 0 ↔ u = -a ((p.F P).coeff 0) := by
    nth_rw 1 [(p.monic P).eq_X_add_C ((p.natDegree P).trans hd)]
    rw [eval₂_add,eval₂_X,eval₂_C,add_eq_zero_iff_eq_neg]
  constructor
  · intro x y h
    exact p.ext h (by rw [(he _ _).mp (p.root x),(he _ _).mp (p.root y),h])
  · intro P
    obtain ⟨x,h,_⟩ := p.point P ((he P _).mpr rfl)
    exact ⟨x,h⟩

lemma special_coord (P : G.pt ρ) : p.coord P = 0 := by
  have h := p.root P
  rw [eval₂_eq_eval_map,p.reduction,eval_pow,eval_X] at h
  by_contra hn; exact pow_ne_zero _ hn h

private lemma dvd_eval {x : G.pt a} (hx : label ρ G x = 0) (f : G.Func) :
    p.coord x ∣ G.eval x f - G.eval (0 : G.pt a) f := by
  rw [p.value x,p.value 0, hx,map_zero,coord_zero,eval₂_eq_eval_map,eval₂_eq_eval_map]
  simpa only [sub_zero] using sub_dvd_eval_sub (p.coord x) 0 ((p.rep 0 f).map a)

private lemma dvd_pair {x y : G.pt a} (hx : label ρ G x = 0) (hy : label ρ G y = 0) :
    let ev (x y : G.pt a) := (G.space.prod G.space).eval (f := a) (x,y)
    ∀ f, p.coord x * p.coord y ∣ ev x y f - ev x 0 f - ev 0 y f + ev 0 0 f := by
  intro ev f
  let e := (Sch.prodFuncEquiv G.space G.space).symm
  obtain ⟨z,rfl⟩ := e.surjective f
  induction z with
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    convert dvd_add h₁ h₂ using 1
    abel
  | tmul u v =>
    have he (x y) : ev x y (e (TensorProduct.tmul R u v)) = G.eval x u * G.eval y v := by
      change (G.space.prod G.space).eval (f := a) _ _ = _
      unfold e
      rw [Sch.prodFuncEquiv_symm_tmul,map_mul,Sch.eval_pullFun,Sch.eval_pullFun]
      rfl
    rw [he,he,he,he]
    convert mul_dvd_mul (p.dvd_eval hx u) (p.dvd_eval hy v) using 1
    ring

lemma coord_add {x y : G.pt a} (hx : label ρ G x = 0) (hy : label ρ G y = 0) :
    p.coord x * p.coord y ∣ p.coord (x+y) - p.coord x - p.coord y := by
  let f := (G.prodFst G + G.prodSnd G).pullFun p.z
  have he (u v : G.pt a) :
      (G.space.prod G.space).eval (f := a) (u,v) f = p.coord (u+v) :=
    GS.eval_pullFun (G.prodFst G + G.prodSnd G) (f := a) (u,v) p.z
  have h := p.dvd_pair hx hy f
  rwa [he,he,he,he,add_zero,zero_add,add_zero,coord_zero,add_zero] at h

lemma local_dual (S : Type) [CommRing S] [IsLocalRing S] : IsLocalRing (DualNumber S) := by
  constructor
  intro x y h
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg (DualNum.proj S) h)

attribute [local instance] local_dual

omit [IsLocalRing S] in
lemma dual_eval (a : R →+* S) (f : R[X]) (u : DualNumber S) (hu : u.fst = 0) :
    f.eval₂ ((algebraMap S (DualNumber S)).comp a) u =
      (⟨a (f.coeff 0), a (f.coeff 1) * u.snd⟩ : DualNumber S) := by
  let b := (algebraMap S (DualNumber S)).comp a
  have hf : (f.divX.eval₂ b u).fst = a (f.coeff 1) := by
    change DualNum.proj S _ = _
    rw [hom_eval₂,show DualNum.proj S u = 0 from hu, eval₂_at_zero, coeff_divX]
    rfl
  change f.eval₂ b u = _
  nth_rw 1 [← divX_mul_X_add f]
  rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
  ext <;> simp [hu,hf] <;> rfl

lemma lin_iff [IsLocalRing R] (a : R →+* S) :
    a ((p.F 0).coeff 1) = 0 ↔
    ∀ r : S, (∀ v : (G.bc a).Lie, r • v = 0) → r = 0 := by
  let b := (algebraMap S (DualNumber S)).comp a
  let x (v : (G.bc a).Lie) : G.pt b := v.val
  have hb : (DualNum.proj S).comp b = a := rfl
  have label0 v : label ρ G (x v) = 0 := by
    rw [← label_map ρ G _ hb, show G.map _ hb (x v) = 0 from v.reduce_eq_zero,map_zero]
  have fst v : (p.coord (x v)).fst = 0 := by
    change DualNum.proj S _ = _
    rw [← p.coord_map _ hb,show G.map _ hb (x v) = 0 from v.reduce_eq_zero,coord_zero]
  have scale v (r : S) : (p.coord (x (r • v))).snd = r * (p.coord (x v)).snd := by
    have hs : (DualNum.scale r).comp b = b := by
      ext
      · rfl
      · exact mul_zero r
    have he : x (r • v) = G.map _ hs (x v) :=
      GS.Lie.smul_val r v
    rw [he,p.coord_map]
    rfl
  constructor
  · intro h r hr
    obtain ⟨y,hy,hc⟩ := p.point 0 (a := b) (u := ⟨0,1⟩) (by
      rw [dual_eval _ _ _ rfl,h,zero_mul,p.constant_zero,map_zero]
      rfl)
    have hp : G.map _ hb y = 0 := p.ext
      (by rw [label_map,hy,map_zero])
      (by rw [coord_map,hc,coord_zero]; rfl)
    let v : (G.bc a).Lie := ⟨y,hp⟩
    have := scale v r
    rw [hr, show x v = y from rfl, hc, show x 0 = 0 from rfl, coord_zero] at this
    simpa using this.symm
  · intro h
    apply h
    intro v
    have hv := p.root (x v)
    rw [label0,dual_eval _ _ _ (fst v)] at hv
    apply GS.Lie.ext
    change x _ = 0
    apply p.ext (by rw [label0,map_zero])
    rw [coord_zero]
    ext
    · exact fst _
    · rw [scale]
      exact congrArg TrivSqZeroExt.snd hv

variable [IsLocalRing R] {A : GS R} {n : ℕ} [(A.tors n).FiniteFree]

lemma lin_tors (p : Portrait ρ (A.tors n)) (ha : A.AbDim 1) (a : R →+* S) :
    a ((p.F 0).coeff 1) = 0 ↔ a (n : R) = 0 := by
  rw [lin_iff, GS.bc_tors,map_natCast]
  refine ⟨fun h => h _ (lie_tors_killed _),fun hn r hr => ?_⟩
  obtain ⟨e⟩ := lie_tors_cyclic (ha.bc a) hn
  simpa using congrArg e (hr (e.symm 1))

private lemma dvd_test (x y : R)
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S), a x = 0 → a y = 0) :
    x ∣ y := by
  let I := Ideal.span {x}
  apply Ideal.mem_span_singleton.mp
  change y ∈ I
  by_cases he : I = ⊤
  · rw [he]; trivial
  · have := Ideal.Quotient.nontrivial_iff.mpr he
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h (Ideal.Quotient.mk I)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)))

lemma associated_tors [IsDomain R] (p : Portrait ρ (A.tors n)) (ha : A.AbDim 1) :
    Associated (n : R) ((p.F 0).coeff 1) :=
  dvd_dvd_iff_associated.mp
    ⟨dvd_test _ _ (fun a => (p.lin_tors ha a).mpr),dvd_test _ _ (fun a => (p.lin_tors ha a).mp)⟩

lemma one_lt_d_tors (p : Portrait ρ (A.tors n)) (ha : A.AbDim 1) (hn : (n:k) = 0) :
    1 < p.d := by
  have h := (p.lin_tors ha ρ).mpr (by rw [map_natCast,hn])
  rw [← coeff_map,p.reduction,coeff_X_pow] at h
  exact lt_of_le_of_ne p.dpos fun e => by rw [_root_.ite_eq_left e] at h; exact one_ne_zero h

lemma label_bijective_unit (ρ : R →+* k) [Closed ρ] (hn : (n:k) ≠ 0) :
    Function.Bijective (label ρ (A.tors n) (a := a)) := by
  have hd : Detects ((A.tors n).bc ρ) 0 := by
    rw [GS.bc_tors]
    exact detects_of_killed_unit _ (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨p,_,h⟩ := portrait_lift ρ (A.tors n) 0 (by rw [map_zero]) (by rwa [map_zero])
  exact p.label_bijective (h rfl)

end Portrait
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
