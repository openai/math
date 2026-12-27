module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Descent

/-!
# Payments on the graph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

/-! ### Vertex orbits -/

lemma modest (p : Projects s) : Modest L := by
  let := p.base.toRingHom.toAlgebra
  have : Module.Finite (RatFunc ℂ) L := p.base_finite
  let e := (Module.finBasis (RatFunc ℂ) L).equivFun
  exact modest_complex.rat.arrow.of_injective e.injective

lemma carries_vert {P : p.Point i} {Q : p.Point j}
    (hv : P.vert = Q.vert) : ∃ h, Steady (G q) h ∧ Carries h P Q := by
  have := p.artin
  let f := P.hom.toRingHom
  let K := f.range.toSubfield (Widget.artin_inv f)
  have le : F q ≤ K := by
    intro x hx
    obtain ⟨r,rfl⟩ := i.of_F hx
    exact ⟨_,P.rat r⟩
  have r := Rigid.of_closure (K := K) (p.modest.range f)
    ((ntF q).imp fun _ => And.imp_left (fun hx => le hx))
  obtain ⟨h,hh,c⟩ := r.move f Q.hom.toRingHom (fun a =>
    show Q.vert a = P.vert a by rw [hv]) rfl
  exact ⟨_,hh.mono (closure_mono le),c⟩

/-- Class with rooting at vertices. -/
structure Rooted (p : Projects s) (q : Nat.Primes) (m : ℕ) where
  cls : Kum m L
  a : L
  rep : cls.Rep a
  u : p.Family q
  good : Consistent u
  pow {i : Spot q} (P : p.Point i) : (u i P)^m = P a
  ne {i : Spot q} (P : p.Point i) : u i P ≠ 0

namespace Rooted

variable {m : ℕ} {P Q : p.Point i}

lemma of_silent (p : Projects s) (hm : ¬ q.val ∣ m) (χ : Kum m L)
    (hs : ∀ v : Widget q L, v.Gauss s → v.Silent χ) :
    ∃ R : p.Rooted q m, R.cls = χ := by
  obtain ⟨a,ha,h⟩ := p.exists_near q χ hs
  have t := tame_res (ProbeField q) hm
  choose u r e using fun (i : Spot q) (P : p.Point i) =>
    Red.root (by rw [one_pow]; exact h.red P) t one_ne_zero
  refine ⟨⟨χ,a,ha,u,?_,e _,fun P => norm_pos_iff.mp (((r _ P).norm one_ne_zero).symm ▸ one_pos)⟩,rfl⟩
  intro g hg _ _ P Q c
  have rg := one_stays hg (rigidG q)
    (root_integral FG (rigidG q) (prime_pos hm) (e _ P)) (r _ P)
  exact rg.root_unique (r _ Q) one_ne_zero t (by rw [← map_pow,e,e,c])

variable (R : p.Rooted q m)

/-- Payment on comparing along h. Used on edges (h over E, taking P to Q). -/
def pay (h : Move q) (P Q : p.Point i) : ProbeField q :=
  h (R.u i P) / R.u i Q

lemma pay_ne : R.pay h P Q ≠ 0 :=
  div_ne_zero ((map_ne_zero h).mpr (R.ne _)) (R.ne _)

lemma pay_pow (c : Carries h P Q) : (R.pay h P Q)^m = 1 := by
  rw [pay,div_pow,← map_pow,R.pow,R.pow,c,div_self (R.rep.isUnit.map Q).ne_zero]

lemma pay_one : R.pay h P Q = 1 ↔ h (R.u i P) = R.u i Q :=
  div_eq_one_iff_eq (R.ne _)

lemma detect (hm : 0 < m)
    (h : ∀ i h, Fixes (E q) h → ∀ P Q : p.Point i, Carries h P Q → R.pay h P Q = 1) :
    R.cls = 0 :=
  R.rep.zero_iff.mpr (descend_root hm R.good
    (fun i _ hh P Q c => R.pay_one.mp (h i _ hh P Q c)) (fun _ => R.pow))

lemma pay_mul (hm : 0 < m) {T : p.Point i}
    (gQ : Carries g Q T) (hP : Carries h P Q) :
    R.pay (g*h) P T = R.pay h P Q * R.pay g Q T := by
  rw [← torsion_fixed hm (R.pay_pow hP) gQ.arch]
  unfold pay
  rw [map_div₀,div_mul_div_cancel₀ ((map_ne_zero g).mpr (R.ne _))]
  rfl

lemma pay_inv (hm : 0 < m) (hP : Carries h P Q) :
    R.pay h⁻¹ Q P = (R.pay h P Q)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← R.pay_mul hm hP.inv hP,inv_mul_cancel,pay_one]; rfl)

lemma pay_steady (hh : Steady (G q) h) (hP : Carries h P Q) :
    R.pay h P Q = 1 := R.pay_one.mpr (R.good _ hh _ _ hP)

/-- Sound at each cluster. -/
def Tuned : Prop := ∀ i (P : p.Point i), Sound (E q) P m R.a

variable {R}

lemma Tuned.same (t : R.Tuned) (hm : 0 < m)
    (hh : Fixes (E q) h) (hP : Carries h P Q)
    (hg : Fixes (E q) g) (gP : Carries g P Q) :
    R.pay h P Q = R.pay g P Q := by
  unfold pay
  rw [((t i P).captured hm (R.pow P)).unique hh hP hg gP]

lemma Tuned.branch (t : R.Tuned) (hm : 0 < m)
    (hh : Fixes (E q) h) (hP : Carries h P Q) (br : Branch P Q) :
    R.pay h P Q = 1 :=
  let ⟨_,hg,gP⟩ := br
  (t.same hm hh hP (hg.mono EB) gP).trans (R.pay_steady (hg.mono GB).steady gP)

lemma Tuned.parallel (t : R.Tuned) (hm : 0 < m) {P' Q' : p.Point i}
    (hh : Fixes (E q) h) (hP : Carries h P Q)
    (hg : Fixes (E q) g) (gP : Carries g P' Q')
    (bp : Branch P P') (bq : Branch Q Q') :
    R.pay h P Q = R.pay g P' Q' := by
  obtain ⟨_,r,c⟩ := bp
  obtain ⟨_,s,d⟩ := bq
  have := t.same hm ((s.mono EB).mul hh) (d.mul hP) (hg.mul (r.mono EB)) (gP.mul c)
  rwa [R.pay_mul hm d hP,R.pay_mul hm gP c,R.pay_steady (r.mono GB).steady c,
    R.pay_steady (s.mono GB).steady d,mul_one,one_mul] at this

variable (R)

lemma compare (S : p.Rooted q m) (hm : 0 < m) (d : ℕ)
    (h : ∀ i h, Fixes (E q) h → ∀ P Q : p.Point i, Carries h P Q →
      R.pay h P Q = (S.pay h P Q)^d) :
    R.cls = d • S.cls := by
  let u : p.Family q := fun i P => R.u i P / S.u i P ^ d
  let a := (S.rep.pow d).isUnit
  have c : Consistent u := fun _ hh _ _ P Q k => by
    unfold u; rw [map_div₀,map_pow,R.good _ hh P Q k,S.good _ hh P Q k]
  have ov i : Over (E q) (u i) := by
    intro g hg P Q k
    have := h i _ hg P Q k
    unfold pay at this
    rw [div_pow] at this
    unfold u
    rw [map_div₀,map_pow,div_eq_div_iff (pow_ne_zero _ ((map_ne_zero _).mpr (S.ne P)))
        (pow_ne_zero _ (S.ne Q)),mul_comm (R.u i Q)]
    exact (div_eq_div_iff (R.ne Q) (pow_ne_zero _ (S.ne Q))).mp this
  have e i P : (u i P)^m = P (R.a * a.unit⁻¹.val) := by
    unfold u
    rw [div_pow,pow_right_comm,R.pow,S.pow,← map_pow,map_mul,div_eq_mul_inv]
    exact congrArg _ (eq_inv_of_mul_eq_one_left
      (by rw [← map_mul,a.val_inv_mul,map_one])).symm
  obtain ⟨y,hy⟩ := descend_root hm c ov e
  exact (R.rep.eq_iff (S.rep.pow d)).mpr ⟨y,by rw [hy,mul_assoc,a.val_inv_mul,mul_one]⟩

lemma potential (hm : 0 < m) (e : R.cls = 0) :
    ∃ b : Widget q L → ProbeField q, (∀ v, b v ≠ 0) ∧
      ∀ i h (P Q : p.Point i), Carries h P Q → R.pay h P Q = b P.vert / b Q.vert := by
  obtain ⟨y,hy⟩ := R.rep.zero_iff.mp e
  have n {i : Spot q} (P : p.Point i) : P y ≠ 0 := by
    intro en
    exact (R.rep.isUnit.map P).ne_zero (by rw [← hy,map_pow,en,zero_pow hm.ne'])
  let b i (P : p.Point i) := R.u i P / P y
  have fixed {i} (P : p.Point i) {h : Move q}
      (ha : ∀ c : ℂ, h (algebraMap _ _ c) = algebraMap _ _ c) : h (b i P) = b i P :=
    torsion_fixed hm (by
      rw [show b i P = _ / _ from rfl, div_pow,R.pow,← map_pow,hy,
        div_self (R.rep.isUnit.map P).ne_zero]) ha
  have ex v : ∃ z, z ≠ 0 ∧ ∀ i (P : p.Point i), P.vert = v → z = b i P := by
    by_cases hv : v.Gauss s
    swap
    · exact ⟨1,one_ne_zero,fun _ P pv => (hv (pv ▸ P.gauss_s)).elim⟩
    obtain ⟨P,rfl⟩ := p.at_vertex (Spot.origin q) hv
    refine ⟨b _ P,div_ne_zero (R.ne _) (n _), fun j Q e => ?_⟩
    obtain ⟨g,hg,c⟩ := carries_vert e.symm
    rw [← fixed P c.arch]
    unfold b; rw [map_div₀,R.good _ hg _ _ c,c]
  choose z nz ez using ex
  refine ⟨z,nz,fun i g P Q c => ?_⟩
  rw [ez _ _ P rfl,ez _ _ Q rfl,← fixed P c.arch]
  unfold b pay
  rw [map_div₀,c,div_div_div_cancel_right₀ (n Q)]

/-! ### Products -/

variable {ι : Type}

def prod (s : Finset ι) (R : ι → p.Rooted q m) : p.Rooted q m where
  cls := ∑ j ∈ s, (R j).cls
  a := ∏ j ∈ s, (R j).a
  rep := Kum.Rep.sum fun j _ => (R j).rep
  u i P := ∏ j ∈ s, (R j).u i P
  good := fun _ hh _ _ P Q c => by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => (R j).good _ hh P Q c
  pow P := by
    rw [← Finset.prod_pow,map_prod]
    exact Finset.prod_congr rfl fun j _ => (R j).pow P
  ne _ := Finset.prod_ne_zero_iff.mpr fun j _ => (R j).ne _

lemma prod_pay (s : Finset ι) (R : ι → p.Rooted q m) :
    (prod s R).pay h P Q = ∏ j ∈ s, (R j).pay h P Q := by
  simp only [pay,prod,map_prod,Finset.prod_div_distrib]

lemma gauge (hm : 0 < m) (z : Widget q L → ProbeField q)
    (hz : ∀ v, (z v)^m = 1) :
    ∃ S : p.Rooted q m, S.cls = R.cls ∧
      ∀ i h (P Q : p.Point i), Carries h P Q →
        S.pay h P Q = R.pay h P Q * (z P.vert / z Q.vert) := by
  have n v : z v ≠ 0 := fun e => by simpa [e,hm.ne'] using hz v
  refine ⟨⟨_,_,R.rep, fun i P => R.u i P * z P.vert, ?_, ?_,
    fun _ => mul_ne_zero (R.ne _) (n _)⟩,rfl,fun i h P Q c => ?_⟩
  · intro h hh _ _ P Q c
    rw [map_mul,torsion_fixed hm (hz _) c.arch,R.good _ hh _ _ c,c.vert hh]
  · intro i P
    rw [mul_pow,R.pow,hz,mul_one]
  · simp only [pay]
    rw [map_mul,torsion_fixed hm (hz _) c.arch,mul_div_mul_comm]

lemma simultaneous (hm : 0 < m) (R : ι → p.Rooted q m) :
    ∃ S : ι → p.Rooted q m, (∀ j, (S j).cls = (R j).cls) ∧
      ∀ s : Finset ι, (∑ j ∈ s, (R j).cls) = 0 →
      ∀ i h (P Q : p.Point i), Carries h P Q → (∏ j ∈ s, (S j).pay h P Q) = 1 := by
  let I := {s : Finset ι // (∑ j ∈ s, (R j).cls) = 0}
  choose b nb e using fun s : I => (prod s.val R).potential hm s.property
  -- Vertices equivalent if differences of all the potentials can
  -- simultaneously be lifted to a tuple of roots of unity.
  let rel v w := ∃ z : ι → ProbeField q, (∀ j, (z j)^m = 1) ∧
    ∀ s : I, (∏ j ∈ s.val, z j) = b s v / b s w
  have eqv : Equivalence rel := by
    refine ⟨fun v => ⟨fun _ => 1,fun _ => one_pow _,fun s => by rw [Finset.prod_const_one,div_self (nb s v)]⟩,
      ?_,?_⟩
    · rintro _ _ ⟨z,hz,f⟩
      exact ⟨fun j => (z j)⁻¹, fun _ => by rw [inv_pow,hz,inv_one],
        fun _ => by rw [Finset.prod_inv_distrib,f,inv_div]⟩
    · rintro _ _ _ ⟨z,hz,f⟩ ⟨w,hw,g⟩
      exact ⟨fun j => z j * w j, fun _ => by rw [mul_pow,hz,hw,mul_one],
        fun _ => by rw [Finset.prod_mul_distrib,f,g,div_mul_div_cancel₀ (nb _ _)]⟩
  let sd : Setoid (Widget q L) := ⟨rel,eqv⟩
  let base v := (Quotient.mk sd v).out
  choose z hz ez using fun v =>
    (show rel (base v) v from Quotient.exact (Quotient.out_eq (Quotient.mk sd v)))
  choose S cls edge using fun j => (R j).gauge hm (fun v => z v j) (fun _ => hz _ _)
  refine ⟨S,cls,?_⟩
  rintro s hs i h P Q c
  have pq : rel P.vert Q.vert :=
    ⟨fun j => (R j).pay h P Q, fun _ => pay_pow _ c,
      fun _ => by rw [← prod_pay,e _ _ _ _ _ c]⟩
  have same : base P.vert = base Q.vert :=
    congrArg Quotient.out (Quotient.sound (s := sd) pq)
  let t : I := ⟨s,hs⟩
  change (∏ j ∈ t.val, _) = _
  simp_rw [edge _ _ _ _ _ c]
  rw [Finset.prod_mul_distrib,← prod_pay,e t _ _ _ _ c,Finset.prod_div_distrib,
    ez _ t,ez _ t,same,div_div_div_comm,div_self (nb _ _),one_div,mul_inv_cancel₀
    (div_ne_zero (nb _ _) (nb _ _))]

end Rooted
end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
