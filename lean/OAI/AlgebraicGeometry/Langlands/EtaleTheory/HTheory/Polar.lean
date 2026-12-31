module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Rescale

/-!
# Polarizations from HR
-/

@[expose] public section

noncomputable section

/-!
## Polarizations on all odd cohomology via primitives

A graded-algebra lemma abstracting the hard Lefschetz step and
propagation of alternating forms. Assumes positivity of primitive
pairings and symmetry of Betti numbers. We need the resulting
alternating forms to respect all graded endomorphisms preserving
the inputs up to scaling of the polarization class.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

set_option autoImplicit false

open LinearMap

variable {d : ℕ} {A : GAlg ℂ}

structure Vase (A : GAlg ℂ) (d : ℕ) where
  h : A 2
  tr : A (2*d) →ₗ[ℂ] ℂ
  J : A.Semi (starRingEnd ℂ) A
  fix_h : J _ h = h

namespace Vase

variable (v : Vase A d) {i j : ℕ}

/-- Raise by n powers of the polarization. -/
def L (n : ℕ) (e : i + 2*n = j) : A i →ₗ[ℂ] A j :=
  (A.cup e).flip (A.pow v.h n)

lemma L_succ (n : ℕ) {k : ℕ} (e : i + 2*n = j) (e' : j+2=k) (x : A i) :
    v.L (j := k) (n+1) (by omega) x = A.cup e' (v.L n e x) v.h :=
  (A.cup_assoc e e' (Nat.mul_succ ..).symm x _ _).symm

lemma L_add (m n : ℕ) {k : ℕ} (e : i+2*m=j) (e' : j+2*n=k) (x : A i) :
    v.L (j := k) (m+n) (by omega) x = v.L n e' (v.L m e x) := by
  induction n generalizing k with
  | zero => subst k; exact (A.cup_one _ _).symm
  | succ n ih =>
    change v.L (m+n+1) _ x = _
    rw [L_succ _ _ (j:=j+2*n) (by omega), ih rfl, L_succ _ n rfl]; omega

def raw (hi : i ≤ d) : A i →ₗ[ℂ] A i →ₗ[ℂ] ℂ :=
  ((-1:ℂ)^((i+1)/2)) • ((A.cup rfl).compr₂
    (v.tr ∘ₗ v.L (d-i) (by omega)))

structure Laws : Prop where
  finite (i : ℕ) : Module.Finite ℂ (A i)
  mirror {i j : ℕ} (e : i+j=2*d) : Module.finrank ℂ (A i) = Module.finrank ℂ (A j)
  high {i : ℕ} (h : 2*d < i) : Subsingleton (A i)
  pos {i : ℕ} (hi : i ≤ d) (ho : Odd i) (x : A i) (p : Primitive A d v.h x)
    (ne : x ≠ 0) : 0 < (v.raw hi x (v.J _ x)).re

lemma skew (hi : i ≤ d) (ho : Odd i) (x y : A i) :
    v.raw hi x y = -v.raw hi y x := by
  unfold raw
  simp only [LinearMap.smul_apply,compr₂_apply]
  rw [A.cup_comm, (ho.mul ho).neg_one_pow]
  simp

variable {v} in
theorem Laws.hard (laws : v.Laws) (ho : Odd i) (n : ℕ) (h : i+n=d) (e : i+2*n=j) :
    Function.Bijective (v.L n e) := by
  have hi : i ≤ d := by omega
  obtain rfl : n = d-i := by omega
  have inj : Function.Injective (v.L _ e) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have p : Primitive A d v.h x := by
      change v.L _ rfl x = 0
      rw [L_succ _ _ e (by omega), hx]
      simp
    by_contra ne
    have u := laws.pos hi ho x p ne
    rw [v.skew _ ho] at u
    have z (y : A i) : v.raw hi y x = 0 := by
      change _ * v.tr (A.cup _ (A.cup rfl y x) (A.pow v.h (d-i))) = 0
      rw [A.cup_assoc _ _ e]
      change _ * v.tr (A.cup _ y (v.L _ e x)) = 0
      rw [hx]
      simp
    simp [z] at u
  have := laws.finite i
  have := laws.finite j
  exact ⟨inj, ((v.L _ e).injective_iff_surjective_of_finrank_eq_finrank
    (laws.mirror (by omega))).mp inj⟩

lemma scale_L {σ} (f : A.Semi σ A) {c : ℂ} (hf : f _ v.h = c • v.h)
    (n : ℕ) (e : i+2*n=j) (x : A i) :
    f _ (v.L n e x) = c^n • v.L n e (f _ x) := by
  simp [L,hf,GAlg.Semi.pow_smul]

structure Good (b : A i →ₗ[ℂ] A i →ₗ[ℂ] ℂ) : Prop where
  skew (x y) : b x y = -b y x
  scale {c : ℂ} (hc : c ≠ 0) (f : A.Semi (RingHom.id ℂ) A)
    (hf : f _ v.h = c • v.h) (ht : ∀ x, v.tr (f _ x) = c^d * v.tr x)
    (x y : A i) : b (f _ x) (f _ y) = c^i * b x y

lemma good_raw (hi : i ≤ d) (ho : Odd i) : v.Good (v.raw hi) where
  skew := v.skew hi ho
  scale {c} hc f hf ht x y := by
    unfold raw
    simp only [LinearMap.smul_apply,compr₂_apply,comp_apply,smul_eq_mul]
    apply mul_left_cancel₀ (pow_ne_zero (d-i) hc)
    rw [mul_left_comm, ← f.map_cup, ← smul_eq_mul (c^(d-i)) (v.tr _), ← v.tr.map_smul,
      ← v.scale_L f hf, ht]
    rw [show c^d = c^(d-i)*c^i by rw [← pow_add, Nat.sub_add_cancel hi]]
    ring

def Polarized (i : ℕ) : Prop :=
  ∃ b, v.Good b ∧ ∀ x : A i, x ≠ 0 → 0 < (b x (v.J _ x)).re

variable {v} {a b : A i →ₗ[ℂ] A i →ₗ[ℂ] ℂ}

lemma Good.add (ha : v.Good a) (hb : v.Good b) : v.Good (a+b) where
  skew x y := by simp only [LinearMap.add_apply]; rw [ha.skew,hb.skew]; ring
  scale hc f hf ht x y := by
    simp only [LinearMap.add_apply,ha.scale hc f hf ht,hb.scale hc f hf ht,mul_add]

def Moves (v : Vase A d) (r : ℕ) (q : A j →ₗ[ℂ] A i) : Prop :=
  ∀ {σ c}, c ≠ (0 : ℂ) → ∀ f : A.Semi σ A, f _ v.h = c • v.h →
  ∀ x, q (f _ x) = c^r • f _ (q x)

lemma Moves.op {r} {q : A j →ₗ[ℂ] A i} (hq : v.Moves r q) (x : A j) :
    q (v.J _ x) = v.J _ (q x) := by
  simpa using hq one_ne_zero v.J (by simp [v.fix_h]) x

lemma Good.lower (ha : v.Good a) {r : ℕ} {q : A j →ₗ[ℂ] A i}
    (e : i+2*r=j) (hq : v.Moves r q) :
    v.Good (a.compl₁₂ q q) where
  skew x y := ha.skew _ _
  scale {c} hc f hf ht x y := by
    change a (q _) (q _) = _ * a (q x) (q y)
    rw [hq hc f hf,hq hc f hf,map_smul,map_smul, LinearMap.smul_apply,ha.scale hc f hf ht]
    rw [show c^j = c^r * c^r * c^i by rw [← pow_add, ← pow_add, show r+r+i=j by omega]]
    simp only [smul_eq_mul]; ring

variable (v) in
lemma splitting (r s : ℕ) (e : i+2*r=j) {k} (e' : j+2*s=k)
    (h : Function.Bijective (v.L (r+s) (i:=i) (j:=k) (by omega))) :
    ∃ q : A j →ₗ[ℂ] A i, v.Moves r q ∧
      ∀ x, v.L s e' (x - v.L r e (q x)) = 0 := by
  have ee : i+2*(r+s)=k := by omega
  let E := LinearEquiv.ofBijective _ h
  let q := E.symm.toLinearMap ∘ₗ v.L s e'
  have hp (x) : v.L (r+s) ee (q x) = v.L s e' x := E.apply_symm_apply _
  refine ⟨q, ?_, ?_⟩
  · intro σ c hc f hf x
    apply h.1
    rw [hp,map_smul]
    apply smul_right_injective _ (pow_ne_zero s hc)
    dsimp only
    rw [smul_smul, mul_comm, ← pow_add, ← v.scale_L f hf, ← v.scale_L f hf,hp]
  · intro x
    rw [map_sub, ← v.L_add,hp,sub_self]

lemma Moves.rest {r : ℕ} {q : A j →ₗ[ℂ] A i}
    (hq : v.Moves r q) (e : i+2*r=j) :
    v.Moves 0 (LinearMap.id - v.L r e ∘ₗ q) := by
  intro σ c hc f hf x
  simp only [LinearMap.sub_apply,id_apply,comp_apply,hq hc f hf,pow_zero,one_smul,map_sub,
    map_smul,v.scale_L f hf]

namespace Laws

variable (laws : v.Laws)
include laws

private lemma low (e : i+2=j) (hj : j ≤ d) (ho : Odd j)
    (ih : v.Polarized i) : v.Polarized j := by
  have hi : Odd i := by rcases ho with ⟨_,_⟩; exact Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq,h⟩ := v.splitting 1 (d-j+1) e rfl (laws.hard hi _ (by omega) _)
  let p := LinearMap.id - v.L 1 e ∘ₗ q
  have hp : v.Moves 0 p := hq.rest _
  obtain ⟨Q,hQ,pos⟩ := ih
  refine ⟨_, (hQ.lower e hq).add ((v.good_raw hj ho).lower rfl hp), ?_⟩
  intro x hx
  change 0 < (Q (q x) (q (v.J _ x))).re +
    (v.raw hj (p x) (p (v.J _ x))).re
  rw [hq.op,hp.op]
  have t := laws.pos hj ho (p x) (h x)
  by_cases h₁ : q x = 0
  · have u : p x ≠ 0 := by simpa [p,h₁]
    simpa [h₁] using t u
  · apply add_pos_of_pos_of_nonneg (pos _ h₁)
    by_cases h₂ : p x = 0
    · simp [h₂]
    · exact (t h₂).le

theorem polarized (j : ℕ) (ho : Odd j) : v.Polarized j := by
  have hm := Nat.odd_iff.mp ho
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j ≤ d
    · by_cases hs : j < 2
      · exact ⟨_, v.good_raw hj ho, fun x => laws.pos hj ho x
          (by unfold Primitive; exact (laws.high (by omega)).allEq ..)⟩
      · exact laws.low (Nat.sub_add_cancel (le_of_not_gt hs)) hj ho
          (ih _ (by omega) (Nat.odd_iff.mpr (by omega)) (by omega))
    by_cases hs : j ≤ 2*d
    · have e : 2*d-j + 2*(j-d) = j := by omega
      have hi : Odd (2*d-j) := Nat.odd_iff.mpr (by omega)
      obtain ⟨Q,hQ,pos⟩ := ih _ (by omega) hi (by omega)
      obtain ⟨q,hq,h⟩ := v.splitting _ 0 e rfl (laws.hard hi _ (by omega) _)
      refine ⟨_, hQ.lower e hq, fun x hx => ?_⟩
      change 0 < (Q (q x) (q (v.J _ x))).re
      rw [hq.op]
      apply pos
      intro he
      have t := h x
      rw [he,map_zero,sub_zero] at t
      exact hx ((A.cup_one _ x).symm.trans t)
    · exact ⟨0, ⟨by simp, by simp⟩, fun x hx => (hx ((laws.high (by omega)).allEq ..)).elim⟩

end Laws
end Vase
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

/-!
## Hodge–Riemann to polarizations

Disconnected spaces via additivity of integral, and connected
positivity after comparing the ratio form of the relations with
numerically positive top powers of hyperplanes. Consequences for
degree 2j−1, twisted by j.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K : Type} [Field K] {X Y : Over (spec K)}
variable {d : ℕ} {T : HTheory K ℂ}

lemma IsHyperplane.pull {l} (h : IsHyperplane X l) {f : Y ⟶ X}
    (hf : ClosedImm f.left) :
    IsHyperplane Y (Pic.pull f.left l) := by
  obtain ⟨n,g,hg,rfl⟩ := h
  exact ⟨n, f ≫ g, hf.comp hg, rfl⟩

namespace HROperator

variable (J : T.HROperator)

def rescale : Rescale (starRingEnd ℂ) T T where
  c := 1
  ne := one_ne_zero
  f hx := ⟨J.op hx,J.one hx,J.cup hx⟩
  square hx hy f := J.natural hx hy f
  pic hx l := (J.c hx l).trans (one_smul _ _).symm

def vase (d : ℕ) (hx : SP X) (l : Pic X.left) : Vase (T.H X) d where
  h := T.c X l
  tr := T.integral X d
  J := J.rescale.f hx
  fix_h := J.c hx l

private lemma arith (k m n : ℕ) (_hm : 0 < m) (hn : 0 < n) (w : ℂ) (h : (m : ℂ)*w=n)
    (z : ℂ) (hz : 0 < (-1 : ℝ)^k * z.re) :
    0 < ((-1 : ℂ)^k * (z*w)).re := by
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg m)
  have t := mul_pos hz (Nat.cast_pos.mpr hn)
  have aux (r : ℝ) (x : ℂ) : (x * r).re = x.re * r := by simp [Complex.mul_re]
  rw [← aux, Complex.ofReal_natCast, mul_assoc, mul_assoc,mul_comm w,h, ← mul_assoc,
    ← Complex.ofReal_natCast, aux,mul_comm _ z, show (-1 : ℂ)^k = ↑((-1 : ℝ)^k) by simp, aux]
  rwa [mul_comm z.re]

variable [ProjectiveFacts K] (ht : T.Numerical)
include ht

private lemma connected (hx : SPD X d) {l} (hl : IsHyperplane X l)
    (hc : ConnectedSpace X.left.Pt)
    {i : ℕ} (hi : i ≤ d) (ho : Odd i)
    (x : T.H X i) (p : Primitive _ d (T.c X l) x) (hne : x ≠ 0) :
    0 < ((J.vase d hx.toSP l).raw hi x (J.op hx.toSP i x)).re := by
  obtain ⟨m,n,hm,hn,e⟩ := ht.positive hx hc _ hl
  obtain ⟨z,hz,eq⟩ := J.positive hx.toSP hc (hx.dim_eq (by infer_instance)) hl ho hi x p hne
  change 0 < ((-1 : ℂ)^_ * T.integral X d
    ((T.H X).cup _ ((T.H X).cup rfl x _) ((T.H X).pow (T.c X l) _))).re
  rw [eq,map_smul]
  exact arith _ _ _ hm hn _ e z hz

theorem laws (hx : SPD X d) {l} (hl : IsHyperplane X l) :
    (J.vase d hx.toSP l).Laws where
  finite := ht.finite hx
  mirror := ht.mirrors hx
  high := ht.zero hx _
  pos {i} hi ho x hp hne := by
    obtain ⟨ι, _, Y, f, pieces, hy, hc, hf⟩ := hx.comps
    let u := J.op hx.toSP i x
    let z := (T.H X).cup (k:=2*d) (by omega) ((T.H X).cup rfl x u) ((T.H X).pow (T.c X l) (d-i))
    let a := (-1 : ℂ)^((i+1)/2)
    let b j := T.pull (f j)
    have p (j) : 0 ≤ (a * T.integral _ d (b j _ z)).re ∧
        (b j i x ≠ 0 → 0 < (a * T.integral _ d (b j _ z)).re) := by
      by_cases h : b j i x = 0
      · refine ⟨?_, fun e => (e h).elim⟩
        simp [z,h]
      suffices 0 < (a * T.integral _ d (b j _ z)).re from ⟨this.le, fun _ => this⟩
      have he := ht.pull_c (hy j).toSP hx.toSP (f j) l
      have prim : Primitive _ d (T.c _ (Pic.pull (f j).left l)) (T.pull (f j) i x) := by
        unfold Primitive
        rw [← he, ← GAlg.Hom.map_pow, ← GAlg.Hom.map_cup]
        exact (congrArg _ hp).trans (map_zero _)
      dsimp [b,z,u]
      rw [GAlg.Hom.map_cup,GAlg.Hom.map_cup,GAlg.Hom.map_pow,he, ← J.natural (hy j).toSP]
      exact J.connected ht (hy j) (hl.pull (hf j)) (hc j) hi ho _ prim h
    change 0 < (a * T.integral X d z).re
    rw [ht.pieces hx hy pieces, Finset.mul_sum]
    change 0 < Complex.reAddGroupHom _
    rw [map_sum]
    have : ∃ j, b j i x ≠ 0 := by
      by_contra! h
      apply hne
      apply (ht.disjoint hx.toSP (fun j => (hy j).toSP) pieces i).1
      rw [map_zero]
      exact funext h
    obtain ⟨j,h⟩ := this
    exact Finset.sum_pos' (fun j _ => (p j).1) ⟨j,Finset.mem_univ _,(p j).2 h⟩

theorem polarization (hx : SPD X d) {l} (hl : IsHyperplane X l)
    (i j : ℕ) (hi : i+1=2*j) :
    ∃ b : T.H X i →ₗ[ℂ] T.H X i →ₗ[ℂ] ℂ,
      (∀ x, b x x = 0) ∧
      (∀ x, x ≠ 0 → 0 < (b x (J.op hx.toSP i x)).re) ∧
      ∀ (c : ℂ), c ≠ 0 → ∀ f : (T.H X).Semi (RingHom.id ℂ) (T.H X),
        f _ (T.c X l) = c • T.c X l → ScaleIntegral T T f d (c^d) →
        ∀ x y, b (c⁻¹^j • f i x) (c⁻¹^j • f i y) = c⁻¹ * b x y := by
  obtain ⟨b,h,p⟩ := (J.laws ht hx hl).polarized i (Nat.odd_iff.mpr (by omega))
  refine ⟨b, fun x => ?_,p,?_⟩
  · exact neg_eq_self.mp (h.skew x x).symm
  intro c hc f hf e x y
  rw [map_smul,map_smul,LinearMap.smul_apply,h.scale hc f hf e]
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← pow_add, ← two_mul, ← hi,pow_succ,mul_comm _ c⁻¹,
    mul_assoc,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hc)]

end HROperator
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
