module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ricercar

/-!
# Clearing gauge denominators via simultaneous jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open AInf

namespace Disk

lemma test_cop {x y : R}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S), f x = 0 → IsUnit (f y)) :
    IsCoprime x y := by
  let f := Ideal.Quotient.mk (Ideal.span {x})
  obtain ⟨b,e⟩ := (h f (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl))).exists_left_inv
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a,g⟩ := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (show f 1 = f (b*y) by rw [map_mul, map_one, e]))
  exact ⟨a,b,by rw [mul_comm a, ← g, sub_add_cancel]⟩

lemma map_unit_nat (hp : IsUnit (p:R)) (f : R →+* S) : IsUnit (p:S) := by
  rw [← map_natCast f]
  exact hp.map f

namespace Band
variable (u : Band p R) (A : X.Desk) (o : Dir) (c : Cut p)

abbrev den := u.face o (A.den c.j)

lemma prod_den (f : R →+* S) :
    f (u.den A o c) = ∏ i ∈ Finset.Ico A.i c.j,
      f (u.face o (xi p i)) ^ A.w := by
  simp only [den, MatRep.Desk.den, xiProd, map_pow, map_prod, Finset.prod_pow]

variable (hd : u.d ≤ A.i)
include hd

lemma reg_den : IsRegular (u.of c (u.den A o c)) := by
  rw [prod_den]
  refine .prod fun i hi => IsRegular.pow _ ?_
  obtain ⟨ai,h⟩ := Finset.mem_Ico.mp hi
  obtain ⟨v,e⟩ := (u.link_face o (hd.trans ai)).map (u.of c)
  rw [← e]
  exact (u.visible_xi c h).reg.mul v.isUnit.isRegular

lemma reg_denH : IsRegular (u.hole c (u.den A o c)) :=
  letI := u.completeP
  Away.regular _ _ (Disc.visible _ _ (u.pair_rad c)).reg (u.reg_den A o c hd)

lemma cop_den : IsCoprime (u.of c (u.den A o c)) (u.of c (u.rad c)) := by
  rw [prod_den]
  refine .prod_left fun i hi => IsCoprime.pow_left (test_cop (fun f e => ?_))
  obtain ⟨_,_,t⟩ := u.exists_twin o (hd.trans (Finset.mem_Ico.mp hi).1)
    (f.comp (u.of c)) (map_unit_nat (Disc.unit ..) f) ⟨1, by rw [pow_one]; exact e⟩
  exact t.unit _

lemma den_dvd (k : R →+* S) (hp : IsUnit (p:S)) (z : S)
    (h : ∀ i, A.i ≤ i → i < c.j →
      ∀ {T : Type} [CommRing T] (f : S →+* T) {x y : BDRPlus p →+* T},
      u.Twin i (f.comp k) x y → f (k (u.den A o c)) = 0 → f z = 0) :
    k (u.den A o c) ∣ z := by
  rw [prod_den]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj ne
    apply IsCoprime.pow
    refine test_cop fun f e => ?_
    obtain ⟨_,_,t⟩ := u.exists_twin o (hd.trans (Finset.mem_Ico.mp hi).1)
      (f.comp k) (map_unit_nat hp f) ⟨1, by rw [pow_one]; exact e⟩
    rw [← RingHom.comp_apply, ← t.leg]
    exact (legPlus_xi_unit p ne).map _
  · intro i hi
    obtain ⟨ai,ic⟩ := Finset.mem_Ico.mp hi
    let f := Ideal.Quotient.mk (Ideal.span {k (u.face o (xi p i)) ^ A.w})
    have kill b : f b = 0 ↔ k (u.face o (xi p i)) ^ A.w ∣ b :=
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    obtain ⟨_,_,t⟩ := u.exists_twin o (hd.trans ai) (f.comp k) (map_unit_nat hp f)
      ⟨A.w, by rw [RingHom.comp_apply, ← map_pow f, kill]⟩
    exact (kill _).mp (h i ai ic f t ((kill _).mpr (by rw [prod_den]; exact Finset.dvd_prod_of_mem _ hi)))

/-- If the lower lattice captures the columns of B on all test jets,
it captures them on the punctured disk. -/
lemma captures {M B : Matrix ι ι (u.H c)} (h : Denom M (u.hole c (u.den A o c)))
    (test : ∀ i, A.i ≤ i → i < c.j →
      ∀ {T : Type} [CommRing T] (f : u.H c →+* T) {x y : BDRPlus p →+* T},
      u.Twin i (f.comp (u.hole c)) x y → M.map f ∣ B.map f) :
    M ∣ B := by
  let d := u.hole c (u.den A o c)
  obtain ⟨N,h,k⟩ := h
  have dvd a b : d ∣ (N*B) a b := by
    refine u.den_dvd A o c hd _ (map_unit_nat (Disc.unit ..) (u.punct c)) _ ?_
    intro i ai ic T _ f x y t e
    obtain ⟨C,eq⟩ := test i ai ic f t
    change ((N*B).map f) a b = 0
    rw [Matrix.map_mul, eq, ← Matrix.mul_assoc, ← Matrix.map_mul, k, map_scale, e, zero_smul,
      Matrix.zero_mul]; rfl
  choose P p using dvd
  have e : N*B = d • Matrix.of P := Matrix.ext p
  exact ⟨Matrix.of P, cancel_scale (u.reg_denH A o c hd) (by
    rw [← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul])⟩

end Band

lemma Loc.regular_of_cop {d s : R} (cop : IsCoprime d s) {x : Loc s}
    (h : (of s) d * x ∈ (of s).range) :
    x ∈ (of s).range := by
  obtain ⟨u,e⟩ := h
  obtain ⟨n,v,f⟩ := Loc.clear _ x
  obtain ⟨a,b,eq⟩ := cop.pow_right (n := n)
  exact ⟨a*u + b*v, by
    rw [map_add, map_mul, map_mul, e, ← f, ← mul_assoc, ← mul_assoc, ← add_mul,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, eq, map_one, one_mul]⟩

lemma Denom.regular_of_cop {M : Matrix ι ι R} {d : R} (h : Denom M d)
    {s : R} (cop : IsCoprime d s) {C : Matrix ι ι (Loc s)}
    (g : (M.map (Loc.of s) * C).Descends (Loc.of s)) :
    C.Descends (Loc.of s) := by
  obtain ⟨N,_,k⟩ := h
  have e := (Matrix.Descends.of_map N (Loc.of s)).mul g
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, k, map_scale,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul, Matrix.one_mul] at e
  exact .of_entry fun a b => Loc.regular_of_cop cop (e.entry a b)
lemma dvd_diag {x y : R} (h : x ∣ y) (w : ι → ℤ) :
    weightDiag x w ∣ weightDiag y w := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨weightDiag z w, by simp only [weightDiag, Matrix.diagonal_mul_diagonal, mul_pow]⟩

lemma captures_diag {M N D E : Matrix ι ι R} (P K L : MIso ι ι R)
    (h : P.val * M = D*K.val) (k : P.val * N = E*L.val) (d : D ∣ E) :
    M ∣ N := by
  obtain ⟨U,rfl⟩ := d
  exact ⟨K.inv * (U * L.val), P.val_mul_cancel (by
    rw [k, ← Matrix.mul_assoc P.val, h, Matrix.mul_assoc, Matrix.mul_assoc, K.val_inv_mul])⟩

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
