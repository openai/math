module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Eigen

/-!
# Kernel equations at a transverse deformation

Portrait polynomial derivative vanishes wherever linear coefficient
at zero does. For prime kernels this and eigen-coordinate scaling
leave very few coefficients of interest. A single non-lifting test
over dual numbers then detects the coefficient needed for charting.

See [Results](../../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Portrait
open Polynomial

attribute [local instance] local_dual

variable {R S : Type} [CommRing R] [CommRing S]

private lemma dual_taylor (a : R →+* S) (f : R[X]) (u : DualNumber S) :
    f.eval₂ ((algebraMap S (DualNumber S)).comp a) u =
      (⟨f.eval₂ a u.fst, (derivative f).eval₂ a u.fst * u.snd⟩ : DualNumber S) := by
  induction f using Polynomial.induction_on with
  | C => ext <;> simp
  | add f g hf hg => rw [eval₂_add,hf,hg]; ext <;> simp [add_mul]
  | monomial a n ih =>
    rw [pow_succ,← mul_assoc,eval₂_mul,ih]
    ext <;> simp [derivative_mul]
    ring

variable [IsLocalRing R] {k : Type} [Field k] [IsAlgClosed k] {ρ : R →+* k} [Closed ρ]
  {G : GS R} [G.FiniteFree] (p : Portrait ρ G)

private lemma derivative_root [IsLocalRing S] (a : R →+* S)
    (h : a ((p.F 0).coeff 1) = 0)
    (P : G.pt ρ) (u : S) (hu : (p.F P).eval₂ a u = 0) :
    (derivative (p.F P)).eval₂ a u = 0 := by
  let i := algebraMap S (DualNumber S)
  let b := i.comp a
  let π := DualNum.proj S
  have hb : π.comp b = a := rfl
  let r := (derivative (p.F P)).eval₂ a u
  let g := DualNum.scale r
  have hg : g.comp b = b := by ext; exacts [rfl,mul_zero r]
  obtain ⟨x,hPx,hx⟩ := p.point P (a := b) (u := i u) (by rw [← hom_eval₂,hu,map_zero])
  obtain ⟨y,hPy,hy⟩ := p.point 0 (a := b) (u := ⟨0,1⟩) (by
    rw [dual_eval _ _ _ rfl,h,zero_mul,p.constant_zero,map_zero]; rfl)
  have hy0 : G.map π hb y = 0 :=
    p.ext (by rw [label_map,hPy,map_zero]) (by rw [coord_map,hy,coord_zero];rfl)
  have he : (p.coord (x+y)).fst = u := by
    change π _ = _
    rw [← p.coord_map _ hb, map_add,hy0,add_zero,coord_map,hx]
    rfl
  have hz := p.root (x+y)
  rw [map_add,hPx,hPy,add_zero,dual_taylor,he] at hz
  have hy' : G.map g hg y = 0 := by
    apply add_left_cancel (a := G.map g hg x)
    rw [← map_add,add_zero]
    refine p.ext (by rw [label_map,label_map,map_add,hPy,add_zero]) ?_
    rw [coord_map,coord_map,hx]
    ext
    · exact he
    · exact (congrArg TrivSqZeroExt.snd hz).trans (mul_zero r).symm
  have hc := congrArg p.coord hy'
  rw [coord_map,hy,coord_zero] at hc
  exact (mul_one r).symm.trans (congrArg TrivSqZeroExt.snd hc)

private lemma derivative_root' (a : R →+* S)
    (h : a ((p.F 0).coeff 1) = 0)
    (P : G.pt ρ) (u : S) (hu : (p.F P).eval₂ a u = 0) :
    (derivative (p.F P)).eval₂ a u = 0 := by
  refine Module.eq_zero_of_localization_maximal (R := S) (fun J _ => Localization.AtPrime J)
    (fun _ _ => Algebra.linearMap ..) _ ?_
  intro J _
  let i := algebraMap S (Localization.AtPrime J)
  change i _ = 0
  rw [hom_eval₂]
  exact p.derivative_root (i.comp a) (by rw [RingHom.comp_apply,h,map_zero]) P _
    (by rw [← hom_eval₂,hu,map_zero])

lemma derivative_zero (a : R →+* S) (h : a ((p.F 0).coeff 1) = 0) (P : G.pt ρ) :
    (derivative (p.F P)).map a = 0 := by
  nontriviality S
  let f := (p.F P).map a
  have hf : f.Monic := (p.monic P).map _
  rw [← derivative_map]
  by_contra hn
  apply hf.not_dvd_of_degree_lt hn (degree_derivative_lt hf.ne_zero)
  apply AdjoinRoot.mk_eq_zero.mp
  have hm : AdjoinRoot.mk f = eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f) :=
    ringHom_ext (fun r => by simp) (by simp)
  rw [hm,coe_eval₂RingHom,derivative_map, eval₂_map]
  exact p.derivative_root' _ (by rw [RingHom.comp_apply,h,map_zero]) P _
    ((eval₂_map ..).symm.trans (AdjoinRoot.eval₂_root f))

variable {q : ℕ} [Fact q.Prime]

lemma dvd_coeff (h : (q:R) ∣ (p.F 0).coeff 1) (P : G.pt ρ)
    {j : ℕ} (hj : ¬ q ∣ j) :
    (q:R) ∣ (p.F P).coeff j := by
  have hc : IsCoprime (q:R) (j:R) := by
    simpa using ((Fact.out (p := q.Prime)).coprime_iff_not_dvd.mpr hj).isCoprime.map
      (Int.castRingHom R)
  apply hc.dvd_of_dvd_mul_right
  cases j with
  | zero => exact (hj (dvd_zero _)).elim
  | succ i =>
    have he := p.derivative_zero (Ideal.Quotient.mk (Ideal.span {(q:R)}))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)) P
    rw [Nat.cast_succ,← coeff_derivative]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [← coeff_map,he,coeff_zero]))

omit [IsLocalRing R] in
private lemma lift_dual [IsLocalRing S] (a : R →+* DualNumber S)
    (h : (p.F 0).map a = X^p.d) (P : G.pt ρ)
    (hP : a ((p.F P).coeff 0) = 0)
    (hg : ∀ Q, ∃ i : ℤ, i • P = Q) :
    Function.Surjective (G.map (DualNum.proj S) (f := a) rfl) := by
  let π := DualNum.proj S
  let f := G.map π (f := a) rfl
  have lift0 (y : G.pt (π.comp a)) (hy : label ρ G y = 0) : ∃ x, f x = y := by
    have hy' := p.root y
    rw [hy,eval₂_eq_eval_map,← map_map,h,Polynomial.map_pow,map_X,eval_pow,eval_X] at hy'
    obtain ⟨x,hx,hc⟩ := p.point 0 (a := a) (u := algebraMap S (DualNumber S) (p.coord y))
      (by rw [eval₂_eq_eval_map,h,eval_pow,eval_X,← map_pow,hy',map_zero])
    exact ⟨x,p.ext (by unfold f; rw [label_map,hx,hy]) (by unfold f; rw [coord_map,hc];rfl)⟩
  obtain ⟨x,hx,_⟩ := p.point P (a := a) (u := 0) (by rwa [eval₂_at_zero])
  intro y
  obtain ⟨i,hi⟩ := hg (label ρ G y)
  obtain ⟨z,hz⟩ := lift0 (y - f (i • x)) (by unfold f; rw [map_sub,label_map,map_zsmul,hx,hi,sub_self])
  exact ⟨z + i • x, show f _ = y by rw [map_add,hz,sub_add_cancel]⟩

/-- Transverse prime-portrait data at a local parameter `w`. -/
structure Transverse (p : Portrait ρ G) (q : ℕ) (w : R) : Prop where
  lin : Associated (q:R) ((p.F 0).coeff 1)
  params : ∀ x, ρ x = 0 → ∃ b c : R, x = w*b + q*c
  obstruct : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (a : R →+* DualNumber S),
    a (q:R) = 0 ∧ (a w)^2 = 0 ∧
      ¬ Function.Surjective (G.map (DualNum.proj S) (f := a) rfl)

namespace Transverse

variable {p} {w : R}

omit [IsLocalRing R] [Fact q.Prime] in
private lemma shape (h : Transverse p q w)
    (D e : ℕ) (he : e < D) (f : R[X]) (hm : f.Monic) (hd : f.natDegree = D)
    (hr : f.map ρ = X^D)
    (hc : ∀ i < D, i ≠ e → (q:R) ∣ f.coeff i) :
    ∃ (b : R) (A : R[X]), f = X^D + C (w*b) * X^e + C (q:R) * A := by
  have hz : ρ (f.coeff e) = 0 := by
    rw [← coeff_map,hr,coeff_X_pow,_root_.ite_eq_right he.ne]
  obtain ⟨b,c,hb⟩ := h.params _ hz
  suffices C (q:R) ∣ f - (X^D + C (w*b)*X^e) from
    ⟨b,this.choose,sub_eq_iff_eq_add'.mp this.choose_spec⟩
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
  rcases lt_trichotomy i D with hi|rfl|hi
  · rw [_root_.ite_eq_right hi.ne,zero_add]
    split
    · subst i; simp [hb]
    · rw [sub_zero]; exact hc _ hi ‹_›
  · rw [_root_.ite_eq_left rfl,_root_.ite_eq_right he.ne',← hd, hm.coeff_natDegree]
    simp
  · rw [_root_.ite_eq_right hi.ne',_root_.ite_eq_right (he.trans hi).ne', coeff_eq_zero_of_natDegree_lt
      (hd.trans_lt hi)]
    simp

omit [IsLocalRing R] [Fact q.Prime] in
private lemma nil_w (h : Transverse p q w)
    {a : R →+* S} (hq : a (q:R) = 0) (hw : (a w)^2 = 0)
    {b : R} (hb : ρ b = 0) : a (w*b) = 0 := by
  obtain ⟨x,y,rfl⟩ := h.params _ hb
  rw [map_mul,map_add,map_mul,map_mul,hq,zero_mul,add_zero,← mul_assoc,← sq,hw,zero_mul]

omit [IsLocalRing R] in
lemma ordinary_line (h : Transverse p q w) (hd : p.d = q) :
    ∃ u : Rˣ, p.line q = X + C (q * (u:R)) := by
  have hq := Fact.out (p := q.Prime)
  obtain ⟨u,hu⟩ := h.lin
  obtain ⟨he,hm⟩ := p.line_degree (q := q) (D := 1) (by rw [hd,one_mul,Nat.sub_add_cancel hq.one_lt.le])
  exact ⟨u,(hm.eq_X_add_C he).trans (by rw [hu,line_coeff,zero_mul])⟩

lemma ordinary_branch (h : Transverse p q w)
    (hl : p.F 0 = (p.line q).comp (X^(q-1))*X)
    (hd : p.d = q) (hc : Nat.card (G.pt ρ) = q) {P : G.pt ρ} (hp : P ≠ 0) :
    ∃ (b : R) (A : R[X]), p.F P = X^q + C (w*b) + C (q:R)*A ∧ ρ b ≠ 0 := by
  have hq := Fact.out (p := q.Prime)
  obtain ⟨b,A,hA⟩ := h.shape p.d 0 p.dpos (p.F P) (p.monic P) (p.natDegree P)
    (p.reduction P) (by
      intro i hi hi0
      exact p.dvd_coeff h.lin.dvd P (fun hdiv =>
        (hi.trans_eq hd).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdiv)))
  rw [hd,pow_zero,mul_one] at hA
  refine ⟨b,A,hA,fun hb => ?_⟩
  obtain ⟨B,_,_,a,hq0,hw,hno⟩ := h.obstruct
  apply hno
  refine lift_dual p a ?_ P ?_ (fun _ => mem_zmultiples_of_prime_card hc hp)
  · obtain ⟨u,hu⟩ := h.ordinary_line hd
    rw [hl,hu,add_comp,X_comp,C_comp,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,map_C,map_mul,hq0,zero_mul,map_zero,add_zero,map_X,
      ← pow_succ,Nat.sub_add_cancel hq.one_lt.le,hd]
  · rw [hA,coeff_add,coeff_add,coeff_X_pow,_root_.ite_eq_right (Ne.symm hq.ne_zero),zero_add,
      coeff_C_zero,coeff_C_mul,map_add,h.nil_w hq0 hw hb,map_mul,hq0,zero_mul,add_zero]

lemma ss_arith (q : ℕ) [Fact q.Prime] : q^2 = (q+1)*(q-1)+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := q.Prime)).ne_zero
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

private lemma not_dvd {i : ℕ} (hi : i < q + 1) (hi1 : i ≠ 1) :
    ¬ q ∣ i*(q-1)+1 := by
  have hq := (Fact.out (p := q.Prime)).one_lt
  intro h
  cases i with
  | zero =>
    rw [zero_mul,zero_add] at h
    exact hq.not_ge (Nat.le_of_dvd Nat.zero_lt_one h)
  | succ i =>
    have h' : q ∣ i.succ*(q-1)+1+i := by
      rw [add_assoc, add_comm 1 i, ← Nat.succ_eq_add_one, ← Nat.mul_succ,show (q-1).succ = q by omega]
      exact dvd_mul_left _ _
    have := Nat.le_of_dvd (show 0 < i by omega) ((Nat.dvd_add_right h).mp h')
    omega

lemma ss_line [IsDomain R] [CharZero R] (h : Transverse p q w)
    (hl : p.F 0 = (p.line q).comp (X^(q-1))*X)
    (hd : p.d = q^2) (hc : Nat.card (G.pt ρ) = 1) :
    ∃ (b : R) (A : R[X]),
      p.line q = X^(q+1) + C (w*b)*X + C (q:R)*A ∧ ρ b ≠ 0 ∧ ρ (A.coeff 0) ≠ 0 := by
  have hq := Fact.out (p := q.Prime)
  rw [ss_arith] at hd
  obtain ⟨de,mo⟩ := p.line_degree hd
  obtain ⟨b,A,hA⟩ := h.shape (q+1) 1 (Nat.succ_lt_succ hq.pos) _ mo de
    (p.line_reduction hd) (by
      intro i hi hi1
      rw [line_coeff]
      exact p.dvd_coeff h.lin.dvd _ (not_dvd hi hi1))
  rw [pow_one] at hA
  refine ⟨b,A,hA,fun hb => ?_,?_⟩
  · obtain ⟨B,_,_,a,hq0,hw,hno⟩ := h.obstruct
    have := Nat.card_eq_one_iff_unique.mp hc
    apply hno
    refine lift_dual p a ?_ 0 (by rw [constant_zero,map_zero]) (fun _ => ⟨0,?_⟩)
    · rw [hl,Polynomial.map_mul,Polynomial.map_comp,hA,Polynomial.map_add,Polynomial.map_add,
        Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hq0,h.nil_w hq0 hw hb,map_zero,
        zero_mul,zero_mul,add_zero,add_zero,Polynomial.map_pow,Polynomial.map_pow,map_X,
        X_pow_comp, ← pow_mul,← pow_succ,mul_comm (q-1),← hd]
    · exact this.1.elim _ _
  · obtain ⟨u,hu⟩ := h.lin
    have ht := p.line_coeff q 0
    rw [zero_mul,zero_add,hA,coeff_add,coeff_add,coeff_X_pow,_root_.ite_eq_right (by omega),zero_add,
      coeff_C_mul,coeff_X_zero,mul_zero,zero_add,coeff_C_mul,← hu] at ht
    rw [mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) ht]
    exact (u.isUnit.map ρ).ne_zero

end Transverse
end Portrait
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
