module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Transfer

/-!
# Linking products by reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped LocalNorm
variable {p ℓ : Nat.Primes} {m : ℕ}

namespace Marks

private lemma clear (h : Admissible p ℓ) (co : m.Coprime 4)
    {A P : C.pts Ω} (ha : (4 : ℕ) • A = 0) (hn : A ≠ 0) (hp : m • P = 0) :
    (auxiliary h).red (A+P) ≠ 0 := by
  intro he
  let D := (auxiliary h).reduction
  change D.red _ = 0 at he
  have hx : m • D.red A = 0 := by
    replace he := congrArg (m • ·) he
    change m • _ = m • _ at he
    rwa [← map_nsmul,smul_add,hp,add_zero,map_nsmul,smul_zero] at he
  have hr : D.red A = 0 := by
    rw [← one_smul ℕ (D.red A), ← co.gcd_eq_one, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,ha,map_zero]))
  exact hn (D.zero (Nat.not_dvd_of_pos_of_lt (by decide) (by have := h.seven; omega)) ha hr)

private lemma term (M : Marks Ω) (h : Admissible p ℓ) (co : m.Coprime 4)
    {A P : C.pts Ω} (ha : addOrderOf A ∣ 4)
    (hn : A ≠ 0) (hf : A ≠ M.fresh) (hp : m • P = 0) :
    ∃ a : k ℓ, a ≠ 0 ∧ ∀ Q, (auxiliary h).red Q = (auxiliary h).red P →
      Down (x (A+Q) - x M.fresh) a := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero] at ha
  have tf : (4 : ℕ) • M.fresh = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,M.ord_fresh]; decide
  have nf := clear h co tf M.fresh_ne (smul_zero _)
  rw [add_zero] at nf
  have na := clear h co ha hn hp
  have nd := clear h co (by rw [smul_sub,ha,tf,sub_self]) (sub_ne_zero.mpr hf) hp
  rw [sub_add_eq_add_sub,map_sub,sub_ne_zero] at nd
  have ef : -M.fresh = M.fresh := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℕ, ← M.ord_fresh, addOrderOf_nsmul_eq_zero]
  refine ⟨x ((auxiliary h).red (A+P)) - x ((auxiliary h).red M.fresh), ?_, ?_⟩
  · simpa only [sub_ne_zero,Ne, x_eq_iff na nf,
      ← map_neg (auxiliary h).red M.fresh, ef, or_self] using nd
  intro Q e
  have eq : (auxiliary h).red (A+Q) = (auxiliary h).red (A+P) := by rw [map_add,e,map_add]
  rw [← eq]
  exact ((auxiliary h).down (eq.symm ▸ na)).1.sub ((auxiliary h).down nf).1

lemma reduces (M : Marks Ω) (h : Admissible p ℓ) (co : m.Coprime 4)
    {P} (hp : m • P = 0) :
    ∃ a : k ℓ, a ≠ 0 ∧ ∀ Q, (auxiliary h).red Q = (auxiliary h).red P →
      Down (M.ratio Q) a := by
  have ho : M.old ≠ M.fresh := fun e ↦ sub_ne_zero.mp M.apart (congrArg x e)
  have hh : M.half ≠ M.fresh := fun e ↦ (by decide : (4:ℕ) ≠ 2)
    (by rw [← M.ord_half,e,M.ord_fresh])
  obtain ⟨a,an,ah⟩ := term M h co (by rw [M.ord_half]) M.half_ne hh hp
  obtain ⟨b,bn,bh⟩ := term M h co (by rw [M.ord_old]; decide) M.old_ne ho hp
  exact ⟨a/b,div_ne_zero an bn,fun Q e ↦ (ah Q e).div (bh Q e) bn⟩

end Marks

/-- Common residue for child and Frobenius on parent. -/
def Pair (u v : Ω) (a : k ℓ) :=
  Down u a ∧ Down (F ℓ v) a

namespace Pair
variable {u v w z : Ω} {a b : k ℓ}

lemma nonzero (h : Pair u v a) (ha : a ≠ 0) : u ≠ 0 ∧ v ≠ 0 :=
  ⟨h.1.nonzero ha,fun e ↦ h.2.nonzero ha (by rw [e,map_zero])⟩

lemma one : Pair 1 1 (1 : k ℓ) := ⟨.one, by rw [map_one]; exact .one⟩

lemma num (n : ℕ) [n.AtLeastTwo] : Pair ofNat(n) ofNat(n) (ofNat(n) : k ℓ) :=
  ⟨.ofNat n, by rw [map_ofNat]; exact .ofNat n⟩

lemma add (h : Pair u v a) (h' : Pair w z b) : Pair (u+w) (v+z) (a+b) :=
  ⟨h.1.add h'.1, by rw [map_add]; exact h.2.add h'.2⟩

lemma neg (h : Pair u v a) : Pair (-u) (-v) (-a) :=
  ⟨h.1.neg, by rw [map_neg]; exact h.2.neg⟩

lemma sub (h : Pair u v a) (h' : Pair w z b) : Pair (u-w) (v-z) (a-b) :=
  ⟨h.1.sub h'.1, by rw [map_sub]; exact h.2.sub h'.2⟩

lemma mul (h : Pair u v a) (h' : Pair w z b) : Pair (u*w) (v*z) (a*b) :=
  ⟨h.1.mul h'.1, by rw [map_mul]; exact h.2.mul h'.2⟩

lemma div (h : Pair u v a) (h' : Pair w z b) (hb : b ≠ 0) : Pair (u/w) (v/z) (a/b) :=
  ⟨h.1.div h'.1 hb, by rw [map_div₀]; exact h.2.div h'.2 hb⟩

lemma sq (h : Pair u v a) : Pair (u^2) (v^2) (a^2) :=
  ⟨h.1.pow _, by rw [map_pow]; exact h.2.pow _⟩

end Pair

namespace Loom
variable (L : Loom)
    (h : Admissible p ℓ) [NeZero m] (co : m.Coprime 4)
    {D R : C.pts Ω} (hd : ℓ.val • D = 0) (hr : m • R = 0)

include h co hd hr in
lemma link_s (i : ℕ) :
    ∃ a : k ℓ, a ≠ 0 ∧ Pair (L.M.s L.J ℓ.val m D R i) (L.M.s L.J 1 m 0 R i) a := by
  choose a an ar using fun b : ZMod m ↦
    L.M.reduces h co (P := (L.J^i) (b.val • R)) (by rw [← map_nsmul,smul_comm,hr,smul_zero,map_zero])
  have hx (t : ZMod ℓ.val) :
      Down (∏ b : ZMod m, L.M.ratio ((L.J^i) (t.val • D + b.val • R))) (∏ b, a b) := by
    refine Down.prod fun b ↦ ar b _ ?_
    rw [map_add,map_add,L.minus.singular h,zero_add]
    rw [← map_nsmul,smul_comm,hd,smul_zero,map_zero]
  refine ⟨-((∏ b, a b)^ℓ.val), neg_ne_zero.mpr (pow_ne_zero _
    (Finset.prod_ne_zero_iff.mpr fun b _ ↦ an b)), Pair.neg ⟨?_,?_⟩⟩
  · simpa only [Finset.prod_const, Finset.card_univ,ZMod.card] using Down.prod hx
  · apply Down.frob
    simpa using Down.prod (fun b ↦ ar b _ rfl)

include h in
private lemma two : (2 : k ℓ) ≠ 0 := by
  simpa using (Integral.cast_nonzero (Nat.not_dvd_of_pos_of_lt (by decide) h.gt_two))

include h co hd hr in
lemma link_t (i : ℕ) (he : L.M.t L.J ℓ.val m D R i ^ 2 = L.M.s L.J ℓ.val m D R (i+1)) :
    ∃ a : k ℓ, a ≠ 0 ∧ Pair (L.M.t L.J ℓ.val m D R i) (L.M.t L.J 1 m 0 R i) a := by
  obtain ⟨x,-,hx⟩ := L.link_s h co hd hr i
  obtain ⟨y,yn,hy⟩ := L.link_s h co hd hr (i+1)
  let a := x*(1+y)/2
  have ha : Pair (L.M.t L.J ℓ.val m D R i) (L.M.t L.J 1 m 0 R i) a :=
    (hx.mul (Pair.one.add hy)).div (Pair.num 2) (two h)
  refine ⟨a,fun e ↦ yn ?_,ha⟩
  have e' := ha.sq.1
  rw [he,e,zero_pow (by decide)] at e'
  exact hy.1.unique e'

private lemma sync (h : Admissible p ℓ) {P Q : E4.pts Ω} {a b : k ℓ}
    (hx : Pair (x P) (x Q) a) (hy : Pair (y P) (y Q) b) (ha : a ≠ 0) :
    (starScreen h).red (transfer Ω P) = (starScreen h).red (F ℓ • transfer Ω Q) := by
  have hn := hx.nonzero ha
  have np := (transfer_zero_iff P).not.mpr hn.1
  have nq : F ℓ • transfer Ω Q ≠ 0 :=
    by simpa only [Ne,smul_eq_zero_iff_eq,transfer_zero_iff] using hn.2
  have h4 : (4 : k ℓ) ≠ 0 := by rw [show (4 : k ℓ)=2^2 by ring]; exact pow_ne_zero _ (two h)
  have h8 : (8 : k ℓ) ≠ 0 := by rw [show (8 : k ℓ)=2^3 by ring]; exact pow_ne_zero _ (two h)
  have tx : Pair (x (transfer Ω P)) (x (transfer Ω Q)) ((a+4/a)/4) := by
    rw [x_transfer,x_transfer]
    exact (hx.add ((Pair.num 4).div hx ha)).div (Pair.num 4) h4
  have ty : Pair (y (transfer Ω P)) (y (transfer Ω Q)) (b*(1-4/a^2)/8) := by
    rw [y_transfer,y_transfer]
    exact (hy.mul (Pair.one.sub ((Pair.num 4).div hx.sq (pow_ne_zero _ ha)))).div (Pair.num 8) h8
  exact (starModel 1 (.inl rfl) h).agree np nq tx.1 ty.1
    (by rw [x_smul]; exact tx.2)
    (by rw [y_smul]; exact ty.2)

include co hd hr in
theorem congruence {P Q} (hp : L.Bears ℓ.val m D R P) (hq : L.Bears m 1 R 0 Q) :
    (starScreen h).red (transfer Ω P) = (starScreen h).red (F ℓ • transfer Ω Q) := by
  obtain ⟨a,an,ha⟩ := L.link_t h co hd hr 0 hp.sq0
  obtain ⟨b,bn,hb⟩ := L.link_t h co hd hr 1 hp.sq1
  refine sync h (a := 2/b) (b := 4/(b*a)) ?_ ?_ (div_ne_zero (two h) bn)
  · rw [hp.xval,hq.swap.xval]
    exact (Pair.num 2).div hb bn
  · rw [hp.yval,hq.swap.yval]
    exact (Pair.num 4).div (hb.mul ha) (mul_ne_zero bn an)

end Loom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
