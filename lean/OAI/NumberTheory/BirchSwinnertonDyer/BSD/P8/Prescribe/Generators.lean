module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe.Products
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Artin

public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Cyclic generators

Use the contact constructions at prime-power degree; for the odd
construction we can use the skew twist as well. Then we give the
ingredients for the abstract splitting from perfect forms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe

open BSD.Common _root_.CategoryTheory CategoryTheory Function

variable {N n d : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable (T : Tower N)

section Contact

variable [NeZero n] (e : n ∣ N) (hn : IsPrimePow n)
include e hn

lemma generator (z : QModZ) (hz : n • z = 0) : Cross T .plain n z := by
  let t := T.level e
  obtain ⟨_,P,y,u,s,h,k,r,-⟩ := Contact.prescribe hn _ t.digit_surj _ t.coherent z hz
  rw [Wheel.contact_eq _ P h k] at r
  exact ⟨_,_,⟨Wheel.Step.pa_isDuality _ s.dual, by simp, by simp⟩,
    _,_,quick_trace T e y h, quick_trace T e u k,by simpa⟩

lemma skew_line (odd : Odd n) (b : Form (ZMod n)) : Realize T .skew b := by
  let t := T.level e
  have z : n • b 1 1 = 0 := by rw [← map_nsmul]; simp
  obtain ⟨E,P,y,u,s,h,k,r,p⟩ := Contact.prescribe hn _ t.digit_surj _ t.coherent _ z
  have yu := p odd; subst u
  rw [Wheel.contact_eq _ P h h] at r
  obtain ⟨m,a⟩ := odd
  let L := (t.wheel E.toAV).absolute
  obtain ⟨Q,d,f,g⟩ := L.exists_skew s.dual ((P.isAdjoint_id_iff _).mp s.symmetric).symm
      (m+1) (by
        have : 2 * (m+1) = n+1 := by omega
        simpa using congrArg (Nat.cast (R := ZMod n)) this)
  let i := traceCyclic _ y h
  have one : Q.ct (i 1) (i 1) = b 1 1 := by
    let x := L.shaTau y h
    have pow : (L.sa ^ (m+1)).onSha x = x := by
      refine (L.pow_shaTau h _).trans (Subtype.ext ?_)
      rw [L.val_shaTau,L.val_shaTau]
      have u : (Wheel.one E.toAV).s = 1 := rfl
      rw [u,one_pow]; rfl
    have h' := g.ct_eq x x
    rw [pow,GS.onSha_id,AddMonoidHom.id_apply] at h'
    unfold i
    rw [traceCyclic_one]
    exact h'.symm.trans r
  rw [Q.linear_flip] at f
  have j : Quick T i := quick_trace T e y h
  have m' : cut Q.ct i = b := one_ext (one_ext one)
  rw [← m']
  exact ⟨_,Q,⟨d,fun _ => f,by simp⟩,i,i,j,j,fun _ => rfl,fun _ _ => rfl⟩

lemma ample_plane (b : Form (Plane n)) (k : Alternating b) : Realize T .ample b := by
  have z : n • b (1,0) (0,1) = 0 := by
    rw [← map_nsmul, show n • ((0,1) : Plane n) = 0 by ext <;> simp,map_zero]
  exact plane k (generator T e hn _ z)

end Contact

lemma cyclic_detect [NeZero n] {z : QModZ} (h : addOrderOf z = n) (x : ZMod n)
    (e : x.val • z = 0) : x = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,h] at e
  simpa using (ZMod.natCast_eq_zero_iff x.val n).mpr e

lemma perfect_line [NeZero n] (b : Form (ZMod n)) (h : addOrderOf (b 1 1) = n) :
    Perfect b := by
  refine Perfect.of_test (fun x hx => cyclic_detect h x ?_)
  have e : x.val • b 1 = b x := by rw [← map_nsmul]; simp
  exact (DFunLike.congr_fun e 1).trans (hx 1)

def Simple (T : Tower N) (G : Type) [AddCommGroup G] : Prop :=
  ∃ b : Form G, Perfect b ∧ Realize T .plain b

lemma simple_line [NeZero n] (e : n ∣ N) (hn : IsPrimePow n) :
    Simple T (ZMod n) := by
  have h : n • QModZ.generator n = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,QModZ.order_generator]
  obtain ⟨A,P,s,i,j,a,d,t⟩ := generator T e hn _ h
  let b := (QModZ.dual j).comp (P.ct.comp i)
  exact ⟨b, perfect_line b ((congrArg addOrderOf t).trans QModZ.order_generator),
    _,P,s,i,j,a,d,by simp,fun _ _ => rfl⟩

/-! ## Extracting cyclic factors -/

structure Spur (G : Type) [AddCommGroup G] (n : ℕ) where
  prime : IsPrimePow n
  i : ZMod n →+ G
  r : G →+ ZMod n
  left : LeftInverse r i

/-- Pick a largest cyclic factor of a finite abelian group, writing
it in elementary divisors. (The subsequent arguments work for any
choice, even without maximality.) -/
lemma spur (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] :
    ∃ n, Nonempty (Spur G n) := by
  classical
  obtain ⟨ι,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let d i := p i ^ e i
  let M i := ZMod (d i)
  have : ∃ i, e i ≠ 0 := by
    by_contra! k
    have u : ∀ i, Subsingleton (M i) := by
      intro i
      unfold M d
      rw [k,pow_zero]
      infer_instance
    obtain ⟨x,y,h⟩ := exists_pair_ne G
    exact h ((f.trans (DirectSum.addEquivProd M)).injective (Subsingleton.elim ..))
  obtain ⟨i,g⟩ := this
  obtain ⟨j,-,h⟩ := Finset.univ.exists_max_image d ⟨i,by simp⟩
  have gt : 1 < d j := (one_lt_pow₀ (hp i).one_lt g).trans_le (h i (by simp))
  let u := DirectSum.lof ℤ ι M j
  let v := DirectSum.component ℤ ι M j
  refine ⟨d j, ⟨⟨?_,f.symm.toAddMonoidHom.comp u.toAddMonoidHom,
    v.toAddMonoidHom.comp f.toAddMonoidHom,?_⟩⟩⟩
  · refine (isPrimePow_nat_iff _).mpr ⟨_,_,hp j, Nat.pos_of_ne_zero fun k => ?_,rfl⟩
    simp [d,k] at gt
  · intro z
    change v (f (f.symm _)) = _
    rw [f.apply_symm_apply]
    exact DirectSum.component.lof_self ..

namespace Spur

variable (S : Spur G n)

lemma order : addOrderOf (S.i 1) = n :=
  (addOrderOf_injective S.i S.left.injective 1).trans (by simp)

include S
lemma dvd (h : KilledBy N G) : n ∣ N :=
  S.order ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h (S.i 1))

lemma pos : 0 < n := Nat.zero_lt_one.trans S.prime.one_lt

lemma odd [Finite G] (o : Odd (Nat.card G)) : Odd n :=
  o.of_dvd_nat (S.dvd (KilledBy.card G))

/-- The chosen generator pairs to order n with another element
killed by n. -/
lemma dual [Finite G] (b : Form G) (h : Perfect b) :
    ∃ x, n • x = 0 ∧ addOrderOf (b x (S.i 1)) = n := by
  have : NeZero n := ⟨S.pos.ne'⟩
  have e : n • QModZ.generator n = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,QModZ.order_generator]
  let t := cyclic _ e
  obtain ⟨x,k⟩ := h.bijective.2 (t.comp S.r)
  refine ⟨x, h.test ?_, ?_⟩
  · intro y
    rw [map_nsmul,k,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,← map_nsmul t]
    simp
  · rw [k,AddMonoidHom.comp_apply,S.left,cyclic_one,QModZ.order_generator]

lemma diagonal [Finite G] (o : Odd n) (b : Form G) (h : Perfect b) (s : Symmetric b) :
    ∃ z, n • z = 0 ∧ addOrderOf (b z z) = n := by
  by_contra! bad
  obtain ⟨x,hx,r⟩ := S.dual b h
  let y := S.i 1
  have hy : n • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [S.order])
  obtain ⟨p,m,hp,hm,e⟩ := (isPrimePow_nat_iff _).mp S.prime
  let d := p ^ (m-1)
  have lt : d < n := by rw [← e]; exact pow_lt_pow_right₀ hp.one_lt (by omega)
  have kill z (t : n • z = 0) : d • b z z = 0 := by
    have a : addOrderOf (b z z) ∣ p^m := by
      rw [e,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,t,map_zero]
    obtain ⟨k,le,f⟩ := (Nat.dvd_prime_pow hp).mp a
    have : k ≠ m := by rintro rfl; exact bad z t (f.trans e)
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,f]
    exact pow_dvd_pow p (by omega)
  have k := kill (x+y) (by rw [smul_add,hx,hy,add_zero])
  rw [map_add b,AddMonoidHom.add_apply,map_add,map_add,s y x,smul_add,smul_add,kill x hx,
      zero_add,smul_add,kill y hy,add_zero] at k
  have v : n ∣ 2*d := by
    rw [← r,addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul,two_smul]
    exact k
  exact lt.not_ge (Nat.le_of_dvd (pow_pos hp.pos _) ((Nat.coprime_two_left.mpr o).symm.dvd_of_dvd_mul_left v))

lemma skew_extract [Finite G] (o : Odd n) (b : Form G) (h : Perfect b)
    (s : Symmetric b) : ∃ i : ZMod n →+ G, Perfect (cut b i) := by
  have : NeZero n := ⟨S.pos.ne'⟩
  obtain ⟨z,g,r⟩ := S.diagonal o b h s
  exact ⟨cyclic _ g,perfect_line _ (by simpa [cut_apply])⟩

lemma plane_extract [Finite G] (b : Form G) (h : Perfect b)
    (a : Alternating b) : ∃ i : Plane n →+ G, Perfect (cut b i) := by
  have : NeZero n := ⟨S.pos.ne'⟩
  obtain ⟨x,g,r⟩ := S.dual b h
  let y := S.i 1
  let i := (cyclic x g).coprod S.i
  have X : i (1,0) = x := by simp [i]
  have Y : i (0,1) = y := by simp [i,y]
  refine ⟨i, Perfect.of_test (fun ⟨u,v⟩ t => ?_)⟩
  have e : (u,v) = u.val • ((1,0) : Plane n) + v.val • (0,1) := by ext <;> simp
  have m (z) : u.val • b x (i z) + v.val • b y (i z) = 0 := by
    have p := t z
    rw [cut_apply,e,map_add,map_nsmul,map_nsmul,X,Y,map_add,AddMonoidHom.add_apply,
      map_nsmul,map_nsmul] at p
    exact p
  refine Prod.ext (cyclic_detect r u ?_) (cyclic_detect r v ?_)
  · simpa [Y,a y] using m (0,1)
  · simpa [X,a x,a.skew y x] using m (1,0)

end Spur

/-! ## Splitting off a realization -/

structure Chord (G H : Type) [AddCommGroup G] [AddCommGroup H] where
  i : H →+ G
  r : G →+ H
  left : LeftInverse r i

namespace Chord

variable (C : Chord G H)

def q : G →+ C.r.ker :=
  (AddMonoidHom.id _ - C.i.comp C.r).codRestrict _ (fun x => by simp [C.left _])

lemma qi (x) : C.q (C.i x) = 0 :=
  Subtype.ext (by change C.i x - C.i _ = 0; rw [C.left,sub_self])

lemma rv (y : C.r.ker) : C.r y.val = 0 := y.prop

lemma qv (y : C.r.ker) : C.q y.val = y :=
  Subtype.ext (by change y.val - C.i _ = _; rw [C.rv,map_zero,sub_zero])

lemma both (x) : C.i (C.r x) + (C.q x).val = x :=
  add_sub_cancel _ _

lemma lt [Finite G] [Nontrivial H] : Nat.card C.r.ker < Nat.card G := by
  have le : Nat.card C.r.ker ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
  refine lt_of_le_of_ne le (fun e => ?_)
  obtain ⟨x,k⟩ := exists_ne (0 : H)
  obtain ⟨y,g⟩ := ((Nat.bijective_iff_injective_and_card
    (Subtype.val : C.r.ker → G)).mpr ⟨Subtype.val_injective,e⟩).2 (C.i x)
  exact k (by rw [← C.left x,← g,C.rv])

lemma killed (h : KilledBy N G) : KilledBy N (C.r.ker) :=
  fun x => Subtype.ext (h x.val)

lemma join_simple {T : Tower N} (a : Simple T H) (b : Simple T C.r.ker) : Simple T G := by
  obtain ⟨u,p,g⟩ := a
  obtain ⟨v,t,h⟩ := b
  refine ⟨_,Perfect.of_test ?_, (g.cut C.r).add (h.cut C.q)⟩
  intro x e
  change ∀ y, u (C.r x) (C.r y) + v (C.q x) (C.q y) = 0 at e
  have y : C.r x = 0 := p.test (fun z => by simpa [C.left z,C.qi] using e (C.i z))
  have z : C.q x = 0 := t.test (fun z => by simpa [C.rv,C.qv] using e z.val)
  rw [← C.both x,y,z,map_zero,zero_add]; rfl

end Chord

theorem simple [Finite G] (h : KilledBy N G) : Simple T G := by
  induction k : Nat.card G using Nat.strong_induction_on generalizing G with
  | h k ih =>
    subst k
    rcases subsingleton_or_nontrivial G with a | a
    · exact ⟨_,fun _ _ _ => Subsingleton.elim ..,realize_zero T _⟩
    obtain ⟨n,⟨S⟩⟩ := spur G
    have : NeZero n := ⟨S.pos.ne'⟩
    have : Fact (1 < n) := ⟨S.prime.one_lt⟩
    let C : Chord G (ZMod n) := ⟨S.i,S.r,S.left⟩
    exact C.join_simple (simple_line T (S.dvd h) S.prime)
      (ih _ C.lt (C.killed h) rfl)

def Shape (s : Kind) (b : Form G) : Prop :=
  (s = .skew ∧ Symmetric b ∧ Odd (Nat.card G)) ∨ (s = .ample ∧ Alternating b)

variable {s : Kind} {b : Form G}

lemma Shape.flip (g : Shape s b) {x y} (e : b y x = 0) : b x y = 0 := by
  rcases g with (⟨-,a,-⟩ | ⟨-,a⟩)
  · rw [a,e]
  · rw [a.skew,e,neg_zero]

lemma Shape.rest (g : Shape s b) (U : AddSubgroup G) : Shape s (cut b U.subtype) := by
  rcases g with (⟨rfl,a,o⟩ | ⟨rfl,a⟩)
  · exact .inl ⟨rfl, fun _ _ => a _ _, o.of_dvd_nat U.card_addSubgroup_dvd_card⟩
  · exact .inr ⟨rfl, fun _ => a _⟩

lemma factor [Finite G] [Nontrivial G] (hn : KilledBy N G) (p : Perfect b) (g : Shape s b) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Finite L) (_ : Nontrivial L)
      (i : L →+ G), Perfect (cut b i) ∧ Realize T s (cut b i) := by
  obtain ⟨n,⟨S⟩⟩ := spur G
  have : NeZero n := ⟨S.pos.ne'⟩
  have : Fact (1 < n) := ⟨S.prime.one_lt⟩
  rcases g with (⟨rfl,a,o⟩ | ⟨rfl,a⟩)
  · obtain ⟨i,h⟩ := S.skew_extract (S.odd o) b p a
    exact ⟨ZMod n, _, inferInstance,inferInstance,i,h,
      skew_line T (S.dvd hn) S.prime (S.odd o) _⟩
  · obtain ⟨i,h⟩ := S.plane_extract b p a
    exact ⟨Plane n, _, inferInstance,inferInstance,i,h,
      ample_plane T (S.dvd hn) S.prime _ (fun _ => a _)⟩

lemma Chord.restrict (C : Chord G H) (p : Perfect b) (g : Shape s b)
    (h : ∀ x y, b x (C.i y) = cut b C.i (C.r x) y) :
    Perfect (cut b C.r.ker.subtype) ∧
      b = cut (cut b C.i) C.r + cut (cut b C.r.ker.subtype) C.q := by
  have m (x : C.r.ker) (y) : b x.val (C.i y) = 0 := by rw [h,C.rv,map_zero]; rfl
  constructor
  · refine Perfect.of_test (fun x e => Subtype.ext (p.test ?_))
    intro y
    rw [← C.both y,map_add,m,zero_add]
    exact e (C.q y)
  · ext x y
    have f : b x (C.q y).val = b (C.q x).val (C.q y).val := by
      conv_lhs => rw [← C.both x,map_add,AddMonoidHom.add_apply,g.flip (m _ _),zero_add]
    conv_lhs => rw [← C.both y,map_add,h,f]
    rfl

/-- Symmetric case at odd order, and alternating case. -/
theorem realize [Finite G] (hn : KilledBy N G) (p : Perfect b) (g : Shape s b) :
    Realize T s b := by
  induction k : Nat.card G using Nat.strong_induction_on generalizing G with
  | h k ih =>
    subst k
    rcases subsingleton_or_nontrivial G with a | a
    · rw [show b = 0 by ext x y; rw [Subsingleton.elim y 0]; simp]
      exact realize_zero T _
    obtain ⟨L,_,_,_,i,t,u⟩ := factor T hn p g
    obtain ⟨r,l,m⟩ := t.retract b i i (fun _ _ => rfl)
    let C : Chord G L := ⟨i,r,l⟩
    obtain ⟨v,e⟩ := C.restrict p g m
    rw [e]
    exact (u.cut C.r).add ((ih _ C.lt (C.killed hn) v (g.rest _) rfl).cut C.q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe
