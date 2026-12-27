module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy

/-!
# Arithmetic representatives

A cochain `a` *respects* a twist τ if it is equivariant on tuples under
turns (automorphisms of ℂ over the ground field). A representative is
*valid* in degree n and twist τ if it is also an n-cocycle. Two cochains
*fuse* if their difference is the differential of a respecting cochain.

Basic operations on cochains interact with these predicates as expected.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Canopy

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}

abbrev cup (P : Canopy B X) (A : Type) [CommRing A] := Net.cup P.map A

def Respects (P : Canopy B X) (τ : GalAbs k →* A) (a : P.net A) : Prop :=
  ∀ (t : B.Turn) (n : ℕ) v, Net.val a n (P.turn t v) = τ t.res * Net.val a n v

structure Valid (P : Canopy B X) (n : ℕ) (τ : GalAbs k →* A) (a : P.net A) : Prop where
  deg : (P.net A).Deg n a
  cycle : (P.net A).Cycle a
  respects : P.Respects τ a

def Fuse (P : Canopy B X) (τ : GalAbs k →* A) (a b : P.net A) : Prop :=
  ∃ c, P.Respects τ c ∧ (P.net A).d c = a - b

variable {a b c : P.net A} {A' : Type} [CommRing A']

namespace Respects

lemma of_deg (n : ℕ) (h : (P.net A).Deg n a)
    (e : ∀ (t : B.Turn) v, Net.val a n (P.turn t v) = τ t.res * Net.val a n v) :
    P.Respects τ a := by
  intro t m v
  by_cases r : m = n
  · subst m; exact e t v
  · simp [(Net.deg_iff _).mp h m (by omega)]

lemma zero : P.Respects τ 0 := by unfold Respects; simp

lemma add (ha : P.Respects τ a) (hb : P.Respects τ b) : P.Respects τ (a+b) := by
  intro t n v
  rw [Net.val_add,ha,hb,Net.val_add,mul_add]

lemma neg (ha : P.Respects τ a) : P.Respects τ (-a) := by
  intro t n v
  rw [Net.val_neg,ha,Net.val_neg,mul_neg]

lemma sub (ha : P.Respects τ a) (hb : P.Respects τ b) : P.Respects τ (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

lemma smul (ha : P.Respects τ a) (r : A) : P.Respects τ (r • a) := by
  intro t n v
  rw [Net.val_smul,ha,Net.val_smul,mul_smul_comm]

lemma part (ha : P.Respects τ a) (i : ℤ) : P.Respects τ ((P.net A).part i a) := by
  intro t n v
  rw [Net.val_part, Net.val_part, ha]; split <;> simp

lemma odd (ha : P.Respects τ a) : P.Respects τ ((P.net A).odd a) := by
  intro t n v
  rw [Net.val_odd,Net.val_odd,ha,Net.tw_nat,Net.tw_nat,mul_smul_comm]

lemma d (ha : P.Respects τ a) : P.Respects τ ((P.net A).d a) := by
  rintro t (_|n) v
  · simp
  rw [Net.val_d_succ, Net.val_d_succ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← turn_sub,ha,mul_smul_comm]

lemma cup (ha : P.Respects τ a) (hb : P.Respects σ b) :
    P.Respects (τ * σ) (P.cup A a b) := by
  intro t n v
  unfold Canopy.cup
  rw [Net.val_cup_sum,Net.val_cup_sum,MonoidHom.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← turn_sub, ← turn_sub,ha,hb, mul_mul_mul_comm]

lemma pull {a : Q.net A} (ha : Q.Respects τ a) (u : P.Lift Q f) :
    P.Respects τ (u.pull A a) := by
  intro t n v
  unfold Lift.pull
  rw [Net.val_pull,Net.val_pull,← u.turn_map,ha]

lemma coeff (ha : P.Respects τ a) (φ : A →+* A') :
    P.Respects (φ.toMonoidHom.comp τ) (Net.coeff P.map φ a) := by
  intro t n v
  rw [Net.val_coeff,Net.val_coeff,ha,map_mul]
  rfl

lemma bc (s : C.Step k) {P : Canopy s.src X} {a : P.net A} (ha : P.Respects τ a) :
    (P.bc s).Respects (τ.comp s.res.toMonoidHom) a := by
  intro t n v
  have h := ha (s.unturn t) n v
  rw [s.unturn_res] at h
  exact h

end Respects

namespace Lift.Cartesian

variable {u : P.Lift Q f}

abbrev «trace» (h : u.Cartesian) (hf : f.IsEtCover) (A : Type) [CommRing A] :=
  Net.trace h (hf.top _) A

lemma turn_trace (h : u.Cartesian) (hf : f.IsEtCover) (t : B.Turn)
    (r : A) (n : ℕ) (he : ∀ v, Net.val b n (P.turn t v) = r * Net.val a n v) (w) :
    Net.val (h.trace hf A b) n (Q.turn t w) = r * Net.val (h.trace hf A a) n w := by
  let e : (u.box.map ⁻¹' {w}) ≃ (u.box.map ⁻¹' {Q.turn t w}) := {
    toFun v := ⟨P.turn t v, (u.turn_map ..).symm.trans (congrArg _ v.prop)⟩
    invFun v := ⟨P.turn t⁻¹ v, (u.turn_map ..).symm.trans
      ((congrArg _ v.prop).trans (Q.turn_inv_turn ..))⟩
    left_inv v := Subtype.ext (P.turn_inv_turn ..)
    right_inv v := Subtype.ext (P.turn_turn_inv ..) }
  unfold Lift.Cartesian.trace
  rw [Net.val_trace_tuple,Net.val_trace_tuple]
  let (w : Tuple Q.map n) := ((Net.tuple_cover h (hf.top _) _).finite w).fintype
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv ?_ _ _ ?_
  · exact e
  intro v
  exact (he v).symm

end Lift.Cartesian

variable {u : P.Lift Q f}

lemma Respects.trace (ha : P.Respects τ a) (h : u.Cartesian) (hf : f.IsEtCover) :
    Q.Respects τ (h.trace hf A a) :=
  fun t n => h.turn_trace hf t _ n (ha t n)

namespace Valid

lemma zero : P.Valid n τ 0 :=
  ⟨DG.deg_zero .., DG.cycle_zero _, .zero⟩

lemma add (ha : P.Valid n τ a) (hb : P.Valid n τ b) : P.Valid n τ (a+b) :=
  ⟨ha.deg.add hb.deg, ha.cycle.add hb.cycle, ha.respects.add hb.respects⟩

lemma sub (ha : P.Valid n τ a) (hb : P.Valid n τ b) : P.Valid n τ (a-b) :=
  ⟨ha.deg.sub hb.deg, ha.cycle.sub hb.cycle, ha.respects.sub hb.respects⟩

lemma neg (ha : P.Valid n τ a) : P.Valid n τ (-a) :=
  ⟨ha.deg.neg,ha.cycle.neg,ha.respects.neg⟩

lemma smul (ha : P.Valid n τ a) (r : A) : P.Valid n τ (r • a) :=
  ⟨ha.deg.smul _,ha.cycle.smul _,ha.respects.smul _⟩

lemma cup (ha : P.Valid m τ a) (hb : P.Valid n σ b) :
    P.Valid (m+n) (τ * σ) (P.cup A a b) :=
  ⟨((P.cup A).deg ha.deg hb.deg).cast (by omega),
   (P.cup A).cycle ha.cycle hb.cycle,ha.respects.cup hb.respects⟩

lemma pull {a : Q.net A} (ha : Q.Valid n τ a) (u : P.Lift Q f) :
    P.Valid n τ (u.pull A a) :=
  ⟨(u.pull A).graded ha.deg,(u.pull A).cycle ha.cycle,ha.respects.pull u⟩

lemma «trace» (ha : P.Valid n τ a) (h : u.Cartesian) (hf : f.IsEtCover) :
    Q.Valid n τ (h.trace hf A a) :=
  ⟨(h.trace hf A).graded ha.deg,(h.trace hf A).cycle ha.cycle,ha.respects.trace h hf⟩

lemma coeff (ha : P.Valid n τ a) (φ : A →+* A') :
    P.Valid n (φ.toMonoidHom.comp τ) (Net.coeff P.map φ a) :=
  ⟨(Net.coeff ..).graded ha.deg,(Net.coeff ..).cycle ha.cycle, ha.respects.coeff φ⟩

lemma bc (s : C.Step k) {P : Canopy s.src X} {a : P.net A} (ha : P.Valid n τ a) :
    (P.bc s).Valid n (τ.comp s.res.toMonoidHom) a :=
  ⟨ha.deg,ha.cycle,ha.respects.bc s⟩

end Valid

namespace Fuse

lemma deg (h : P.Fuse τ a b) {i : ℤ}
    (ha : (P.net A).Deg i a) (hb : (P.net A).Deg i b) :
    ∃ c, (P.net A).Deg (i-1) c ∧ P.Respects τ c ∧ (P.net A).d c = a-b := by
  obtain ⟨c,hc,ec⟩ := h
  exact ⟨_,DG.deg_part ..,hc.part _,by rw [← DG.part_d,ec,(ha.sub hb).eq]⟩

lemma refl (a : P.net A) : P.Fuse τ a a := ⟨0,.zero, by simp⟩

lemma symm (h : P.Fuse τ a b) : P.Fuse τ b a := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.neg,by rw [map_neg,e,neg_sub]⟩

lemma trans (h : P.Fuse τ a b) (k : P.Fuse τ b c) : P.Fuse τ a c := by
  obtain ⟨x,h,e⟩ := h
  obtain ⟨y,k,d⟩ := k
  exact ⟨_,h.add k,by rw [map_add,e,d,sub_add_sub_cancel]⟩

lemma neg (h : P.Fuse τ a b) : P.Fuse τ (-a) (-b) := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.neg,by rw [map_neg,e]; abel⟩

lemma smul (h : P.Fuse τ a b) (r : A) : P.Fuse τ (r • a) (r • b) := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.smul r,by rw [DG.d_smul,e,smul_sub]⟩

lemma cup {d : P.net A} (h : P.Fuse τ a c) (k : P.Fuse σ b d)
    (ha : P.Valid m τ a) (hd : P.Valid n σ d) :
    P.Fuse (τ * σ) (P.cup A a b) (P.cup A c d) := by
  apply trans (b := P.cup A a d)
  · obtain ⟨x,k,e⟩ := k
    refine ⟨_,ha.respects.odd.cup k,?_⟩
    rw [DG.Pair.d_apply,ha.cycle.odd.eq,e,DG.odd_odd]
    simp
  · obtain ⟨x,h,e⟩ := h
    refine ⟨_,h.cup hd.respects,?_⟩
    rw [DG.Pair.d_apply,e,hd.cycle.eq]
    simp

lemma pull {a b : Q.net A} (h : Q.Fuse τ a b) (u : P.Lift Q f) :
    P.Fuse τ (u.pull A a) (u.pull A b) := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.pull u,by rw [DG.Hom.d_apply,e,map_sub]; simp⟩

lemma «trace» (k : P.Fuse τ a b) (h : u.Cartesian) (hf : f.IsEtCover) :
    Q.Fuse τ (h.trace hf A a) (h.trace hf A b) := by
  obtain ⟨x,k,e⟩ := k
  exact ⟨_,k.trace h hf,by rw [DG.Hom.d_apply,e,map_sub]; simp⟩

lemma coeff (h : P.Fuse τ a b) (φ : A →+* A') :
    P.Fuse (φ.toMonoidHom.comp τ) (Net.coeff P.map φ a) (Net.coeff P.map φ b) := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.coeff φ,by rw [DG.Hom.d_apply,e,map_sub]; simp⟩

lemma bc (s : C.Step k) {P : Canopy s.src X} {a b : P.net A} (h : P.Fuse τ a b) :
    (P.bc s).Fuse (τ.comp s.res.toMonoidHom) a b := by
  obtain ⟨x,h,e⟩ := h
  exact ⟨_,h.bc s,e⟩

end Fuse

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
