module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Ink

/-!
# Restoring row scores

Define the scored read by supremizing over row paints with the row
fees universally minorizing the true scores. Fine paints compute
the supremum up to fine additive error: alongside any existing
reading we can cheaply record the paint tags, and then erase the
old paint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)

abbrev dye (p : Ink N A) (q : Ink N B) (T : Tag N) := p.tag ⊗ₜₛ (T ⊗ₜₛ q.tag)

abbrev spot (p : Ink N A) (q : Ink N B) (T : Tag N)
    (f : Entries F L A B T) : Entries F L A B (dye p q T) :=
  fun l i n y x =>
    if p.ink n x = i.1 ∧ q.ink n y = i.2.2 then f l i.2.1 n y x else 0

namespace Env

def swatch [Finite L] (p : Ink N A) (q : Ink N B) (T : Tag N)
    (f : Entries F L A B T) :=
  e.bare A B (dye p q T) (spot p q T f)

def reader : Reader s F N e.q.data where
  read A B T f :=
    ⨆ (p : Ink N A) (_ : p.Permit e) (_ : p.Low)
      (q : Ink N B) (_ : q.Permit e) (_ : q.Low), e.swatch p q T f

variable [Finite L]
variable {f : Entries F L A B T}
variable {p : Ink N A} {q : Ink N B}


lemma read_le {P} (h : ∀ p : Ink N A, p.Permit e → p.Low →
    ∀ q : Ink N B, q.Permit e → q.Low → e.swatch p q T f ≤ P) :
    e.reader.read A B T f ≤ P := by
  simpa only [reader, iSup_le_iff]

lemma dry (v : Valid e.p A B T f) (a : p.Permit e) (b : q.Permit e) :
    Valid e.p A B (p.raw ⊗ₜₛ (T ⊗ₜₛ q.raw)) (spot p q T f) ∧
    e.bare A B (p.raw ⊗ₜₛ (T ⊗ₜₛ q.raw)) (spot p q T f) ≤ e.bare A B T f := by
  let z : Entries F L A B (T ⊗ₜₛ q.raw) :=
    fun l i n y x => if q.ink n y = i.2 then f l i.1 n y x else 0
  have h := e.seq v b.valid (z := z) (by
    intro l i n y x
    rw [finsum_eq_single _ y]
    · simp [z, Ink.gate]
    · exact fun _ t => mul_eq_zero_of_left (ite_eq_right (fun u => t u.1)) _)
  have k := e.seq a.valid h.1 (z := spot p q T f) (by
    intro l i n y x
    rw [finsum_eq_single _ x]
    · simp [spot, Ink.gate, z, ite_and]
    · exact fun _ t => mul_eq_zero_of_right _ (ite_eq_right (fun u => t u.1.symm)))
  have hh := h.2.trans ((mul_le_mul' le_rfl b.cheap).trans_eq (mul_one _))
  exact ⟨k.1,k.2.trans ((mul_le_mul' a.cheap hh).trans_eq (one_mul _))⟩


lemma valid (v : Valid e.p A B T f) (a : p.Permit e) (b : q.Permit e) :
    Valid e.p A B (dye p q T) (spot p q T f) :=
  ⟨v.grade,(e.dry v a b).1.runs⟩

end Env

lemma spot_ne {f : Entries F L A B T} {p : Ink N A} {q : Ink N B} {l i n y x}
    (h : spot p q T f l i n y x ≠ 0) :
    p.ink n x = i.1 ∧ q.ink n y = i.2.2 ∧ f l i.2.1 n y x ≠ 0 := by
  rw [spot] at h
  split at h
  · next t => exact ⟨t.1,t.2,h⟩
  · exact False.elim (h rfl)

lemma spot_sum (p : Ink N A) (q : Ink N B) (T : Tag N) (f : Entries F L A B T)
    (P : (dye p q T).Val → Prop) [DecidablePred P] (l n y x) :
    (∑ᶠ i, if P i then spot p q T f l i n y x else 0) =
    ∑ᶠ t, if P (p.ink n x,t,q.ink n y) then f l t n y x else 0 := by
  rw [finsum_prod, finsum_eq_single _ (p.ink n x)]
  · rw [finsum_prod]
    refine finsum_congr fun t => ?_
    rw [finsum_eq_single _ (q.ink n y)]
    · simp [spot]
    · exact fun _ h => by simp [spot, Ne.symm h]
  · exact fun _ h => by simp [spot, Ne.symm h]

namespace Env
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Erasure)
variable [Finite L]
variable {f : Entries F L A B T}
variable {p : Ink N A} {q : Ink N B}


lemma read_erase (h : Valid e.p A B T f)
    (r : T.Val → Option U.Val) (S : T.Val → Prop)
    (d : Erasure T.fmt U.fmt S r)
    (live : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n y x ≠ 0 → S t)
    (c : ℝ)
    (fee : ∀ l t u, r t = some u →
      ∀ᶠ n in s.U, ∀ y x, f l t n y x ≠ 0 →
        A.score n x + B.score n y + U.score u ≤ T.score t + c)
    {z} (w : ∀ l u n y x, z l u n y x = ∑ᶠ t, if r t = some u then f l t n y x else 0) :
    e.reader.read A B U z ≤ (e.bare A B T f).shift c := by
  refine e.read_le fun p a ap q b bq => ?_
  obtain ⟨v,k⟩ := e.dry h a b
  let r' : (dye p q T).Val → Option (dye p q U).Val :=
    fun i => (r i.2.1).map fun u => (i.1,u,i.2.2)
  refine (e.erase v r' (fun i => S i.2.1) ⟨?_,?_⟩ ?_ c ?_ ?_).trans (Probe.shift_mono k le_rfl)
  · intro i hi h
    have u : r i.2.1 = none := Option.map_eq_none_iff.mp h
    exact (d.drop _ hi u).imp fun _ k j hj eq =>
      Option.map_eq_none_iff.mpr (k _ hj eq.2.1)
  · intro i j hi hj l m u v x t
    obtain ⟨_,hu,rfl⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨_,hv,rfl⟩ := Option.map_eq_some_iff.mp v
    exact ⟨t.1,d.localize _ _ hi hj _ _ hu hv x t.2.1,t.2.2⟩
  · exact fun l i => (live l i.2.1).mono fun _ k y x h => k y x (spot_ne h).2.2
  · intro l i j u
    obtain ⟨m,hu,rfl⟩ := Option.map_eq_some_iff.mp u
    filter_upwards [ap,bq,fee l _ _ hu] with n pa qb f y x h
    obtain ⟨ea,eb,ne⟩ := spot_ne h
    change p.tag.score i.1 + (U.score m + q.tag.score i.2.2) ≤ 0 + (T.score i.2.1 + 0) + c
    rw [← ea, ← eb, zero_add, add_zero, add_comm (U.score m), ← add_assoc]
    exact (add_le_add (add_le_add (pa x) (qb y)) le_rfl).trans (f _ _ ne)
  · rintro l ⟨i,u,j⟩ n y x
    rw [spot, w]
    refine Eq.trans ?_ ((spot_sum _ _ _ f (fun t => r' t = some (i,u,j)) l n y x).symm.trans
      (finsum_congr fun t => by split_ifs <;> rfl))
    by_cases ha : p.ink n x = i <;> by_cases hb : q.ink n y = j <;> simp [r',ha,hb]


variable {δ δ' : ℝ}

lemma thin_approx (h : Valid e.p A B T f) (a : p.Fine e δ) (b : q.Fine e δ')
    (i : Route A' A) (j : Route B' B)
    (r : T.Val → Option U.Val) (S : T.Val → Prop)
    (d : Erasure T.fmt U.fmt S r)
    (live : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n (j.row n y) (i.row n x) ≠ 0 → S t)
    (c : ℝ)
    (fee : ∀ l t u, r t = some u →
      ∀ᶠ n in s.U, ∀ y x, f l t n (j.row n y) (i.row n x) ≠ 0 →
        A'.score n x + B'.score n y + U.score u ≤
        A.score n (i.row n x) + B.score n (j.row n y) + T.score t + c) :
    e.reader.read A' B' U (fun l u n y x =>
      ∑ᶠ t, if r t = some u then f l t n (j.row n y) (i.row n x) else 0) ≤
    (e.swatch p q T f).shift (c + (δ + δ') : ℝ) := by
  have v := e.valid h a.toPermit b.toPermit
  refine (e.read_erase (v.route i j) (fun t => r t.2.1) (fun t => S t.2.1)
    ⟨?_,?_⟩ ?_ _ ?_ ?_).trans (Probe.shift_mono (e.route v i j) le_rfl)
  · exact fun _ hi k => (d.drop _ hi k).imp fun _ t _ hj eq => t _ hj eq.2.1
  · exact fun _ _ hi hj _ _ u v _ eq => d.localize _ _ hi hj _ _ u v _ eq.2.1
  · exact fun l t => (live l t.2.1).mono fun _ k y x h => k y x (spot_ne h).2.2
  · intro l t u g
    filter_upwards [a.gap,b.gap,fee l _ _ g] with n ap bq f y x h
    obtain ⟨ea,eb,ne⟩ := spot_ne h
    change _ ≤ p.tag.score t.1 + (T.score t.2.1 + q.tag.score t.2.2) + _
    rw [← ea, ← eb]
    refine (f _ _ ne).trans (add_le_add_left (add_le_add_left (add_le_add (ap _) (bq _)) _) _ |>.trans ?_)
    unfold Ink.fee
    exact le_of_eq (by ring)
  · exact fun l u _ _ _ => (spot_sum _ _ _ _ (fun t => r t.2.1 = some u) l _ _ _).symm

lemma lower (a : p.Fine e δ) (b : q.Fine e δ') :
    e.swatch p q T f ≤ e.reader.read A B T f :=
  le_iSup_of_le p (le_iSup_of_le a.toPermit (le_iSup_of_le a.low
    (le_iSup_of_le q (le_iSup_of_le b.toPermit (le_iSup_of_le b.low le_rfl)))))


lemma upper (h : Valid e.p A B T f) (a : p.Fine e δ) (b : q.Fine e δ') :
    e.reader.read A B T f ≤ (e.swatch p q T f).shift (δ + δ' : ℝ) := by
  have k := e.thin_approx h a b (.refl _) (.refl _) (U := T) some (fun _ => True)
    ⟨by simp, by simp⟩ (by simp) 0
    (fun _ _ _ t => Option.some.inj t ▸ .of_forall fun _ _ _ _ => le_of_eq (add_zero _).symm)
  rw [zero_add] at k
  refine le_trans (le_of_eq (congrArg _ ?_)) k
  funext l u n y x
  rw [finsum_eq_single _ u, ite_eq_left rfl]
  · rfl
  · exact fun _ t => ite_eq_right (mt Option.some.inj t)

lemma plain (h : Valid e.p A B T f) (x : ∀ n t, A.score n t = 0) (y : ∀ n t, B.score n t = 0) :
    e.reader.read A B T f = e.bare A B T f := by
  have a := Ink.blank_fine (e := e) x le_rfl
  have b := Ink.blank_fine (e := e) y le_rfl
  have g := e.upper h a b
  rw [add_zero,EReal.coe_zero,Probe.shift_zero] at g
  rw [g.antisymm (e.lower a b)]
  exact e.reindex h (U := dye (Ink.blank A) (Ink.blank B) T)
    ⟨fun i => ((),i,()), fun t => t.2.1, fun _ => rfl,fun _ => rfl⟩
    (fun _ _ _ => ⟨fun h => h.2.1,fun h => ⟨trivial,h,trivial⟩⟩)
    (fun i => by change 0 + (_ + 0) = _; simp)
    (fun _ _ _ _ _ => ite_eq_left ⟨rfl,rfl⟩)

lemma thin (h : Valid e.p A B T f) (i : Route A' A) (j : Route B' B)
    (r : T.Val → Option U.Val) (S : T.Val → Prop)
    (d : Erasure T.fmt U.fmt S r)
    (live : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n (j.row n y) (i.row n x) ≠ 0 → S t)
    (c : ℝ)
    (fee : ∀ d > c, ∀ l t u, r t = some u →
      ∀ᶠ n in s.U, ∀ y x, f l t n (j.row n y) (i.row n x) ≠ 0 →
        A'.score n x + B'.score n y + U.score u ≤
        A.score n (i.row n x) + B.score n (j.row n y) + T.score t + d) :
    e.reader.read A' B' U (fun l u n y x =>
      ∑ᶠ t, if r t = some u then f l t n (j.row n y) (i.row n x) else 0) ≤
      (e.reader.read A B T f).shift c := by
  refine Probe.le_of_le_shift fun ε he => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨_,a⟩ := Ink.exists_fine e A hp
  obtain ⟨_,b⟩ := Ink.exists_fine e B hp
  rw [Probe.shift_shift, ← EReal.coe_add]
  refine (e.thin_approx h a b i j r S d live (c + ε/3) (fee _ (lt_add_of_pos_right _ hp))).trans
    (Probe.shift_mono (e.lower a b) ?_)
  exact le_of_eq (congrArg _ (by ring))

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
