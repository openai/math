module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Press
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Cut
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Record

/-!
# Contraction prices on an abstract table
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open Stamp Filter OAI.NumberTheory.HeckeWeil.T PP Moment Layout
open scoped Classical Topology

variable {I : Type 1} {K τ : Type} [Field K] [CharZero K] {A B : Rows I} {L M : Layout τ}
    {S : Setup K I} {s : Spec S} {D : Decor τ}
    (T : Table S) (r : Ribbon s D) (J : ℝ)

@[expose] public section

def fee (x : T.X A) (y : T.Y D A L) : WithBot (Money s.u) :=
  (r.hand J).val (D.joint J (T.back x) (T.back y))

def bill (x : T.X A) (y : T.Y D A L) : WithBot (Money s.u) :=
  T.fee r J x y + ↑(-(r.hand J).tax L) + ↑(-s.rowPrice J A)

end

lemma le_eps {U : Ultrafilter I} {x y : WithBot (Money U)}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(Money.cast U ε)) : x ≤ y := by
  induction x
  · exact bot_le
  induction y
  · simpa using h 1 zero_lt_one
  · simpa only [WithBot.coe_le_coe] using
      Money.le_of_eps (by simpa only [← WithBot.coe_add, WithBot.coe_le_coe] using h)

variable [ScoreAPI] [GetsAPI]

lemma val_mono {x x' y y'} (hx : Near S.u x) (hx' : Near S.u x')
    (hy : Near S.u y) (hy' : Near S.u y')
    (h : T.deck A x ≤ T.deck A x') (k : T.deck (D.rows A L) y ≤ T.deck _ y') :
    (r.hand J).val (D.joint J x y) ≤ (r.hand J).val (D.joint J x' y') := by
  apply le_eps
  intro ε he
  refine (r.hand J).cheaper (c := fun _ => ε) (hx.caged.joint hy.caged J)
    (hx'.caged.joint hy'.caged J) ?_
  filter_upwards [(T.deck_le_iff hx hx').mp h _ (half_pos he),
    (T.deck_le_iff hy hy').mp k _ (half_pos he)]
  rintro i ⟨_, -, p⟩ ⟨_, -, q⟩
  exact (p.cheaper.contract q.cheaper (S.na i) D.dir J).mono (by linarith)

public lemma fee_deck {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.fee r J (T.deck A x) (T.deck (D.rows A L) y) = (r.hand J).val (D.joint J x y) :=
  le_antisymm
    (T.val_mono r J (T.near_back _) hx (T.near_back _) hy
      (T.deck_back _).le (T.deck_back _).le)
    (T.val_mono r J hx (T.near_back _) hy (T.near_back _)
      (T.deck_back _).ge (T.deck_back _).ge)

public lemma bill_deck {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.bill r J (T.deck A x) (T.deck (D.rows A L) y) = (r.hand J).q J x y := by
  rw [bill, T.fee_deck r J hx hy]
  rfl

public lemma bill_mono {x x' : T.X A} {y y' : T.Y D A L}
    (h : x ≤ x') (k : y ≤ y') :
    T.bill r J x y ≤ T.bill r J x' y' := by
  refine add_le_add_left (add_le_add_left ?_ _) _
  refine T.val_mono r J (T.near_back x) (T.near_back x')
    (T.near_back y) (T.near_back y') ?_ ?_ <;> simpa [T.deck_back]

public lemma bill_origin [WidthAPI] (hJ : 0 ≤ J) :
    T.bill r J (T.X A).o (T.Y D A L).o = 0 := by
  rw [← T.deck_wire, ← T.deck_wire, T.bill_deck r J .wire .wire]
  exact (r.hand J).q_origin L hJ _

public lemma bill_rel (e : Hom L M) (x : T.X A) (y : T.Y D A L) :
    T.bill r J x (T.rel D e y) = T.bill r J x y := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [rel, ← T.deck_perm _ hy]
  unfold bill
  rw [T.fee_deck r J hx (hy.rows _), T.fee_deck r J hx hy, (r.hand J).tax_rename e,
    ← (r.hand J).rename (hx.caged.joint hy.caged J) e]
  rfl

omit [GetsAPI] in
lemma val_shift {x : Slip K A} {y : Slip K (D.rows A L)}
    (hx : Near S.u x) (hy : Near S.u y) (a b : ℝ) :
    (r.hand J).val (D.joint J (fun i => (x i).shift a) (fun i => (y i).shift b)) =
      (r.hand J).val (D.joint J x y) + ↑(Money.cast s.u (a+b)) := by
  have hx' := (hx.shift (fun _ => a)).caged
  have hy' := (hy.shift (fun _ => b)).caged
  have c := hx.caged.joint hy.caged J
  have c' := hx'.joint hy' J
  apply le_antisymm
  · refine (r.hand J).cheaper (c := fun _ => a+b) c' c
      (Eventually.of_forall fun i P z => ?_)
    have p : Gen.Cheaper (S.C i) ((x i).shift a) (x i) a :=
      fun P z => (Gen.pin_shift P z _ a).le
    exact p.contract (fun P z => (Gen.pin_shift P z _ b).le) (S.na i) _ _ P z
  · have q := (r.hand J).cheaper (c := fun _ => -(a+b)) c c'
    rw [s.mkMoney_const, map_neg] at q
    refine (add_le_add_left (q (Eventually.of_forall fun i => ?_)) _).trans ?_
    · rw [neg_add_rev, add_comm]
      exact Gen.Cheaper.contract
        (fun P z => by rw [Gen.pin_shift, add_assoc, ← WithBot.coe_add]; simp)
        (fun P z => by rw [Gen.pin_shift, add_assoc, ← WithBot.coe_add]; simp)
        (S.na i) _ _
    · rw [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

public lemma bill_lift (x : T.X A) (y : T.Y D A L) (a b : ℝ) :
    T.bill r J ((T.X A).lift x a) ((T.Y D A L).lift y b) =
      T.bill r J x y + ↑(Money.cast s.u (a+b)) := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [← T.deck_shift hx, ← T.deck_shift hy]
  unfold bill
  rw [T.fee_deck r J (hx.shift _) (hy.shift _), T.fee_deck r J hx hy,
    val_shift r J hx hy]
  ac_rfl

public lemma fee_adj (f : Mat A B) (x : T.X A) (y : T.Y D B L) :
    T.fee r J (T.act f x) y = T.fee r J x (T.actY D f.tr y) := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  unfold actY act
  rw [T.push_deck _ hx, T.push_deck _ hy, T.fee_deck r J (hx.left _) hy,
    T.fee_deck r J hx (hy.left _)]
  refine (r.hand J).val_iso ((hx.left _).caged.joint hy.caged J)
    (hx.caged.joint (hy.left _).caged J) (Eventually.of_forall fun i =>
    ⟨.refl _, fun _ _ _ => Iff.rfl, fun _ => rfl, ?_⟩)
  rintro u ⟨j,k⟩
  change (∑ b : B i, (castMat K f i * (x i).T) b j * (y i).T (b,u) k) =
    ∑ a : A i, (x i).T a j * (castMat K
      (f.tr ⊡ Mat.id (A := D.alphabet I L)) i * (y i).T) (a,u) k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cast_apply, Mat.prod_apply]
  simp [apply_ite (fun q : ℚ => (q : K)), Matrix.one_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm ((x i).T _ _) (↑(f i _ _) : K), ← mul_assoc]

lemma fee_zero (x : T.X B) (y : T.Y D A L) :
    T.fee r J (T.act 0 x) y = ⊥ := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [act, cast_zero, T.push_deck _ hx, T.fee_deck r J (hx.left _) hy]
  by_contra h
  obtain ⟨i,p⟩ := ((r.hand J).ne_bot ((hx.left _).caged.joint hy.caged J) |>.mp h).exists
  apply p
  ext u z
  change (x i).X × (y i).X at z
  change (∑ a : A i, ((0 : Matrix (A i) (B i) K) * (x i).T) a z.1 * (y i).T (a,u) z.2) = 0
  simp

public lemma fee_orth {x : T.X A} {y : T.Y D A L}
    (h : Scale.Orth (X := T.left τ) (Y := T.right D) x y) :
    T.fee r J x y = ⊥ := by
  obtain ⟨_, _, e, f, hef, ⟨x,rfl⟩, ⟨y,rfl⟩⟩ := h
  change T.fee r J (T.act e x) (T.actY D f y) = _
  rw [T.fee_adj, ← T.actY_comp, hef]
  exact (T.fee_adj r J 0 x y).symm.trans (T.fee_zero ..)

lemma fee_ten (x : T.X A) (y : T.Y D A L) (z : T.X B) (w : T.Y D B M) :
    T.fee r J (T.prod x z) (T.ten D y w) = T.fee r J x y + T.fee r J z w := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  obtain ⟨z,hz,rfl⟩ := T.repr z
  obtain ⟨w,hw,rfl⟩ := T.repr w
  have l := hx.prod hz
  have r' := hy.prod hw
  have c := hx.caged.joint hy.caged J
  have d := hz.caged.joint hw.caged J
  rw [ten, ← T.deck_prod hx hz, ← T.deck_prod hy hw, ← T.deck_perm _ r',
    T.fee_deck r J l (r'.rows _), T.fee_deck r J hx hy, T.fee_deck r J hz hw,
    ← (r.hand J).prod c d]
  refine (r.hand J).val_iso (l.caged.joint (r'.rows _).caged J) (c.mul d)
    (Eventually.of_forall fun i => ⟨Equiv.prodProdProdComm .., ?_, ?_, ?_⟩)
  · rintro p ⟨⟨j,k⟩,a,b⟩ ⟨⟨j',k'⟩,a',b'⟩
    let e := OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_prod (x i).view (z i).view (· - J • D.dir)
    refine Iff.trans (and_congr_left'
      ((congrArg (fun v => v.rel p (j,k) (j',k')) e).to_iff)) ?_
    exact and_and_and_comm
  · rintro ⟨⟨j,k⟩,a,b⟩
    exact add_add_add_comm ((x i).s j) ((z i).s k) ((y i).s a) ((w i).s b)
  · rintro u ⟨⟨j,k⟩,a,b⟩
    let p := (pack L M D.alpha).symm u
    change (∑ c : A i × B i, ((x i).T c.1 j * (z i).T c.2 k) *
      ((y i).T (c.1,p.1) a * (w i).T (c.2,p.2) b)) =
      (∑ c, (x i).T c j * (y i).T (c,p.1) a) * ∑ c, (z i).T c k * (w i).T (c,p.2) b
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

public lemma bill_ten (x : T.X A) (y : T.Y D A L) (z : T.X B) (w : T.Y D B M) :
    T.bill r J (T.prod x z) (T.ten D y w) = T.bill r J x y + T.bill r J z w := by
  have e : s.rowPrice J (A.prod B) = s.rowPrice J A + s.rowPrice J B := by
    unfold Spec.rowPrice Spec.mkMoney
    rw [← Money.mk_add]
    refine Money.mk_congr (Eventually.of_forall fun i => ?_)
    change J * Real.log (Nat.card (A i.1 × B i.1)) = _
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add] <;>
      exact (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold bill
  rw [T.fee_ten, (r.hand J).tax_append, e]
  simp only [neg_add_rev, WithBot.coe_add]
  ac_rfl

public lemma bill_pad (L : Layout τ) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.bill r J (T.deck A x) (T.pad D L (T.deck A y)) = simpleQ s D A J x y := by
  rw [pad, ← T.deck_wire, ← T.deck_prod hy .wire, bill,
    T.fee_deck r J hx (hy.prod .wire)]
  let z i := Gen.traceProd ((x i).move (· - J • D.dir)) (y i)
  change _ = s.ask z + _
  have hz : Caged S.u z := (hx.caged.translate _).prod hy.caged
  have v := caged_idCard K S.u D L
  refine congrArg (· + _) ?_
  refine Eq.trans (congrArg (· + _) (Eq.trans ?_ ((r.hand J).val_attach hz v))) ?_
  · refine (r.hand J).val_iso (hx.caged.joint (hy.prod .wire).caged J) (hz.prod v)
      (Eventually.of_forall fun i => ⟨(Equiv.prodAssoc ..).symm,
      fun _ _ _ => and_assoc.symm, ?_, ?_⟩)
    · exact fun t => (add_assoc ((x i).s t.1) ((y i).s t.2.1) 0).symm
    · rintro u ⟨j,k,a⟩
      let b := (D.idCard K L).T u a
      change (∑ p, (x i).T p j * ((y i).T p k * b)) =
        (∑ᶠ p, (x i).T p j * (y i).T p k) * b
      simp only [finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  · rw [(r.hand J).val_tax, add_assoc, ← WithBot.coe_add]; simp

public lemma bill_roll (A : Rows I) {v} (hv : Tendsto v S.u (𝓝 0)) :
    T.bill r J (T.X A).o (T.roll D A v) ≠ ⊥ := by
  rw [← T.deck_wire, roll, T.bill_pad r J _ .wire (.record hv _),
    simpleQ, WithBot.add_ne_bot]
  refine ⟨Money.bill_ne_bot.mpr (Eventually.of_forall ?_), WithBot.coe_ne_bot⟩
  rintro ⟨i,P⟩
  rw [Gen.pin_eq, Ne, Gen.ask_eq_bot]
  let a := Classical.arbitrary (A i)
  refine Gen.T_ne (r := ()) (x := (a,a)) ?_
  change (∑ᶠ b : A i, (Gen.wire K _ 0).T b a * (record K _ (v i) 0).T b a) ≠ 0
  simp [finsum_eq_sum_of_fintype, Gen.wire_apply, record_T]

omit [ScoreAPI] [GetsAPI] in
lemma row_add (s : Spec S) (J J' : ℝ) (A : Rows I) :
    s.rowPrice (J+J') A = s.rowPrice J A + s.rowPrice J' A := by
  simp only [Spec.rowPrice, Spec.mkMoney, add_mul, Money.mk_add]

variable [WidthAPI]

public lemma bill_anti (x : T.X A) (y : T.Y D A L)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    T.bill r b x y ≤ T.bill r a x y := by
  have hx := (T.near_back x).caged
  have hy := (T.near_back y).caged
  have p : T.fee r b x y ≤ T.fee r a x y + ↑(s.rowPrice (b-a) A) :=
    (r.anti ha hab (hx.joint hy b)).trans
      ((r.hand a).cheaper (hx.joint hy b) (hx.joint hy a)
        (Eventually.of_forall fun i => Gen.separation_cheaper (S.na i) D.unit ha.le hab _ _))
  unfold bill
  rw [r.tax_eq b a]
  refine (add_le_add_left (add_le_add_left p _) _).trans (le_of_eq ?_)
  have e := row_add s (b-a) a A
  rw [sub_add_cancel] at e
  simp only [add_assoc, ← WithBot.coe_add, e]
  congr 2
  abel

lemma val_half {x : Slip K A} {y : Slip K (D.rows A L)}
    (hx : Caged S.u x) (hy : Caged S.u y) (hJ : 0 < J) :
    (r.hand (J+J)).m (J+J) x y ≤
      (r.hand J).m J x (origin K (D.rows A L)) + (r.hand J).m J (origin K A) y := by
  let z i := Gen.peel D.dir J (x i)
  let w i := (z i).move (· - J • D.dir)
  have hw : Caged S.u w := (hx.peel ..).translate _
  have eq : s.ask w = s.ask z :=
    Money.bill_congr (Eventually.of_forall fun t => by
      simp only [w, sub_eq_add_neg, Gen.ask_translate _ (S.na _)])
  have c := hx.joint hy (J+J)
  have d : Caged S.u (D.joint J (origin K A) y) := caged_origin.joint hy J
  have p : (r.hand (J+J)).val (D.joint (J+J) x y) ≤
      s.ask z + (r.hand J).val (D.joint J (origin K A) y) := by
    rw [← eq, ← (r.hand J).val_attach hw d]
    exact (r.anti hJ (by linarith) c).trans ((r.hand J).cheaper_zero c (hw.prod d)
      (Eventually.of_forall fun i => Gen.contract_cut (S.na i) _ _ _ _ _))
  unfold Hand.m
  rw [(r.hand J).val_origin_right L hx, r.tax_eq (J+J) J]
  rw [add_assoc (s.ask z), ← WithBot.coe_add, add_neg_cancel,
    WithBot.coe_zero, add_zero, ← add_assoc]
  exact add_le_add_left p _

public lemma bill_half (x : T.X A) (y : T.Y D A L) (hJ : 0 < J) :
    T.bill r (J+J) x y ≤ T.bill r J x (T.Y D A L).o + T.bill r J (T.X A).o y := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [← T.deck_wire, ← T.deck_wire, T.bill_deck r _ hx hy, T.bill_deck r _ hx .wire,
    T.bill_deck r _ .wire hy]
  unfold Hand.q
  rw [row_add, neg_add_rev, WithBot.coe_add]
  exact (add_le_add_left (val_half r J hx.caged hy.caged hJ) _).trans_eq
    (add_add_add_comm ..)

end OAI.NumberTheory.BSD.RADCOM.Print.Table
