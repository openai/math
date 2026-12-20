module
public import OAI.NumberTheory.BSD.C02.Spray.Rectangle
public import OAI.NumberTheory.BSD.C02.Spray.Mild
public import OAI.NumberTheory.BSD.C02.Spray.Receipt

/-!
Pairing price descends to the row posets. To isolate dependencies we collect
the input lemmas needed about pricing into `Judge`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Filter Topology Format
open scoped Classical SprayWeather

universe u
variable {I : Type u} {K : Type} [Field K] {c : Canvas I K}
variable {D : Catalog Arena2} {p : Ink c D}

structure Judge (p : Ink c D) : Prop extends p.Sound where
  matchLE_le {r : Rack D} {t u : Tile I K r}
    (h : ∀ᶠ i in c.U, (t.fmt i).MatchLE (u.fmt i) (t.data i) (u.data i)) :
    p.val t ≤ p.val u
  test_le {r : Rack D} {t u : Tile I K r} (b : I → ℝ)
    (h : ∀ᶠ i in c.U, ∀ G L, c.probe i G L t ≤ c.probe i G L u + ↑(b i)) :
    p.val t ≤ p.val u + ↑(Cost.mk c.U b)
  fee_via {r s : Rack D} (e : r.Iso s) : p.fee r = p.fee s
  fee_mul (r s : Rack D) : p.fee (r*s) = p.fee r + p.fee s
  fee_one : p.fee 1 = 0
  val_wire (r : Rack D) : p.val (Tile.wire I K r) = ↑(p.fee r)
  shift {r : Rack D} (t : Tile I K r) (b : I → ℝ) :
    p.val (t.shift b) = p.val t + ↑(Cost.mk c.U b)
  face {r : Rack D} (F : I → Format Arena2) (x y : ∀ i, F i → r → K)
    (h : ∀ᶠ i in c.U, ∃ w, (F i).view.Score w ∧ (∀ z, x i z ≠ 0 → 0 ≤ w z) ∧
      ∀ z, y i z = if w z = 0 then x i z else 0) :
    p.val (R := r) ⟨F,y⟩ ≤ p.val (R := r) ⟨F,x⟩
  anti (i : I) {j k : ℝ} (hj : 0 < j) (hle : j ≤ k)
    {A : Slot} (x y : Spit K A) :
    fare (c.price i) k x y ≤ fare (c.price i) j x y +
      ↑((k-j)*Real.log (Fintype.card A))
  norm (i : I) {j : ℝ} (hj : 0 < j) (A : Slot) :
    fare (c.price i) j (.origin K 1 A) (.origin ..) =
      ↑(j*Real.log (Fintype.card A))

variable {A E : Row I}

section
variable (hp : Judge p)
include hp

lemma Judge.read_eq {r : Rack D} {t u : Tile I K r}
    (h : ∀ᶠ i in c.U, (t.fmt i).Match (u.fmt i) (t.data i) (u.data i)) :
    p.val t = p.val u :=
  le_antisymm (hp.matchLE_le (h.mono fun _ g => g.le))
    (hp.matchLE_le (h.mono fun _ g => g.symm.le))

lemma reach_left (r : Rack D) (j : ℝ)
    {x x' : Mist c.U K 1 A} (h : Reach c x x') (y : Stream K r.slot A) :
    p.prize r j x y ≤ p.prize r j x' y := by
  unfold Ink.prize
  refine add_le_add ?_ le_rfl
  induction h with
  | step _ _ hx hx' => exact hx.trans hx'
  | align hx =>
    exact hp.matchLE_le (hx.mono fun _ h => contract_matchLE _ h (.id _))
  | witness hx =>
    refine cost_le_eps fun ε hε => hp.test_le (fun _ => ε) ?_
    filter_upwards [hx.src, hx.get ε hε] with i hd ⟨m,hm,b⟩ G L
    rw [probe_fare, probe_fare]
    exact (fare_left_bill _ (c.na i) _ hd hm _).trans (add_le_add le_rfl b)

lemma reach_right (r : Rack D) (j : ℝ)
    (x : Stream K 1 A) {y y' : Mist c.U K r.slot A} (h : Reach c y y') :
    p.prize r j x y ≤ p.prize r j x y' := by
  unfold Ink.prize
  refine add_le_add ?_ le_rfl
  induction h with
  | step _ _ hy hy' => exact hy.trans hy'
  | align hy =>
    exact hp.matchLE_le (hy.mono fun _ h => contract_matchLE _ (.id _) h)
  | witness hy =>
    refine cost_le_eps fun ε hε => hp.test_le (fun _ => ε) ?_
    filter_upwards [hy.src, hy.get ε hε] with i hd ⟨m,hm,b⟩ G L
    rw [probe_fare, probe_fare]
    exact (fare_right_bill _ (c.na i) _ _ hd hm G L).trans (add_le_add le_rfl b)

end

private def pick {B : Slot} (x : Pool c B A) : Mist c.U K B A := (put_surj x).choose

private lemma put_pick {B : Slot} (x : Pool c B A) : put c (pick x) = x :=
  (put_surj x).choose_spec

/-- Pairing price in exact internal units. -/
@[no_expose] def loot (p : Ink c D) (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) :
    WithBot (Cost c.U) :=
  p.prize r j (pick x) (pick y)

variable (hp : Judge p)
include hp

lemma loot_put (r : Rack D) (j : ℝ) (x : Mist c.U K 1 A) (y : Mist c.U K r.slot A) :
    loot p r j (put c x) (put c y) = p.prize r j x y := by
  apply le_antisymm
  · exact (reach_left hp r j (put_le.mp (put_pick _).le) _).trans
      (reach_right hp r j _ (put_le.mp (put_pick _).le))
  · exact (reach_left hp r j (put_le.mp (put_pick _).ge) _).trans
      (reach_right hp r j _ (put_le.mp (put_pick _).ge))

lemma loot_mono (r : Rack D) (j : ℝ) {x x' : Pool c 1 A} {y y' : Pool c r.slot A}
    (hx : x ≤ x') (hy : y ≤ y') :
    loot p r j x y ≤ loot p r j x' y' :=
  (reach_left hp r j (put_le.mp (((put_pick _).le.trans hx).trans (put_pick _).ge)) _).trans
    (reach_right hp r j _ (put_le.mp (((put_pick _).le.trans hy).trans (put_pick _).ge)))

/-- Abbreviation for the origin in the quotient. -/
def floor (c : Canvas I K) (B : Slot) (A : Row I) : Pool c B A :=
  put c (.origin c.U K B A)

lemma raw_one (j : ℝ) (x y : Stream K 1 A) :
    p.val (Stream.pairTile 1 j x y) =
      Cost.mkB c.U (fun i => fare (c.price i) j (x i) (y i)) :=
  hp.ordinary _ (fun i => Spit.contract j (x i) (y i))

lemma prize_one (j : ℝ) (x y : Stream K 1 A) :
    p.prize 1 j x y = Cost.mkB c.U (c.reward j x y) := by
  rw [Ink.prize,raw_one hp,hp.fee_one,neg_zero,zero_sub,Row.subtract,
    ← map_neg, ← Cost.mkB_coe, ← Cost.mkB_add]
  rfl

lemma loot_floor (j : ℝ) (r : Rack D) (x : Pool c 1 A) :
    loot p r j x (floor c _ A) = loot p 1 j x (floor c _ A) := by
  obtain ⟨x,rfl⟩ := put_surj x
  let t := Stream.pairTile (1 : Rack D) j x (Mist.origin c.U K 1 A)
  let w := Tile.wire I K r
  let e := Rack.Iso.leftUnit r
  have h : p.val (Stream.pairTile r j x (Mist.origin c.U K r.slot A)) =
      p.val t + ↑(p.fee r) := by
    rw [← hp.val_wire, ← hp.prod, ← hp.via (t.prod w) e]
    exact hp.read_eq (.of_forall fun _ => contract_wire ..)
  rw [floor, floor, loot_put hp, loot_put hp, Ink.prize, Ink.prize, h, hp.fee_one,
    add_assoc, ← WithBot.coe_add]
  simp [← add_sub_assoc]
  rfl

lemma loot_norm {j : ℝ} (hj : 0 < j) (r : Rack D) (A : Row I) :
    loot p r j (floor c 1 A) (floor c _ A) = 0 := by
  rw [loot_floor hp]
  unfold floor
  rw [loot_put hp, Ink.prize, hp.fee_one,raw_one hp]
  erw [Cost.mkB_congr (.of_forall fun i => hp.norm i hj (A i)),Cost.mkB_coe,
    ← WithBot.coe_add]
  simp [Row.subtract]

lemma loot_via (j : ℝ) {r s : Rack D} (e : r.Iso s)
    (x : Pool c 1 A) (y : Pool c r.slot A) :
    loot p s j x (pass e.perm y) = loot p r j x y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  rw [pass_put,loot_put hp, loot_put hp, Ink.prize, Ink.prize,hp.fee_via e]
  exact congrArg (· + _) (hp.via (Stream.pairTile r j x y) e)

lemma prize_bot (r : Rack D) (j : ℝ) (x : Stream K 1 A) (y : Stream K r.slot A) :
    p.prize r j x y = ⊥ ↔ ∀ᶠ i in c.U, Spray.contract j (x i) (y i) = 0 := by
  simp [Ink.prize,hp.eq_bot,Stream.pairTile]

lemma loot_bot_left (j : ℝ) (r : Rack D) (y : Pool c r.slot A) :
    loot p r j ⊥ y = ⊥ := by
  obtain ⟨y,rfl⟩ := put_surj y
  rw [show (⊥ : Pool c 1 A) = put c 0 from rfl,loot_put hp, prize_bot hp]
  refine .of_forall fun i => funext fun _ => funext fun _ =>
    Finset.sum_eq_zero (fun _ _ => zero_mul _)

lemma loot_bot_right (j : ℝ) (r : Rack D) (x : Pool c 1 A) :
    loot p r j x ⊥ = ⊥ := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [show (⊥ : Pool c r.slot A) = put c 0 from rfl,loot_put hp, prize_bot hp]
  refine .of_forall fun i => funext fun _ => funext fun _ =>
    Finset.sum_eq_zero (fun _ _ => mul_zero _)

lemma loot_lift_left (r : Rack D) (j : ℝ) (x : Mist c.U K 1 A) (y : Pool c r.slot A) (b : I → ℝ) :
    loot p r j (put c (x.shift b)) y = loot p r j (put c x) y + ↑(Cost.mk c.U b) := by
  obtain ⟨y,rfl⟩ := put_surj y
  rw [loot_put hp, loot_put hp, Ink.prize, Ink.prize, add_right_comm,
    ← hp.shift _ b]
  refine congrArg (· + _) (hp.read_eq (.of_forall fun _ =>
    Match.of_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl)
      (fun _ => add_right_comm ..) (fun _ => rfl)))

lemma loot_lift_right (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Mist c.U K r.slot A) (b : I → ℝ) :
    loot p r j x (put c (y.shift b)) = loot p r j x (put c y) + ↑(Cost.mk c.U b) := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [loot_put hp, loot_put hp, Ink.prize, Ink.prize, add_right_comm,
    ← hp.shift _ b]
  refine congrArg (· + _) (hp.read_eq (.of_forall fun _ =>
    Match.of_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl)
      (fun _ => add_assoc ..) (fun _ => rfl)))

lemma loot_normalize (r : Rack D) (j : ℝ) (y : Mist c.U K r.slot A)
    (hy : ∀ᶠ i in c.U, (y i).val ≠ 0) :
    ∃ b : I → ℝ, loot p r j (floor c 1 A) (put c (y.shift b)) = 0 := by
  cases h : loot p r j (floor c 1 A) (put c y) with
  | bot =>
    rw [floor,loot_put hp, prize_bot hp] at h
    obtain ⟨i,hi,ne⟩ := (h.and hy).exists
    exact (ne ((contract_o_zero ..).mp hi)).elim
  | coe s =>
    obtain ⟨b,hb⟩ := Cost.mk_surj (-s)
    exact ⟨b, by rw [loot_lift_right hp,h,hb,← WithBot.coe_add]; simp⟩

section
variable [CharZero K] [c.toAtmos.Air]

def lift {B : Slot} (x : Pool c B A) (s : ℝ) : Pool c B A :=
  push (Change.token c.toAtmos A s).hom x

lemma loot_shift_left (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) (s : ℝ) :
    loot p r j (lift x s) y = loot p r j x y + ↑(Cost.real c.U s) := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [lift,← push_token _ tendsto_const_nhds]
  exact loot_lift_left hp ..

lemma loot_shift_right (r : Rack D) (j : ℝ) (x : Pool c 1 A) (y : Pool c r.slot A) (s : ℝ) :
    loot p r j x (lift y s) = loot p r j x y + ↑(Cost.real c.U s) := by
  obtain ⟨y,rfl⟩ := put_surj y
  rw [lift,← push_token _ tendsto_const_nhds]
  exact loot_lift_right hp ..

end

def box (x : Pool c 1 A) (x' : Pool c 1 E) : Pool c 1 (A*E) :=
  pass (Equiv.punitProd _) (tensor x x')

lemma loot_tensor (j : ℝ) (r s : Rack D)
    (x : Pool c 1 A) (x' : Pool c 1 E) (y : Pool c r.slot A) (y' : Pool c s.slot E) :
    loot p (r*s) j (box x x') (tensor y y') =
      loot p r j x y + loot p s j x' y' := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨x',rfl⟩ := put_surj x'
  obtain ⟨y,rfl⟩ := put_surj y
  obtain ⟨y',rfl⟩ := put_surj y'
  rw [box,tensor_put,pass_put,tensor_put]
  erw [loot_put hp, loot_put hp, loot_put hp]
  unfold Ink.prize
  conv => rhs; rw [add_add_add_comm, ← hp.prod, ← WithBot.coe_add]
  rw [subtract_mul,hp.fee_mul]
  exact congrArg₂ (· + ·)
    (hp.read_eq (.of_forall fun i => contract_product j (x i) (x' i) (y i) (y' i)))
    (congrArg _ (by abel))

lemma prize_anti {j k : ℝ} (hj : 0 < j) (hle : j ≤ k)
    (r : Rack D) (x : Stream K 1 A) (y : Stream K r.slot A) :
    p.prize r k x y ≤ p.prize r j x y := by
  have h : p.val (Stream.pairTile r k x y) ≤
      p.val (Stream.pairTile r j x y) + ↑(Row.subtract c.U (k-j) A) := by
    refine hp.test_le _ (.of_forall fun i G L => ?_)
    rw [probe_fare,probe_fare]
    exact hp.anti i hj hle ..
  unfold Ink.prize
  apply (add_le_add h le_rfl).trans_eq
  rw [add_assoc, ← WithBot.coe_add, show Row.subtract c.U k A =
    Row.subtract c.U (k-j) A + Row.subtract c.U j A from by
      rw [← subtract_add,sub_add_cancel]]
  congr 2
  abel

lemma loot_anti {j k : ℝ} (hj : 0 < j) (hle : j ≤ k)
    (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    loot p r k x y ≤ loot p r j x y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  rw [loot_put hp, loot_put hp]
  exact prize_anti hp hj hle ..

lemma raw_split (a b : ℝ) (r : Rack D) (x : Stream K 1 A) (y : Stream K r.slot A) :
    p.val (Stream.pairTile r (a+b) x y) ≤
      p.val (Stream.pairTile 1 a x (Mist.origin c.U K 1 A)) +
      p.val (Stream.pairTile r b (Mist.origin c.U K 1 A) y) := by
  rw [raw_one hp]
  let t i := fare (c.price i) a (x i) (.origin ..)
  by_cases h : Cost.mkB c.U t = ⊥
  · refine Eq.trans_le ((hp.eq_bot _).mpr ?_) bot_le
    filter_upwards [Cost.mkB_bot_iff.mp h] with i hi
    change Spray.contract _ (x i) (y i) = 0
    funext _ _
    simp [Spray.contract,fare_right_bot _ _ _ hi]
  obtain ⟨d,e⟩ := Cost.mkB_exists_coe h
  erw [Cost.mkB_congr e, Cost.mkB_coe]
  conv => rhs; rw [add_comm]
  apply hp.test_le
  filter_upwards [e] with i hi G L
  rw [probe_fare,probe_fare,add_comm _ (↑(d i) : WithBot ℝ),← hi]
  exact fare_split _ (c.na i) ..

lemma loot_split (a b : ℝ) (r : Rack D) (x : Pool c 1 A) (y : Pool c r.slot A) :
    loot p r (a+b) x y ≤ loot p 1 a x (floor c 1 A) + loot p r b (floor c 1 A) y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  unfold floor
  erw [loot_put hp, loot_put hp, loot_put hp]
  unfold Ink.prize
  conv => rhs; rw [add_add_add_comm, ← WithBot.coe_add,hp.fee_one]
  rw [subtract_add]
  exact add_le_add (raw_split hp ..) (WithBot.coe_le_coe.mpr (le_of_eq (by abel)))

lemma loot_common {p' : Ink c D} (hp' : Judge p') (j : ℝ) (x y : Pool c 1 A) :
    loot p 1 j x y = loot p' 1 j x y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨y,rfl⟩ := put_surj y
  erw [loot_put hp, loot_put hp',prize_one hp, prize_one hp']

end SprayRoom
end OAI.NumberTheory.BSD.C02
