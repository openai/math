module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.PileTurn

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

/-! ## Fan adjunction -/

omit [CharZero K] in
lemma pin_fan [ScoreAPI] {C : Tariff K} [C.Full] (P : Price Site C)
    {B : Type} [Finite B] (a : ℝ) (σ : B → Hom L L) (z g : Card K D L) :
    Gen.pin P z (D.fan a σ g) = Gen.pin P (D.fan a (fun b => (σ b).symm) z) g := by
  rw [Gen.pin_eq, Gen.pin_eq]
  refine Gen.ask_iso P
    (e := ((Equiv.refl z.X).prodCongr (Equiv.prodComm g.X B)).trans
      (Equiv.prodAssoc ..).symm)
    ⟨fun _ _ _ => (and_congr_right' and_comm).trans and_assoc.symm,
      fun _ => rfl, ?_⟩
  rintro _ ⟨x,y,b⟩
  change (∑ᶠ r, z.T r x * g.T (((σ b).relabel D.alpha).symm r) y) =
    ∑ᶠ r, z.T (((σ b).symm.relabel D.alpha).symm r) x * g.T r y
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv ((σ b).relabel D.alpha).symm _ _ (by simp)

omit [CharZero K] in
lemma cheaper_fan [ScoreAPI] {C : Tariff K} [C.Full] {g h : Card K D L} {c : ℝ}
    (p : Gen.Cheaper C g h c) {B : Type} [Finite B] (a : ℝ) (σ : B → Hom L L) :
    Gen.Cheaper C (D.fan a σ g) (D.fan a σ h) c := by
  intro P z; rw [pin_fan, pin_fan]; exact p ..

omit [CharZero K] in
lemma pin_mark [ScoreAPI] {C : Tariff K} [C.Full] (P : Price Site C)
    (a : ℝ) (z g : Card K D L) :
    Gen.pin P z (D.mark a g) = Gen.pin P z (D.fan a id g) := by
  rw [Gen.pin_eq, Gen.pin_eq]
  symm
  refine Gen.ask_congr P id
    (fun x => (x.1, x.2.1, x.2.2, x.2.2))
    (fun _ _ _ => .rfl) (fun x _ => ⟨x,rfl⟩) ?_ ?_ ?_
  · rintro ⟨x,y,u,v⟩ h
    by_cases e : u = v
    · subst v; exact ⟨(x,y,u),rfl⟩
    · exfalso; apply h
      change (∑ᶠ r, z.T r x * (if u = v then (D.rename u g).T r y else 0)) = 0
      simp [e]
  · rintro ⟨x,y,u⟩
    change z.s x + g.s y = z.s x + (g.s y + (0+0))
    simp
  · rintro ⟨x,y,u⟩
    change _ = ∑ᶠ r, z.T r x * (if u = u then (D.rename u g).T r y else 0)
    simp only [↓reduceIte]
    rfl

omit [CharZero K] in
lemma Caged.mark {u : Ultrafilter I} {g : I → Card K D L} (hg : Caged u g) (a : ℝ) :
    Caged u (fun i => D.mark a (g i)) :=
  hg.prod (caged_const ((Gen.wire K (Hom L L) 0).prod (Gen.wire K (Hom L L) (D.spot a))))

lemma Hand.val_mark [ScoreAPI] (E : Hand s D) (a : ℝ) {g : I → Card K D L} (hg : Caged S.u g) :
    E.val (fun i => D.mark a (g i)) = E.val (fun i => D.fan a id (g i)) := by
  apply le_antisymm
  · exact E.cheaper_zero (hg.mark _) (hg.fan ..)
      (Eventually.of_forall fun _ _ _ => by rw [pin_mark, WithBot.coe_zero, add_zero])
  · exact E.cheaper_zero (hg.fan ..) (hg.mark _)
      (Eventually.of_forall fun _ _ _ => by rw [pin_mark, WithBot.coe_zero, add_zero])

omit [CharZero K] in
lemma iso_fan_empty (a : ℝ) (z : Card K D empty) (g : Card K D L) :
    Gen.Iso (D.fan a id (D.rename (Hom.left L) (D.prod z g)))
      (D.rename (Hom.left L) (D.prod z (D.fan a id g)))
      (Equiv.prodAssoc ..) := by
  refine ⟨fun _ _ _ => and_assoc, fun _ => rfl, ?_⟩
  rintro r ⟨⟨x,y⟩,σ⟩
  change z.T _ x * g.T ((σ.relabel D.alpha).symm r) y =
    z.T _ x * g.T ((σ.relabel D.alpha).symm r) y
  exact congrArg (fun u => z.T u x * _) (Subsingleton.elim ..)

def Pile.Spectator (x : Pile S D) : Prop :=
  ∃ (z : I → Card K D empty) (hz : Caged S.u z), hz.pile = x

namespace Hand

variable [ScoreAPI] (E : Hand s D) (a : ℝ)

def floor (x : Pile S D) : WithBot (Money s.u) :=
  E.price (x.tag a) + ↑(-(Money.cast s.u (x.rent a)))

lemma floor_ne_bot (x : Pile S D) : E.floor a x ≠ ⊥ ↔ x.Live := by
  simp [floor, price_ne_bot, Pile.live_tag]

lemma floor_erase (x : Pile S D) : E.floor a (Pile.erase x) = E.floor a x := by
  rw [floor, Pile.tag_erase, price_erase, Pile.rent_erase]; rfl

lemma floor_mark {g : I → Card K D L} (hg : Caged S.u g) :
    E.floor a hg.pile =
      E.val (fun i => D.mark a (g i)) + ↑(-(Money.cast s.u (rent a L))) := by
  rw [E.val_mark a hg]; rfl

lemma floor_card {g : I → Card K D L} (hg : Caged S.u g) :
    E.floor a hg.pile =
      E.val (fun i => D.fan a id (g i)) + ↑(-(Money.cast s.u (rent a L))) := rfl

lemma floor_spectator {z : Pile S D} (hz : z.Spectator) (x : Pile S D) :
    E.floor a (z * x) = E.price z + E.floor a x := by
  rw [← floor_erase, map_mul, ← E.floor_erase a x, ← E.price_erase z]
  cases x using Pile.ind with
  | mk g =>
    obtain ⟨z',hz',rfl⟩ := hz
    change E.floor a (hz'.pile * g.caged.pile) = E.val z' + E.floor a g.caged.pile
    rw [← Caged.pile_mul, ← (hz'.mul g.caged).pile_rename (.left _),
      floor_card, floor_card, ← add_assoc, ← E.prod hz' (g.caged.fan ..),
      ← E.rename (hz'.mul (g.caged.fan ..)) (.left _)]
    congr 1
    exact E.val_iso (((hz'.mul g.caged).rename _).fan ..)
      ((hz'.mul (g.caged.fan ..)).rename _)
      (Eventually.of_forall fun _ => ⟨_, iso_fan_empty ..⟩)

lemma floor_turn {x y : Pile S D} (h : Pile.Turn a x y) :
    E.floor a x = E.floor a y := by
  rw [floor, h.tag, h.rent]; rfl

/-- Replacement inequality valid also inside a product. -/
def Swap (x y : Pile S D) (c : Money s.u) : Prop :=
  ∀ z, E.floor a (x*z) ≤ E.floor a (y*z) + ↑c

lemma swap_cheaper {g h : I → Card K D L} (hg : Caged S.u g) (hh : Caged S.u h)
    {c : I → ℝ} (p : ∀ᶠ i in S.u, Gen.Cheaper (S.C i) (g i) (h i) (c i)) :
    E.Swap a hg.pile hh.pile (s.mkMoney c) := by
  intro z
  cases z using Pile.ind with
  | mk k =>
    let g' := (Scroll.plain hg).mul k
    let h' := (Scroll.plain hh).mul k
    rw [floor, floor, add_right_comm (E.price ((hh.pile * k.pile).tag a))]
    refine add_le_add ?_ le_rfl
    exact E.cheaper (g'.tag a).caged (h'.tag a).caged
      (p.mono fun i hi => cheaper_fan ((hi.prod_right (k.card i)).rows _) _ _)

variable {E a} {x y : Pile S D} {c : Money s.u}

lemma Swap.bound (h : E.Swap a x y c) : E.floor a x ≤ E.floor a y + ↑c := by
  simpa only [mul_one] using h 1

lemma Swap.live (h : E.Swap a x y c) (hx : x.Live) : y.Live := by
  have t := (bot_lt_iff_ne_bot.mpr ((E.floor_ne_bot a _).mpr hx)).trans_le h.bound
  simpa [bot_lt_iff_ne_bot, floor_ne_bot] using t

lemma Swap.refl (x : Pile S D) : E.Swap a x x 0 := by intro; simp

lemma Swap.mono {d : Money s.u} (h : E.Swap a x y c) (le : c ≤ d) : E.Swap a x y d :=
  fun z => (h z).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr le))

lemma Swap.trans {z : Pile S D} {d : Money s.u} (h : E.Swap a x y c) (k : E.Swap a y z d) :
    E.Swap a x z (c+d) := by
  intro w; rw [add_comm c, WithBot.coe_add, ← add_assoc]
  exact (h w).trans (add_le_add (k w) le_rfl)

lemma Swap.mul_right (h : E.Swap a x y c) (z : Pile S D) :
    E.Swap a (x*z) (y*z) c := by
  intro; rw [mul_assoc,mul_assoc]; exact h _

lemma Swap.mul {z w : Pile S D} {d : Money s.u} (h : E.Swap a x y c) (k : E.Swap a z w d) :
    E.Swap a (x*z) (y*w) (c+d) :=
  (h.mul_right z).trans (by rw [mul_comm y, mul_comm y]; exact k.mul_right _)

lemma Swap.pow (h : E.Swap a x y c) (n : ℕ) : E.Swap a (x^n) (y^n) (n • c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_smul]; exact .refl _
  | succ n ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul h

variable (E a)

lemma swap_turn (h : Pile.Turn a x y) :
    E.Swap a x y 0 ∧ E.Swap a y x 0 := by
  constructor <;> intro <;>
    rw [E.floor_turn a (h.mul (.refl ..)), WithBot.coe_zero, add_zero]

lemma swap_erase (x : Pile S D) :
    E.Swap a x (Pile.erase x) 0 ∧ E.Swap a (Pile.erase x) x 0 := by
  constructor <;> intro z <;>
    rw [← E.floor_erase a (x*z), ← E.floor_erase a (Pile.erase x*z),
      map_mul, map_mul, Pile.erase_erase, WithBot.coe_zero, add_zero]

lemma swap_drop {v : Money s.u} (hx : x.Spectator) (vx : E.price x = ↑v)
    (y : Pile S D) :
    E.Swap a (x*y) y v ∧ E.Swap a y (x*y) (-v) := by
  constructor <;> intro <;> rw [mul_assoc, floor_spectator _ _ hx, vx,
    add_comm (↑v : WithBot (Money s.u))]
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

lemma swap_tag [WidthAPI] (ha : 0 < a) (x : Pile S D) :
    E.Swap a (x.tag a) x (Money.cast s.u (x.rent a)) := by
  cases x using Pile.ind with
  | mk g =>
    let B := Hom g.lay g.lay
    let z := Scroll.banner S D a B
    have h : Pile.Turn a (z.pile * g.pile) (g.pile.tag a) := by
      rw [mul_comm]; exact g.fan_turn a id
    have hz : z.pile.Spectator := ⟨_, z.caged, rfl⟩
    exact ((E.swap_turn a h).2.trans
      (E.swap_drop a hz (Scroll.price_banner E ha B) g.pile).1).mono
      (by rw [zero_add]; exact le_rfl)

/-! ## Lower bound properties -/

/-- The old price is ready for marking (or shortening) at distance `a`. -/
structure Stage : Prop where
  pos : 0 < a
  picker : E.Picker
  le (x : Pile S D) : E.price x ≤ E.floor a x

variable {E a}

lemma Stage.superadd [WidthAPI] (h : Stage E a) (x y : Pile S D) :
    E.floor a x + E.floor a y ≤ E.floor a (x*y) := by
  have q := (h.le _).trans
    ((E.swap_tag a h.pos x).mul (E.swap_tag a h.pos y)).bound
  rw [price_mul] at q
  rw [floor, floor, add_add_add_comm, ← WithBot.coe_add, ← neg_add]
  refine (add_le_add q le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

lemma Stage.floor_one [WidthAPI] (h : Stage E a) : E.floor a 1 = 0 := by
  apply le_antisymm
  · rw [← WithBot.add_le_add_iff_right ((E.floor_ne_bot a 1).mpr Pile.live_one), zero_add]
    simpa only [mul_one] using h.superadd 1 1
  · rw [← E.price_one]; exact h.le _

omit [ScoreAPI] in
lemma fee_le_iff {A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    (x y : WithBot A) (v : A) : x ≤ y + ↑v ↔ x + ↑(-v) ≤ y := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := -v)),
    add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

lemma stage_raw [SliceAPI] [FanBound] (s : Spec S) (D : Decor τ) (ha : 0 < a) :
    Stage (s.raw D) a := by
  refine ⟨ha, SliceAPI.picker (fun _ => rfl), ?_⟩
  rintro ⟨g⟩
  rw [floor, fee_le_iff, neg_neg]
  change s.ordinary D g.card + ↑(s.mkMoney (fun _ => rent a g.lay)) ≤
    s.ordinary D (g.tag a).card
  rw [Spec.ordinary, Spec.ordinary, Spec.mkMoney, ← Money.bill_coe, ← Money.bill_add]
  exact Money.bill_mono (Eventually.of_forall fun _ => FanBound.quote (S.na _) _ id _ ha)

lemma floor_anti [FanBound] (E : Hand s D) {b : ℝ} (h : a ≤ b) (x : Pile S D) :
    E.floor b x ≤ E.floor a x := by
  have le : E.price (x.tag b) ≤ E.price (x.tag a) +
      ↑(Money.cast s.u (x.rent b - x.rent a)) := by
    obtain ⟨g⟩ := x
    refine E.cheaper (c := fun _ => rent b g.lay - rent a g.lay)
      (g.tag b).caged (g.tag a).caged (Eventually.of_forall fun i => ?_)
    rw [rent, rent, ← sub_mul]
    exact FanBound.movement (S.na i) id _ h
  rw [floor, floor]
  refine (add_le_add le le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, map_sub,
    sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]

lemma floor_relay [WidthAPI] (ha : 0 < a) (r : E.Relay a) (x : Pile S D) :
    E.floor a x = E.price x := by
  rw [floor, price_tag ha r, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
    add_zero]

lemma stage_of_relay [FanBound] [WidthAPI] {b : ℝ} (ha : 0 < a) (h : a ≤ b)
    (r : E.Relay b) (p : E.Picker) : Stage E a :=
  ⟨ha, p, fun x => (floor_relay (ha.trans_le h) r x).ge.trans (E.floor_anti h x)⟩

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
