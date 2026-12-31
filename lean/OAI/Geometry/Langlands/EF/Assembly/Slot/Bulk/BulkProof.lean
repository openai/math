module

public import OAI.Geometry.Langlands.EF.Assembly.Slot.API
import OAI.Geometry.Langlands.Tagged
import OAI.Geometry.Langlands.EF.BV.Arithmetic
import OAI.Geometry.Langlands.EF.Bitonic.BatchFacts
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Tagged realization of stable reordering
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

namespace Sorting

open Bitonic

abbrev Word (h : ℕ) := BitVec h
abbrev Place (h : ℕ) := Fin (2^h)
abbrev Dest (h : ℕ) := Place h → Word h
abbrev ListOf (h : ℕ) := Place h → Word h × Word h

variable {h : ℕ}

def idx : Word h ≃ Place h :=
  ⟨BitVec.toFin, fun i => ⟨i⟩, fun _ => rfl, fun _ => rfl⟩

def score (y : ListOf h) (d : Dest h) (i) := (y i).1 ++ d i

def check (y : ListOf h) (d : Dest h) : Place h → Bool :=
  fun i => (score y d (prev i)).ule (score y d i)

private lemma monotone_prev (f : Place h → ℕ) :
    Monotone f ↔ ∀ i, f (prev i) ≤ f i := by
  constructor
  · exact fun h i => h (Nat.sub_le ..)
  · intro h i j hij
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases hij.eq_or_lt with rfl|l
      · exact le_rfl
      change i.val < j.val at l
      refine (ih (prev j) ?_ ?_).trans (h j) <;>
        simp only [prev,Fin.lt_def,Fin.le_def] <;> omega

lemma checked (x : ListOf h) (p : Equiv.Perm (Place h)) :
    check (x ∘ p) (idx.symm ∘ p) = (fun _ => true) ↔
      p = Tuple.sort (val ∘ x) := by
  let f (i) := (score (x ∘ p) (idx.symm ∘ p) i).toNat
  rw [funext_iff]
  simp only [check,BitVec.ule_iff_le]
  change (∀ i, f (prev i) ≤ f i) ↔ _
  rw [← monotone_prev,Tuple.eq_sort_iff]
  constructor
  · intro u
    constructor
    · intro i j le
      apply le_of_not_gt
      intro n
      exact (u le).not_gt (app_lt (.inl n))
    · intro i j lt eq
      refine (le_of_not_gt ?_).lt_of_ne (fun e => lt.ne (p.injective e))
      intro n
      exact (u lt.le).not_gt (app_lt (.inr ⟨eq.symm,n⟩))
  · rintro ⟨mono,tie⟩ i j le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    rcases (mono le).lt_or_eq with l | e
    · exact le_of_lt (app_lt (.inl l))
    · exact le_of_lt (app_lt (.inr ⟨e, tie i j lt e⟩))

def pins (proj : Word h × Word h → Word h) (x y : ListOf h) (d : Dest h) :
    TagPins h h :=
  fun i => (d (idx i), proj (y (idx i)), proj (x (idx i)))

def passes (proj : Word h × Word h → Word h) (x y : ListOf h) (d : Dest h) :=
  Function.Bijective (fun i => idx (d i)) ∧ ∀ i, proj (y i) = proj (x (idx (d i)))

lemma via (proj) (x y : ListOf h) (d : Dest h) :
    tag (pins proj x y d) = iv (passes proj x y d) := by
  rw [tag,passes]
  unfold pins
  apply congrArg iv
  apply propext
  refine and_congr ?_ ?_
  · constructor
    · intro b
      exact idx.bijective.comp (show Function.Bijective d from by
        simpa [Function.comp_def] using b.comp idx.symm.bijective)
    · intro b
      simpa [Function.comp_def] using (idx.symm.bijective.comp b).comp idx.bijective
  · exact ⟨fun p i => by simpa using p (idx.symm i), fun p i => p (idx i)⟩

def route (x : ListOf h) : Dest h := idx.symm ∘ Tuple.sort (val ∘ x)

lemma law (x y : ListOf h) (d : Dest h) :
    passes Prod.fst x y d ∧ passes Prod.snd x y d ∧ check y d = (fun _ => true) ↔
    d = route x ∧ byKey x = y := by
  constructor
  · rintro ⟨⟨b,e⟩,⟨_,f⟩,c⟩
    let p := Equiv.ofBijective _ b
    have g : d = idx.symm ∘ p :=
      funext fun i => (idx.symm_apply_apply _).symm
    have a : y = x ∘ p := funext fun i => Prod.ext (e i) (f i)
    rw [a,g] at c
    rw [g,a,(checked ..).mp c]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp only [passes,route,byKey,checked, Function.comp_apply, Equiv.apply_symm_apply]
    simp

abbrev Arg (h : ℕ) := (ListOf h × ListOf h) × Dest h

lemma tagged1 :
    Tags h (2^h * (3*h))
      (fun u : Arg h => iv (passes Prod.fst u.1.1 u.1.2 u.2)) := by
  simp_rw [← via]
  refine (Tags.single h).wire (f := fun u : Arg h => pins Prod.fst u.1.1 u.1.2 u.2) ?_
  rintro ⟨i,b|b|b⟩
  · exact .inl ⟨.inr ⟨idx i,b⟩,rfl⟩
  · exact .inl ⟨.inl (.inr ⟨idx i,.inl b⟩),rfl⟩
  · exact .inl ⟨.inl (.inl ⟨idx i,.inl b⟩),rfl⟩

lemma tagged2 :
    Tags h (2^h * (3*h))
      (fun u : Arg h => iv (passes Prod.snd u.1.1 u.1.2 u.2)) := by
  simp_rw [← via]
  refine (Tags.single h).wire (f := fun u : Arg h => pins Prod.snd u.1.1 u.1.2 u.2) ?_
  rintro ⟨i,b|b|b⟩
  · exact .inl ⟨.inr ⟨idx i,b⟩,rfl⟩
  · exact .inl ⟨.inl (.inr ⟨idx i,.inr b⟩),rfl⟩
  · exact .inl ⟨.inl (.inl ⟨idx i,.inr b⟩),rfl⟩

lemma test (hh : 1 ≤ h) : TV (2^h * (100*h))
    (fun u : Arg h => iv (check u.1.2 u.2 = fun _ => true)) := by
  unfold check score
  tvolume
  simp [finsum_eq_sum_of_fintype]
  rw [← mul_one_add]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma iv_and (a b) : iv a * iv b = iv (a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]

lemma sort (hh : 1 ≤ h) :
    Switch h (2^h * (120*h)) (fun x : ListOf h => byKey x) := by
  refine (Switch.ofGraph
    ((tagged1.mul (tagged2.mul (Tags.ofTV h (test hh)))).trace.congr ?_)).mono ?_
  · classical
    let := Fintype.ofFinite (Dest h)
    rintro ⟨x,y⟩
    simp only [iv_and,law,finsum_eq_sum_of_fintype]
    rw [Finset.sum_eq_single_of_mem (route x) (Finset.mem_univ _)]
    · simp
    · intro _ _ n; simp [n]
  · simp [Dest,ListOf,Word,width_bitVec, ← mul_add]
    omega

end Sorting
end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Full-width batch lookup
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

open Sorting Bitonic

variable {h : ℕ}
abbrev Addr (h : ℕ) := BitVec (h-1)
abbrev Q (h : ℕ) := Fin (half h)
abbrev SmallIn (h : ℕ) := (Addr h → Word h) × (Q h → Addr h)

def check (y : ListOf h) := iv (lhs y = rhs y)

lemma checkCost : Tags h (2^h * (100*h)) (@check h) := by
  apply Tags.ofTV
  unfold check lhs rhs
  tvolume
  simp [finsum_eq_sum_of_fintype,width_bitVec, ← mul_add]
  omega

lemma places (hh : 1 ≤ h) : Nonempty (Place h ≃ Addr h ⊕ Q h) := by
  let := Fintype.ofFinite (Addr h)
  apply Fintype.card_eq.mp
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_sum,
    Nat.card_fin,Nat.card_fin, Bits.card]
  rw [width_bitVec]
  cases h with
  | zero => omega
  | succ n => simp [half,pow_succ,mul_two]

lemma half_le (h) : half h ≤ 2^h := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

abbrev Answers (h : ℕ) := Q h → Word h

def lines (e : Place h ≃ Addr h ⊕ Q h) (p : Pad (Addr h) (Word h))
    (x : SmallIn h × Answers h) := records e p.send x.1.1 x.1.2 x.2

lemma linesWire (e p) : Rewire (@lines h e p) := by
  apply Rewire.pi
  intro i
  unfold lines records
  cases e i with
  | inl a => exact .pair (.const _) (.comp (.eval _) (.comp .fst .fst))

  | inr b =>
    exact .pair (p.wire.comp (.comp (.eval _) (.comp .snd .fst))) (.comp (.eval _) .snd)

def short (x : SmallIn h) : Answers h := x.1 ∘ x.2

lemma shortCost (hh : 1 ≤ h) :
    Switch h (2^h * (221*h)) (@short h) := by
  obtain ⟨e⟩ := places hh
  obtain ⟨p⟩ : Nonempty (Pad (Addr h) (Word h)) := pad (by simp [Addr,Word,width_bitVec])
  have t := ((sort hh).enter checkCost).wire (linesWire e p)
  refine (Switch.ofGraph (t.congr ?_)).mono ?_
  · intro x; exact congrArg iv (propext (lookup e p.ok.injective x.1.1 x.1.2 x.2))
  · rw [width_fun,Nat.card_fin,width_bitVec]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right h (half_le h)) _).trans ?_
    rw [← mul_add, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

abbrev LongIn (h : ℕ) := (Word h → Word h) × (Q h → Word h)

def feed (p : Pad (Word h) (Bool × Addr h)) (b : Bool)
    (x : LongIn h) : SmallIn h :=
  (fun a => x.1 (p.read (b,a)), fun i => (p.send (x.2 i)).2)

lemma feedWire (p b) : Rewire (@feed h p b) :=
  .pair (.pi fun _ => .comp (.eval _) .fst)
    (.pi fun _ => .comp .snd (p.wire.comp (.comp (.eval _) .snd)))

def side (p : Pad (Word h) (Bool × Addr h)) (x : LongIn h) (i) := (p.send (x.2 i)).1

lemma sideWire (p) : Rewire (@side h p) :=
  .pi fun _ => .comp .fst (p.wire.comp (.comp (.eval _) .snd))

def mix (x : (Q h → Bool) × Answers h × Answers h) : Answers h :=
  fun i => bif x.1 i then x.2.1 i else x.2.2 i

lemma mixCost : Switch h (2^h * (100*h)) (@mix h) := by
  apply Switch.ofTC
  unfold mix
  tvolume
  simp [finsum_eq_sum_of_fintype,width_bitVec]
  exact Nat.mul_le_mul (half_le _) (by omega)

public theorem claim : Claim := by
  intro h hh
  obtain ⟨p⟩ : Nonempty (Pad (Word h) (Bool × Addr h)) :=
    pad (by simp [Word,Addr,width_bitVec]; omega)
  have t (b) := (shortCost hh).after (feedWire p b)
  have z := mixCost.comp ((Switch.wire h (sideWire p)).pair ((t true).pair (t false)))
  refine (z.congr ?_).mono ?_
  · intro x
    funext i
    dsimp only [mix,side,short,feed,Function.comp_apply]
    have := p.ok (x.2 i)
    generalize p.send (x.2 i) = w at *
    cases w with
    | mk b a => cases b <;> simp [this]
  · rw [zero_add, ← mul_add, ← mul_add,price,mul_comm h, mul_left_comm (10^5)]
    exact Nat.mul_le_mul_left _ (by omega)

end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot
