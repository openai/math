module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.Path
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington
import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC Barrington

variable {K : ℕ} {A ι : Type}

/-! ### Accumulator; coins and noise -/

def Channel.p : Channel → ℕ
  | .v => 3
  | _ => 2

theorem Channel.two_le (c : Channel) : 2 ≤ c.p := by cases c <;> decide
theorem Channel.le_three (c : Channel) : c.p ≤ 3 := by cases c <;> decide

instance (c : Channel) : NeZero c.p := ⟨(lt_of_lt_of_le (by decide) c.two_le).ne'⟩

abbrev Acc (c : Channel) := Fin 3 → ZMod c.p

scoped instance (n : ℕ) [NeZero n] : Encode (ZMod n) := .finite
scoped instance (α : Type) [Finite α] : Encode (Equiv.Perm α) := .finite

variable {c : Channel}

namespace Acc

theorem card (c : Channel) : Nat.card (Acc c) = c.p ^ 3 := by
  rw [Acc, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem small (c : Channel) : Nat.card (Acc c) ≤ 27 :=
  (card c).le.trans (Nat.pow_le_pow_left c.le_three _)

/-- One-hot encoding, with zero for zero. -/
def heat (a : Acc c) : ℕ :=
  if a = 0 then 0 else 2 ^ label a

theorem heat_zero : heat (0 : Acc c) = 0 := ite_eq_left rfl

theorem size_heat (a : Acc c) : (heat a).size ≤ 27 := by
  rw [heat]
  split
  · exact Nat.zero_le _
  rw [Nat.size_le]
  exact Nat.pow_lt_pow_right (by decide)
    ((Finite.equivFin _ a).isLt.trans_le (small _))

def read (c : Channel) (n : ℕ) : Acc c :=
  ∑ a : Acc c, if n.testBit (label a) then a else 0

theorem read_zero (c : Channel) : read c 0 = 0 := by
  simp only [read, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]

theorem read_heat (a : Acc c) : read c (heat a) = a := by
  rw [heat]
  split
  · rw [read_zero]; exact Eq.symm ‹_›
  simp only [read, Nat.testBit_two_pow, decide_eq_true_eq, label_inj.eq_iff,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Value signaling a set bit. -/
def eye (c : Channel) : Acc c := Pi.single 0 1

theorem eye_ne_zero (c : Channel) : eye c ≠ 0 := by
  have : Fact (1 < c.p) := ⟨c.two_le⟩
  simp [eye]

end Acc

def coins (c : Channel) (u : Buf K) : Fin K → ℕ := fun j => u (j, .coin c)

def noise (c : Channel) (z : Fin K → ℕ) : Acc c := ∑ j, Acc.read c (z j)

/-! ### Arrow hypotheses -/

abbrev Guard (K : ℕ) := Finset (Fin K)

/-- Static data for an arrow: which coins to use, and which source slots
to consult for each query with each guard. -/
structure Rule (K : ℕ) where
  coin : Channel
  keep : Slot K → Guard K → Slot K → Bool

/-- Available source data for a guarded query. -/
def Rule.cut (r : Rule K) (q : Slot K) (g : Guard K) (u : Buf K) : Buf K :=
  fun j => if r.keep q g j then u j else 0

/-- The two records and the algorithm answering a guarded query. -/
structure Arrow (K : ℕ) where
  src : Input → Buf K
  tgt : Input → Buf K
  guard : Input → Guard K
  read : Slot K → Guard K → Buf K → ℕ

theorem Match.mono {s t : Finset (Fin K)} {u v : Buf K} (h : Match s u v)
    (ht : t ⊆ s) : Match t u v := fun _ hmem => h _ (ht hmem)

theorem Match.trans {s : Finset (Fin K)} {u v w : Buf K} (h : Match s u v)
    (h' : Match s v w) : Match s u w := fun j hj l => (h j hj l).trans (h' j hj l)

theorem Match.symm {s : Finset (Fin K)} {u v : Buf K} (h : Match s u v) : Match s v u :=
  fun j hj l => (h j hj l).symm

theorem World.finite_pop (W : World K A) (b : Bool) : Finite (W.Pop b) :=
  Finite.of_injective (fun i => (⟨i.val, i.property.1⟩ : Fin W.q))
    (fun _ _ e => Subtype.ext (congrArg Fin.val e))

namespace Arrow
variable (a : Arrow K) (r : Rule K) (W : World K A)

def proj (q : Slot K) (g : Guard K) (x : Input) := r.cut q g (a.src x)

def z (x : Input) := coins r.coin (a.src x)
def mask (x : Input) := noise r.coin (a.z r x)

structure Obs (s : Finset (Fin K)) (x y : Input) : Prop where
  src : Match s (a.src x) (a.src y)
  tgt : Match s (a.tgt x) (a.tgt y)

section
variable {a} {s t : Finset (Fin K)} {x y z : Input}

theorem Obs.trans (h : a.Obs s x y) (h' : a.Obs s y z) : a.Obs s x z :=
  ⟨h.src.trans h'.src, h.tgt.trans h'.tgt⟩

theorem Obs.symm (h : a.Obs s x y) : a.Obs s y x := ⟨h.src.symm, h.tgt.symm⟩

theorem Obs.mono (h : a.Obs s x y) (ht : t ⊆ s) : a.Obs t x y :=
  ⟨h.src.mono ht, h.tgt.mono ht⟩

end

/-- Data needed at ordinary (non-masked) times of a query. -/
def Basic (q : Slot K) (x y : Input) : Prop :=
  a.z r x = a.z r y ∧ a.tgt x q = a.tgt y q

/-- Data needed to talk about locality during a masked computation. -/
structure Detail (q : Slot K) (g : Guard K) (x y : Input) : Prop where
  basic : a.Basic r q x y
  guard : a.guard x = a.guard y
  proj : a.proj r q g x = a.proj r q g y

/-- Projection agreement for a masked computation (all guards). -/
def Same (q : Slot K) (x y : Input) : Prop :=
  ∀ g, a.proj r q g x = a.proj r q g y

/-- Slot query at a valid input is guarded; security conditions. -/
structure OK : Prop where
  size_src : ∀ ⦃x⦄, W.Valid x → ∀ q, (a.src x q).size ≤ W.w
  size_tgt : ∀ ⦃x⦄, W.Valid x → ∀ q, (a.tgt x q).size ≤ W.w
  read : ∀ q g ⦃x⦄, W.Valid x →
    a.read q g (a.proj r q g x) = if g = a.guard x then a.tgt x q else 0
  align : ∀ s : Finset (Fin K), s.card ≤ W.T + 1 →
    W.Secret fun x y => a.Obs s x y ∧ a.z r x = a.z r y
  blind : ∀ q (s : Finset (Fin K)), s.card ≤ W.T → ∀ b x, W.child.Valid x → ∀ δ,
    ∃ σ : Equiv.Perm (W.Pop b), ∀ i,
      a.Obs s (x, i.val) (x, (σ i).val) ∧ a.Same r q (x, i.val) (x, (σ i).val) ∧
        a.mask r (x, (σ i).val) = a.mask r (x, i.val) + δ
  locality : ∀ q g j, W.Local fun x y => a.Obs {j} x y ∧ a.Detail r q g x y

structure Easy (C : Ctx ι) (a : ι → Arrow K) : Prop where
  src : Access C (fun i => (a i).src)
  tgt : Access C (fun i => (a i).tgt)
  read : ∀ q g, Access C (fun i => (a i).read q g)

/-! ### Interim safety -/

/-- Secret and local, including the scratch accumulator in the clear. -/
structure Safe (v : Input → Acc c) : Prop where
  secret : ∀ s : Finset (Fin K), s.card ≤ W.T →
    W.Secret fun x y => a.Obs s x y ∧ v x = v y
  locality : ∀ j, W.Local fun x y => a.Obs {j} x y ∧ v x = v y

/-- Turn blindness to any fixed shift into blindness to a
view-preserving permutation of the mask alphabet. -/
theorem adjust {X G : Type} [Finite X] [AddCommGroup G]
    (obs : X → X → Prop) (m : X → G) (f : X → Equiv.Perm G)
    (h : ∀ δ, ∃ σ : Equiv.Perm X, ∀ i,
      obs i (σ i) ∧ f i = f (σ i) ∧ m (σ i) = m i + δ) :
    ∃ σ : Equiv.Perm X, ∀ i, obs i (σ i) ∧ f i (m i) = m (σ i) := by
  choose p hp using h
  let d (i : X) := f i (m i) - m i
  let s (i : X) := p (d i) i
  have act (i) : f i (m i) = m (s i) :=
    ((hp _ i).2.2.trans (add_sub_cancel ..)).symm
  have same (i) : f i = f (s i) := (hp _ i).2.1
  have inj : Function.Injective s := by
    intro i j e
    have ef : f i = f j := by rw [same i, same j, e]
    have em : m i = m j :=
      (f i).injective (by rw [act, ef, act, e])
    have ed : d i = d j := by unfold d; rw [ef, em]
    apply (p (d i)).injective
    exact e.trans (congrArg (p · j) ed.symm)
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj),
    fun i => ⟨(hp _ i).1, act i⟩⟩

namespace OK
variable {a r W} (H : a.OK r W) (q : Slot K)
include H

/-- Safety at ordinary times: scratch depends on coins and query output. -/
theorem safe_basic {v : Input → Acc c}
    (hv : ∀ x y, W.Valid x → W.Valid y → a.Basic r q x y → v x = v y) :
    a.Safe W v where
  secret s hs := (H.align (insert q.1 s) ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right hs _))).mono fun x y hx hy h =>
      ⟨h.1.mono (Finset.subset_insert ..),
       hv x y hx hy ⟨h.2, h.1.tgt.at_slot (Finset.mem_insert_self ..)⟩⟩
  locality j := (H.locality q ∅ j).mono fun x y hx hy _ _ h =>
    ⟨h.1, hv x y hx hy h.2.basic⟩

/-- Safety at masked times: scratch is a permutation applied to
total noise. That permutation sees only the restricted data (the
`Same` condition is for privacy, `Detail` condition for locality). -/
theorem safe_mask (f : Input → Equiv.Perm (Acc r.coin))
    (hf : ∀ x y, a.Same r q x y → f x = f y)
    (hl : ∃ g, ∀ x y, W.Valid x → W.Valid y → a.Detail r q g x y → f x = f y) :
    a.Safe W fun x => f x (a.mask r x) where
  locality j := by
    obtain ⟨g, hg⟩ := hl
    apply (H.locality q g j).mono
    intro x y hx hy _ _ h
    exact ⟨h.1, by rw [hg x y hx hy h.2, mask, mask, h.2.basic.1]⟩
  secret s hs := by
    intro b x y hx hy he
    let v (x : Input) := f x (a.mask r x)
    have perm (x) (hx : W.child.Valid x) : ∃ σ : Equiv.Perm (W.Pop b), ∀ i,
        a.Obs s (x, i.val) (x, (σ i).val) ∧ v (x, i.val) = a.mask r (x, (σ i).val) := by
      have := W.finite_pop b
      apply adjust (X := W.Pop b) (fun i j => a.Obs s (x, i.val) (x, j.val))
        (fun i => a.mask r (x, i.val)) (fun i => f (x, i.val))
      intro δ
      obtain ⟨σ, hσ⟩ := H.blind q s hs b x hx δ
      exact ⟨σ, fun i => ⟨(hσ i).1, hf _ _ (hσ i).2.1, (hσ i).2.2⟩⟩
    obtain ⟨σ, hσ⟩ := perm x hx
    obtain ⟨τ, hτ⟩ := perm y hy
    obtain ⟨p, hp⟩ := H.align s (Nat.le_succ_of_le hs) b x y hx hy he
    refine ⟨(σ.trans p).trans τ.symm, fun i => ?_⟩
    have hy' := hτ (τ.symm (p (σ i)))
    rw [Equiv.apply_symm_apply] at hy'
    exact ⟨((hσ i).1.trans (hp _).1).trans hy'.1.symm,
      ((hσ i).2.trans (congrArg (noise r.coin) (hp _).2)).trans hy'.2.symm⟩

end OK
end Arrow

/-! ### Instruction words -/

/-- Control coordinate and permutation depending on the bit. -/
abbrev Instr (K : ℕ) (c : Channel) := Slot K × ℕ × (Bool → Equiv.Perm (Acc c))

abbrev Spell (K : ℕ) (c : Channel) := List (Instr K c)

def act (u : Buf K) (s : Instr K c) : Equiv.Perm (Acc c) :=
  s.2.2 ((u s.1).testBit s.2.1)

namespace Spell

def effect (u : Buf K) (w : Spell K c) : Equiv.Perm (Acc c) :=
  rprod (act u) w

theorem effect_nil (u : Buf K) : effect (c := c) u [] = 1 := rfl

theorem effect_one (u : Buf K) (s : Instr K c) : effect u [s] = act u s :=
  rprod_singleton ..

theorem effect_append (u : Buf K) (w w' : Spell K c) :
    effect u (w ++ w') = effect u w' * effect u w :=
  rprod_append ..

theorem effect_next (u : Buf K) (w : Spell K c) {t} (ht : t < w.length) :
    effect u (w.take (t + 1)) = act u w[t] * effect u (w.take t) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, effect_append,
    effect_one]

theorem add_zero_eq : Equiv.addRight (0 : Acc c) = 1 :=
  Equiv.ext (fun x => add_zero x)

theorem add_add_eq (x y : Acc c) :
    Equiv.addRight (x + y) = Equiv.addRight y * Equiv.addRight x :=
  Equiv.ext (fun z => (add_assoc z x y).symm)

theorem rprod_sum [Fintype ι] (f : ι → Equiv.Perm (Acc c)) (g : ι → Acc c)
    (h : ∀ i, f i = Equiv.addRight (g i)) :
    rprod f Finset.univ.toList = Equiv.addRight (∑ i, g i) := by
  rw [← Finset.sum_map_toList]
  generalize (Finset.univ.toList : List ι) = l
  induction l with
  | nil => exact add_zero_eq.symm
  | cons i l ih =>
    rw [rprod_cons, h, ih, List.map_cons, List.sum_cons, add_add_eq]

/-! ### Mask/unmask -/

def coinInstr (f : Acc c →+ Acc c) (p : Fin K × Acc c) : Instr K c :=
  ((p.1, .coin c), label p.2, fun b => Equiv.addRight (f (if b then p.2 else 0)))

def shift (K : ℕ) (f : Acc c →+ Acc c) : Spell K c :=
  Finset.univ.toList.map (coinInstr f)

theorem effect_shift (u : Buf K) (f : Acc c →+ Acc c) :
    effect u (shift K f) = Equiv.addRight (f (noise c (coins c u))) := by
  rw [effect, shift, rprod_map, rprod_sum (fun p => act u (coinInstr f p)) (fun p =>
    f (if (coins c u p.1).testBit (label p.2) then p.2 else 0)) (fun _ => rfl),
    ← map_sum, Fintype.sum_prod_type]
  rfl

theorem same_shift {u v : Buf K} (h : coins c u = coins c v) (f) (t) :
    effect u ((shift (c := c) K f).take t) = effect v ((shift K f).take t) := by
  have e : (fun p => act u (coinInstr f p)) = fun p => act v (coinInstr f p) := by
    funext p
    have : u (p.1, .coin c) = v (p.1, .coin c) := congrFun h _
    simp only [act, coinInstr, this]
  rw [shift, ← List.map_take, effect, effect, rprod_map, rprod_map, e]

def load (K : ℕ) (c : Channel) : Spell K c := shift K (.id _)
def unload (K : ℕ) (c : Channel) : Spell K c := shift K (-AddMonoidHom.id _)

/-! ### Guarded computation -/

def middle (w : Guard K → Spell K c) : Spell K c :=
  Finset.univ.toList.flatMap w

/-- Chain ordinary guarded computations to a single secure computation. -/
def secure (w : Guard K → Spell K c) : Spell K c :=
  (load K c ++ middle w) ++ unload K c

end Spell

namespace Arrow
open Spell

variable (a : Arrow K) (r : Rule K) (W : World K A) (q : Slot K) (i : ℕ)

/-- Signal for a desired output bit. -/
def signal (x : Input) : Acc r.coin :=
  if (a.tgt x q).testBit i then Acc.eye r.coin else 0

/-- Specification of an ordinary (non-secure) guarded computation. -/
structure Ordinary (g : Guard K) (w : Spell K r.coin) : Prop where
  result : ∀ x, W.Valid x → effect (a.src x) w =
    Equiv.addRight (if g = a.guard x then a.signal r q i x else 0)
  depends : ∀ x y, a.proj r q g x = a.proj r q g y → ∀ t,
    effect (a.src x) (w.take t) = effect (a.src y) (w.take t)

/-- Specification of a secure computation. -/
structure Computes (w : Spell K r.coin) : Prop where
  result : ∀ x, W.Valid x → effect (a.src x) w 0 = a.signal r q i x
  safe : ∀ t, a.Safe W fun x => effect (a.src x) (w.take t) 0

theorem init_load (x : Input) : effect (a.src x) (load K r.coin) 0 = a.mask r x := by
  rw [load, effect_shift]
  exact zero_add (a.mask r x)

variable {a r W q i} {w : Guard K → Spell K r.coin}
  (hw : ∀ g, a.Ordinary r W q i g (w g))
include hw

theorem result_middle (x) (hx : W.Valid x) :
    effect (a.src x) (middle w) = Equiv.addRight (a.signal r q i x) := by
  rw [effect, middle, rprod_flatMap]
  exact (rprod_sum _ _ (fun g => (hw g).result x hx)).trans (by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)])

/-- For the privacy argument. -/
theorem same_middle {x y} (he : a.Same r q x y) (t) :
    effect (a.src x) ((middle w).take t) = effect (a.src y) ((middle w).take t) := by
  rw [middle]
  generalize (Finset.univ.toList : List (Guard K)) = l
  induction l generalizing t with
  | nil => rw [List.flatMap_nil, List.take_nil, effect_nil, effect_nil]
  | cons g l ih =>
    rw [List.flatMap_cons, List.take_append, effect_append, effect_append, ih,
      (hw g).depends _ _ (he g)]

/-- For the locality argument. -/
theorem local_middle (t) :
    ∃ g, ∀ x y, W.Valid x → W.Valid y → a.Detail r q g x y →
      effect (a.src x) ((middle w).take t) = effect (a.src y) ((middle w).take t) := by
  rw [middle]
  generalize (Finset.univ.toList : List (Guard K)) = l
  induction l generalizing t with
  | nil =>
    rw [List.flatMap_nil, List.take_nil]
    exact ⟨∅, fun _ _ _ _ _ => rfl⟩
  | cons g l ih =>
    rw [List.flatMap_cons]
    rcases le_total t (w g).length with ht | ht
    · rw [List.take_append_of_le_length ht]
      exact ⟨g, fun _ _ _ _ h => (hw g).depends _ _ h.proj t⟩
    · rw [List.take_append, List.take_of_length_le ht]
      obtain ⟨g', hh⟩ := ih (t - (w g).length)
      refine ⟨g', fun x y hx hy h => ?_⟩
      rw [effect_append, effect_append, hh x y hx hy h, (hw g).result x hx,
        (hw g).result y hy, signal, signal, h.guard, h.basic.2]

/-- Single bit, securely computed. -/
theorem computes_secure (H : a.OK r W) : a.Computes r W q i (secure w) where
  result x hx := by
    rw [secure, effect_append, effect_append, result_middle hw x hx, unload, effect_shift,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, init_load]
    exact add_neg_cancel_comm (a.mask r x) (a.signal r q i x)
  safe t := by
    rw [secure]
    rcases le_total t (load K r.coin ++ middle w).length with ht | ht
    · rw [List.take_append_of_le_length ht]
      rcases le_total t (load K r.coin).length with h | h
      · rw [List.take_append_of_le_length h]
        apply H.safe_basic q
        intro x y _ _ he
        rw [load, same_shift he.1]
      · rw [List.take_append, List.take_of_length_le h]
        simp only [effect_append, Equiv.Perm.mul_apply, init_load]
        exact H.safe_mask q _ (fun _ _ e => same_middle hw e _) (local_middle hw _)
    · rw [List.take_append, List.take_of_length_le ht]
      apply H.safe_basic q
      intro x y hx hy he
      simp only [effect_append, Equiv.Perm.mul_apply, init_load]
      rw [result_middle hw x hx, result_middle hw y hy, unload, same_shift he.1,
        signal, signal, he.2, mask, mask, he.1]

end Arrow
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

/-!
## Secure XOR on physical pulses

Run a word computing one bit, toggle, then run the word backwards.
Here we go up to a path writing one slot. Note that we touch a slot bit
and the scratch accumulator with a single joint gate, so secrecy needn't
apply at finer granularity.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC

variable {K ℓ : ℕ} {A : Type} {c : Channel}

/-! ### Scratch, and a data bit -/

structure Codec (ℓ : ℕ) (c : Channel) where
  scratch : Acc c ↪ Bits ℓ
  zero : scratch 0 = fun _ => false

namespace Codec

theorem nonempty (h : 5 ≤ ℓ) (c : Channel) : Nonempty (Codec ℓ c) := by
  obtain ⟨f⟩ : Nonempty (Acc c ↪ Bits ℓ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Acc.small c).trans ((by decide : 27 ≤ 2 ^ 5).trans
      (Nat.pow_le_pow_right (by decide) h))
  exact ⟨f.trans (Equiv.swap (f 0) _).toEmbedding, Equiv.swap_apply_left ..⟩

variable (e : Codec ℓ c)

def localBits (p : Bool × Acc c) : Bits (ℓ + 1) :=
  Fin.cons p.1 (e.scratch p.2)

theorem injective : Function.Injective e.localBits := by
  intro x y h
  refine Prod.ext (congrFun h 0) (e.scratch.injective (funext fun i => ?_))
  simpa only [localBits, Fin.cons_succ] using congrFun h i.succ

open Classical in
def gate (g : Equiv.Perm (Bool × Acc c)) : Equiv.Perm (Bits (ℓ + 1)) :=
  g.extendDomain (Equiv.ofInjective _ e.injective)

open Classical in
theorem gate_action (g : Equiv.Perm (Bool × Acc c)) (x) :
    e.gate g (e.localBits x) = e.localBits (g x) :=
  g.extendDomain_apply_image (Equiv.ofInjective _ e.injective) x

end Codec

/-! ### The desk: writing a slot -/

/-- Between slots. -/
def pause (W : World K A) (a : Arrow K) (side : Bool) (s : Finset (Slot K)) : View :=
  fun x => W.pack (both side (a.src x) (fun j => if j ∈ s then a.tgt x j else 0)) 0

structure Desk (ℓ : ℕ) (r : Rule K) (A : Type) where
  blank : A
  side : Bool
  doneSlots : Finset (Slot K)
  q : Slot K
  codec : Codec ℓ r.coin

namespace Desk
variable {r : Rule K} (d : Desk ℓ r A) (W : World K A) (a : Arrow K)

def low (i : ℕ) (j : Slot K) (v : ℕ) : ℕ :=
  if j = d.q then v % 2 ^ i else if j ∈ d.doneSlots then v else 0

def progress (i : ℕ) (x : Input) : Buffers K :=
  both d.side (a.src x) (fun j => d.low i j (a.tgt x j))

def saved (i : ℕ) (x : Input) (v : Acc r.coin) : ℕ :=
  W.store (d.progress a i x) (d.codec.scratch v)

/-- State when `i` bits are written. -/
def rest (i : ℕ) : View := fun x => d.saved W a i x 0

variable {W a}

theorem matched {s : Finset (Fin K)} {x y} (h : a.Obs s x y) (i b) :
    Match s (d.progress a i x b) (d.progress a i y b) := by
  rw [progress, progress, both, both]
  split
  · exact h.src
  · exact fun _ hj _ => congrArg _ (h.tgt _ hj _)

theorem safe (R : W.Room ℓ) (i : ℕ) {v : Input → Acc r.coin} (hv : a.Safe W v) :
    W.Safe (fun x => d.saved W a i x (v x)) := by
  have match_saved {s x y} (h : a.Obs s x y ∧ v x = v y) :
      Agrees W.m s (d.saved W a i x (v x)) (d.saved W a i y (v y)) := by
    rw [h.2]
    exact R.agrees (d.matched h.1 i) _
  exact
    { size := fun _ _ => W.size_pack ..
      secret := fun s hs => (hv.secret s hs).mono fun _ _ _ _ => match_saved
      locality := fun j => (hv.locality j).mono fun _ _ _ _ _ _ => match_saved }

theorem rest_begin (hq : d.q ∉ d.doneSlots) :
    W.Same (d.rest W a 0) (pause W a d.side d.doneSlots) := by
  intro x _
  rw [rest, saved, d.codec.zero, World.store_zero, pause, progress]
  apply congrArg (W.pack · 0)
  apply congrArg (both _ _)
  funext j
  rw [low]
  split
  · rename_i e; rw [e, pow_zero, Nat.mod_one, ite_eq_right hq]
  · rfl

theorem rest_end (h : a.OK r W) :
    W.Same (d.rest W a W.w) (pause W a d.side (insert d.q d.doneSlots)) := by
  intro x hx
  rw [rest, saved, d.codec.zero, World.store_zero, pause, progress]
  apply congrArg (W.pack · 0)
  apply congrArg (both _ _)
  funext j
  rw [low, Nat.mod_eq_of_lt (Nat.size_le.mp (h.size_tgt hx _))]
  by_cases e : j = d.q <;> simp only [Finset.mem_insert, e, true_or, false_or, ↓reduceIte]

/-! ### Running a spell -/

variable (W a)

/-- Finite transition, hardwiring false on an out-of-bounds address. -/
def moveGate (ok : Bool) (f : Bool → Equiv.Perm (Acc r.coin)) : Equiv.Perm (Bits (ℓ + 1)) :=
  d.codec.gate (Equiv.prodCongrRight fun b => f (ok && b))

def move (s : Instr K r.coin) : Pulse (ℓ + 1) A :=
  W.joint d.blank d.side s.1 (s.2.1 % W.w)
    (d.moveGate (decide (s.2.1 < W.w)) s.2.2)

/-- Dummy instruction for off-the-end indexing only. -/
def dummy : Instr K r.coin := (d.q, 0, fun _ => 1)

def run (i : ℕ) (w : Spell K r.coin) : Path (ℓ + 1) A where
  len := w.length
  pulse t := d.move W (w[t]?.getD d.dummy)
  snap t x := d.saved W a i x (Spell.effect (a.src x) (w.take t) 0)

variable {W a}

theorem move_ok (R : W.Room ℓ) (s) : (d.move W s).OK (K * W.m) :=
  R.ok_joint _ _ _ (Nat.mod_lt _ ((Nat.succ_pos _).trans_le R.width)) _

theorem move_fwd (h : a.OK r W) (R : W.Room ℓ) (i : ℕ)
    {x : Input} (hx : W.Valid x) (s v) :
    (d.move W s).fwd (d.saved W a i x v) = d.saved W a i x (act (a.src x) s v) := by
  apply R.fwd_joint _ (Nat.mod_lt _ ((Nat.succ_pos _).trans_le R.width))
    (World.Outside.refl _ _ _ _)
  rw [progress, both_self]
  let b := (a.src x s.1).testBit (s.2.1 % W.w)
  have e : (decide (s.2.1 < W.w) && b) = (a.src x s.1).testBit s.2.1 := by
    by_cases hv : s.2.1 < W.w
    · simp only [b, decide_eq_true hv, Bool.true_and, Nat.mod_eq_of_lt hv]
    · rw [decide_eq_false hv, Bool.false_and,
        testBit_of_size_le ((h.size_src hx _).trans (le_of_not_gt hv))]
  refine (d.codec.gate_action _ (b, v)).trans ?_
  change d.codec.localBits (b, s.2.2 (decide (s.2.1 < W.w) && b) v) = _
  rw [e]; rfl

theorem silent_run (h : a.OK r W) (R : W.Room ℓ)
    {j w} (hw : a.Computes r W d.q j w) (i) :
    (d.run W a i w).Silent W d.blank (d.rest W a i) ((d.run W a i w).snap w.length) := by
  constructor
  · exact fun t _ => d.safe R i (hw.safe t)
  · intro t ht
    dsimp only [run] at ht ⊢
    rw [List.getElem?_eq_getElem ht, Option.getD_some]
    exact
      { ok := d.move_ok R _
        next := fun _ hx => by dsimp only; rw [Spell.effect_next _ _ ht, d.move_fwd h R i hx]; rfl
        cmd := fun _ _ => rfl }
  · intro x _
    dsimp only [run]
    rw [List.take_zero]; rfl
  · exact .refl ..

/-! ### Toggle -/

/-- The only bit that may change. -/
theorem outside_progress (a : Arrow K) (i : ℕ) (x) :
    World.Outside (!d.side) d.q i (d.progress a i x) (d.progress a (i + 1) x) := by
  intro b j t ht
  rw [progress, progress, both, both]
  split
  · rfl
  rename_i hb
  dsimp only [low]
  split
  · rename_i hj
    have e : (!d.side) = b := by cases b <;> simp_all
    have ne : i ≠ t := fun he => ht ⟨e, hj.symm, he⟩
    simp only [Nat.testBit_mod_two_pow, show t < i ↔ t < i + 1 by omega]
  · rfl

def toggleWord (c : Channel) : Equiv.Perm (Bool × Acc c) :=
  Equiv.prodCongrLeft fun v => if v = 0 then 1 else Equiv.swap false true

def toggle (W : World K A) (i : ℕ) : Pulse (ℓ + 1) A :=
  W.joint d.blank (!d.side) d.q i (d.codec.gate (toggleWord _))

theorem toggles (a : Arrow K) (i) (x) :
    toggleWord _ (false, a.signal r d.q i x) =
      ((a.tgt x d.q).testBit i, a.signal r d.q i x) := by
  rw [Arrow.signal, toggleWord, Equiv.prodCongrLeft_apply]
  cases (a.tgt x d.q).testBit i
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; rfl
  · rw [ite_eq_left rfl, ite_eq_right (Acc.eye_ne_zero _), Equiv.swap_apply_left]

theorem step_toggle (R : W.Room ℓ) {i} (hi : i < W.w)
    {w} (hw : a.Computes r W d.q i w) :
    Path.Step W (d.toggle W i)
      ((d.run W a i w).snap w.length)
      ((d.run W a (i + 1) w).snap w.length)
      (fun _ => d.blank) where
  ok := R.ok_joint _ _ _ hi _
  next x hx := by
    dsimp only [run]
    rw [List.take_length, hw.result x hx]
    apply R.fwd_joint _ hi (d.outside_progress a i x)
    simp only [progress, both_other, low, ↓reduceIte, Nat.testBit_mod_two_pow,
      decide_eq_false (lt_irrefl i), decide_eq_true (Nat.lt_succ_self i),
      Bool.true_and, Bool.false_and]
    refine (d.codec.gate_action _ (false, a.signal r d.q i x)).trans ?_
    rw [toggles]
    rfl
  cmd _ _ := rfl

/-! ### Cycle, then loop -/

def cycle (W : World K A) (a : Arrow K) (i : ℕ) (w : Spell K r.coin) : Path (ℓ + 1) A :=
  let t := d.run W a i w
  let u := d.run W a (i + 1) w
  let v := Path.one (d.toggle W i) (t.snap t.len) (u.snap u.len)
  (t.append v).append (u.back d.blank)

theorem len_cycle (W : World K A) (a : Arrow K) (i w) :
    (d.cycle W a i w).len = w.length + 1 + w.length := rfl

theorem silent_cycle (h : a.OK r W) (R : W.Room ℓ) {i} (hi : i < W.w)
    {w} (hw : a.Computes r W d.q i w) :
    (d.cycle W a i w).Silent W d.blank (d.rest W a i) (d.rest W a (i + 1)) := by
  have ht := d.silent_run h R hw i
  have hu := d.silent_run h R hw (i + 1)
  exact (ht.append (Path.silent_one (ht.safe _ le_rfl) (hu.safe _ le_rfl)
    (d.step_toggle R hi hw))).append hu.back

def write (W : World K A) (a : Arrow K) (w : ℕ → Spell K r.coin) : Path (ℓ + 1) A :=
  Path.loop W.w (fun i => d.cycle W a i (w i))

theorem silent_write (h : a.OK r W) (R : W.Room ℓ) (hq : d.q ∉ d.doneSlots)
    {w} (hw : ∀ i, a.Computes r W d.q i (w i)) (hlen : ∀ i, (w i).length = (w 0).length) :
    (d.write W a w).Silent W d.blank
      (pause W a d.side d.doneSlots) (pause W a d.side (insert d.q d.doneSlots)) := by
  refine Path.Silent.congr ?_ (d.rest_begin hq) (d.rest_end h)
  apply Path.silent_loop _ (d.rest W a)
  · exact (Nat.succ_pos _).trans_le R.width
  · exact Nat.add_pos_left (Nat.succ_pos _) _
  · intro i _; rw [len_cycle, len_cycle, hlen i]
  · exact fun i hi => d.silent_cycle h R hi (hw i)

end Desk
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
