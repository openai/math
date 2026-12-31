module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.Spell
import OAI.MathematicalPhysics.NewtonianGravity.NC.BarringtonIndex
import OAI.MathematicalPhysics.NewtonianGravity.NC.PiRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Order.Filter.Finite
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC

/-!
# Compiling secure words and arrows

## Compiling secure words

Use the Barrington compiler with affine elementary operations on the
accumulator. Guarded queries have NC circuits on a suitable set of inputs;
compile to words, then secure words as in `Spell`. We get not only
quasipolynomial length and efficient indexing but also NC access to
the result at any prefix.

Here we keep words at lengths uniform over bit positions in a slot,
so path indexing later just needs division/mod.

Then (second part below): Compiling arrows.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC Barrington Filter

variable {c : Channel} {K : ℕ} {ι ι' : Type} {C : Ctx ι} {D : Ctx ι'} {p : ι' → ι}

/-! ### Barrington alphabet -/

namespace Shear

def get (j : Option (Fin 3)) (x : Acc c) : ZMod c.p := j.elim 1 x

theorem get_add_single {i j} (h : j ≠ some i) (x : Acc c) (a : ZMod c.p) :
    get j (x + Pi.single i a) = get j x := by
  cases j with
  | none => rfl
  | some j =>
    simp only [get, Option.elim_some, Pi.add_apply]
    rw [Pi.single_eq_of_ne (mt (congrArg some) h), add_zero]

def add (i : Fin 3) (j : Option (Fin 3)) (a : ZMod c.p) (x : Acc c) : Acc c :=
  x + Pi.single i (a * get j x)

theorem undo {i j} (h : j ≠ some i) (a b : ZMod c.p) (he : a + b = 0) (x : Acc c) :
    add i j b (add i j a x) = x := by
  rw [add, add, get_add_single h, add_assoc, ← Pi.single_add, ← add_mul,
    he, zero_mul, Pi.single_zero, add_zero]

abbrev Alphabet (c : Channel) :=
  {l : Fin 3 × Option (Fin 3) // l.2 ≠ some l.1} × ZMod c.p

/-- Shear (or translation) acting on the accumulator. -/
def val (l : Alphabet c) : Equiv.Perm (Acc c) where
  toFun := add l.1.val.1 l.1.val.2 l.2
  invFun := add l.1.val.1 l.1.val.2 (-l.2)
  left_inv := undo l.1.property _ _ (add_neg_cancel _)
  right_inv := undo l.1.property _ _ (neg_add_cancel _)

def const (c : Channel) (a : ZMod c.p) : Alphabet c :=
  (⟨(0, none), by decide⟩, a)

theorem val_const (a : ZMod c.p) :
    val (const c a) = Equiv.addRight (Pi.single 0 a) := by
  apply Equiv.ext
  intro x
  change x + Pi.single 0 (a * 1) = _
  rw [mul_one]; rfl

/-- commutator of i←k and k←j, rearranged. -/
theorem braid {i k j} (hi : j ≠ some i) (hk : j ≠ some k) (a : ZMod c.p) (x : Acc c) :
    add i j a (add k j a (add i (some k) 1 x)) =
      add i (some k) 1 (add k j a x) := by
  simp only [add, one_mul, get_add_single hk, get_add_single hi]
  have h (a : ZMod c.p) : get (some k) (x + Pi.single k a) = get (some k) x + a := by
    simp only [get, Option.elim_some, Pi.add_apply, Pi.single_eq_same]
  rw [h, Pi.single_add, add_right_comm x, add_assoc]

theorem middle : ∀ (i : Fin 3) (j : Option (Fin 3)),
    ∃ k, some k ≠ some i ∧ j ≠ some k := by decide

theorem ready (c : Channel) : Ready (val (c := c)) where
  one := ⟨const c 0, by rw [val_const, Pi.single_zero, Spell.add_zero_eq]⟩
  inv l := ⟨(l.1, -l.2), Equiv.ext fun _ => rfl⟩
  comm := by
    rintro ⟨⟨⟨i, j⟩, h⟩, a⟩
    obtain ⟨k, h₁, h₂⟩ := middle i j
    have mem (l : Alphabet c) : val l ∈ Subgroup.closure (Set.range val) :=
      Subgroup.subset_closure ⟨_, rfl⟩
    refine ⟨_, mem (⟨(i, some k), h₁⟩, 1), _, mem (⟨(k, j), h₂⟩, a), ?_⟩
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    exact Equiv.ext (braid h h₂ a)

end Shear

/-! ### Word complexity -/

namespace Spell

structure Easy (C : Ctx ι) (w : ι → Spell K c) : Prop where
  index : Index .nc C w
  short : Polylog C.l C.n (fun a => (w a).length.size)
  product : ∀ {ι' : Type} {D : Ctx ι'} {p}, Ext C D p →
    ∀ {u t}, Runs .nc D u → Runs .nc D t →
      Runs .nc D (fun a => effect (u a) ((w (p a)).take (t a)))

namespace Easy
variable {w w' : ι → Spell K c}

theorem append (h : Easy C w) (h' : Easy C w') :
    Easy C fun a => w a ++ w' a where
  index := h.index.append h'.index
  short := by simp only [List.length_append]; exact h.short.size_add h'.short
  product := by
    intro ι' D p e u t hu ht
    simp only [List.take_append, effect_append]
    have hsub : Runs .nc D (fun a => t a - (w (p a)).length) := by nc [h.index.length]
    exact ((h'.product e hu hsub).pair (h.product e hu ht)).finite (fun x => x.1 * x.2)

theorem nil : Easy C (fun _ => ([] : Spell K c)) where
  index := .const _
  short := .const _
  product := by
    intros
    simp only [List.take_nil, effect_nil]
    exact .const _

theorem one (s : Instr K c) : Easy C (fun _ => [s]) where
  index := .const _
  short := .const _
  product := by
    intro ι' D p e u t hu ht
    have eq (u) (t : ℕ) : effect u ([s].take t) = if t = 0 then 1 else act u s := by
      cases t
      · exact effect_nil _
      · rw [ite_eq_right (Nat.succ_ne_zero _), List.take_of_length_le (Nat.succ_pos _), effect_one]
    simp only [eq, act]
    nc

theorem const (w : Spell K c) : Easy C fun _ => w := by
  induction w with
  | nil => exact nil
  | cons s w ih => exact (one s).append ih

end Easy

/-- Word complexity for a family of words (indexed by a bit position). -/
structure Family (C : Ctx ι) (w : ι → ℕ → Spell K c) : Prop where
  easy : ∀ {ι' : Type} {D : Ctx ι'} {p}, Ext C D p →
    ∀ {i}, Runs .nc D i → Easy D (fun a => w (p a) (i a))
  length : ∀ a i, (w a i).length = (w a 0).length

namespace Family

theorem append {w w' : ι → ℕ → Spell K c} (h : Family C w) (h' : Family C w') :
    Family C (fun a i => w a i ++ w' a i) where
  easy e _ hi := (h.easy e hi).append (h'.easy e hi)
  length a i := by rw [List.length_append, List.length_append, h.length a i, h'.length a i]

theorem const (w : Spell K c) : Family C (fun _ _ => w) where
  easy _ _ _ := .const _
  length _ _ := rfl

theorem secure {w : Guard K → ι → ℕ → Spell K c} (h : ∀ g, Family C (w g)) :
    Family C (fun a i => Spell.secure (fun g => w g a i)) := by
  refine ((const _).append ?_).append (const _)
  unfold middle
  generalize (Finset.univ.toList : List (Guard K)) = l
  induction l with
  | nil => exact const _
  | cons g l ih => exact (h g).append ih

end Family
end Spell

/-! ### Wire assignment

Compile the circuit on a public parameter and a restricted buffer.
Its Barrington controls are bit tests; specialize each, to either a constant
or a bit test directly on the source buffer.
-/

namespace Rule
open Spell
variable (r : Rule K) (q : Slot K) (g : Guard K)

def input (v : ℕ) (u : Buf K) : ℕ :=
  code (v, r.cut q g u)

theorem card_pos (q : Slot K) : 0 < Nat.card (Slot K) :=
  Nat.zero_lt_of_lt (Finite.equivFin _ q).isLt

def lane (j : ℕ) : Slot K :=
  (Finite.equivFin _).symm ⟨_, Nat.mod_lt j (card_pos q)⟩

theorem test_input (v u j) :
    (r.input q g v u).testBit j =
      if j % 2 = 0 then v.testBit (j / 2)
      else if r.keep q g (lane q (j / 2)) then
        (u (lane q (j / 2))).testBit (j / 2 / Nat.card (Slot K)) else false := by
  rw [input, code_pair, testBit_weave, code_nat, code_pi, testBit_weavePi,
    dite_eq_left (Nat.mod_lt _ (card_pos q)), code_nat, cut, lane]
  rw [apply_ite (Nat.testBit · _), Nat.zero_testBit]

def control (v : ℕ) (s : Option ℕ × Shear.Alphabet r.coin) : Instr K r.coin :=
  let j := s.1.getD 0
  let q' := lane q (j / 2)
  (q', j / 2 / Nat.card (Slot K), fun b =>
    let x := if j % 2 = 0 then v.testBit (j / 2) else if r.keep q g q' then b else false
    if s.1 = none ∨ x then Shear.val s.2 else 1)

theorem act_control (v : ℕ) (u s) :
    act u (r.control q g v s) =
      select Shear.val (r.input q g v u).testBit s := by
  rcases s with ⟨_ | j, a⟩
  · dsimp only [act, control]
    rw [select_none, ite_eq_left (Or.inl rfl)]
  · dsimp only [act, control]
    rw [select_some, test_input]
    exact if_congr (or_iff_right (Option.some_ne_none j)) rfl rfl

@[local nc] theorem runs_lane {j : ι → ℕ} (hj : Runs .nc C j) :
    Runs .nc C (fun a => lane q (j a)) := by
  unfold lane
  apply Runs.finite _ ((Finite.equivFin _).symm)
  nc

theorem runs_control {v : ι → ℕ} {s} (hv : Runs .nc C v) (hs : Runs .nc C s) :
    Runs .nc C (fun a => r.control q g (v a) (s a)) := by
  unfold control
  nc [hs.snd.finite Shear.val]

theorem runs_input {v : ι → ℕ} {u} (hv : Runs .nc C v) (hu : Runs .nc C u) :
    Runs .nc C (fun a => r.input q g (v a) (u a)) := by
  unfold input cut
  nc

def raw (F : Circuit) (i : ℕ) :=
  (Shear.ready r.coin).compile F i (Shear.const _ 1)

/-- Guarded computation of one bit, given circuit F for the slot algorithm. -/
def word (F : Circuit) (v i : ℕ) : Spell K r.coin :=
  (r.raw F i).map (r.control q g v)

theorem effect_map (v : ℕ) (u w) :
    effect u (w.map (r.control q g v)) =
      rprod (select Shear.val (r.input q g v u).testBit) w := by
  rw [effect, rprod_map, funext (act_control r q g v u)]

theorem result (F : Circuit) (v i : ℕ) (u) :
    effect u (r.word q g F v i) =
      if F.run (r.input q g v u).testBit i then Equiv.addRight (Acc.eye r.coin) else 1 := by
  rw [word, effect_map, raw, Ready.select_compile, Shear.val_const]
  rfl

theorem length (F : Circuit) (v i : ℕ) :
    (r.word q g F v i).length = (Shear.ready r.coin).factor ^ F.depth := by
  rw [word, List.length_map, raw, Ready.length_compile]

variable {F : ℕ → Circuit}

theorem easy_word (h : Uniform F) {n v i : ι → ℕ}
    (hn : Runs .nc C n) (pn : C.Poly n)
    (hv : Runs .nc C v) (hi : Runs .nc C i) :
    Easy C (fun a => r.word q g (F (n a)) (v a) (i a)) where
  index := by
    unfold word raw
    apply Index.map
    · exact Ready.index_compile _ h hn pn hi (.const _)
    · exact fun e _ hs _ => runs_control r q g (hv.lift e) hs
  short := by
    simp only [length]
    have pd := pn.polylog_trans (h.shallow.pull tendsto_top)
    exact (((IsPoly.const _).mul pd).add (.const 1)).mono
      (Eventually.of_forall fun _ => size_pow ..)
  product := by
    intro ι' D p e u t hu ht
    simp only [word, ← List.map_take, effect_map, raw]
    exact Ready.runs_prefix_nat _ h (hn.lift e) (e.poly pn) (hi.lift e) (.const _)
      (runs_input _ _ _ (hv.lift e) hu) ht

theorem family_word (h : Uniform F) (C : Ctx ι) :
    Family C (fun a => r.word q g (F (C.n a)) (C.inp a)) where
  easy e _ hi := easy_word r q g h (Runs.n.lift e) (e.poly .self) e.inp hi
  length _ _ := by rw [length, length]

end Rule

/-! ### Extracting circuits and compiling -/

theorem circuit {X : Type} [Encode X] {r : ι → X → Prop}
    (hs : (C.fiber r).Small Prod.snd)
    {f : ι → X → ℕ} (hf : Access C f) :
    ∃ F : ℕ → Circuit, Uniform F ∧ ∀ᶠ a in C.l, ∀ x, r a x →
      (F (C.n a)).run (code (C.inp a, x)).testBit = (f a x).testBit := by
  have h := hf ((Ext.fiber C r).trans (Ext.more hs)) (Runs.extra (x := Prod.snd))
  rw [Runs, NC.Computes] at h
  obtain ⟨F, hF, ok⟩ := h
  exact ⟨F, hF, C.eventually_fiber.mp ok⟩

namespace Arrow
open Spell
variable {A : Type}

def Fits (k : ℕ) (u : Buf K) : Prop := ∀ j, (u j).size ≤ k

theorem small {k : ι → ℕ} (pk : C.Poly k) :
    (C.fiber (fun i => Fits (K := K) (k i))).Small Prod.snd := by
  obtain ⟨d, hd⟩ := (IsPoly.const (Nat.card (Slot K))).mul pk
  exact ⟨d, C.eventually_fiber.mpr (hd.mono fun _ hi _ hu =>
    (size_weavePi_le _ hu).trans hi)⟩

theorem OK.fits {a : Arrow K} {r : Rule K} {W : World K A}
    (h : a.OK r W) (q g) {x} (hx : W.Valid x) : Fits W.w (a.proj r q g x) := by
  intro j
  rw [proj, Rule.cut]
  split
  · exact h.size_src hx j
  · exact Nat.zero_le _

theorem OK.ordinary {a : Arrow K} {r : Rule K} {W : World K A}
    (h : a.OK r W) {q g} {F : Circuit} {v : ℕ}
    (hf : ∀ u, Fits W.w u →
      F.run (code (v, u)).testBit = (a.read q g u).testBit)
    (i : ℕ) : a.Ordinary r W q i g (r.word q g F v i) where
  result x hx := by
    rw [Rule.result]
    change (if F.run (code (v, a.proj r q g x)).testBit i then _ else _) = _
    rw [hf _ (h.fits q g hx), h.read q g hx]
    by_cases he : g = a.guard x
    · rw [ite_eq_left he, ite_eq_left he, signal]
      split
      · rfl
      · exact add_zero_eq.symm
    · rw [ite_eq_right he, ite_eq_right he, Nat.zero_testBit, add_zero_eq]
      rfl
  depends x y he t := by
    have eq : r.input q g v (a.src x) = r.input q g v (a.src y) :=
      congrArg (fun u : Buf K => code (v, u)) he
    rw [Rule.word, ← List.map_take, Rule.effect_map, Rule.effect_map, eq]

theorem Easy.compile {a : ι → Arrow K} {r : Rule K} {W : ι → World K A}
    (ha : Easy C a) (pw : C.Poly (fun i => (W i).w))
    (hok : ∀ᶠ i in C.l, (a i).OK r (W i)) (q : Slot K) :
    ∃ w : ι → ℕ → Spell K r.coin, Family C w ∧
      ∀ᶠ i in C.l, ∀ j, (a i).Computes r (W i) q j (w i j) := by
  choose F hF hw using (fun g => circuit (small pw) (ha.read q g))
  refine ⟨_, Family.secure (fun g => r.family_word q g (hF g) C), ?_⟩
  filter_upwards [hok, eventually_all.mpr hw] with i hi hg
  exact fun j => computes_secure (fun g => hi.ordinary (hg g) j) hi

end Arrow
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

/-!
## Compiling arrows

NC proofs for paths, physical gates, XOR, and the assembly into a path
writing a whole record (`Arrow.compile`). The final statements are tools
to build full stages.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC Filter

variable {K ℓ n : ℕ} {A ι ι' : Type} {C : Ctx ι} {D : Ctx ι'} {p : ι' → ι}

/-! ### Path complexity -/

namespace Path.Easy
variable [Finite A] {t u : ι → Path n A}

theorem append (ht : Easy C t) (hu : Easy C u) :
    Easy C (fun i => (t i).append (u i)) where
  len := ht.len.add hu.len
  short := ht.short.size_add hu.short
  pulse := by
    dsimp only [Path.append]
    nc [ht.len, ht.pulse, hu.pulse]
  snap := by
    simp only [Path.append, ite_apply]
    nc [ht.len, @ht.snap, @hu.snap]

theorem one {g : ι → Pulse n A} {f h : ι → View}
    (hg : Runs .nc C g) (hf : Access C f) (hh : Access C h) :
    Easy C (fun i => Path.one (g i) (f i) (h i)) where
  len := .const _
  short := by dsimp only [Path.one]; exact .const _
  pulse := fun _ _ _ e _ _ => hg.lift e
  snap := by
    simp only [Path.one, ite_apply]
    nc

theorem last (ht : Easy C t) : Access C (fun i => (t i).snap (t i).len) :=
  fun _ _ _ e _ hx => ht.snap e (ht.len.lift e) hx

@[local nc] theorem runs_inverse [Encode A] (b : A) {g : ι → Pulse n A}
    (hg : Runs .nc C g) : Runs .nc C (fun i => inverse b (g i)) := by
  unfold inverse
  nc

theorem back [Encode A] (ht : Easy C t) (b : A) :
    Easy C (fun i => (t i).back b) where
  len := ht.len
  short := ht.short
  pulse := by dsimp only [Path.back]; nc [ht.len, ht.pulse]
  snap := by dsimp only [Path.back]; nc [ht.len, @ht.snap]

theorem loop {k : ι → ℕ} (hk : Runs .nc C k) (pk : C.Poly k) {t : ι → ℕ → Path n A}
    (ht : ∀ {ι' : Type} {D : Ctx ι'} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      Easy D (fun a => t (p a) (i a))) :
    Easy C (fun a => Path.loop (k a) (t a)) := by
  have h0 := ht (.refl C) (.const 0)
  constructor
  · dsimp only [Path.loop]; nc [h0.len]
  · exact pk.size_polylog.size_mul h0.short
  · intro ι' D p e i hi
    dsimp only [Path.loop]
    exact (ht e (hi.div (h0.len.lift e))).pulse.eval (hi.mod (h0.len.lift e))
  · intro ι' D p e i x hi hx
    simp only [Path.loop, ite_apply]
    have hl := h0.len.lift e
    exact Runs.ite (by nc) ((ht e (hi.div hl)).snap (.refl _) (hi.mod hl) hx)
      ((ht e ((hk.lift e).sub (.const 1))).snap (.refl _) hl hx)

theorem stage (ht : Easy C t) {j} (hj : Runs .nc C j) :
    Stage.Easy C (fun i => (t i).stage (j i)) where
  prog := {
    index := (Index.range ht.len).map (fun e _ hx _ => ht.pulse e hx)
    short := by
      simpa only [Path.stage, Program.len, List.length_map, List.length_range] using ht.short }
  hit := hj
  snap e _ _ _ hx ha hi := ht.snap e hi (hx.pair ha)

theorem finish (ht : Easy C t) {g} (hg : Runs .nc C g) (hu : Easy C u) :
    Stage.Easy C (fun i => Path.finish (t i) (g i) (u i)) :=
  (ht.append ((one hg ht.last ht.last).append hu)).stage ht.len

end Path.Easy

/-! ### World complexity -/

variable {W : ι → World K A}

/-- Computational condition for the layout. -/
@[nc_pred]
public structure World.Easy (C : Ctx ι) (W : ι → World K A) : Prop where
  m : Runs .nc C (fun i => (W i).m)
  w : Runs .nc C (fun i => (W i).w)
  pm : C.Poly (fun i => (W i).m)
  pw : C.Poly (fun i => (W i).w)

@[local nc_forward] theorem World.Easy.lift (h : World.Easy C W) (e : Ext C D p) :
    World.Easy D (fun i => W (p i)) :=
  ⟨h.m.lift e, h.w.lift e, e.poly h.pm, e.poly h.pw⟩

attribute [local nc] World.Easy.m World.Easy.w World.Easy.pm World.Easy.pw

@[local nc] theorem runs_addr (h : World.Easy C W) {b j k} (hb : Runs .nc C b)
    (hj : Runs .nc C j) (hk : Runs .nc C k) :
    Runs .nc C (fun i => (W i).addr (b i) (j i) (k i)) := by
  unfold World.addr
  nc [(hb.pair hj.snd).finite (fun x => fieldIdx x.1 x.2)]

@[local nc] theorem runs_fieldBit (h : World.Easy C W)
    {u k} (hu : Runs .nc C u) (hk : Runs .nc C k) :
    Runs .nc C (fun i => (W i).fieldBit (u i) (k i)) := by
  unfold World.fieldBit
  nc

@[local nc] theorem runs_store (h : World.Easy C W)
    {u v} (hu : Runs .nc C u) (hv : Runs .nc C v) :
    Runs .nc C (fun i => (W i).store (u i) (v i : Bits ℓ)) := by
  unfold World.store World.pack
  nc [hv.finite Nat.ofBits]

@[local nc] theorem runs_pins (h : World.Easy C W) {b j k} (hb : Runs .nc C b)
    (hj : Runs .nc C j) (hk : Runs .nc C k) :
    Runs .nc C (fun i => (W i).pins ℓ (b i) (j i) (k i)) := by
  apply Runs.pi
  intro t
  cases t using Fin.cases
  · simp only [World.pins_zero]; nc
  · simp only [World.pins_succ]; nc

variable [Finite A] [Encode A]

@[local nc] theorem runs_joint (h : World.Easy C W) (blank : A)
    {b j k} {g : ι → Equiv.Perm (Bits (ℓ + 1))} (hb : Runs .nc C b)
    (hj : Runs .nc C j) (hk : Runs .nc C k) (hg : Runs .nc C g) :
    Runs .nc C (fun i => (W i).joint blank (b i) (j i) (k i) (g i)) := by
  unfold World.joint
  nc [hg.finite (fun g => (g : _ → _))]

theorem runs_display (h : World.Easy C W) (blank : A) (b j) :
    Runs .nc C (fun i => (W i).display ℓ blank b j) := by
  unfold World.display
  nc

/-! ### Writing a slot -/

variable {a : ι → Arrow K} {r : Rule K}

namespace Desk
variable (d : Desk ℓ r A)

omit [Finite A] [Encode A] in
@[local nc] theorem runs_saved (h : World.Easy C W)
    {j : ι → ℕ} {x : ι → Input} {v}
    (hj : Runs .nc C j)
    (hs : Runs .nc C (fun i => (a i).src (x i)))
    (ht : Runs .nc C (fun i => (a i).tgt (x i)))
    (hv : Runs .nc C v) :
    Runs .nc C (fun i => d.saved (W i) (a i) (j i) (x i) (v i)) := by
  unfold saved progress both low
  nc [hv.finite d.codec.scratch]

omit [Finite A] [Encode A] in
@[local nc] theorem runs_moveGate {ok f} (ho : Runs .nc C ok) (hf : Runs .nc C f) :
    Runs .nc C (fun i => d.moveGate (ok i) (f i)) :=
  (ho.pair hf).finite (fun p => d.moveGate p.1 p.2)

@[local nc] theorem runs_move (h : World.Easy C W) {s} (hs : Runs .nc C s) :
    Runs .nc C (fun i => d.move (W i) (s i)) := by
  unfold move
  nc

theorem runs_toggle (h : World.Easy C W) {j} (hj : Runs .nc C j) :
    Runs .nc C (fun i => d.toggle (W i) (j i)) := by
  unfold toggle
  nc

variable (h : World.Easy C W) (ha : Arrow.Easy C a)
include h ha

theorem easy_run {j w} (hj : Runs .nc C j) (hw : Spell.Easy C w) :
    Path.Easy C (fun i => d.run (W i) (a i) (j i) (w i)) where
  len := hw.index.length
  short := hw.short
  pulse := by
    intro ι' D p e t ht
    exact d.runs_move (h.lift e) ((hw.index.query e ht).getD (.const _))
  snap := by
    intro ι' D p e t x ht hx
    have hs := ha.src e hx
    exact d.runs_saved (h.lift e) (hj.lift e) hs (ha.tgt e hx)
      ((hw.product e hs ht).finite (fun g => g 0))

theorem easy_cycle {j w} (hj : Runs .nc C j) (hw : Spell.Easy C w) :
    Path.Easy C (fun i => d.cycle (W i) (a i) (j i) (w i)) := by
  have ht := d.easy_run h ha hj hw
  have hu := d.easy_run h ha hj.succ hw
  exact (ht.append (.one (d.runs_toggle h hj) ht.last hu.last)).append (hu.back _)

theorem easy_write {w} (hw : Spell.Family C w) :
    Path.Easy C (fun i => d.write (W i) (a i) (w i)) := by
  apply Path.Easy.loop h.w h.pw
  intro ι' D p e j hj
  have ha' : Arrow.Easy D (fun i => a (p i)) :=
    ⟨ha.src.lift e, ha.tgt.lift e, fun q g => (ha.read q g).lift e⟩
  exact d.easy_cycle (h.lift e) ha' hj (hw.easy e hj)

end Desk

/-! ### Composition, stage assembly -/

variable {blank : A} {f g h : ι → View}

/-- Conditions for compilation. -/
public structure World.Ready (C : Ctx ι) (W : ι → World K A) (ℓ : ℕ) : Prop where
  easy : World.Easy C W
  pos : 0 < K
  arity : Mask.arity A ≤ ℓ + 1
  room : ∀ᶠ i in C.l, (W i).Room ℓ

omit [Finite A] [Encode A] in
theorem World.Ready.scratch (R : World.Ready C W ℓ) : 5 ≤ ℓ :=
  Nat.le_of_succ_le_succ ((by decide : 6 ≤ 12).trans ((le_max_left ..).trans R.arity))

omit [Encode A] in
public theorem Reach.trans (h₁ : Reach C n W blank f g) (h₂ : Reach C n W blank g h) :
    Reach C n W blank f h := by
  obtain ⟨_, et, ht⟩ := h₁
  obtain ⟨_, eu, hu⟩ := h₂
  exact ⟨_, et.append eu, (ht.and hu).mono fun _ p => p.1.append p.2⟩

public theorem Reach.symm (h₁ : Reach C n W blank f g) : Reach C n W blank g f := by
  obtain ⟨_, et, ht⟩ := h₁
  exact ⟨_, et.back _, ht.mono fun _ ht => ht.back⟩

/-- Build a complete stage when a joint has the right command
(the other nodes needn't have it). -/
public theorem stage (R : World.Ready C W ℓ)
    (side : Bool) (v : ι → Input → Buf K)
    (ht : Reach C (ℓ + 1) W blank f (fun i x => (W i).frame side (v i x)))
    (hu : Reach C (ℓ + 1) W blank (fun i x => (W i).frame side (v i x)) g)
    (hv : ∀ᶠ i in C.l, ∀ x, (W i).Valid x → ∀ j,
      v i x (j, .cmd) = label ((W i).call blank x)) :
    ∃ S : ι → Stage (ℓ + 1) A, Stage.Easy C S ∧
      ∀ᶠ i in C.l, Path.Correct (S i) (W i) blank (f i) (g i) := by
  let j : Fin K := ⟨0, R.pos⟩
  obtain ⟨_, et, ht⟩ := ht
  obtain ⟨_, eu, hu⟩ := hu
  refine ⟨_, et.finish (runs_display R.easy blank side j) eu, ?_⟩
  filter_upwards [R.room, ht, hu, hv] with i room hti hui hvi
  exact Path.correct_finish hti
    (room.display_step R.arity blank side j _ _ (fun x hx => hvi x hx j)) hui

/-! ### Compiling an arrow -/

/-- Hypotheses on an arrow family. -/
public structure Arrow.Ready (C : Ctx ι) (W : ι → World K A)
    (r : Rule K) (a : ι → Arrow K) : Prop where
  easy : Arrow.Easy C a
  ok : ∀ᶠ i in C.l, (a i).OK r (W i)

/-- Write all of the target using the source. -/
public theorem Arrow.compile (R : World.Ready C W ℓ) (ha : Arrow.Ready C W r a)
    (blank : A) (side : Bool) :
    Reach C (ℓ + 1) W blank
      (fun i x => (W i).frame side ((a i).src x))
      (fun i x => (W i).pack (both side ((a i).src x) ((a i).tgt x)) 0) := by
  let pauseAt (s) := fun i x => pause (W i) (a i) side s x
  have go (s) (q : Slot K) (hq : q ∉ s) :
      Reach C (ℓ + 1) W blank (pauseAt s) (pauseAt (insert q s)) := by
    obtain ⟨codec⟩ := Codec.nonempty R.scratch r.coin
    let d : Desk ℓ r A := ⟨blank, side, s, q, codec⟩
    obtain ⟨w, ew, hw⟩ := ha.easy.compile R.easy.pw ha.ok q
    refine ⟨_, d.easy_write R.easy ha.easy ew, ?_⟩
    filter_upwards [ha.ok, R.room, hw] with i hi room hwi
    exact d.silent_write hi room hq hwi (ew.length i)
  have all (s) : s = ∅ ∨ Reach C (ℓ + 1) W blank (pauseAt ∅) (pauseAt s) := by
    induction s using Finset.induction_on with
    | empty => exact .inl rfl
    | insert q s h ih =>
      right
      rcases ih with rfl | ih
      · exact go ∅ q h
      · exact ih.trans (go s q h)
  have : Nonempty (Slot K) := ⟨⟨⟨0, R.pos⟩, .cmd⟩⟩
  simpa only [pauseAt, pause, Finset.notMem_empty, Finset.mem_univ, ↓reduceIte] using!
    (all Finset.univ).resolve_left Finset.univ_nonempty.ne_empty

/-- Compile both directions of an edge. Write, then erase. -/
public theorem edge (R : World.Ready C W ℓ) (ha : Arrow.Ready C W r a)
    {a' r'} (ha' : Arrow.Ready C W r' a')
    (hs : ∀ i, (a' i).src = (a i).tgt)
    (ht : ∀ i, (a' i).tgt = (a i).src)
    (blank : A) (side : Bool) :
    Reach C (ℓ + 1) W blank
      (fun i x => (W i).frame side ((a i).src x))
      (fun i x => (W i).frame (!side) ((a i).tgt x)) := by
  apply (Arrow.compile R ha blank side).trans
  have h := (Arrow.compile R ha' blank (!side)).symm
  simpa only [hs, ht, ← both_swap] using h

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
