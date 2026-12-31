module

public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Algorithms for reversible circuits

## Computing with reversible gates and circuits

Computation with reversible gates. Addresses need not be polynomial,
except the target when computing gate action on the whole memory. -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

open Filter NC

variable {α β : Type*} {C : Ctx α} {m : NC.Mode}
variable {s i j k : α → ℕ} {b : α → Bool}

@[nc] theorem runs_toggle (hs : Runs m C s) (hi : Runs m C i) (hb : Runs m C b)
    (poly : C.Poly i) :
    Runs m C (fun a => toggle (s a) (i a) (b a)) :=
  hb.cond (hs.xor (hi.two_pow poly)) hs

namespace Wire

variable {w : α → Wire}

@[nc] theorem runs_number (hw : Runs m C w) :
    Runs m C (fun a => (w a).number) := hw

@[nc] theorem runs_const (hb : Runs m C b) :
    Runs m C (fun a => const (b a)) :=
  hb.bool_toNat

@[nc] theorem runs_bit (hi : Runs m C i) :
    Runs m C (fun a => bit (i a)) :=
  hi.add (Runs.const 2)

theorem number_ofNumber (n : ℕ) : (ofNumber n).number = n := by
  rcases n with _ | _ | n <;> rfl

@[nc] theorem runs_ofNumber (hi : Runs m C i) :
    Runs m C (fun a => ofNumber (i a)) :=
  hi.congr (Eventually.of_forall fun _ => (number_ofNumber _).symm)

theorem split (w : Wire) :
    (if w.number < 2 then const (w.number == 1) else bit (w.number - 2)) = w := by
  rcases w with ⟨_ | _⟩ | i
  · rfl
  · rfl
  · simp [number]

theorem runs_elim [Encode β] (f : α → Wire → β) (hw : Runs m C w)
    (hc : ∀ {b}, Runs m C b → Runs m C (fun a => f a (const (b a))))
    (hb : ∀ {i}, Runs m C i → Runs m C (fun a => f a (bit (i a)))) :
    Runs m C (fun a => f a (w a)) := by
  have hn := runs_number hw
  refine ((hn.lt (Runs.const 2)).ite (hc (hn.beq (Runs.const 1)))
    (hb (hn.sub (Runs.const 2)))).congr ?_
  exact Eventually.of_forall fun a =>
    (apply_ite (f a) _ _ _).symm.trans (congrArg (f a) (split _))

theorem runs_cases [Encode β] {x : α → β} (hw : Runs m C w)
    (hc : ∀ {b}, Runs m C b → Runs m (C.on {a | w a = const (b a)}) x)
    (hb : ∀ {i}, Runs m C i → Runs m (C.on {a | w a = bit (i a)}) x) :
    Runs m C x := by
  have hn := runs_number hw
  apply (hn.lt (Runs.const 2)).cases
  · refine (hc (hn.beq (Runs.const 1))).lift ((Ext.on C _).of_on ?_)
    exact C.mem_on.mono fun _ hi => (split _).symm.trans (ite_eq_left hi)
  · refine (hb (hn.sub (Runs.const 2))).lift ((Ext.on C _).of_on ?_)
    exact C.mem_on.mono fun _ hi => (split _).symm.trans (ite_eq_right hi)

@[nc] theorem runs_read (hw : Runs m C w) (hs : Runs m C s) :
    Runs m C (fun a => (w a).read (s a)) :=
  runs_elim (fun a w => w.read (s a)) hw (fun h => h) (fun h => hs.testBit h)

@[nc] theorem runs_Fits (hw : Runs m C w) (hi : Runs m C i) :
    Runs m C (fun a => (w a).Fits (i a)) :=
  runs_elim (fun a w => w.Fits (i a)) hw (fun _ => Runs.const True) (fun h => h.lt hi)

end Wire

namespace Gate

variable {g : α → Gate}

@[nc] theorem runs_tuple (hg : Runs m C g) :
    Runs m C (fun a => (g a).tuple) := hg

@[nc] theorem runs_mk {x y : α → Wire} (hi : Runs m C i) (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => mk (i a) (x a) (y a)) :=
  hi.pair (hx.pair hy)

@[nc] theorem runs_target (hg : Runs m C g) :
    Runs m C (fun a => (g a).target) := (runs_tuple hg).fst

@[nc] theorem runs_x (hg : Runs m C g) :
    Runs m C (fun a => (g a).x) := (runs_tuple hg).snd.fst

@[nc] theorem runs_y (hg : Runs m C g) :
    Runs m C (fun a => (g a).y) := (runs_tuple hg).snd.snd

@[nc] theorem runs_not (hi : Runs m C i) :
    Runs m C (fun a => not (i a)) := by
  unfold not; nc

@[nc] theorem runs_xor (hi : Runs m C i) (hj : Runs m C j) :
    Runs m C (fun a => xor (i a) (j a)) := by
  unfold xor; nc

@[nc] theorem runs_and (hi : Runs m C i) (hj : Runs m C j) (hk : Runs m C k) :
    Runs m C (fun a => and (i a) (j a) (k a)) := by
  unfold and; nc

@[nc] theorem runs_Fits (hg : Runs m C g) (hi : Runs m C i) :
    Runs m C (fun a => (g a).Fits (i a)) :=
  ((runs_target hg).lt hi).and
    ((Wire.runs_Fits (runs_x hg) hi).and (Wire.runs_Fits (runs_y hg) hi))

@[nc] theorem runs_ctrl (hg : Runs m C g) (hs : Runs m C s) :
    Runs m C (fun a => (g a).ctrl (s a)) := by
  unfold ctrl; nc

@[nc] theorem runs_act (hg : Runs m C g) (hs : Runs m C s)
    (poly : C.Poly (fun a => (g a).target)) :
    Runs m C (fun a => (g a).act (s a)) := by
  unfold act; nc

end Gate

end OAI.MathematicalPhysics.NewtonianGravity.Rev

/-! Uniform access to gates in a reversible circuit. -/

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Index

open Filter

variable {α : Type*} {C : Ctx α} {m : Mode} {c : α → Rev.Circuit}

@[nc] theorem gate (hc : Index m C c) {i} (hi : Runs .nc C i) :
    Runs m C (fun a => (c a).gate (i a)) :=
  (hc.getElem? hi).getD (Runs.const _)

theorem gate_of_nc (hc : Index .nc C c) {i} (hi : Runs m C i) :
    Runs m C (fun a => (c a).gate (i a)) :=
  (hc.query_of_nc (Ext.refl C) hi).getD (Runs.const _)

theorem each_gate (hc : Index m C c) :
    Each m C (fun a => (c a).length) (fun a => (c a).gate) :=
  fun e _ hi _ => (hc.lift e).gate hi

theorem of_gate (hl : Runs .nc C (fun a => (c a).length))
    (hg : Each m C (fun a => (c a).length) (fun a => (c a).gate)) :
    Index m C c :=
  of_each hl fun e _ hi hil =>
    (hg e hi hil).mk_some.congr (hil.mono fun _ h => by
      dsimp only; rw [Rev.Circuit.gate, List.getElem?_eq_getElem h]; rfl)

@[nc] theorem circuit_make {len} (hl : Runs .nc C len) {g} (hg : Each m C len g) :
    Index m C (fun a => Rev.Circuit.make (len a) (g a)) := by
  apply of_gate
  · simpa only [Rev.Circuit.length_make]
  · simp only [Rev.Circuit.length_make]
    exact hg.congr (Eventually.of_forall fun _ _ h => (Rev.Circuit.gate_make h _).symm)

end OAI.MathematicalPhysics.NewtonianGravity.NC.Index

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

open Filter NC Cascade

variable {α : Type*} {C : Ctx α} {m : NC.Mode}

@[nc] theorem index_mcx {n t : α → ℕ} {r : α → ℕ → ℕ} {lit : α → ℕ → Lit}
    (hn : Runs .nc C n) (ht : Runs m C t)
    (hr : Each m C (fun a => n a + 1) r) (hl : Each m C n lit) :
    Index m C (fun a => mcx (n a) (t a) (r a) (lit a)) := by
  have edgesIndex {xs} (hx : Index .nc C xs) (hb : ∀ a, ∀ i ∈ xs a, i < n a) :
      Index m C (fun a => edges (r a) (lit a) (xs a)) := by
    refine hx.flatMap (Runs.const 2) (Eventually.of_forall fun _ _ _ => rfl)
      (fun {δ D p} e {i} hi hm => ?_)
    have h : ∀ᶠ a in D.l, i a < n (p a) :=
      Eventually.of_forall fun a => hb _ _ (hm a)
    have h₁ := hr e hi (h.mono fun _ => Nat.lt_succ_of_lt)
    have h₂ := hr e (hi.add (Runs.const 1)) (h.mono fun _ => Nat.succ_lt_succ)
    have h₃ := hl e hi h
    unfold link
    nc
  have hz := hr.get_nc (Runs.const 0) (Eventually.of_forall fun _ => Nat.zero_lt_succ _)
  have hc : Index m C (fun a => cascade (n a) (r a) (lit a)) :=
    ((edgesIndex (Index.range hn).reverse (by simp)).append
      (Index.singleton (Gate.runs_not hz))).append (edgesIndex (Index.range hn) (by simp))
  have hlast := hr.get_nc hn (Eventually.of_forall fun _ => Nat.lt_succ_self _)
  unfold mcx
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Rev

end

/-!
## Bounded gates (§T)

Using Toffoli gates (constants allowed) in the expanded circuit format
doesn't restrict the reversible gate basis. For **fixed arity** all
permutations controlled by values of a bounded number of bits have fixed
circuit templates. We allow ourselves to borrow a bounded number of other
mutable bits: thus no parity obstruction, and suitable for grid widths
tending to infinity. These bits may be dirty and are restored.

First a transposition between hypercube neighbors conditional on one
pattern of controls, then use generation of permutations by such swaps.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Bounded

open Equiv

variable {k t : ℕ}

abbrev Word (n : ℕ) := Fin n → Bool

/-- Function table for a gate on k bits with t control inputs. -/
abbrev Table (k t : ℕ) := Word t → Perm (Word k)

structure Layout (k t : ℕ) where
  addr : Fin k → ℕ
  ctrl : Fin t → Wire
  scratch : ℕ → ℕ

namespace Layout

variable (f : Layout k t)

def read (s : ℕ) : Word k := fun i => s.testBit (f.addr i)
def input (s : ℕ) : Word t := fun i => (f.ctrl i).read s

structure OK : Prop where
  inj : Function.Injective f.addr
  borrowed : Set.InjOn f.scratch (Set.Iic (k + t))
  other : ∀ i ≤ k + t, ∀ j, f.scratch i ≠ f.addr j
  ctrl : ∀ i, (f.ctrl i).On (Set.range f.addr ∪ f.scratch '' Set.Iic (k + t))ᶜ

structure On (dst src : Set ℕ) : Prop where
  addr (i) : f.addr i ∈ dst ∩ src
  scratch (i) : i ≤ k + t → f.scratch i ∈ dst ∩ src
  ctrl (i) : (f.ctrl i).On src

/-- Correct implementation, with all other bits restored. -/
structure Implements (c : Circuit) (g : Table k t) : Prop where
  output (s) : f.read (c.run s) = (g (f.input s)) (f.read s)
  rest (s i) : i ∉ Set.range f.addr → (c.run s).testBit i = s.testBit i

variable {f} {g h : Table k t} {c c' : Circuit}

theorem Implements.input (hc : f.Implements c g) (hf : f.OK) (s) :
    f.input (c.run s) = f.input s := by
  funext i
  have hi := hf.ctrl i
  unfold Layout.input
  generalize f.ctrl i = w at *
  cases w with
  | const => rfl
  | bit j => exact hc.rest s j (fun hj => hi (Or.inl hj))

theorem Implements.append (hc : f.Implements c g) (hc' : f.Implements c' h) (hf : f.OK) :
    f.Implements (c ++ c') (h * g) where
  output s := by
    rw [Circuit.run_append, hc'.output, hc.input hf, hc.output]
    rfl
  rest s i hi := by rw [Circuit.run_append, hc'.rest _ i hi, hc.rest _ i hi]

end Layout

/-- Pattern condition: all controls match and all data bits other than the
target match. -/
structure Pattern (k t : ℕ) where
  input : Word t
  target : Fin k
  data : Word k

variable (f : Layout k t)

def literals (p : Pattern k t) (i : ℕ) : Lit :=
  if h : i < k then
    if (⟨i, h⟩ : Fin k) = p.target then (.const true, true)
    else (.bit (f.addr ⟨i, h⟩), p.data ⟨i, h⟩)
  else if h : i - k < t then (f.ctrl ⟨_, h⟩, p.input ⟨_, h⟩)
  else (.const true, true)

def step (p : Pattern k t) : Circuit :=
  mcx (k + t) (f.addr p.target) f.scratch (literals f p)

theorem step_on {D S} (hf : f.On D S) (p) : (step f p).On D S := by
  refine mcx_on (hf.addr _).1 hf.scratch (fun i _ => ?_)
  unfold literals
  split
  · split
    · trivial
    · exact (hf.addr _).2
  · split
    · exact hf.ctrl _
    · trivial

theorem run_step (hf : f.OK) (p) (s) :
    (step f p).run s =
      toggle s (f.addr p.target) (matchAll (k + t) (literals f p) s) := by
  refine run_mcx hf.borrowed (fun i hi => hf.other i hi p.target) (fun i _ => ?_) s
  unfold literals
  split
  · split
    · trivial
    · rename_i h
      rintro (he | ⟨j, hj, he⟩)
      · exact h (hf.inj he)
      · exact hf.other _ hj _ he
  · split
    · apply (hf.ctrl _).mono
      exact Set.compl_subset_compl.mpr (Set.insert_subset
        (Or.inl ⟨_, rfl⟩) Set.subset_union_right)
    · trivial

theorem match_literals (p) (s) :
    matchAll (k + t) (literals f p) s ↔
      f.input s = p.input ∧ ∀ i ≠ p.target, f.read s i = p.data i := by
  rw [matchAll_eq_true]
  constructor
  · intro h
    constructor
    · funext j
      have hj := h (k + j.val) (by omega)
      simpa [literals, Layout.input, j.isLt] using hj
    intro i hi
    simpa [literals, Layout.read, i.isLt, hi, Wire.read] using h i.val (by omega)
  rintro ⟨h₁, h₂⟩ i _
  unfold literals
  split
  · split
    · rfl
    · exact h₂ _ ‹_›
  · split
    · exact congrFun h₁ _
    · rfl

def guard (x : Word t) (π : Perm (Word k)) : Table k t :=
  fun y => if y = x then π else 1

theorem step_implements (hf : f.OK) (x : Word t) {a b : Word k} {i : Fin k}
    (eq : ∀ j ≠ i, a j = b j) (ne : a i ≠ b i) :
    f.Implements (step f ⟨x, i, a⟩) (guard x (swap a b)) where
  rest s j hj := by
    rw [run_step f hf]
    exact testBit_toggle_of_ne (fun he => hj ⟨i, he.symm⟩) _ _
  output s := by
    rw [run_step f hf]
    have match_iff : matchAll (k + t) (literals f ⟨x, i, a⟩) s ↔
        f.input s = x ∧ ∀ j ≠ i, f.read s j = a j := match_literals ..
    cases h : matchAll (k + t) (literals f ⟨x, i, a⟩) s
    · rw [toggle_false, guard]
      split
      · rename_i hinput
        rw [Equiv.swap_apply_def]
        rw [h] at match_iff
        split
        · rename_i hr
          have := match_iff.mpr ⟨hinput, fun j _ => congrFun hr j⟩
          contradiction
        split
        · rename_i hr
          have := match_iff.mpr ⟨hinput, fun j hj => (congrFun hr j).trans (eq j hj).symm⟩
          contradiction
        · rfl
      · rfl
    · obtain ⟨hin, hoff⟩ := match_iff.mp h
      rw [guard, ite_eq_left hin]
      let y := f.read (toggle s (f.addr i) true)
      change y = _
      have yoff j (hj : j ≠ i) : y j = a j :=
        (testBit_toggle_of_ne (fun he => hj (hf.inj he)) _ _).trans (hoff j hj)
      have yi : y i ≠ f.read s i := by simp [y, Layout.read]
      have ext {u v : Word k} (hu : ∀ j ≠ i, u j = a j)
          (hv : ∀ j ≠ i, a j = v j) (hi : u i = v i) : u = v := by
        funext j
        by_cases hj : j = i
        · exact hj ▸ hi
        · exact (hu _ hj).trans (hv _ hj)
      have ends : ∀ p q r s : Bool, p ≠ q → s ≠ r →
          (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by decide
      rcases ends _ _ _ _ ne yi with ⟨hai, hbi⟩ | ⟨hbi, hai⟩
      · rw [ext hoff (fun _ _ => rfl) hai, swap_apply_left]
        exact ext yoff eq hbi
      · rw [ext hoff eq hbi, swap_apply_right]
        exact ext yoff (fun _ _ => rfl) hai

def Feasible (g : Table k t) : Prop :=
  ∃ ps : List (Pattern k t), ∀ f : Layout k t, f.OK → f.Implements (ps.flatMap (step f)) g

theorem Feasible.one : Feasible (1 : Table k t) :=
  ⟨[], fun _ _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩

theorem Feasible.mul {g h : Table k t} (hg : Feasible g) (hh : Feasible h) :
    Feasible (g * h) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  refine ⟨q ++ p, fun f hf => ?_⟩
  rw [List.flatMap_append]
  exact (hq f hf).append (hp f hf) hf

private def monoid (k : ℕ) (x : Word t) : Submonoid (Perm (Word k)) where
  carrier := {π | Feasible (guard x π)}
  one_mem' := by
    change Feasible (guard x _)
    rw [show guard x (1 : Perm (Word k)) = 1 from funext fun _ => by simp [guard]]
    exact .one
  mul_mem' {π σ} hπ hσ := by
    change Feasible (guard x _)
    have e : guard x (π * σ) = guard x π * guard x σ := by
      funext y
      simp only [guard, Pi.mul_apply]
      split <;> simp
    rw [e]
    exact Feasible.mul hπ hσ

private theorem adjacent (x : Word t) {a b : Word k} {i : Fin k}
    (eq : ∀ j ≠ i, a j = b j) : swap a b ∈ monoid k x := by
  by_cases hi : a i = b i
  · have : a = b := by
      funext j
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact eq _ hj
    rw [this, swap_self]
    exact (monoid k x).one_mem
  refine ⟨[⟨x, i, a⟩], fun f hf => ?_⟩
  simpa using step_implements f hf x eq hi

theorem Feasible.guard (x : Word t) (π : Perm (Word k)) : Feasible (guard x π) := by
  have swaps (s : Finset (Fin k)) (a b : Word k)
      (h : ∀ j ∉ s, a j = b j) : swap a b ∈ monoid k x := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      rw [show a = b from funext (fun j => h j (by simp)), swap_self]
      exact (monoid k x).one_mem
    | @insert i s _ ih =>
      let c := Function.update a i (b i)
      have ac : swap a c ∈ monoid k x := adjacent x (i := i) fun j hj => by simp [c, hj]
      refine SubmonoidClass.swap_mem_trans _ ac (ih c (fun j hj => ?_))
      by_cases e : j = i
      · simp [c, e]
      · simpa [c, e] using h j (by simp [e, hj])
  change π ∈ monoid k x
  induction π using Perm.swap_induction_on with
  | one => exact (monoid k x).one_mem
  | swap_mul π a b _ ih =>
    exact (monoid k x).mul_mem (swaps Finset.univ a b (by simp)) ih

theorem feasible (g : Table k t) : Feasible g := by
  let on (s : Finset (Word t)) : Table k t := fun x => if x ∈ s then g x else 1
  have aux (s) : Feasible (on s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show on ∅ = 1 from funext fun _ => by simp [on]]
      exact .one
    | @insert x s hx ih =>
      have e : on (insert x s) = guard x (g x) * on s := by
        funext y
        by_cases h : y = x <;> simp [on, guard, h, hx]
      rw [e]
      exact (Feasible.guard ..).mul ih
  rw [← show on Finset.univ = g from funext fun _ => by simp [on]]
  exact aux _

/-- Pick one recipe for each table. -/
def recipe (g : Table k t) : List (Pattern k t) := (feasible g).choose

theorem recipe_spec (g) (hf : f.OK) : f.Implements ((recipe g).flatMap (step f)) g :=
  (feasible g).choose_spec f hf

/-- Cost in Toffoli gates before padding. -/
def cost (g : Table k t) : ℕ := (recipe g).length * (8 * (k + t) + 4)

theorem bound_exists (k t : ℕ) : ∃ n : ℕ, ∀ g : Table k t, cost g ≤ n :=
  ⟨Finset.univ.sup cost, fun g => Finset.le_sup (f := cost) (Finset.mem_univ g)⟩

/-- Uniform cost. -/
def bound (k t : ℕ) := (bound_exists k t).choose

def idle : Gate := ⟨f.scratch 0, .const false, .const false⟩

/-- Compile a bounded gate into a fixed-length sequence of Toffoli gates. -/
def compile (g : Table k t) : Circuit :=
  (recipe g).flatMap (step f) ++ List.replicate (bound k t - cost g) (idle f)

theorem compile_on (g) {D S} (hf : f.On D S) : (compile f g).On D S := by
  refine (Circuit.On.flatMap (fun p _ => step_on f hf p)).append ?_
  intro x hx
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
  exact ⟨(hf.scratch _ (Nat.zero_le _)).1, trivial, trivial⟩

private theorem raw_length (ps : List (Pattern k t)) :
    (ps.flatMap (step f)).length = ps.length * (8 * (k + t) + 4) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul ps.length]
    rw [step, length_mcx, Nat.add_comm]

@[simp] theorem length_compile (g) : (compile f g).length = bound k t := by
  rw [compile, List.length_append, raw_length, List.length_replicate]
  exact Nat.add_sub_of_le ((bound_exists k t).choose_spec g)

theorem compile_implements (g) (hf : f.OK) : f.Implements (compile f g) g := by
  have idles n s : Circuit.run (List.replicate n (idle f)) s = s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Circuit.run_cons]
      exact ih
  constructor
  · intro s
    rw [compile, Circuit.run_append, idles]
    exact (recipe_spec f g hf).output _
  · intro s i hi
    rw [compile, Circuit.run_append, idles]
    exact (recipe_spec f g hf).rest _ i hi

end OAI.MathematicalPhysics.NewtonianGravity.Rev.Bounded

end
end

/-! Uniformity of the bounded-gate conversion. All finite-table choices
here are fixed, not input-length-dependent advice. -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Bounded

open Filter NC

variable {α : Type*} {m : NC.Mode} {C : Ctx α} {k t : ℕ}

private theorem each_fixed {β : Type*} [Encode β] {n : ℕ} {f : α → ℕ → β}
    (h : ∀ i < n, Runs m C (fun a => f a i)) :
    Each m C (fun _ => n) f := by
  intro δ D p e i hi hil
  refine Runs.cover (fun j : Fin n => hi.up.eq (Runs.const j.val))
    (hil.mono fun _ h => ⟨⟨_, h⟩, rfl⟩) (fun j => ?_)
  exact (((h j.val j.isLt).lift e).on _).congr
    (D.mem_on.mono fun _ h => congrArg _ h.symm)

variable {f : α → Layout k t}

theorem index_step
    (ha : ∀ i, Runs m C (fun a => (f a).addr i))
    (hc : ∀ i, Runs m C (fun a => (f a).ctrl i))
    (hs : ∀ i ≤ k + t, Runs m C (fun a => (f a).scratch i))
    (p : Pattern k t) :
    Index m C (fun a => step (f a) p) := by
  unfold step
  apply index_mcx (Runs.const _) (ha _)
  · apply each_fixed
    exact fun i hi => hs i (Nat.le_of_lt_succ hi)
  apply each_fixed
  intro i _
  unfold literals
  split
  · split <;> nc
  · split <;> nc

theorem runs_compile_fixed
    (ha : ∀ i, Runs m C (fun a => (f a).addr i))
    (hc : ∀ i, Runs m C (fun a => (f a).ctrl i))
    (hs : ∀ i ≤ k + t, Runs m C (fun a => (f a).scratch i))
    (g : Table k t) :
    Runs m C (fun a => compile (f a) g) := by
  have steps (ps) : Index m C (fun a => List.flatMap (step (f a)) ps) := by
    induction ps with
    | nil => exact Index.const []
    | cons p ps ih =>
      simp only [List.flatMap_cons]
      exact (index_step ha hc hs p).append ih
  have idx : Index m C (fun a => compile (f a) g) :=
    (steps _).append (Index.replicate (Runs.const _)
      (Gate.runs_mk (hs _ (Nat.zero_le _)) (Runs.const _) (Runs.const _)))
  exact idx.runs (by simp only [length_compile]; exact IsPoly.const _)

theorem runs_compile {g : α → Table k t}
    (ha : ∀ i, Runs m C (fun a => (f a).addr i))
    (hc : ∀ i, Runs m C (fun a => (f a).ctrl i))
    (hs : ∀ i ≤ k + t, Runs m C (fun a => (f a).scratch i))
    (hg : ∀ t, Runs m C (fun a => g a = t)) :
    Runs m C (fun a => compile (f a) (g a)) :=
  Runs.cover hg (Eventually.of_forall fun _ => ⟨_, rfl⟩) fun t =>
    ((runs_compile_fixed ha hc hs t).on _).congr
      (C.mem_on.mono fun _ h => congrArg _ h.symm)

end OAI.MathematicalPhysics.NewtonianGravity.Rev.Bounded
