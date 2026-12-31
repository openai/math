module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Data.Fintype.Order
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# Indexing into Barrington programs

For uniform circuits, the compiled word has NC indexed access
(see `index_compile`). When the group is finite, we also show that the
product of any prefix can be computed in NC.

Both algorithms follow a path down the expansion tree, so they need only
depth-many (polylog) iterations on small states, despite the potentially
quasi-polynomial word length.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington.Ready

/-! ## The path algorithm

The digit of the cursor dictates the next child; there are no recursive
calls needed at the older siblings even for prefix evaluation. Indeed,
the product from any such complete child is determined by a query to
the circuit at an intermediate layer (also NC, as shown below).
-/

variable {A G : Type*} [Group G] {v : A → G} (h : Ready v)
variable (c : Circuit)

def cap (s : Option ℕ × A) : Option ℕ × A :=
  (s.1.map (min c.width), s.2)

variable [Finite A]

theorem word_cap (d : ℕ) (s : Option ℕ × A) :
    h.word c d (cap c s) = h.word c d s := by
  rcases s with ⟨_ | j, a⟩
  · rfl
  change h.word c d (some (min c.width j), a) = _
  rcases lt_or_ge j c.width with hj | hj
  · rw [min_eq_right hj.le]
  rw [min_eq_left hj]
  cases d with
  | zero => simp only [word, leaf, Option.elim_some, ite_eq_right (lt_irrefl _), ite_eq_right hj.not_gt]
  | succ d =>
    simp only [word, children, raw, Option.elim_some, ite_eq_right (lt_irrefl _), ite_eq_right hj.not_gt]

/-- Digit of a cursor, in radix equal to the expansion factor. -/
def digit (i d : ℕ) : ℕ := (i % h.factor ^ (d + 1)) / h.factor ^ d

theorem digit_lt (i d : ℕ) : h.digit i d < h.factor :=
  Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.mod_lt _ (pow_pos h.factor_pos _))

variable (x : ℕ → Bool)

def next (i d : ℕ) (s : Option ℕ × A) : Option ℕ × A :=
  cap c ((h.children c d s)[h.digit i d]'((h.digit_lt i d).trans_eq
    (h.length_children c d s).symm))

/-- Product up to beginning of the chosen child. -/
def beforeChild (i d : ℕ) (s : Option ℕ × A) : G :=
  rprod (select v (c.eval x d)) ((h.children c d s).take (h.digit i d))

theorem descend (i d : ℕ) (s : Option ℕ × A) :
    let w := h.word c (d + 1) s
    let w' := h.word c d (h.next c i d s)
    let j := i % h.factor ^ (d + 1)
    let j' := i % h.factor ^ d
    w[j]? = w'[j']? ∧
      rprod (select v x) (w.take j) =
        rprod (select v x) (w'.take j') * h.beforeChild c x i d s := by
  rw [next, h.word_cap, word]
  dsimp only
  have hi : i % h.factor ^ (d + 1) < ((h.children c d s).flatMap (h.word c d)).length := by
    rw [← word, h.length_word]
    exact Nat.mod_lt _ (pow_pos h.factor_pos _)
  have bl : UniformBlocks (h.children c d s) (h.word c d) (h.factor ^ d) :=
    fun t _ => h.length_word ..
  rw [bl.getElem?, List.getElem?_eq_getElem (bl.div_lt hi), Option.bind_some, bl.take hi,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ d)), rprod_append, rprod_flatMap,
    funext (h.select_word c x d)]
  exact ⟨rfl, rfl⟩

variable (i j : ℕ) (a : A)

/-- Path corresponding to cursor `i` in the word for output wire `j`
with target `a`. (On out-of-bounds cursor, wrap around modulo length.)
At depth `k` from the root, returns the current node; remaining circuit depth
is `c.depth - k`. Addresses outside the circuit are capped to bound
the state directly, independently of sizes of the outputs of the circuit
indexing routines. -/
def path : ℕ → Option ℕ × A
  | 0 => cap c (some j, a)
  | k + 1 => h.next c i (c.depth - (k + 1)) (path k)

/-- Product before the current node of the path. -/
def past : ℕ → G
  | 0 => 1
  | k + 1 => h.beforeChild c x i (c.depth - (k + 1)) (h.path c i j a k) * past k

theorem along (hi : i < h.factor ^ c.depth) (k : ℕ) (hk : k ≤ c.depth) :
    let d := c.depth - k
    let w := h.word c d (h.path c i j a k)
    let l := i % h.factor ^ d
    (h.compile c j a)[i]? = w[l]? ∧
      rprod (select v x) ((h.compile c j a).take i) =
        rprod (select v x) (w.take l) * h.past c x i j a k := by
  dsimp only
  induction k with
  | zero =>
    rw [path, word_cap, past, mul_one, Nat.sub_zero, Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨g, r⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨g', r'⟩ := h.descend c x i (c.depth - (k + 1)) (h.path c i j a k)
    rw [g, r, show c.depth - k = c.depth - (k + 1) + 1 by omega, g', r']
    rw [path, past, mul_assoc]
    exact ⟨rfl, rfl⟩

theorem lookup_eq :
    (h.compile c j a)[i]? = if i < h.factor ^ c.depth then
      some (h.leaf c (h.path c i j a c.depth)) else none := by
  split
  next hi =>
    rw [(h.along c (fun _ => false) i j a hi c.depth le_rfl).1,
      Nat.sub_self, word, pow_zero, Nat.mod_one]
    rfl
  next hi =>
    exact List.getElem?_eq_none (by rwa [h.length_compile, ← not_lt])

theorem prefix_eq :
    rprod (select v x) ((h.compile c j a).take i) =
      if i < h.factor ^ c.depth then h.past c x i j a c.depth
      else select v (c.eval x c.depth) (some j, a) := by
  split
  next hi =>
    rw [(h.along c x i j a hi c.depth le_rfl).2, Nat.sub_self, pow_zero,
      Nat.mod_one, List.take_zero, rprod_nil, one_mul]
  next hi =>
    rw [List.take_of_length_le (by rwa [h.length_compile, ← not_lt])]
    exact h.select_word ..

theorem path_capped (k : ℕ) : ∃ s, h.path c i j a k = cap c s := by
  cases k <;> rw [path]
  · exact ⟨_, rfl⟩
  · rw [next]
    exact ⟨_, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington.Ready

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter
variable {α : Type*} {C : Ctx α} {F : ℕ → Circuit} {n j : α → ℕ}

/-! ## Circuit evaluation at variable depth -/

attribute [local nc] Uniform.width_runs Uniform.depth_runs
  Uniform.op_runs Uniform.left_runs Uniform.right_runs

private theorem unrestricted {c : α → Circuit} {x : α → ℕ → Bool} {d : α → ℕ}
    (hw : Runs .nc C (fun b => (c b).width)) (hj : Runs .nc C j)
    (hy : Each .nc C (fun b => (c b).width) (fun b => (c b).eval (x b) (d b))) :
    Runs .nc C (fun b => (c b).eval (x b) (d b) (j b)) := by
  have ht : Runs .nc C (fun b => j b < (c b).width) := by nc
  apply Runs.cases ht
  · exact hy (.on ..) (hj.on _) C.mem_on
  · exact (Runs.const false).congr (C.mem_on.mono fun b hb =>
      ((c b).eval_high (Nat.le_of_not_gt hb) _ _).symm)

@[local nc] private theorem runGate {op : α → ℕ} {x y : α → Bool}
    (ho : Runs .nc C op) (hx : Runs .nc C x) (hy : Runs .nc C y) :
    Runs .nc C (fun b => Circuit.gate (op b) (x b) (y b)) := by
  unfold Circuit.gate
  nc

/-- Wire queries at any intermediate layer (even beyond circuit depth,
if layered descriptions are supplied to the desired depth). -/
theorem Uniform.runs_eval (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    {x : α → ℕ → Bool}
    (hx : Each .nc C (fun b => (F (n b)).width) x)
    {d : α → ℕ} (hd : Runs .nc C d) (pd : Polylog C.l C.n d)
    (hj : Runs .nc C j) :
    Runs .nc C (fun b => (F (n b)).eval (x b) (d b) (j b)) := by
  apply unrestricted (u.width_runs hn) hj
  apply Each.iter (fun b => (F (n b)).eval (x b)) (u.width_runs hn)
    (u.width.poly pn pn pn) hd pd
  · have hb (q : Bool) : (code q).size ≤ 1 := by cases q <;> decide
    exact ⟨0, Eventually.of_forall fun _ _ _ _ _ => (hb _).trans_eq (pow_zero _).symm⟩
  · intro δ D p e i hi hi'
    apply (hx e hi hi').congr
    filter_upwards [hi'] with a hh
    rw [Circuit.eval, ite_eq_left hh]
  intro δ D p e hw i hi hi' hy ε E q e' j hj hj'
  simp only [Circuit.eval]
  have get {k : ε → ℕ} (h : Runs .nc E k) :
      Runs .nc E (fun b => (F (n (p (q b)))).eval (x (p (q b))) (i (q b)) (k b)) :=
    unrestricted (hw.lift e') h (hy.lift e')
  nc only [u, hn, e, e', hi, hj, @get]

/-! ## Indexing the compiled word -/

namespace Barrington.Ready

variable {A G : Type*} [Group G] {v : A → G} (h : Ready v) [Finite A] [Encode A]
variable {i : α → ℕ} {a : α → A}

variable {d : α → ℕ} {s : α → Option ℕ × A}

@[local nc] private theorem index_gate
    {o l r : α → ℕ} (ho : Runs .nc C o) (hl : Runs .nc C l) (hr : Runs .nc C r)
    (ha : Runs .nc C a) :
    Index .nc C (fun b => h.gate (o b) (l b) (r b) (a b)) := by
  have hw : Index .nc C (fun b => h.rule (a b)) :=
    Index.finite_bind (f := fun _ => h.rule) ha fun _ => Index.const _
  unfold gate relabel
  nc

@[local nc] private theorem index_raw (u : Uniform F) (hn : Runs .nc C n)
    (hd : Runs .nc C d) (hs : Runs .nc C s) :
    Index .nc C (fun b => h.raw (F (n b)) (d b) (s b)) := by
  have e (c : Circuit) (d : ℕ) (s : Option ℕ × A) :
      h.raw c d s =
        let j := s.1.getD 0
        if s.1 = none then [s]
        else if j < c.width then h.gate (c.op d j) (c.left d j) (c.right d j) s.2
        else [] := by
    rcases s with ⟨_ | _, _⟩ <;> rfl
  simp only [e]
  nc

private theorem index_children (u : Uniform F) (hn : Runs .nc C n)
    (hd : Runs .nc C d) (hs : Runs .nc C s) :
    Index .nc C (fun b => h.children (F (n b)) (d b) (s b)) := by
  unfold children
  nc

omit [Encode A] in
private theorem runs_digit (hi : Runs .nc C i) (hd : Runs .nc C d) (pd : C.Poly d) :
    Runs .nc C (fun b => h.digit (i b) (d b)) := by
  unfold digit
  nc

omit [Finite A] in
private theorem runs_cap (u : Uniform F) (hn : Runs .nc C n) (hs : Runs .nc C s) :
    Runs .nc C (fun b => cap (F (n b)) (s b)) := by
  unfold cap
  nc

private theorem runs_next (u : Uniform F) (hn : Runs .nc C n)
    (hi : Runs .nc C i) (hd : Runs .nc C d) (pd : C.Poly d) (hs : Runs .nc C s) :
    Runs .nc C (fun b => h.next (F (n b)) (i b) (d b) (s b)) := by
  unfold next
  apply runs_cap u hn
  exact (h.index_children u hn hd hs).getElem (h.runs_digit hi hd pd) _

private theorem depth_polylog (u : Uniform F) (pn : C.Poly n) :
    Polylog C.l C.n (fun b => (F (n b)).depth) :=
  pn.polylog_trans (u.shallow.pull tendsto_top)

private theorem runs_path (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hi : Runs .nc C i) (hj : Runs .nc C j) (ha : Runs .nc C a)
    (hd : Runs .nc C d) (pd : Polylog C.l C.n d) :
    Runs .nc C (fun b => h.path (F (n b)) (i b) (j b) (a b) (d b)) := by
  apply Runs.iter (fun b => h.path (F (n b)) (i b) (j b) (a b)) hd pd
  · obtain ⟨m, hm⟩ := Finite.bddAbove_range fun a : A => (code a).size
    obtain ⟨k, hk⟩ := (IsPoly.const 2).mul
      (((u.width.poly pn pn pn).add (.const 1)).max (.const m))
    refine ⟨k, hk.mono fun b hb l _ => le_trans ?_ hb⟩
    obtain ⟨s, e⟩ := h.path_capped (F (n b)) (i b) (j b) (a b) l
    rw [e, cap]
    refine (size_code_pair ..).trans (Nat.mul_le_mul_left _
      (max_le_max ((size_le_self _).trans ?_) (hm ⟨_, rfl⟩)))
    cases s.1
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (min_le_left _ _)
  · exact runs_cap u hn (by nc)
  · intro δ D p e k hk _ hs
    simp only [path]
    exact h.runs_next u (hn.lift e) (hi.lift e) (by nc)
      ((e.poly (depth_polylog u pn).poly).sub _) hs

private theorem elim_eq {β γ : Type*} (o : Option β) (y : γ) (f : β → γ) :
    o.elim y f = (o.map f).getD y := by cases o <;> rfl

omit [Finite A] in
@[local nc] private theorem runs_leaf (u : Uniform F) (hn : Runs .nc C n) (hs : Runs .nc C s) :
    Runs .nc C (fun b => h.leaf (F (n b)) (s b)) := by
  simp only [leaf, elim_eq]
  nc

omit [Encode A] in
private theorem runs_length (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n) :
    Runs .nc C (fun b => h.factor ^ (F (n b)).depth) := by
  nc [(depth_polylog u pn).poly]

private theorem runs_lookup (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hj : Runs .nc C j) (ha : Runs .nc C a) (hi : Runs .nc C i) :
    Runs .nc C (fun b => (h.compile (F (n b)) (j b) (a b))[i b]?) := by
  simp only [h.lookup_eq]
  nc [h.runs_length u hn pn, h.runs_path u hn pn hi hj ha
    (u.depth_runs hn) (depth_polylog u pn)]

theorem index_compile (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hj : Runs .nc C j) (ha : Runs .nc C a) :
    Index .nc C (fun b => h.compile (F (n b)) (j b) (a b)) where
  length := by simpa only [h.length_compile] using h.runs_length u hn pn
  query e _ hi := h.runs_lookup u (hn.lift e) (e.poly pn) (hj.lift e) (ha.lift e) hi

theorem index_compileMany (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hj : Runs .nc C j) {w : α → List A} (hw : Index .nc C w) :
    Index .nc C (fun b => h.compileMany (F (n b)) (j b) (w b)) := by
  apply hw.flatMap (k := fun b => h.factor ^ (F (n b)).depth)
  · simpa only [h.length_compile] using
      (h.index_compile u hn pn hj (.const h.pad)).length
  · exact Eventually.of_forall fun _ _ _ => h.length_compile ..
  · exact fun e _ ha _ =>
      h.index_compile u (hn.lift e) (e.poly pn) (hj.lift e) ha

/-! ## Prefix evaluation -/

variable [Finite G] [Encode G]

private theorem runsRprod {w : α → List G} (hw : Index .nc C w)
    {k : ℕ} (hk : ∀ b, (w b).length ≤ k) :
    Runs .nc C (fun b => rprod id (w b)) := by
  have cut (l : ℕ) : Runs .nc C (fun b => rprod id ((w b).take l)) := by
    induction l with
    | zero =>
      simp only [List.take_zero]
      exact .const _
    | succ l ih =>
      simp only [List.take_add_one, rprod_append]
      exact ((hw.getElem? (.const l)).pair ih).finite
        (fun p => rprod id p.1.toList * p.2)
  exact (cut k).congr (Eventually.of_forall fun b =>
    congrArg _ (List.take_of_length_le (hk b)))

variable {x : α → ℕ → Bool}

omit [Finite G] in
private theorem runs_select (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hx : Each .nc C (fun b => (F (n b)).width) x)
    (hd : Runs .nc C d) (pd : Polylog C.l C.n d) (hs : Runs .nc C s) :
    Runs .nc C (fun b => select v ((F (n b)).eval (x b) (d b)) (s b)) := by
  have eqn (z : ℕ → Bool) (p : Option ℕ × A) :
      select v z p = if p.1 = none ∨ z (p.1.getD 0) then v p.2 else 1 := by
    rcases p with ⟨_ | _, _⟩ <;> simp [select]
  simp only [eqn]
  nc [hs.snd.finite v, u.runs_eval hn pn hx hd pd (hs.fst.getD (.const 0))]

private theorem runs_before (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hx : Each .nc C (fun b => (F (n b)).width) x)
    (hi : Runs .nc C i) (hd : Runs .nc C d) (pd : Polylog C.l C.n d)
    (hs : Runs .nc C s) :
    Runs .nc C (fun b => h.beforeChild (F (n b)) (x b) (i b) (d b) (s b)) := by
  have hw := (h.index_children u hn hd hs).take (h.runs_digit hi hd pd.poly)
  have hm := hw.map (f := fun b => select v ((F (n b)).eval (x b) (d b)))
    (fun e _ ht _ => runs_select u (hn.lift e) (e.poly pn) (hx.lift e)
      (hd.lift e) (e.polylog pd) ht)
  have hr := runsRprod hm (k := h.factor) (fun _ => by
    rw [List.length_map, List.length_take, h.length_children]
    exact min_le_right ..)
  simpa only [beforeChild, rprod_map, id_eq] using hr

private theorem runs_past (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hx : Each .nc C (fun b => (F (n b)).width) x)
    (hi : Runs .nc C i) (hj : Runs .nc C j) (ha : Runs .nc C a) :
    Runs .nc C (fun b => h.past (F (n b)) (x b) (i b) (j b) (a b) (F (n b)).depth) := by
  have pd := depth_polylog u pn
  apply Runs.iter (fun b => h.past (F (n b)) (x b) (i b) (j b) (a b))
    (u.depth_runs hn) pd
  · obtain ⟨l, hl⟩ := Finite.bddAbove_range fun g : G => (code g).size
    obtain ⟨k, hk⟩ := IsPoly.const (l := C.l) (n := C.n) l
    exact ⟨k, hk.mono fun b hb _ _ => le_trans (hl ⟨_, rfl⟩) hb⟩
  · exact .const _
  intro δ D p e k hk hk' hz
  have hs := h.runs_path u (hn.lift e) (e.poly pn) (hi.lift e) (hj.lift e) (ha.lift e)
    hk ((e.polylog pd).mono (hk'.mono fun _ => le_of_lt))
  have hd : Runs .nc D (fun b => (F (n (p b))).depth - (k b + 1)) := by nc
  have hb := h.runs_before u (hn.lift e) (e.poly pn)
    (x := fun b => x (p b)) (hx.lift e) (hi.lift e)
    hd ((e.polylog pd).sub _) hs
  simp only [past]
  exact (hb.pair hz).finite (fun p => p.1 * p.2)

/-- Prefix product for any indexed cut. -/
theorem runs_prefix (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hj : Runs .nc C j) (ha : Runs .nc C a)
    {x : α → ℕ → Bool} (hx : Each .nc C (fun b => (F (n b)).width) x)
    (hi : Runs .nc C i) :
    Runs .nc C (fun b => rprod (select v (x b))
      ((h.compile (F (n b)) (j b) (a b)).take (i b))) := by
  simp only [h.prefix_eq]
  refine Runs.ite ?_ (h.runs_past u hn pn hx hi hj ha) ?_
  · nc [h.runs_length u hn pn]
  · exact runs_select u hn pn hx (u.depth_runs hn) (depth_polylog u pn) (by nc)

theorem runs_prefix_nat (u : Uniform F) (hn : Runs .nc C n) (pn : C.Poly n)
    (hj : Runs .nc C j) (ha : Runs .nc C a)
    {x : α → ℕ} (hx : Runs .nc C x) (hi : Runs .nc C i) :
    Runs .nc C (fun b => rprod (select v (x b).testBit)
      ((h.compile (F (n b)) (j b) (a b)).take (i b))) :=
  h.runs_prefix u hn pn hj ha (by nc) hi

end Barrington.Ready
end OAI.MathematicalPhysics.NewtonianGravity.NC
