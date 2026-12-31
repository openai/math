module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Comp
public import Mathlib.Computability.TuringDegree

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Comp
open scoped Computability

variable {o : Oracle} {f : ℕ →. ℕ}

abbrev Rel (o : Oracle) (f : ℕ →. ℕ) :=
  Nat.RecursiveIn {(o : ℕ →. ℕ)} f

/-! ## From oracle recursion to semidecision -/

theorem total_iff {g : ℕ → ℕ} :
    Comp o g ↔ Comp o (fun x y => y ∈ Part.some (g x)) := by
  simp only [Part.mem_some_iff]
  constructor
  · intro h; effective
  · intro h
    apply nat_of_graph
    exact h.congr fun _ => funext fun _ => propext eq_comm

theorem recursive_graph (hf : Rel o f) : Comp o (fun x y => y ∈ f x) := by
  induction hf with
  | zero => exact (total_iff (g := fun _ => 0)).mp (by effective)
  | succ => exact total_iff.mp succ
  | left => exact total_iff.mp unpair.fst
  | right => exact total_iff.mp unpair.snd
  | oracle g hg =>
    rw [Set.mem_singleton_iff.mp hg]
    exact total_iff.mp orcl
  | pair _ _ hf hg =>
    simp only [seq_eq_bind_map, bind_map_left]
    simp only [Part.bind_eq_bind, Part.mem_bind_iff, Part.map_eq_map, Part.mem_map_iff]
    effective
  | comp _ _ hf hg =>
    simp only [Part.bind_eq_bind, Part.mem_bind_iff]
    effective
  | rfind _ hf =>
    simp only [Nat.mem_rfind, Part.map_eq_map, Part.mem_map_iff]
    effective
  | @prec f g _ _ hf hg =>
    refine implement (fun x =>
      Nat.rec (fun y => y ∈ f x.unpair.1)
        (fun i p y => ∃ z, p z ∧ y ∈ g (Nat.pair x.unpair.1 (Nat.pair i z))) x.unpair.2)
      (by effective) ?_
    funext x
    simp only [Part.bind_eq_bind]
    cases x.unpair with
    | mk a n =>
      dsimp only
      induction n with
      | zero => rfl
      | succ n ih =>
        funext y
        simp only [Part.mem_bind_iff, ih]

/-! ## Building oracle recursive functions -/

open Encodable Denumerable

abbrev lft (n : ℕ) := n.unpair.1
abbrev rgt (n : ℕ) := n.unpair.2

def Total (o : Oracle) (g : ℕ → ℕ) := Rel o (fun n => Part.some (g n))

namespace Total

variable {g h : ℕ → ℕ}

theorem prim (hg : Primrec g) : Total o g :=
  RecursiveIn.iff_nat.mp hg.computableIn

theorem left : Total o lft := Nat.RecursiveIn.left

theorem right : Total o rgt := Nat.RecursiveIn.right

theorem oracle : Total o o := Nat.RecursiveIn.oracle _ rfl

theorem pair' (hg : Total o g) (hh : Total o h) : Total o (fun x => Nat.pair (g x) (h x)) :=
  (Nat.RecursiveIn.pair hg hh).of_eq fun _ => by simp [seq_eq_bind_map]

theorem pre (hf : Rel o f) (hg : Total o g) : Rel o (fun x => f (g x)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun _ => Part.bind_some _ _

theorem comp (hg : Total o g) (hh : Total o h) : Total o (fun x => g (h x)) :=
  pre (f := fun x => Part.some (g x)) hg hh

theorem binary {k : ℕ → ℕ → ℕ}
    (hk : Primrec₂ k) (hg : Total o g) (hh : Total o h) :
    Total o (fun x => k (g x) (h x)) := by
  simpa [Nat.unpaired] using (prim (Primrec₂.unpaired.mpr hk)).comp (hg.pair' hh)

/-- Primitive recursion (without parameters). -/
theorem recurrence (hh : Total o h) (s : ∀ n, h (Nat.pair n (g n)) = g (n + 1)) : Total o g := by
  refine (pre (Nat.RecursiveIn.prec (prim (.const (g 0))) (hh.comp right))
    ((prim (.const 0)).pair' (prim .id))).of_eq fun n => ?_
  simp only [Part.bind_eq_bind, rgt, Nat.unpair_pair, id_eq]
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, Part.bind_some, s]

end Total

/-- To compute a partial function it suffices to verify (by a zero test) the graph with witnesses.
Search over the candidate value and witness together. -/
theorem of_test (t : ℕ → ℕ → ℕ → ℕ)
    (ht : Total o (fun p => t (lft p) (lft (rgt p)) (rgt (rgt p))))
    (e : ∀ x y, y ∈ f x ↔ ∃ z, t x y z = 0) :
    Rel o f := by
  let p (x n : ℕ) := Part.some (decide (t x (lft n) (rgt n) = 0))
  have hr : Rel o (fun x => Nat.rfind (p x)) := by
    simpa [p, lft, rgt] using Nat.RecursiveIn.rfind ht
  have sound {x n} (h : n ∈ Nat.rfind (p x)) : lft n ∈ f x :=
    (e x _).2 ⟨rgt n, by simpa [p] using Nat.rfind_spec h⟩
  refine (Nat.RecursiveIn.comp Total.left hr).of_eq fun x => Part.ext fun y => ?_
  simp only [Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_some_iff]
  constructor
  · rintro ⟨_, h, rfl⟩; exact sound h
  · intro hy
    obtain ⟨z, hz⟩ := (e x y).1 hy
    have : (Nat.rfind (p x)).Dom :=
      Nat.rfind_dom.mpr ⟨Nat.pair y z, by simp [p, lft, rgt, hz], fun _ => trivial⟩
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp this
    exact ⟨n, hn, Part.mem_unique hy (sound hn)⟩

/-! ## Snapshots of the oracle -/

/-- First n query/answer pairs (latest first). -/
def snap (o : Oracle) (n : ℕ) : List ℕ :=
  (List.range n).reverse.map fun i => Nat.pair i (o i)

theorem mem_snap {i n : ℕ} :
    i ∈ snap o n ↔ i.unpair.1 < n ∧ o i.unpair.1 = i.unpair.2 := by
  simp only [snap, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨_, h, rfl⟩; simpa using h
  · rintro ⟨h, e⟩
    exact ⟨_, h, by rw [e, Nat.pair_unpair]⟩

theorem within_snapshot (l : List ℕ) :
    (∀ i ∈ l, o i.unpair.1 = i.unpair.2) ↔ ∃ n, ∀ i ∈ l, i ∈ snap o n := by
  let s := 0 :: l.map (fun i => i.unpair.1)
  simp only [mem_snap]
  constructor
  · intro h
    refine ⟨(s.max (by simp [s])) + 1, fun i hi => ⟨Nat.lt_succ_of_le ?_, h i hi⟩⟩
    exact List.le_max_of_mem (show i.unpair.1 ∈ s from
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · exact fun ⟨_, h⟩ i hi => (h i hi).2

open Total in
theorem snap_total : Total o (fun n => encode (snap o n)) := by
  apply recurrence ((prim .succ).comp ((left.pair' (oracle.comp left)).pair' right))
  simp [snap, List.range_succ, encode_list_cons, lft, rgt]

/-- Graph membership can be certified from a snapshot and a stage, with a primitive
recursive test on ((input/output pair, encoded snapshot), stage). -/
theorem certificates (h : Comp o (fun x y => y ∈ f x)) :
    ∃ r : ℕ → ℕ → Prop, PrimrecRel r ∧
      ∀ x y, y ∈ f x ↔ ∃ n s, r (Nat.pair (Nat.pair x y) (encode (snap o n))) s := by
  obtain ⟨q, hq, e⟩ := h.uncurry.decomp_oracle
  -- Existence of suitable oracle data within a given list is ordinarily c.e.
  have hp : Comp 0 (fun k : ℕ => ∃ l, q k.unpair.1.unpair l ∧
      ∀ i ∈ l, i ∈ ofNat (List ℕ) k.unpair.2) := by
    have := decode_list_nat (o := 0)
    effective
  obtain ⟨r, hr, s⟩ := GM.stages (re_iff.mp hp)
  refine ⟨r, hr, fun x y => (e (x, y)).trans ?_⟩
  simp only [within_snapshot, ← s, Nat.unpair_pair, ofNat_encode, ← exists_and_left]
  exact exists_comm

open Total in
theorem of_graph_comp (h : Comp o (fun x y => y ∈ f x)) : Rel o f := by
  classical
  obtain ⟨r, hr, e⟩ := certificates h
  let test k s : ℕ := if r k s then 0 else 1
  have tp : Primrec₂ test := Primrec.ite hr (.const _) (.const _)
  -- Witness codes snapshot length and stage.
  apply of_test (fun x y z => test (Nat.pair (Nat.pair x y) (encode (snap o (lft z)))) (rgt z))
  · have witness : Total o (fun p => rgt (rgt p)) := right.comp right
    have data := (left.pair' (left.comp right)).pair' (snap_total.comp (left.comp witness))
    exact binary tp data (right.comp witness)
  · intro x y
    have test_eq k s : test k s = 0 ↔ r k s := by simp [test]
    simp only [test_eq, e]
    exact ⟨fun ⟨n, s, h⟩ => ⟨Nat.pair n s, by simpa [lft, rgt] using h⟩,
      fun ⟨_, h⟩ => ⟨_, _, h⟩⟩

/-! ## Equivalence -/

/-- Semidecision of a partial-function graph in the oracle is equivalent to Turing reducibility
to the oracle. -/
public theorem partial_graph_iff : Comp o (fun x y => y ∈ f x) ↔ f ≤ᵀ o :=
  (show _ ↔ Rel o f from ⟨of_graph_comp, recursive_graph⟩).trans RecursiveIn.iff_nat.symm

public theorem turing_iff {g : ℕ → ℕ} : Comp o g ↔ g ≤ᵀ o :=
  total_iff.trans (partial_graph_iff (f := g))

public theorem computable_iff {g : ℕ → ℕ} : Comp 0 g ↔ Computable g :=
  turing_iff.trans ⟨TuringReducible.partrec_of_const (f := g) (s := Part.some 0),
    fun h => h.partrec.turingReducible⟩

/-! ## Discrete data -/

variable {α β : Type} [Rep α] [Rep β]

/-- A discrete partial algorithm with its input presented by a number.
Use e.g. `Disc.presents` with the discrete encoding; also works on any
subtype (promise problem). -/
public theorem graph_turing_iff {i : α → ℕ} (hi : Presents i) {R : α → ℕ → Prop}
    (hu : ∀ x y y', R x y → R x y' → y = y') :
    Comp o R ↔ ∃ g : ℕ →. ℕ, g ≤ᵀ o ∧ ∀ x n, n ∈ g (i x) ↔ R x n := by
  constructor
  · intro h
    -- Extend to a predicate on all inputs; no longer necessarily a function.
    obtain ⟨q, cq, hq⟩ := h.uncurry.extension (hi.prodMap Presents.id)
    -- Pick a single witness on the effective domain.
    let S n := ∃ m, q (n, m)
    have cS : Comp o S := by unfold S; effective
    have : Comp o (fun n : Subtype S => fun m => q (n, m)) := by effective
    obtain ⟨r, cr, hr⟩ := this.search (fun n => n.2)
    refine ⟨fun n => ⟨S n, fun hn => r ⟨n, hn⟩⟩, partial_graph_iff.mp ?_, fun x n => ?_⟩
    · change Comp o (fun n m => ∃ hn, r ⟨n, hn⟩ = m)
      effective
    · have hsel (hx : S (i x)) : R x (r ⟨i x, hx⟩) :=
        (hq (x, r ⟨i x, hx⟩)).mpr (hr ⟨i x, hx⟩)
      constructor
      · rintro ⟨hx, rfl⟩
        exact hsel hx
      · intro hn
        have hx : S (i x) := ⟨n, (hq (x, n)).mp hn⟩
        exact ⟨hx, hu _ _ _ (hsel hx) hn⟩
  · rintro ⟨g, hg, h⟩
    exact ((partial_graph_iff.mpr hg).comp hi.comp.lift).congr fun x =>
      funext fun n => propext (h x n)

variable [Disc α] [Disc β]

/-- A discrete algorithm with a promise on its input. Computability
on a subtype means the partial computation can be carried out on
promised inputs; no condition is imposed on the others. -/
public theorem promise_iff {P : α → Prop} {f : Subtype P → β} :
    Comp o f ↔ ∃ g : ℕ →. ℕ, g ≤ᵀ o ∧ ∀ x : Subtype P,
      Disc.encode (f x) ∈ g (Disc.encode x.val) := by
  rw [Disc.presents.comp_iff]
  have he : Comp o (fun x => Disc.encode (f x)) ↔
      Comp o (fun x n => Disc.encode (f x) = n) := ⟨fun h => by effective, nat_of_graph⟩
  rw [he, graph_turing_iff (Presents.subtype.trans Disc.presents)
    (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂)]
  refine exists_congr fun g => and_congr_right fun _ => forall_congr' fun x => ?_
  exact ⟨fun h => (h _).mpr rfl, fun h n => ⟨Part.mem_unique h, fun e => e ▸ h⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four.Comp
