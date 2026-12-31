module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Data
public import Mathlib.Order.Filter.AtTopBot.Basic

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

/-!
## Bases and sharp spaces

A `Based` structure presents the representation as being given by a countable family of
observations (semidecision tests). In particular there are names serving every element
(see `Comp.exists_oracle` below in the development).

A `Sharp` structure presents it by observations with decidable answers (oracle outputs).

We supply instances. Note there is no need to work with the specific bases chosen here;
in many applications it is natural to use other presentations, even on the same type.
-/

section
variable {α β ι : Type} [Rep α] [Rep β] [Rep ι] {o : Oracle}

/-! ### Some generic constructions -/

namespace Presents

/-- Combine two representations with product inputs. -/
theorem prodMap {γ δ : Type} [Rep γ] [Rep δ] {f : α → β} {g : γ → δ}
    (hf : Presents f) (hg : Presents g) : Presents (fun x : α × γ => (f x.1, g x.2)) :=
  of_test
    ((hf.comp.comp .prod_fst).pair' (hg.comp.comp .prod_snd))
    (fun _ h => (hf.pull h.fst).pair' (hg.pull h.snd))

/-- Combine two functions using sum indices. -/
theorem sumElim {κ : Type} [Rep κ] {f : α → (ι → β) × (κ → β)}
    (hf : Presents f) : Presents (fun x => Sum.elim (f x).1 (f x).2) := by
  suffices h : Presents (fun y : (ι → β) × (κ → β) => Sum.elim y.1 y.2) from hf.trans h
  exact of_inv (g := fun f => (f ∘ .inl, f ∘ .inr))
    (by effective) (by effective) (fun _ => rfl)

theorem uncurry {κ : Type} [Rep κ] {f : α → ι → κ → β}
    (hf : Presents f) : Presents (fun x (i : ι × κ) => f x i.1 i.2) := by
  suffices h : Presents (fun (y : ι → κ → β) (i : ι × κ) => y i.1 i.2) from hf.trans h
  exact of_inv (g := fun f i j => f (i, j)) (by effective) (by effective) (fun _ => rfl)

theorem constFamily (α : Type) [Rep α] :
    Presents (fun x : α => fun _ : ℕ => x) :=
  of_inv (g := fun f => f 0) (by effective) (by effective) (by simp)

/-- Reindex a family of observations to use natural number indices. -/
theorem number [Disc ι] {f : α → ι → β} (hf : Presents f) {z : β} (hz : Comp 0 z) :
    Presents (fun x n => (Disc.decode n).elim z (f x)) := by
  have pack : Presents (fun g : ι → β => fun n => (Disc.decode n).elim z g) :=
    of_inv (g := fun t x => t (Disc.encode x))
      (by effective) (by effective) (by simp)
  exact hf.trans pack

/-- Observing an optional value by a tag and arbitrarily defaulted data. -/
theorem withTag {f : α → β} (hf : Presents f) {z : β} (hz : Comp 0 z) :
    Presents (fun x : Option α => (x.isSome, x.elim z f)) := by
  have := hf.comp
  refine of_test (by effective) ?_
  intro δ inst g hg
  -- On the "some" branch, we can recover the value.
  let get (x : {x : δ // (g x).isSome}) := (g x).get x.2
  have hc : Comp 0 get := by
    apply hf.pull
    refine (hg.snd.comp Comp.sub_val).congr fun x => ?_
    change (g x).elim z f = f (get x)
    have : g x = some (get x) := (Option.some_get _).symm
    rw [this]; rfl
  have : Comp 0 (fun x => (g x).isSome) := hg.fst
  refine Comp.implement (fun x => if h : (g x).isSome then some (get ⟨x, h⟩) else none)
    (by effective) ?_
  funext x
  split
  · exact Option.some_get _
  · rename_i h
    symm; simpa using h

end Presents

/-! ### Bases -/

namespace Based

@[effective] theorem comp_obs [Based α] : Comp o (obs (α := α)) :=
  presents.comp.lift

theorem comp_iff [Based β] {f : α → β} :
    Comp o f ↔ Comp o (fun x => obs (f x)) :=
  presents.comp_iff

@[implicit_reducible]
def ofPresents [Based β] {f : α → β} (h : Presents f) : Based α :=
  ⟨fun x => obs (f x), h.trans presents⟩

@[implicit_reducible]
def via {δ : Type} [Based β] (f : δ → β) :
    letI := Rep.via f
    Based δ :=
  letI := Rep.via f
  ofPresents (Presents.via f)

@[implicit_reducible]
def ofDisc [Disc α] : Based α where
  obs x n := Disc.encode x = n
  presents :=
    Disc.presents.trans (Presents.of_test (f := fun k n : ℕ => k = n)
      (by effective) (fun _ => Comp.nat_of_graph))

/-- Observations indexed by any discrete type suffice. -/
@[implicit_reducible]
def ofTests [Disc ι] {f : α → ι → Prop} (hf : Presents f) : Based α :=
  ⟨_, hf.number (Comp.prop_val False)⟩

end Based

instance : Based ℕ := Based.ofDisc
instance : Based Bool := Based.ofDisc
instance : Based Unit := Based.ofDisc
instance (n : ℕ) : Based (Fin n) := Based.ofDisc
instance : Based ℤ := Based.ofDisc
instance : Based ℚ := Based.ofDisc
instance [Disc α] : Based (Finset α) := Based.ofDisc

instance : Based Prop where
  obs p _ := p
  presents := Presents.constFamily _

instance [Based α] {p : α → Prop} : Based (Subtype p) :=
  Based.via Subtype.val

instance [Based α] [Based β] : Based (α × β) :=
  Based.ofTests (Based.presents.prodMap Based.presents).sumElim

instance [Disc α] [Based β] : Based (α → β) :=
  Based.ofTests Based.presents.post.uncurry

instance [Disc α] : Based (Set α) := inferInstanceAs (Based (α → Prop))

instance [Based α] : Based (Option α) :=
  Based.ofPresents (Based.presents.withTag (z := fun _ => False) (by effective))

instance [Based α] [Based β] : Based (α ⊕ β) :=
  Based.via (fun x : α ⊕ β => (x.getLeft?, x.getRight?))

instance [Based α] : Based (List α) :=
  Based.via (fun l : List α => (l.length, fun n : ℕ => l[n]?))

/-! ### Sharp spaces -/

namespace Sharp

theorem ofPresents [Sharp β] {f : α → β} (h : Presents f) : Sharp α := by
  obtain ⟨g, hg⟩ := sharp (α := β)
  exact ⟨_, h.trans hg⟩

theorem via {δ : Type} [Sharp β] (f : δ → β) :
    letI := Rep.via f
    Sharp δ :=
  letI := Rep.via f
  ofPresents (Presents.via f)

instance (priority := low) [Disc α] : Sharp α :=
  ⟨_, Disc.presents.trans (Presents.constFamily ℕ)⟩

private theorem ofTests [Disc ι] {f : α → ι → ℕ} (hf : Presents f) : Sharp α :=
  ⟨_, hf.number (Comp.nat_val 0)⟩

instance [Sharp α] {p : α → Prop} : Sharp (Subtype p) := via Subtype.val

instance [Sharp α] [Sharp β] : Sharp (α × β) := by
  obtain ⟨f, hf⟩ := sharp (α := α)
  obtain ⟨g, hg⟩ := sharp (α := β)
  exact ofTests (hf.prodMap hg).sumElim

instance [Disc α] [Sharp β] : Sharp (α → β) := by
  obtain ⟨f, hf⟩ := sharp (α := β)
  exact ofTests hf.post.uncurry

instance [Sharp α] : Sharp (Option α) := by
  obtain ⟨f, hf⟩ := sharp (α := α)
  exact ofPresents (hf.withTag (z := fun _ => 0) (by effective))

instance [Sharp α] [Sharp β] : Sharp (α ⊕ β) :=
  via (fun x : α ⊕ β => (x.getLeft?, x.getRight?))

instance [Sharp α] : Sharp (List α) :=
  via (fun l : List α => (l.length, fun n : ℕ => l[n]?))

@[implicit_reducible]
def based [Sharp α] : Based α :=
  Based.ofPresents (sharp (α := α)).choose_spec

end Sharp

end

/-!
## Effective opens in terms of observations

A presentation by observations lets us equivalently use the observation profile itself as the
name. A semidecision then becomes (by reading off the rules of the realizer) a c.e. disjunction
of finite conjunctions of observations: see `Comp.decomp`. We have a version `Comp.decomp₂`
uniform in parameters in a based space. This in turn lets us treat higher-order inputs
(see `Comp.of_decomp`).
-/

variable {α β : Type} [Rep α] [Rep β] {o : Oracle}

open GM

/-! ### Observation profile itself as name -/

/-- With an observation profile as name, the observations form a presentation. -/
theorem Presents.direct {δ : Type} (b : δ → ℕ → Prop) :
    letI : Rep δ := ⟨fun s x => s = {n | b x n}⟩
    Presents b := by
  let : Rep δ := ⟨fun s x => s = {n | b x n}⟩
  constructor
  · let F (s : Info) : Info := {_k | ∃ n ∈ col s 1, n ∈ col s 0}
    have hF : Pos 0 F :=
      (((Pos.var.col' 1).sub .snd).and ((Pos.var.col' 0).sub .snd)).ex
    refine Comp.curry (hF.tracks ?_)
    rintro s ⟨x, n⟩ ⟨(a : col s 0 = _), (d : col s 1 = _)⟩
    change 0 ∈ F s ↔ b x n
    simp [F, a, d]
  · obtain ⟨r, hr, e⟩ := ((Pos.var (o := 0)).askNat (.const 0) .id).lam
    refine ⟨r, hr, fun s x h => ?_⟩
    rw [e]
    exact Set.ext fun n => h _ n rfl

private structure Direct {δ : Type} (b : δ → ℕ → Prop) where
  val : δ

private instance {δ : Type} (b : δ → ℕ → Prop) : Rep (Direct b) :=
  ⟨fun s x => s = {n | b x.val n}⟩

private instance {δ : Type} (b : δ → ℕ → Prop) : Based (Direct b) :=
  ⟨fun x => b x.val, Presents.direct _⟩

private theorem Direct.comp {b : α → ℕ → Prop} (h : Presents b) :
    Comp o (@Direct.val _ b) :=
  h.pull (Based.comp_obs (α := Direct b))

namespace Comp

/-- Semidecision with an oracle is precisely enumeration-reducibility to its graph. -/
theorem ce_iff {p : ℕ → Prop} : Comp o p ↔ CE o {n | p n} := by
  let x : Direct (fun q : ℕ → Prop => q) := ⟨p⟩
  change Comp o (obs x) ↔ _
  rw [← Based.presents.value_iff]
  exact ⟨fun ⟨r, hr, (e : r = _)⟩ => e ▸ hr, fun h => ⟨_, h, rfl⟩⟩

/-- Eliminate an arbitrary representation as input: suffices to precompose by computable
families indexed by arbitrary based spaces. -/
theorem of_based {f : α → β}
    (h : ∀ {δ : Type} [Rep δ] [Based δ] (g : δ → α), Comp o g →
      Comp o (fun x => f (g x))) :
    Comp o f := by
  -- The test space is that of all named inputs equipped with a name.
  let b (p : {p : Info × α // Rep.Names p.1 p.2}) := fun n => n ∈ p.val.1
  have : Comp o (fun x : Direct b => x.val.val.2) := by
    refine Pos.var.tracks ?_
    rintro s x (e : s = _)
    exact e.symm ▸ x.val.2
  obtain ⟨r, hr, e⟩ := h _ this
  exact ⟨r, hr, fun s x hx => e s ⟨⟨(s, x), hx⟩⟩ rfl⟩

/-! ### Effective opens -/

open Encodable

theorem rule_code : Comp o (encode : List ℕ × ℕ → ℕ) := by
  have := encode_list_nat (o := o)
  change Comp o (fun p : List ℕ × ℕ => Nat.pair (encode p.1) p.2)
  effective

private theorem decomp_nat [Based α] {b : β → ℕ → Prop} {p : α → β → Prop}
    (hp : Comp o p) (hb : Presents b) :
    ∃ q : α → List ℕ → Prop, Comp o q ∧
      ∀ x y, p x y ↔ ∃ l, q x l ∧ ∀ i ∈ l, b y i := by
  -- Use observation profiles as names in both variables.
  have : Comp o (fun (x : Direct (obs (α := α))) (y : Direct b) => p x.val y.val) := by
    have a := Direct.comp (o := o) (Based.presents (α := α))
    have b := Direct.comp (o := o) hb
    effective
  obtain ⟨r, hr, e⟩ := this
  -- The finite lists are given by the rules of the partially applied realizer.
  refine ⟨fun x l => encode (l, (0 : ℕ)) ∈ ap r {n | obs x n}, ?_,
    fun x y => (e _ ⟨x⟩ rfl _ ⟨y⟩ rfl).symm⟩
  have rComp : Comp o r := ce_iff.mpr hr
  have := rule_code (o := o)
  simp only [ap, Set.mem_ofPred_eq]
  effective

-- Change of index to an arbitrary discrete type.
variable {ι : Type} [Rep ι] [Disc ι]

/-- Uniform version in two variables: decompose in the second (holding the first fixed).
We require a based parameter space too, to have canonical names. -/
theorem decomp₂ [Based α] {b : β → ι → Prop} {p : α → β → Prop} (hp : Comp o p)
    (hb : Presents b) :
    ∃ q : α → List ι → Prop, Comp o q ∧
      ∀ x y, p x y ↔ ∃ l, q x l ∧ ∀ i ∈ l, b y i := by
  obtain ⟨q, hq, e⟩ := hp.decomp_nat (hb.number (Comp.prop_val True))
  have eq (t : Option ι) (f : ι → Prop) : t.elim True f ↔ ∀ i, t = some i → f i := by
    cases t <;> simp
  simp only [eq, ← List.forall_mem_filterMap] at e
  refine ⟨fun x l => ∃ m, q x m ∧ m.filterMap Disc.decode = l,
    by effective, fun x y => (e x y).trans ?_⟩
  constructor
  · rintro ⟨m, h, g⟩
    exact ⟨_, ⟨m, h, rfl⟩, g⟩
  · rintro ⟨_, ⟨m, h, rfl⟩, g⟩
    exact ⟨m, h, g⟩

/-- An effective open is exactly a c.e. union of finite intersections of observations.
Here is the nontrivial direction. -/
theorem decomp {b : α → ι → Prop} {p : α → Prop} (hp : Comp o p) (hb : Presents b) :
    ∃ q : List ι → Prop, Comp o q ∧
      ∀ x, p x ↔ ∃ l, q l ∧ ∀ i ∈ l, b x i := by
  obtain ⟨q, hq, e⟩ := (hp.const (α := ℕ)).decomp₂ hb
  exact ⟨q 0, by effective, e 0⟩

theorem decomp_obs [Based α] {p : α → Prop} (hp : Comp o p) :
    ∃ q : List ℕ → Prop, Comp o q ∧
      ∀ x, p x ↔ ∃ l, q l ∧ ∀ i ∈ l, obs x i :=
  hp.decomp Based.presents

/-- Higher-order elimination of opens as inputs, via their presentations by observations. -/
theorem of_decomp {b : α → ι → Prop} {f : (α → Prop) → β} (hb : Presents b)
    (hf : Comp o (fun q : List ι → Prop => f (fun x => ∃ l, q l ∧ ∀ i ∈ l, b x i))) :
    Comp o f := by
  apply of_based
  intro δ inst based p hp
  obtain ⟨q, hq, e⟩ := hp.decomp₂ hb
  exact (hf.comp hq).congr fun x => congrArg f (funext fun y => propext (e x y).symm)

/-- Extension along a presentation into a based space (e.g. from a subtype). -/
theorem extension [Based β] {p : α → Prop} {f : α → β} (hp : Comp o p)
    (hf : Presents f) :
    ∃ q : β → Prop, Comp o q ∧ ∀ x, p x ↔ q (f x) := by
  obtain ⟨r, hr, e⟩ := hp.decomp (hf.trans Based.presents)
  exact ⟨fun y => ∃ l, r l ∧ ∀ i ∈ l, obs y i, by effective, e⟩

theorem extend [Based α] {s : α → Prop} {p : Subtype s → Prop} (hp : Comp o p) :
    ∃ q : α → Prop, Comp o q ∧ ∀ x, p x ↔ q x :=
  hp.extension Presents.subtype

/-- Glue over an effective open cover (agreement on overlaps). -/
theorem glue [Based β] {f : α → β} (p : α → ι → Prop) (hp : Comp o p)
    (h : ∀ x, ∃ i, p x i)
    (hf : Comp o (fun y : {y : α × ι // p y.1 y.2} => f y.val.1)) :
    Comp o f := by
  let g := fun y : {y : α × ι // p y.1 y.2} => f y.val.1
  have : Comp o g := hf
  apply Based.comp_iff.mpr
  refine implement (fun x n => ∃ i, ∃ hi : p x i, obs (g ⟨(x, i), hi⟩) n)
    (by effective) ?_
  funext x n
  simp only [g, exists_prop, exists_and_right, h, true_and]

theorem glue_pair [Based β] {f : α → β} {s t : Set α} (hs : Comp o s) (ht : Comp o t)
    (h : ∀ x, x ∈ s ∨ x ∈ t)
    (hfs : CompOn o f s) (hft : CompOn o f t) :
    Comp o f := by
  let a (x : s) := f x
  let b (x : t) := f x
  have aComp : Comp o a := hfs
  have bComp : Comp o b := hft
  apply Based.comp_iff.mpr
  refine implement (fun x n =>
    (∃ hx : x ∈ s, obs (a ⟨x, hx⟩) n) ∨ (∃ hx : x ∈ t, obs (b ⟨x, hx⟩) n))
    (by effective) ?_
  funext x n
  simp only [a, b, exists_prop, ← or_and_right, h, true_and]

end Comp

/-!
## Oracle computation and search

We show universality of our indexing of c.e. predicates, and obtain universal semidecision
on based spaces.

On sharp spaces (given by decidable observations), we also have a witness form of semidecision
and hence a computable search principle among discrete choices.
-/

namespace Comp

open Nat.Partrec (Code)
open Encodable Denumerable

/-! ### Universality -/

/-- Agreement with mathlib's recursively enumerable predicates. -/
theorem re_iff {p : ℕ → Prop} : Comp 0 p ↔ REPred p := by
  rw [ce_iff]
  exact ⟨CE.re, CE.of_re⟩

@[effective] theorem halts_op : Comp o halts := by
  have dom : Comp 0 (fun (e k : ℕ) => ((ofNat Code e).eval k).Dom) := by
    have d := re_iff.mpr (Code.eval_part.comp
      ((Primrec.ofNat Code).comp (Primrec.fst.comp .unpair)).to_comp
      (Primrec.snd.comp .unpair).to_comp).dom_re
    apply curry
    simpa using d.comp nat_pair.uncurry
  have := rule_code (o := o)
  unfold halts
  simp only [ap, graph, Set.mem_ofPred_eq]
  effective

/-- Indices for predicates semidecidable relative to an oracle. -/
theorem code_iff {p : ℕ → Prop} :
    Comp o p ↔ ∃ e : ℕ, p = halts o e := by
  constructor
  · intro hp
    obtain ⟨r, hr, e⟩ := ce_iff.mp hp
    obtain ⟨c, hc⟩ := re_code hr
    have : {k | (c.eval k).Dom} = r := Set.ext fun k => (hc k).symm
    refine ⟨encode c, ?_⟩
    funext n
    simp only [halts, ofNat_encode, this, e, Set.mem_ofPred_eq]
  · rintro ⟨_, rfl⟩
    effective

theorem disc_code [Disc α] {p : α → Prop} (hp : Comp o p) :
    ∃ e, ∀ x, p x ↔ halts o e (Disc.encode x) := by
  have : Comp o (fun n => (Disc.decode n).elim False p) := by effective
  obtain ⟨e, he⟩ := code_iff.mp this
  exact ⟨e, fun _ => by simp [← he]⟩

/-- A universal effective open set, parameterized by an oracle and an index. -/
theorem universal (α : Type) [Rep α] [Based α] :
    ∃ e : Oracle → ℕ → α → Prop, Comp 0 e ∧
      ∀ o p, Comp o p → ∃ n, e o n = p := by
  refine ⟨fun o e x => ∃ l : List ℕ, halts o e (Disc.encode l) ∧ ∀ i ∈ l, obs x i,
    by effective, fun o p hp => ?_⟩
  obtain ⟨q, hq, h⟩ := hp.decomp_obs
  obtain ⟨e, he⟩ := hq.disc_code
  exact ⟨e, funext fun x => propext (by simp only [h, he])⟩

/-! ### Witnesses -/

theorem presents_oracle_graph :
    Presents (fun a : Oracle => fun i : ℕ => a i.unpair.1 = i.unpair.2) := by
  refine Presents.of_test (by effective) ?_
  intro δ inst g hg
  apply curry
  apply nat_of_graph
  have : Comp 0 (fun (z : δ × ℕ) n =>
      g z.1 (Nat.pair z.2 n).unpair.1 = (Nat.pair z.2 n).unpair.2) := by
    effective
  simpa using this

theorem disc_surjection (α : Type) [Rep α] [Disc α] [Nonempty α] :
    ∃ d : ℕ → α, Comp 0 d ∧ Function.Surjective d := by
  inhabit α
  exact ⟨fun n => (Disc.decode n).getD default, by effective,
    fun x => ⟨Disc.encode x, by simp⟩⟩

private theorem split_zero [Sharp α] {p : α → Prop} (hp : Comp 0 p) :
    ∃ f : α → ℕ → Bool, Comp 0 f ∧ ∀ x, p x ↔ ∃ n, f x n = true := by
  obtain ⟨a, ha⟩ := Sharp.sharp (α := α)
  obtain ⟨q, hq, h⟩ := hp.decomp (ha.trans presents_oracle_graph)
  obtain ⟨d, hd, surj⟩ := disc_surjection (List ℕ)
  -- Semidecision holds when some finite list of observations suffices and all give the
  -- requisite answers. Witness this by the list index and a stage certifying sufficiency.
  obtain ⟨r, hr, e⟩ := stages (re_iff.mp (hq.comp hd))
  have aComp := ha.comp
  have rComp := of_primrecRel (o := 0) hr
  refine ⟨fun x n => ans (r n.unpair.1 n.unpair.2 ∧
    ∀ i ∈ d n.unpair.1, a x i.unpair.1 = i.unpair.2), by effective, fun x => ?_⟩
  rw [h, surj.exists]
  simp only [e, ans_eq_true]
  constructor
  · rintro ⟨k, ⟨s, g⟩, h⟩
    exact ⟨Nat.pair k s, by rw [Nat.unpair_pair]; exact ⟨g, h⟩⟩
  · rintro ⟨n, g, h⟩
    exact ⟨_, ⟨_, g⟩, h⟩

/-- Stage (or witness) form for semidecision on sharp inputs. -/
theorem split [Sharp α] {p : α → Prop} (hp : Comp o p) :
    ∃ f : α → ℕ → Bool, Comp o f ∧ ∀ x, p x ↔ ∃ n, f x n = true := by
  obtain ⟨f, hf, e⟩ := hp.discharge.uncurry.split_zero
  exact ⟨fun x => f (⟨o, rfl⟩, x), by effective, fun x => e (⟨o, rfl⟩, x)⟩

/-- Computable choice among discrete witnesses on sharp inputs. -/
theorem search [Sharp α] [Disc β] {p : α → β → Prop} (hp : Comp o p)
    (h : ∀ x, ∃ y, p x y) :
    ∃ f : α → β, Comp o f ∧ ∀ x, p x (f x) := by
  obtain ⟨f, hf, e⟩ := hp.uncurry.split
  have ex (x : α) : ∃ z : β × ℕ, f (x, z.1) z.2 = true := by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨n, hn⟩ := (e (x, y)).1 hy
    exact ⟨(y, n), hn⟩
  obtain ⟨g, hg, h⟩ := search_decidable (o := o) (by effective) ex
  exact ⟨_, hg.fst, fun x => (e (x, (g x).1)).2 ⟨_, h x⟩⟩

/-- Enumerate a c.e. predicate (uniformly in inputs from a sharp space). -/
theorem enum [Sharp α] [Disc β] {p : α → β → Prop} (hp : Comp o p) :
    ∃ f : α → ℕ → Option β, Comp o f ∧
      ∀ x y, p x y ↔ ∃ n, f x n = Option.some y := by
  obtain ⟨f, hf, e⟩ := hp.uncurry.split
  refine ⟨fun x n => (Disc.decode n).bind fun z : β × ℕ =>
    if f (x, z.1) z.2 then some z.1 else none, by effective, fun x y => ?_⟩
  refine (e (x, y)).trans ⟨?_, ?_⟩
  · rintro ⟨k, h⟩
    exact ⟨Disc.encode (y, k), by simp [h]⟩
  · rintro ⟨n, h⟩
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.mp h
    split at hz
    · rename_i hf
      rw [← Option.some.inj hz]
      exact ⟨z.2, hf⟩
    · cases hz

/-- With a nonemptiness promise we can enumerate without blanks. -/
theorem enumerate [Sharp α] [Disc β] {p : α → β → Prop} (hp : Comp o p)
    (h : ∀ x, ∃ y, p x y) :
    ∃ f : α → ℕ → β, Comp o f ∧
      (∀ x n, p x (f x n)) ∧ ∀ x y, p x y → ∃ n, f x n = y := by
  obtain ⟨a, ca, ha⟩ := hp.search h
  obtain ⟨g, cg, hg⟩ := hp.enum
  refine ⟨fun x n => (g x n).getD (a x), by effective, fun x n => ?_, fun x y hy => ?_⟩
  · dsimp only
    cases e : g x n
    · exact ha x
    · exact (hg x _).mpr ⟨n, e⟩
  · obtain ⟨n, e⟩ := (hg x y).mp hy
    exact ⟨n, by simp [e]⟩

theorem enumerate' [Disc β] {p : β → Prop} (hp : Comp o p) (h : ∃ y, p y) :
    ∃ f : ℕ → β, Comp o f ∧ (∀ n, p (f n)) ∧ ∀ y, p y → ∃ n, f n = y := by
  obtain ⟨f, cf, hf, e⟩ := enumerate (p := fun _ : ℕ => p) hp.const (fun _ => h)
  exact ⟨_, cf.app (Disc.comp 0), hf 0, e 0⟩

/-! ### More on oracle reducibility -/

@[effective] theorem ojoin_op : Comp o ojoin := by
  unfold ojoin
  effective

theorem ojoin_left {o' : Oracle} : Comp (ojoin o o') o := by
  refine implement (fun n => ojoin o o' (2 * n)) (by effective) ?_
  funext n
  simp [ojoin]

theorem ojoin_right {o' : Oracle} : Comp (ojoin o o') o' := by
  refine implement (fun n => ojoin o o' (2 * n + 1)) (by effective) ?_
  funext n
  simp [ojoin, Nat.mul_add_div]

theorem exists_oracle [Based α] (x : α) : ∃ o, Comp o x := by
  let a : Oracle := fun n => (ans (obs x n)).toNat
  refine ⟨a, Based.presents.value_iff.mpr ?_⟩
  exact of_ans (presents_bool.pull orcl)

/-- Express relative semidecision as absolute semidecision with a finite chunk of oracle
information. -/
theorem decomp_oracle [Based α] {p : α → Prop} (hp : Comp o p) :
    ∃ q : α → List ℕ → Prop, Comp 0 q ∧
      ∀ x, p x ↔ ∃ l, q x l ∧ ∀ i ∈ l, o i.unpair.1 = i.unpair.2 := by
  have h : Comp 0 (fun x (_ : {z : Oracle // z = o}) => p x) :=
    curry ((hp.discharge.comp prod_snd).apply prod_fst)
  obtain ⟨q, hq, e⟩ := h.decomp₂ (Presents.subtype.trans presents_oracle_graph)
  exact ⟨q, hq, fun x => e x ⟨o, rfl⟩⟩

end Comp

/-!
## The jump

Basic reducibility results follow quickly from universality. We also derive versions of
Post's theorem (semidecidable in the jump ⇒ Σ₂) and the limit lemma (discrete-valued map
computable in the jump ⇒ limit computable). Both work on sharp input spaces (e.g. Cantor
space); it is still the jump of the fixed oracle, not a jump jointly with the input.
-/

@[simp] theorem iterJump_zero : iterJump o 0 = o := rfl
theorem iterJump_succ (n) : iterJump o (n + 1) = jump (iterJump o n) := rfl

namespace Comp

/-! ### Reducibility -/

/-- Moving to the jump turns semidecision into decision, on discrete inputs. -/
theorem jump_ans [Disc α] {p : α → Prop} (hp : Comp o p) :
    Comp (jump o) (fun x => ans (p x)) := by
  obtain ⟨e, he⟩ := hp.disc_code
  apply presents_bool.pull
  refine implement (fun x => jump o (Nat.pair e (Disc.encode x))) (by effective) ?_
  simp only [he, jump, Nat.unpair_pair]

theorem jump_not [Disc α] {p : α → Prop} (hp : Comp o p) :
    Comp (jump o) (fun x => ¬p x) :=
  hp.jump_ans.not_of_ans

theorem toJump {x : α} (hx : Comp o x) : Comp (jump o) x := by
  have : Comp o (fun p : ℕ × ℕ => o p.1 = p.2) := by effective
  exact hx.mono (nat_of_graph (curry this.jump_ans.of_ans))

theorem toIterJump {x : α} (hx : Comp o x) (n : ℕ) : Comp (iterJump o n) x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ih.toJump

theorem iterJump_le {i j : ℕ} (h : i ≤ j) : Comp (iterJump o j) (iterJump o i) := by
  induction j, h using Nat.le_induction with
  | base => exact orcl
  | succ _ _ ih => exact ih.toJump

theorem jump_mono {o' : Oracle} (h : Comp o o') : Comp (jump o) (jump o') := by
  have : Comp o (fun n : ℕ => halts o' n.unpair.1 n.unpair.2) := by effective
  exact bool_toNat.comp this.jump_ans

theorem iterJump_mono {o' : Oracle} (h : Comp o o') (n : ℕ) :
    Comp (iterJump o n) (iterJump o' n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.jump_mono

theorem not_jump : ¬ Comp o (jump o) := by
  intro h
  have : Comp o (fun n => halts o n n) := by effective
  obtain ⟨e, he⟩ := code_iff.mp (this.jump_not.mono h)
  exact iff_not_self (Iff.of_eq (congrFun he e)).symm

/-! ### Approximating the jump -/

open Filter

theorem approximate_jump (o : Oracle) :
    ∃ a : ℕ → Oracle, Comp o a ∧ ∀ n, ∀ᶠ t in atTop, a t n = jump o n := by
  have : Comp o (fun n : ℕ => halts o n.unpair.1 n.unpair.2) := by effective
  obtain ⟨f, hf, e⟩ := this.split
  refine ⟨fun t n => (ans (∃ s ≤ t, f n s = true)).toNat, by effective, fun n => ?_⟩
  have : ∀ᶠ t in atTop, (∃ s ≤ t, f n s = true) ↔ ∃ s, f n s = true := by
    by_cases h : ∃ s, f n s = true
    · obtain ⟨s, hs⟩ := h
      exact (eventually_ge_atTop s).mono fun _ le => iff_of_true ⟨s, le, hs⟩ ⟨s, hs⟩
    · exact Eventually.of_forall fun _ =>
        iff_of_false (fun ⟨s, _, hs⟩ => h ⟨s, hs⟩) h
  exact this.mono fun _ h => by simp only [jump, h, e]

private theorem eventually_list {r : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ t in atTop, r i t)
    (l : List ℕ) : ∀ᶠ t in atTop, ∀ i ∈ l, r i t := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact (h i).and ih

/-! ### Σ₂ normal form -/

theorem post_jump_dec [Sharp α] {p : α → Prop} (hp : Comp (jump o) p) :
    ∃ r : α → ℕ → ℕ → Bool, Comp o r ∧ ∀ x, p x ↔ ∃ w, ∀ t, r x w t = true := by
  let : Based α := Sharp.based
  obtain ⟨q, hq, h⟩ := hp.decomp_oracle
  obtain ⟨f, hf, e⟩ := hq.uncurry.split
  obtain ⟨a, ha, conv⟩ := approximate_jump o
  -- Witness: finite oracle data, evidence that these suffice, and a stage after which
  -- the approximation always agrees with the data.
  obtain ⟨d, hd, surj⟩ := disc_surjection (List ℕ × ℕ × ℕ)
  let R x (z : List ℕ × ℕ × ℕ) t := f (x, z.1) z.2.1 = true ∧
    (z.2.2 ≤ t → ∀ i ∈ z.1, a t i.unpair.1 = i.unpair.2)
  refine ⟨fun x w t => ans (R x (d w) t), by unfold R; effective, fun x => ?_⟩
  simp only [ans_eq_true]
  rw [h, ← surj.exists (p := fun z => ∀ t, R x z t)]
  constructor
  · rintro ⟨l, hl, data⟩
    obtain ⟨s, hs⟩ := (e (x, l)).1 hl
    obtain ⟨u, hu⟩ := eventually_atTop.mp (eventually_list (fun i => conv i.unpair.1) l)
    exact ⟨(l, s, u), fun t => ⟨hs, fun le i hi => (hu t le i hi).trans (data i hi)⟩⟩
  · rintro ⟨z, hz⟩
    refine ⟨z.1, (e (x, z.1)).2 ⟨_, (hz 0).1⟩, fun i hi => ?_⟩
    obtain ⟨t, ht, le⟩ := ((conv i.unpair.1).and (eventually_ge_atTop z.2.2)).exists
    exact ht.symm.trans ((hz t).2 le i hi)

/-- A predicate semidecidable in the jump has a Σ₂ normal form. -/
theorem post_jump [Sharp α] {p : α → Prop} (hp : Comp (jump o) p) :
    ∃ q : α → ℕ → Prop, Comp o q ∧ ∀ x, p x ↔ ∃ n, ¬ q x n := by
  obtain ⟨r, hr, e⟩ := hp.post_jump_dec
  exact ⟨fun x n => ∃ t, ¬ r x n t = true, by effective,
    fun x => by simp [e]⟩

/-! ### Limit lemma -/

/-- A discrete-valued function computable in the jump admits an approximation
computable in the original oracle, eventually constant for each input. -/
theorem limit_jump [Sharp α] [Disc β] [Nonempty β] {f : α → β} (hf : Comp (jump o) f) :
    ∃ g : α → ℕ → β, Comp o g ∧ ∀ x, ∀ᶠ t in atTop, g x t = f x := by
  classical
  have : Comp (jump o) (fun z : α × β => z.2 = f z.1) := by effective
  obtain ⟨r, hr, e⟩ := this.post_jump_dec
  obtain ⟨d, hd, surj⟩ := disc_surjection (β × ℕ)
  -- Candidate i: a value and a witness. There is always one passing all tests.
  let passes x i s := r (x, (d i).1) (d i).2 s = true
  have good (x) : ∃ i, ∀ s, passes x i s := by
    obtain ⟨w, hw⟩ := (e (x, f x)).1 rfl
    obtain ⟨i, hi⟩ := surj (f x, w)
    exact ⟨i, by simpa only [passes, hi] using hw⟩
  have ex (x t) : ∃ i, ∀ s ≤ t, passes x i s := by
    obtain ⟨i, hi⟩ := good x
    exact ⟨i, fun s _ => hi s⟩
  refine ⟨fun x t => (d (Nat.find (ex x t))).1, ?_, fun x => ?_⟩
  · have : Comp o (fun x i s => ans (passes x i s)) := by unfold passes; effective
    effective
  obtain ⟨n, hn⟩ := good x
  -- The least candidate passing all tests up to t is at most n.
  -- Eventually for all such candidates this implies passing all tests.
  have eventual (i) : ∀ᶠ t in atTop, (∀ s ≤ t, passes x i s) → ∀ s, passes x i s := by
    by_cases h : ∀ s, passes x i s
    · exact Eventually.of_forall fun _ _ => h
    · obtain ⟨s, hs⟩ := not_forall.mp h
      exact (eventually_ge_atTop s).mono fun _ le g => (hs (g s le)).elim
  refine (eventually_list eventual (List.range (n + 1))).mono fun t h => ?_
  have le : Nat.find (ex x t) ≤ n := Nat.find_min' _ (fun s _ => hn s)
  have all := h _ (List.mem_range.mpr (Nat.lt_succ_of_le le)) (Nat.find_spec (ex x t))
  exact (e (x, (d (Nat.find (ex x t))).1)).2 ⟨_, all⟩

end Comp

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
