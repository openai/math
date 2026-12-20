module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Package

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Incident arc side. -/
@[oom_inline] abbrev Side := Port f.D

/-- Line slot. -/
@[oom_inline] abbrev Jack := Vec f.n × f.J

/-- Input names for evaluation job. -/
@[oom_inline] abbrev Name := Unit ⊕ f.Side ⊕ f.Jack ⊕ (f.Side × Index.Part c)

end Format

namespace Index

variable (f : Format c)

/-- Data for key: shifts to source lane, exterior presences/shifts, chunk counts. -/
structure Panel where
  turn : f.Side → f.X
  ext : f.Jack → Option (Stripe c)
  want : f.Side → Part c

derive_bus Panel f only finite

variable {f : Format c}

/-- Row file input. -/
def main : f.Name := .inl ()

/-- Offset file input. -/
def index (p : f.Side) : f.Name := .inr (.inl p)

/-- Exterior input name. -/
def line (j : f.Jack) : f.Name := .inr (.inr (.inl j))

/-- Cable input name. -/
def plug (p : f.Side) (i : Part c) : f.Name := .inr (.inr (.inr (p, i)))

namespace Panel

variable (w : Panel f)

/-- Name active. -/
def on : f.Name → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl j)) => (w.ext j).isSome
  | .inr (.inr (.inr (p, i))) => i < w.want p

/-- Port assignment to active names. -/
def ports : Ports c f.Name :=
  Ports.make {a | w.on a} ⟨main, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
    ((card_le_univ _).trans (by oom))

lemma live (n) : n ∈ w.ports.live ↔ w.on n := mem_filter.trans (and_iff_right (mem_univ _))

/-- Present lines. -/
def wired : Finset f.Jack := {j | (w.ext j).isSome}

lemma sum (cost : f.Name → ℕ) :
    ∑ n ∈ w.ports.live, cost n =
      cost main + (∑ p, cost (index p)) + (∑ j ∈ w.wired, cost (line j)) +
        ∑ p, ∑ i ∈ Iio (w.want p), cost (plug p i) := by
  change ∑ n ∈ {a | w.on a}, cost n = _
  have h (p) : Iio (w.want p) = ({i | i < w.want p} : Finset _) := by ext; simp
  simp only [wired, h, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, on,
    add_assoc, index, plug, line, main]
  simp only [univ_unique, PUnit.default_eq_unit, ↓reduceIte, sum_singleton]
  congr!

lemma arity : w.ports.size.val + 1 =
    1 + Fintype.card f.Side + #w.wired + ∑ p, (w.want p).val := by
  rw [Ports.arity]
  simpa using w.sum (fun _ => 1)

end Panel

variable (k : Index f) (a : f.Front) (v : f.B)

/-- Source base and shift of an incident arc. -/
@[wire_rule] def origin (p : f.Side) :=
  if p.2 then a.1.graph.dart v p else (v, 0)

/-- Incident arc. -/
@[wire_rule] def arc (p : f.Side) : f.Arc := ((origin a v p).1, p.1)

/-- Exterior line assigned at slot. -/
@[wire_rule] def socket (j : f.Jack) := a.1.lines v j.1 j.2

/-- Build key data. -/
def panel : Panel f where
  turn p := (origin a v p).2
  ext j := (socket a v j).map Prod.snd
  want p := chunks a (arc a v p)

/-- Fallback exterior address. -/
def dummy (c : Scale) : c.Outer := (⟨0, by oom⟩, ⟨0, by oom⟩)

/-- Exterior chunk address. -/
@[wire_rule] def input (j : f.Jack) : c.Outer :=
  ((socket a v j).getD (dummy c, 0)).1

/-- Address by input name. -/
def sources : f.Name → Ref c :=
  concat (fun _ => inner (k.s.p.loc v)) <|
    concat (fun p => inner (k.p.loc (arc a v p).1)) <|
      concat (fun j => outer (input a v j))
        (fun r => inner (addr a (arc a v r.1) r.2))

/-- Evaluation job for a base. -/
def job (key : Panel f → c.TaskKey) (a : f.Front) (v : f.B) :=
  (panel a v).ports.job (key (panel a v)) (k.sources a v)

lemma input_ok (j) (o t) (h : socket a v j = some (o, t)) :
    j ∈ (panel a v).wired ∧ input a v j = o ∧ (panel a v).ext j = some t := by
  simp [input, panel, h, Panel.wired]

lemma wired (j) (h : j ∈ (panel a v).wired) :
    ∃ t, socket a v j = some (input a v j, t) := by
  cases e : socket a v j with
  | none => simp [panel, Panel.wired, e] at h
  | some u => exact ⟨u.2, by simp [input, e]⟩

lemma hits {A : Type} (s : Finset A) {n} (loc : A → c.Page × Fin n) (inj : Set.InjOn loc ↑s)
    (p : c.Page) : (∑ i ∈ s, if (loc i).1 = p then 1 else 0) ≤ n := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_trans (card_le_card_of_injOn (fun i => (loc i).2) (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi j hj e
  obtain ⟨hi, pi⟩ := mem_filter.mp hi
  obtain ⟨hj, pj⟩ := mem_filter.mp hj
  exact inj hi hj (Prod.ext (pi.trans pj.symm) e)

namespace Point

variable {k : Index f} (x : k.Point) (p : c.Page)

lemma arc_inj (s : f.Side) : Function.Injective (fun v => (arc x.front v s).1) := by
  by_cases h : s.2
  · simp only [arc, origin, h, ite_true]
    have left : Function.LeftInverse (fun v => (x.front.1.graph.dart v (rev s)).1)
        (fun v => (x.front.1.graph.dart v s).1) :=
      fun v => congrArg Prod.fst (x.ok.1.good.1 s (v, 0))
    exact left.injective
  · simp only [arc, origin, ite_eq_right h]; exact Function.injective_id (α := f.B)

/-- Charge exterior uses at most one exterior fill, by line thinness. -/
lemma hits_line :
    (∑ v, ∑ j ∈ (panel x.front v).wired, if (input x.front v j).1 = p then 1 else 0) ≤
      c.extFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, f.Jack) => input x.front i.1 i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  obtain ⟨_, hw⟩ := wired x.front v j (mem_sigma.mp h).2
  obtain ⟨_, hw'⟩ := wired x.front v' j' (mem_sigma.mp h').2
  change input x.front v j = input x.front v' j' at e
  rw [e] at hw
  cases show (v, j) = (v', j') from x.ok.1.thin.base hw hw'
  rfl

/-- Charge cable uses at most one inner fill per side, by allocation injectivity. -/
lemma hits_plug (s : f.Side) :
    (∑ v, ∑ i ∈ Iio ((panel x.front v).want s),
        if (addr x.front (arc x.front v s) i).1 = p then 1 else 0) ≤ c.innerFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, Part c) => addr x.front (arc x.front i.1 s) i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  have g : j < chunks x.front (arc x.front v s) := mem_Iio.mp (mem_sigma.mp h).2
  have g' : j' < chunks x.front (arc x.front v' s) := mem_Iio.mp (mem_sigma.mp h').2
  obtain ⟨he, rfl⟩ := x.addr_inj g g' e
  rw [x.arc_inj s (congrArg Prod.fst he)]

lemma uses (key) : (∑ v, (k.job key x.front v).uses p) ≤
    c.extFill + c.T ^ 2 / c.r ^ ⌜1500⌝ := by
  let b := ∑ _s : f.Side, c.innerFill
  have h : strip c + b + c.extFill + b ≤ c.extFill + c.T ^ 2 / c.r ^ ⌜1500⌝ := by
    have : strip c + b + b ≤ c.T ^ 2 / c.r ^ ⌜1500⌝ := by oom
    omega
  apply le_trans _ h
  simp only [job, Ports.uses, Panel.sum, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (k.s.p.charge _) ?_) (x.hits_line _)) ?_
  · rw [sum_comm]
    exact sum_le_sum fun s _ => hits univ
      (fun v => k.p.loc (arc x.front v s).1)
      ((k.p.loc.injective.comp (x.arc_inj s)).injOn) p
  · rw [sum_comm]
    exact sum_le_sum fun s _ => x.hits_plug p s

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point
