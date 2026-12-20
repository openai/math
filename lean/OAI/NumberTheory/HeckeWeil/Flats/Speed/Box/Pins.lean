module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Bill
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Seal

/-!
# Catalyst assignment; pins at both stages

A catalyst port has two parts. Both are used fully. Even though
chains will swirl (in phase two), catalyst requirements don't
see permutations, since each catalyst wire stays within one row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

/-- Dependent array concatenation. -/
def weld {I J : Type} (A : I ⊕ J → Type)
    (x : ∀ i, A (.inl i)) (y : ∀ j, A (.inr j)) : ∀ k, A k :=
  Sum.rec x y

@[wire_rule] lemma weld_gates {I J : Type} [Finite I] [Finite J]
    (A : I ⊕ J → Type) [∀ i, Bus (A i)] :
    Gates (fun p : _ × _ => weld A p.1 p.2) 0 := by
  refine (Cost.pi' _ (fun _ => 0) ?_).le (by oom)
  rintro (i | j) <;> dsimp [weld] <;> wire <;> oom

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

@[oom_inline] abbrev Input := BoxInput g.layout f

/-- Reindex catalyst capacity over slots and roles. -/
def port :
    (Slot f × ((Bool × Fin (g.cap₁ f)) ⊕ (g.Rung × Bool × Fin (g.cap₂ f)))) ≃
    Fin (g.layout.capacity f) :=
  Fintype.equivOfCardEq (by simp [Slot, Base.Rung, g.capacity])

variable (x : g.Input f)

@[wire_rule] def cat₁ (s : Slot f) (a : Dir c.k) (t : Bool) : Bits (g.cap₁ f) :=
  fun i => x.2 (!t, a.2) (g.port f (s, .inl (a.1, i)))

@[wire_rule] def cat₂ (s : Slot f) (j : g.Rung) (a : Dir c.k) (t : Bool) : Bits (g.cap₂ f) :=
  fun i => x.2 (!t, a.2) (g.port f (s, .inr (j, a.1, i)))

def Paired₁ := ∀ s a, g.cat₁ f x s a false = g.cat₁ f x s a true
def Paired₂ := ∀ s j a, g.cat₂ f x s j a false = g.cat₂ f x s j a true

lemma rail_eq :
    returnRail x.2 = (check (g.Paired₁ f x) : ℚ) * check (g.Paired₂ f x) := by
  rw [returnRail, ← SignType.coe_mul, check_pair, check_cast]
  have h : (∀ i, x.2 (false, i) = x.2 (true, i)) ↔ g.Paired₁ f x ∧ g.Paired₂ f x := by
    constructor
    · intro h
      constructor
      · intro s a
        funext i
        exact congrFun (h a.2).symm _
      · intro s j a
        funext i
        exact congrFun (h a.2).symm _
    · rintro ⟨h, p⟩ i
      funext w
      obtain ⟨⟨s, ⟨b, t⟩ | ⟨j, b, t⟩⟩, rfl⟩ := (g.port f).surjective w
      · exact congrFun (h s (b, i)).symm t
      · exact congrFun (p s j (b, i)).symm t
  simp only [h]

/-- Payload and catalysts kept together per side of a slot (Phase 1). -/
@[oom_inline] abbrev Pocket :=
  Bits f.v × (Fin c.k → Bool → Bits (g.cap₁ f))

@[wire_rule] def pocket (t : Bool) (s : Slot f) : g.Pocket f :=
  (if t then x.1.tgt s else x.1.src s, fun i r => g.cat₁ f x s (t, i) r)

@[wire_rule] def pack₁ (p : Bool → g.Pocket f) : Pins (g.order₁ f).width :=
  weld (fun i => Bool → Bits ((g.order₁ f).width i))
    (fun _ t => (p t).1)
    (fun a => (p a.1).2 a.2)

variable (π : Perm f)

/-- Source and target pockets at opposite ends of first rung. -/
def pins₁ (s : Slot f) : Pins (g.order₁ f).width :=
  g.pack₁ f fun b => g.pocket f x b (bif b then π s else s)

def Matches : Prop := x.1.dst = π

lemma ask_prod {I D : Type} [Fintype I] {w : I → D → ℕ}
    (pins : ∀ i, Pins (w i)) :
    ∏ i, ask (pins i) = (check (∀ i d, pins i d false = pins i d true) : ℚ) := by
  rw [← check_prod, cast_sign_prod]
  simp only [check_cast, ask]

lemma ask₁ (h : g.Matches f x π) :
    ∏ s, ask (g.pins₁ f x π s) = x.1.eval * check (g.Paired₁ f x) := by
  rw [ask_prod, Call.eval, ← check_cast, ← SignType.coe_mul, check_pair]
  congr 2
  apply propext
  unfold Call.Valid
  rw [show x.1.dst = _ from h]
  constructor
  · intro e
    refine ⟨⟨π.bijective, fun i => (e i (.inl ())).symm⟩, ?_⟩
    rintro s ⟨_ | _, i⟩
    · exact e s (.inr (false, i))
    · obtain ⟨s, rfl⟩ := π.surjective s
      exact e s (.inr (true, i))
  · rintro ⟨⟨_, pay⟩, cat⟩ s (a | a)
    · exact (pay s).symm
    · exact cat _ _

@[oom_inline] abbrev Board := Stack g.Edge (spool f)
@[oom_inline] abbrev Rolls := Slot f → g.Board f

/-- Rung j gets the bits congruent to j mod m, padded. -/
@[wire_rule] def frag (K : g.K₁ f) (a : Dir c.k) (j : g.Rung)
    (z : Bits (spool f)) (i : ℕ) : Bool :=
  let w := j.val + g.F.m * i
  if h : w < spool f then
    if w < g.beam f K a then z ⟨w, h⟩ else false
  else false

@[oom_inline] abbrev Keys (b : ℕ) := Slot f → Key g.Edge (spool f) b

def Bridges {b : ℕ} (K : g.Keys f b) (Y : g.Rolls f) : Prop :=
  ∀ s a, Tied (K s) (Y s) (g.bridge a)

variable (K : g.Book₁ f) (Y : g.Rolls f)

/-- Key color transported by the payload permutation. -/
def received (s : Slot f) := g.color f (K (π.symm s))

variable [PairAPI]

/-- Color-respecting successor for running chains. -/
def step : Perm f :=
  π.trans (matchColor (g.received f π K) (fun i => g.color f (K i)))

lemma step_color (s : Slot f) :
    g.color f (K (g.step f π K s)) = g.color f (K s) := by
  have count (z : g.Color) :
      pop (fun i => g.received f π K i = z) = pop (fun i => g.color f (K i) = z) :=
    Nat.card_congr (π.symm.subtypeEquiv fun _ => Iff.rfl)
  refine (matchColor_eq _ _ count (π s)).trans ?_
  simp [received]

lemma step_pow_color (j : ℕ) (s : Slot f) :
    g.color f (K ((g.step f π K ^ j) s)) = g.color f (K s) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, g.step_color, ih]

/-- Diagonal demand bits for rung j taken from the j-th successor's bridge. -/
def sample (s : Slot f) (a : Dir c.k) (j : g.Rung) (t : Bool) : ℕ → Bool :=
  let i := (g.step f π K ^ j.val) s
  g.frag f (K i) a j (Y i (g.bridge a) t)

/-- Second request, at anchor s. -/
def pins₂ (s : Slot f) :
    Pins (g.order₂ f (g.color f (K s))).width :=
  weld (fun i => Bool → Bits ((g.order₂ f (g.color f (K s))).width i))
    (fun p t w => g.sample f π K Y s p.1 p.2 t w.val)
    (fun p =>
      let i := (g.step f π K ^ (g.level p.1 p.2.1).val) s
      g.cat₂ f x i p.1 p.2)

lemma sample_bridges (ac : g.Bridges f K Y) (s a j w) :
    g.sample f π K Y s a j false w = g.sample f π K Y s a j true w := by
  simp only [sample, frag]
  split_ifs with h hw
  · exact ac _ _ _ hw
  · rfl
  · rfl

/-- Converse: the diagonal demand equalities imply all bridge ties,
since the widths suffice (same rounded color along successor cycles). -/
lemma bridges_sample (v : g.Valid₁ f K)
    (e : ∀ s a j w, w < g.stock f (g.color f (K s)) a →
      g.sample f π K Y s a j false w = g.sample f π K Y s a j true w) :
    g.Bridges f K Y := by
  intro i a b h
  change b.val < g.beam f (K i) a at h
  let j : g.Rung := ⟨b.val % g.F.m, Nat.mod_lt _ g.F.m_pos⟩
  let w := b.val / g.F.m
  have num : j.val + g.F.m * w = b.val := Nat.mod_add_div ..
  obtain ⟨s, rfl⟩ := (g.step f π K ^ j.val).surjective i
  have bound : w < g.stock f (g.color f (K s)) a := by
    rw [← g.step_pow_color f π K j.val s]
    apply (Nat.div_lt_iff_lt_mul g.F.m_pos).mpr
    rw [mul_comm]
    exact h.trans_le (g.stocked f _ (v _) a)
  simpa [sample, frag, num, b.isLt, h] using e s a j w bound

/-- Recover exactly the missing ties, despite reindexing by chains! -/
lemma ask₂ (v : g.Valid₁ f K) :
    ∏ s, ask (g.pins₂ f x π K Y s) =
      (check (g.Bridges f K Y) : ℚ) * check (g.Paired₂ f x) := by
  rw [ask_prod, ← SignType.coe_mul, check_pair]
  congr 2
  apply propext
  constructor
  · intro e
    constructor
    · apply g.bridges_sample f π K Y v
      intro s a j w le
      exact congrFun (e s (.inl (a, j))) ⟨w, le⟩
    · intro i j a
      obtain ⟨s, rfl⟩ := (g.step f π K ^ (g.level j a.1).val).surjective i
      exact e s (.inr (j, a))
  · rintro ⟨ac, cat⟩ s (p | p)
    · funext w
      exact g.sample_bridges f π K Y ac s p.1 p.2 w.val
    · exact cat _ _ _

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
