module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage

/-! Active stock: decode a row from public graph/exponent/etc + private metadata words. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Gate code. -/
@[oom_inline] abbrev Code := Bits f.codeBits

/-- Position type. -/
@[oom_inline] abbrev Pos := f.B × f.X

/-- Private metadata by position. -/
@[oom_inline] abbrev File := f.Pos → Word c

end Format

/-- Static memory and codec. -/
structure Stock (f : Format c) where
  p : Placement c f.B
  o : Offset c f.X
  short : Word c → f.Code
  decode : f.Code → Gate f.D f.J

/-- Exponent range during iteration (bounds are deliberately loose). -/
@[oom_hint] def radius (c : Scale) := c.E * c.H ^ 20

variable (f : Format c)

/-- Public data (not including explicit width tables). -/
structure Header where
  graph : f.Graph
  lines : f.Lines
  exponent : Signed (radius c)

derive_bus Header f only finite

variable {f : Format c}

namespace Stock

variable (s : Stock f)

/-- Tape for the file. -/
def tape := s.p.tape s.o

/-- Decode gate via short code. -/
def gate (w : Word c) := s.decode (s.short w)

/-- Decode row (wiring public, widths from private file). -/
def row (a : Header f) (b : f.File) : f.Row :=
  ⟨a.graph, s.gate ∘ b⟩

/-- Invariant during iteration. -/
structure Valid (weight : Weight) (limit : ℕ) (a : Header f) (b : f.File) : Prop where
  thin : a.lines.Thin
  good : (s.row a b).web.Good
  small : (s.row a b).Small
  load z : (s.row a b).web.load z ≤ f.loadCap
  safe : (s.row a b).web.potential weight ≤ limit

/-- Dyadically weighted row. -/
def value (a : Header f) (b : f.File) (x : c.Exterior) : ℚ :=
  2 ^ a.exponent.val * ((s.row a b).eval (a.lines.ext (air x)) : ℚ)

/-- Header-file stage with potential target. -/
abbrev stage (weight : Weight) (limit : ℕ) : Stage c where
  Public := Header f
  Local := f.File
  view := s.tape.get
  ok := s.Valid weight limit
  value := s.value

namespace Valid

variable {s : Stock f} {weight : Weight} {limit : ℕ} {a : Header f} {b : f.File}

lemma W (h : s.Valid weight limit a b) : (s.row a b).web.W ≤ limit := by
  exact_mod_cast ((s.row a b).web.potential_ge weight).trans h.safe

/-- Large absolute exponent: can discard using magnitude bound and integrality. -/
lemma far (h : s.Valid weight limit a b) (x : c.Exterior)
    (e : aim c + limit ≤ a.exponent.val.natAbs) :
    Near (aim c) (s.value a b x) 0 := by
  refine Near.far _ (Coeff.mono ⟨⟨_, rfl⟩, ?_⟩ h.W) e
  exact_mod_cast (s.row a b).abs_eval_le h.small _

end Valid
end Stock

/-- Any metadata with a small type can occupy one word. -/
lemma file_encode {A : Type} [Finite A] (h : Nat.clog 2 (Nat.card A) ≤ word c) :
    Nonempty (A ↪ Word c) := by
  let := Fintype.ofFinite A
  exact Function.Embedding.nonempty_of_card_le (by oom)

/-- Word allocation in this format. -/
def spacing (f : Format c) : Offset c f.X := offset (by oom)

lemma place {B : Type} [Finite B] (n) (room : n < c.p)
    (small : Nat.card B ≤ c.E / c.H * c.p ^ 4) :
    ∃ p : Placement c B, p.start = floorAt c n :=
  placement _ (by oom) (by oom)

/-- Install a given gate description type as long as it fits the code budget. File placed in
a given slot. -/
lemma Stock.create (f : Format c) (n : ℕ) (room : n < c.p) {A : Type} [Finite A]
    (read : A → Gate f.D f.J) (small : Nat.clog 2 (Nat.card A) ≤ f.codeBits) :
    ∃ (s : Stock f) (write : A ↪ Word c),
      s.p.start = floorAt c n ∧ ∀ a, s.gate (write a) = read a := by
  let := Fintype.ofFinite A
  obtain ⟨p, hp⟩ := place (B := f.B) n room (by oom)
  obtain ⟨k⟩ : Nonempty (A ↪ f.Code) := Function.Embedding.nonempty_of_card_le (by oom)
  obtain ⟨w⟩ := file_encode (A := f.Code) (c := c) (by oom)
  let d := Function.extend k read (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
  refine ⟨⟨p, spacing f, Function.invFun w, d⟩, k.trans w, hp, fun a => ?_⟩
  change d (Function.invFun w (w (k a))) = _
  rw [Function.leftInverse_invFun w.injective]
  exact k.injective.extend_apply ..

lemma prod_yes {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, yes (P i) = yes (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [yes, h]
  rw [show yes (∀ i, P i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma cast_bitSign (P : Prop) : (bitSign P : ℚ) = yes P := by
  by_cases h : P <;> simp [bitSign, yes, h]

end OAI.NumberTheory.HeckeWeil.Flats.Press
