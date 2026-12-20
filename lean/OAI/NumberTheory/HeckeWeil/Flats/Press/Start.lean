module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stock
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Seed

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

/-- Stage with no data. -/
abbrev emptyStage {c : Scale} (value : c.Exterior → ℚ) : Stage c where
  Public := Unit
  Local := Unit
  view _ := ()
  ok _ _ := True
  value _ _ := value

namespace Seed

variable {c : Scale} (g : c.Prepared)

/-- Initial stage: prepared value. -/
abbrev origin := emptyStage (g.eval (unlane c))

/-- Initial potential bound. -/
@[oom_hint] def big (c : Scale) := c.E * c.s ^ ⌜500⌝

variable (D : Alphabet) (dirs : Nat.card D.ty ≤ c.M)

/-- Start progress `1`. -/
abbrev fmt (dirs : Nat.card D.ty ≤ c.M) : Format c where
  n := hi c
  high := le_rfl
  progress := 1
  started := le_rfl
  early := by oom
  B := Fin g.n
  bases := by oom
  bus_size := by oom
  D := D
  dirs := dirs
  J := alphabet Unit
  slots := by simp

variable (e : Scale.Dir ↪ D)

include e in
lemma potential (j) (w : Weight) (ha : w.a ≤ c.M) (hb : w.b ≤ c.M) :
    (row e g j).web.potential w ≤ big c := by
  let r := (row e g j).web
  let n := Fintype.card (Fin g.n × First c)
  let l := 12 * L c
  have W : r.W ≤ n * l := by
    unfold r; rw [Seed.W]
    oom
  have hv : r.V ≤ (n : ℝ) * l := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have en : r.energy = (n : ℝ) * (l : ℝ) ^ 2 := by
      unfold r Fabric.energy
      simp_rw [load]
      rw [sum_const, nsmul_eq_mul, card_univ]
    rw [en]
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * (l : ℝ) ^ 2) := by gcongr; exact r.n_le
      _ = _ := by ring
  change w.a * r.W + w.b * r.V ≤ _
  have : 0 ≤ r.V := Real.sqrt_nonneg _
  calc
    _ ≤ (c.M : ℝ) * ((n : ℝ) * l) + (c.M : ℝ) * ((n : ℝ) * l) := by gcongr; exact_mod_cast W
    _ ≤ _ := by norm_cast; oom

/-- Initial header for exponent. -/
def head (dirs : Nat.card D.ty ≤ c.M) (e : Scale.Dir ↪ D)
    (j : c.GraphIndex) : Header (fmt g D dirs) :=
  ⟨graph e g, lines g, ⟨j.val, by oom⟩⟩

/-- Job parameters. -/
@[oom_inline] abbrev Token (c : Scale) := Params c × Bool

/-- Gate description adding lane. -/
@[oom_inline] abbrev Message (c : Scale) := Token c × First c

/-- Job parameters by exponent and base. -/
def token (j : c.GraphIndex) (v : Fin g.n) : Token c := (params g v, g.flag v j)

/-- Canonical initial file. -/
def make (write : Message c ↪ Word c) (j) (z : Fin g.n × First c) :=
  write (token g j z.1, z.2)

variable (s : Stock (fmt g D dirs))

/-- Local word test (empty statistics). -/
def test (write : Message c ↪ Word c) (z : Token c) (y : First c)
    (box : Unit → Bits c.q) : Mark Empty :=
  (s.o.see (box ()) y = write (z, y), Empty.elim)

/-- Verification job per base. -/
def work (v : Validator c (Token c) Unit Empty) (j : c.GraphIndex) (b : Fin g.n) : c.Job :=
  v.job (token g j b) Empty.elim (fun _ => s.p.loc b)

/-- Charge flag circuits (part of `Prepared`). -/
lemma gates (v : Validator c (Token c) Unit Empty) :
    Gates (fun p : Unit × c.GraphIndex =>
      (head g D dirs e p.2, True, work g D dirs s v p.2))
      (1 * charge c - 1) := by
  let task (b : Fin g.n) (flag : Bool) :=
    v.job (params g b, flag) Empty.elim (fun _ => s.p.loc b)
  change Gates (fun p : Unit × c.GraphIndex =>
    (head g D dirs e p.2, True, fun b => task b (g.flag b p.2))) _
  wire [head, g.gates]; oom

set_option synthInstance.maxSize 1024 in -- `Finite` for the message
/-- Thus one `Advance` using one slot. -/
lemma start (weight : Weight) (ha : weight.a ≤ c.M) (hb : weight.b ≤ c.M)
    (limit : ℕ) (l : big c ≤ limit) (e : Scale.Dir ↪ D) :
    ∃ s : Stock (fmt g D dirs), Advance (origin g) (s.stage weight limit) 0 1 := by
  obtain ⟨s, w, bot, read⟩ := Stock.create (fmt g D dirs) 0 (by oom)
    (fun z : Message c => gate e z.1.1 z.1.2 z.2)
    (by unfold Format.codeBits; dsimp only [fmt]; oom)
  obtain ⟨v, hv⟩ := Validator.build (test g D dirs s w) (fun z y label =>
    ((s.o.read (label ()) y).map (fun r => (r = w (z, y), Empty.elim))).le (by intro; oom))
    (by oom) (by simp) (by oom) (by oom) (show 0 < c.p by oom)
  have eq (j) : s.row (head g D dirs e j) (make g w j) = row e g j := by
    have h : s.gate ∘ make g w j = (row e g j).gate := funext fun _ => read _
    unfold Stock.row; rw [h]; rfl
  refine ⟨s,
    { Seed := c.GraphIndex
      Secret := (fmt g D dirs).File
      Index := Fin g.n
      tape := s.tape
      need := v.Need (test g D dirs s w)
      valid := fun _ _ j z => z = make g w j
      info := fun _ => head g D dirs e
      hide := fun _ z => z
      jobs := fun _ j => (True, work g D dirs s v j) },
    { width_le := by change width c.GraphIndex ≤ _; oom
      count := by change Nat.card (Fin g.n) ≤ _; oom
      before := by
        have := s.p.before s.o
        rw [bot, floorAt, zero_mul, zero_add] at this
        rw [floorAt, zero_add, one_mul]
        exact this
      after := fun _ => by simp [floorAt]
      dict := hv
      gates := gates g D dirs e s v
      view := fun _ => rfl
      ok := ?_
      load := ?_
      test := ?_
      near := ?_ }⟩
  · intro _ _ j z _ h
    change z = _ at h; subst z
    change s.Valid weight limit (head g D dirs e j) _
    refine ⟨thin g, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
    · exact good ..
    · exact small e g j
    · intro z; rw [load]; oom
    · exact (potential g D e j weight ha hb).trans (by exact_mod_cast l)
  · intro _ _ j _ p _ _
    change (∑ b, (work g D dirs s v j b).uses p) ≤ _
    simp only [work, v.uses, Fintype.sum_unique]
    exact (s.p.charge p).trans (by oom)
  · intro _ u j d x _ need
    change v.Need (test g D dirs s w) d at need
    change audit d x u (True, work g D dirs s v j) = yes (s.tape.get u = make g w j)
    rw [audit, ite_eq_left trivial]
    unfold Validator.Need at need
    simp_rw [work, need, cast_bitSign]
    rw [prod_yes]
    apply congrArg yes
    simp only [Claims, test]
    apply propext
    constructor
    · intro h; funext ⟨b, y⟩; exact (h b).1 y
    · exact fun h b => ⟨fun y => congrFun h (b, y), fun k => k.elim⟩
  · intro _ _ x _
    simp only [Draft.pay, Stock.stage]
    simp_rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), Stock.value, eq]
    dsimp only [head]
    suffices (g.eval (unlane c) x) = _ from this ▸ Near.refl _
    exact sum_congr rfl fun j _ => congrArg (_ * ·) (eval e g j x).symm

end OAI.NumberTheory.HeckeWeil.Flats.Press.Seed
