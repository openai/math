module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Engine
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Ribbon

/-!
# Compiled form
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

open Ribbon

namespace Engine

variable (E : Engine)

/-- Input split. -/
def pins (i) (x : E.Input) : Pins (E.T.req i).width :=
  fun j t => static (d := fun i => (E.T.req i).width j)
    (by simpa using congrFun E.T.width j) (x j t) i

lemma pins_rel {x x'} (i s) (h : E.r.layout.rel s x x') :
    (E.T.req i).layout.rel s (E.pins i x) (E.pins i x') := by
  rw [Request.rel] at *
  rw [E.T.edge]
  intro j t e
  unfold pins; rw [h j t e]

lemma pins_ask (x) : ∏ i, ask (E.pins i x) = ask x := by
  unfold ask
  by_cases h : ∀ j, x j false = x j true
  · simp [pins, h]
  rw [ite_eq_right h]
  obtain ⟨j, ne⟩ := not_forall.mp h
  have fail : ¬ ∀ i, E.pins i x j false = E.pins i x j true := by
    intro g; exact ne (Equiv.injective _ (funext g))
  obtain ⟨i, d⟩ := not_forall.mp fail
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun g => d (g j)))

lemma pins_wire (i) : Gates (E.pins i) 0 := by
  unfold pins
  wire [static_wire]; oom

/-- Sign on one small block, ignoring unused bits. -/
def cellSign (s i) (t : Bits (E.len i))
    (x : Pins (E.T.req i).width) (v : E.M.A → Bits E.s) :=
  (E.leaf i t).sign s x (fun a => take ((E.info i t).width a).is_le (v a))

/-- Payload edge's piece lengths. -/
def slots (t : E.Tag) (a : E.M.A) (i) := (E.info i (t i)).width a

/-- Product of signs of leaves chosen by tag. -/
def output (s : E.M.S) (t : E.Tag) (x : E.Input) (v : E.BusMap) : SignType :=
  let vv := fun a => gather (E.slots t a) (v a)
  ∏ i, E.cellSign s i (t i) (E.pins i x) (fun a => vv a i)

lemma output_local {s t x x'} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : ∀ a, E.M.At s a → v a = v' a) :
    E.output s t x v = E.output s t x' v' := by
  refine Finset.prod_congr rfl fun i _ =>
    (E.leaf i (t i)).local_sign s (E.pins_rel i s h) ?_
  intro a e; simp only [g a e]

/-- Check metadata. -/
def checked (s) (k : E.Code) (t : E.Tag) (x : E.Input) (v : E.BusMap) :=
  keep (E.code t = k) (E.output s t x v)

/-- Tag decode. -/
def tags : Bits E.headLen ≃ E.Tag := static rfl

/-- Check header and emit. -/
def emit (s) (k : E.Code) (x : E.Input) (y : Stock E.head) (v : E.BusMap) :=
  let t := E.tags (Market.hear s y)
  keep (Market.audible s y) (E.checked s k t x v)

lemma emit_local {s k x x'} {y y' : Stock E.head} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : E.M.Sees s y y')
    (p : ∀ a, E.M.At s a → v a = v' a) :
    E.emit s k x y v = E.emit s k x' y' v' := by
  simp only [emit, checked, g.audible_eq, g.hear_eq, E.output_local h p]

lemma emit_sum (k x v) :
    (∑ y, ∏ s, (E.emit s k x y v : ℚ)) =
      ∑ t, if E.code t = k then ∏ s, (E.output s t x v : ℚ) else 0 := by
  refine (Market.sum_broadcast (fun s z => E.checked s k (E.tags z) x v)).trans ?_
  refine Fintype.sum_equiv E.tags _ _ (fun z => ?_)
  split <;> simp [checked, keep, *]

/-- Compiled form. -/
def form : Form E.M.S E.M.A E.r.width E.w E.b where
  valid := E.valid
  sign s k x y :=
    E.emit s k x (fun a => take (E.head_le a) (y a)) (fun a => drop (E.head a) (y a))

lemma digit_local (s) (k : E.Code) (x x' : E.Input) (y y' : Load k)
    (h : ∀ i t, E.r.edge i t = s → x i t = x' i t)
    (g : ∀ a t, E.M.edge a t = s → y a = y' a) :
    E.form.digit k x y s = E.form.digit k x' y' s := by
  have p a (e : E.M.At s a) : pad y a = pad y' a := by
    obtain ⟨t, e⟩ := e; unfold pad; rw [g a t e]
  refine E.emit_local ((E.r.rel ..).mpr h) ?_ ?_ <;> intro a e <;> simp only [p a e]

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
