module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ShiftPower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KitBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Tickets: vouchers at scored price

Take an unscored voucher on one power, one sector. The score adjustment
on that sector behaves like the (temporal) bill: linear in placement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Filter
open scoped Ac NNReal
open Tensor (Format)

class BatchAPI : Prop where
  runs {C : Ac.{0}} [Tensor C] (A B : Ports C) (s : Shape)
    (f : s.pos → Mor A.obj B.obj) : (∀ i, Runs A B (f i)) →
    Runs (A.pow s) (B.pow s) (batch A B s f)
  structural {C : Ac.{0}} [Tensor C] (A : Ports C) (s : Shape) : StructuralIso (A.batch s)

variable {C : Ac.{0}} [Tensor C] {k : Kit C} {A B : Ports C}
  {D : Tensor.OnStamp (Tensor.stamp C)} {k' : Kit D.cat}
  {I P Q S L H : Type}

structure Packet (L : Type) where
  shape : Shape
  nonempty : Nonempty shape.pos
  j : shape.pos → L

attribute [instance] Packet.nonempty

namespace Packet

variable (a : Packet L)

def mult : ℝ := Nat.card a.shape.pos

theorem pos : 0 < a.mult := Nat.cast_pos.2 Nat.card_pos

def total : (L → ℝ) →ₗ[ℝ] ℝ where
  toFun s := ∑ i, s (a.j i)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

def data (A B : Ports C) (F : Format S L) (f : L → Mor A.obj B.obj) :=
  (F.sector a.j).indicator (powEntries A B a.shape f)

theorem runs [BatchAPI] {f : L → Mor A.obj B.obj} (F : Format S L)
    {s : Seating A.pos B.pos S H} (hf : s.Runs A B f) :
    s.Runs (A.pow a.shape) (B.pow a.shape) (a.data A B F f) := by
  intro i
  by_cases hi : i ∈ F.sector a.j
  · rw [data, Set.indicator_of_mem hi]
    exact BatchAPI.runs (s.portsIn A) (s.portsOut B) a.shape (fun k => f (i k)) (fun _ => hf _)
  rw [data, Set.indicator_of_notMem hi]
  exact .zero _ _

theorem shift (φ : Shift k k') (A B : Ports C) (F : Format S L) (f : L → Mor A.obj B.obj) :
    (fun i => φ.map (a.data A B F f i)) = a.data (C := D.cat) A B F (φ.map ∘ f) := by
  funext i
  unfold data
  by_cases hi : i ∈ F.sector a.j
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    exact φ.map_powEntries ..
  rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  exact φ.map_zero

end Packet

/-- Voucher for the packet, with fixed slack ε. -/
structure Ticket (C : Ac.{0}) [Tensor C] (I P Q S L : Type) extends Voucher C I P Q S where
  a : Packet L
  err : ℝ

def Ticket.quote (v : Ticket C I P Q S L) (m z : ℝ) (σ : L → ℝ) (times : Schedule P Q S) :=
  v.a.mult * z - v.a.total σ + m * v.err - v.bill times

theorem good_pow (ha : A.Good k.good) (s : Shape) : (A.pow s).Good k.good := by
  intro i
  rw [Ports.pow_wire]
  induction s with
  | one => exact k.good_unit
  | leaf => exact ha _
  | pair _ _ h g => exact (h i).tensor (g i)

variable {R : Ledger I H} {t : Timer I} [Zero H] [Finite L]

/-- Scored price at a seating. -/
abbrev value (p : Price C H) (A B : Ports C) (F : Format S L) (f : L → Mor A.obj B.obj)
    (s : Seating A.pos B.pos S H) (σ : L → ℝ) :=
  p.score.val (s.portsIn A) (s.portsOut B) (F.map s.place) σ f

abbrev Ticket.Valid (R : Ledger I H) (t : Timer I) (k : Kit C) (A B : Ports C)
    (F : Format S L) (f : L → Mor A.obj B.obj) (check : Set (Seating A.pos B.pos S H))
    (v : Ticket C I A.pos B.pos S L) :=
  R.Valid t k (A.pow v.a.shape) (B.pow v.a.shape) (.pi fun _ => F) (v.a.data A B F f)
    check v.err v.toVoucher

variable {F : Format S L} {f : L → Mor A.obj B.obj}

theorem value_le {p : Price C H} (hp : p.ScoreLaw k.good)
    {s : Seating A.pos B.pos S H} {σ : L → ℝ}
    (ha : A.Good k.good) (hb : B.Good k.good) (hf : s.Runs A B f) (hσ : F.LocalSum σ) (z : ℝ) :
    value p A B F f s σ ≤ ↑z ↔
    ∀ a : Packet L,
      s.value p (A.pow a.shape) (B.pow a.shape) (.pi fun _ => F) (a.data A B F f) ≤
        ↑(a.mult * z - a.total σ) := by
  rw [value, hp.sector _ (show Allowed _ (s.portsIn A) (s.portsOut B) F σ f from ⟨ha, hb, hσ, hf⟩)]
  have iff (x : WithBot ℝ) (c d : ℝ) : x ≤ ↑(c - d) ↔ x + ↑d ≤ ↑c := by
    cases x with
    | bot => simp
    | coe => rw [← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe, le_sub_iff_add_le]
  simp only [Seating.value, Format.map_pi, iff, Packet.mult,
    WithBot.coe_mul, WithBot.coe_natCast, finsum_eq_sum_of_fintype]
  constructor
  · exact fun h a => h a.shape a.j
  · intro h shape hpos j; exact h ⟨shape, hpos, j⟩

variable [QLinear C]

structure Issuance (R : Ledger I H) (k : Kit C) (b : Deck I C H) (p : Price C H) : Prop where
  cert : R.cert k b p
  score : p.ScoreLaw k.good

variable {s : Seating A.pos B.pos S H} {σ : L → ℝ}
  {check : Set (Seating A.pos B.pos S H)} {m z : ℝ}
  {v : Ticket C I A.pos B.pos S L}

variable [BatchAPI]

section Shift

variable [QLinear D.cat] {b : Deck I D.cat H} {p : Price D.cat H}

omit [QLinear C] in
theorem Ticket.Valid.pay_shift
    (hv : v.Valid R t k A B F f check)
    (φ : Shift k k') (hp : Issuance R k' b p)
    (ha : A.Good k'.good) (hb : B.Good k'.good)
    (hs : s ∈ check)
    (hf : s.Runs (C := D.cat) A B (φ.map ∘ f)) (hσ : F.LocalSum σ)
    (hz : value p A B F (φ.map ∘ f) s σ ≤ ↑z) :
    b.call (v.src.place s.paint s.across0) (v.tgt.place s.paint s.across0)
      (fun i => φ.map (v.run i)) (v.quote 1 z σ s.times) = 0 := by
  rw [quote, one_mul]
  apply hv.guarantee φ hp.cert hs
  · erw [v.a.shift φ A B F f]
    exact v.a.runs F hf
  · erw [v.a.shift φ A B F f]
    exact (value_le hp.score ha hb hf hσ z).mp hz v.a

theorem capture_shift
    (hR : R.Certified t) (φ : Shift k k') (hp : Issuance R k' b p)
    (ha : A.Good k.good) (hb : B.Good k.good)
    (hf : s.Runs (C := D.cat) A B (φ.map ∘ f)) (hσ : F.LocalSum σ)
    (hz : ↑z < value p A B F (φ.map ∘ f) s σ)
    (hc : check.Finite) (hm : 0 < m) :
    ∃ v : Ticket C I A.pos B.pos S L,
      v.Valid R t k A B F f check ∧
      0 < b.call (v.src.place s.paint s.across0) (v.tgt.place s.paint s.across0)
        (fun i => φ.map (v.run i)) (v.quote m z σ s.times) := by
  have ha' : A.Good k'.good := by
    intro i; unfold Kit.good; erw [φ.fits]; exact ha i
  have hb' : B.Good k'.good := by
    intro i; unfold Kit.good; erw [φ.fits]; exact hb i
  rw [← not_le, value_le hp.score ha' hb' hf hσ] at hz
  push Not at hz
  obtain ⟨a, hz⟩ := hz
  obtain ⟨w, hlo, hhi⟩ := WithBot.lt_iff_exists_coe_btwn.mp hz
  let y := a.mult * z - a.total σ
  let ε := (w - y) / m
  have hε : 0 < ε := div_pos (sub_pos.mpr (WithBot.coe_lt_coe.mp hlo)) hm
  have he : y + m * ε = w := by rw [mul_div_cancel₀ _ hm.ne']; ring
  obtain ⟨v, hv, low⟩ := hR.capture (F := .pi fun _ : a.shape.pos => F) (f := a.data A B F f)
    (good_pow ha a.shape) (good_pow hb a.shape) φ hp.cert s
    (by erw [a.shift φ A B F f]; exact a.runs F hf) w
    (by erw [a.shift φ A B F f]; exact hhi)
    check hc ε hε
  refine ⟨⟨v, a, ε⟩, hv, ?_⟩
  rw [← he] at low
  exact low

end Shift

variable {b : Deck I C H} {p : Price C H}

theorem Ticket.Valid.pay
    (hv : v.Valid R t k A B F f check)
    (hp : Issuance R k b p)
    (ha : A.Good k.good) (hb : B.Good k.good)
    (hs : s ∈ check)
    (hf : s.Runs A B f) (hσ : F.LocalSum σ)
    (hz : value p A B F f s σ ≤ ↑z) :
    b.call (v.src.place s.paint s.across0) (v.tgt.place s.paint s.across0)
      v.run (v.quote 1 z σ s.times) = 0 := by
  let : QLinear (Tensor.onStamp C).cat := inferInstanceAs (QLinear C)
  exact hv.pay_shift (.refl k) hp ha hb hs hf hσ hz

theorem capture
    (hR : R.Certified t) (hp : Issuance R k b p)
    (ha : A.Good k.good) (hb : B.Good k.good)
    (hf : s.Runs A B f) (hσ : F.LocalSum σ)
    (hz : ↑z < value p A B F f s σ)
    (hc : check.Finite) (hm : 0 < m) :
    ∃ v : Ticket C I A.pos B.pos S L,
      v.Valid R t k A B F f check ∧
      0 < b.call (v.src.place s.paint s.across0) (v.tgt.place s.paint s.across0)
        v.run (v.quote m z σ s.times) := by
  let : QLinear (Tensor.onStamp C).cat := inferInstanceAs (QLinear C)
  exact capture_shift hR (.refl k) hp ha hb hf hσ hz hc hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
