module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Log

/-!
# Closing a log: payload

Besides all the log tasks/variables a plate has a *payload*, which
produces the signed contraction we really want. The payload contributes
more tasks and variables. This file assembles the plate, and evaluates
its contribution upon restricting to a genuine history.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

/-- A simple plate backend. Variables of the log are available (read
only) to any task. One common payload LUT with no header or stats. -/
structure Payload {p : Params} {Ω : Type} (m : Log p Ω) (A B P : Type) where
  width : Ω → B → ℕ
  ref : Ω → A → p.Port → Option ((m.V ⊕ B) ⊕ P)
  shift : Ω → A → p.Port → p.Low
  gate : p.Low → (p.Port → Plate.Word) → ℚ
  dig (l x) : Dig (gate l x)

namespace Payload

variable {p : Params} {b : Board} {Ω : Type} {m : Log p Ω} {A B P : Type}
variable (g : Payload m A B P)

abbrev Vars (ω : Ω) := (v : B) → Plate.Row p (g.width ω v)

def atPort (ω : Ω) (y : P → p.Bundle) (x : g.Vars ω) (a : A) (l : p.Low) (i : p.Port) :
    Plate.Word :=
  let r := g.shift ω a i + l
  match g.ref ω a i with
  | none => Plate.nilWord
  | some (.inr z) => ⟨p.w,y z r⟩
  | some (.inl (.inl v)) => m.mem ω (v,r)
  | some (.inl (.inr v)) => (x v).val r


def eval [Fintype A] [Fintype B] (ω : Ω) (y : P → p.Bundle) : ℚ :=
  ∑ x : g.Vars ω, ∏ a, ∏ l, g.gate l (g.atPort ω y x a l)

/-! ## Assembling the plate -/

def logTag (m : Log p Ω) (h : m.H) := num h + 1

abbrev bw (p : Params) := p.q * memBits p

def plate (ω : Ω) : Plate p (m.V ⊕ A) (m.V ⊕ B) P where
  width := Sum.elim (fun _ => bw p) (g.width ω)
  header := Sum.elim (fun v => logTag m (m.spec ω v).tag) (fun _ => 0)
  total := Sum.elim (m.total ω) (fun _ _ => 0)
  ref := Sum.elim
    (fun v i => some (.inl (.inl ((m.spec ω v).addr i))))
    (g.ref ω)
  shift := Sum.elim (fun v => (m.spec ω v).shift) (g.shift ω)

def decode (m : Log p Ω) (z : ℕ) :=
  if h : ∃ t, logTag m t = z then some h.choose else none

lemma decode_zero : decode m 0 = none := by simp [decode,logTag]

lemma decode_log (h : m.H) : decode m (logTag m h) = some h := by
  have e : ∃ t, logTag m t = logTag m h := ⟨_,rfl⟩
  rw [decode,_root_.dite_eq_left e,num_inj (Nat.add_right_cancel e.choose_spec)]


def lut : Plate.LUT p where
  val z l x := (decode m z).elim (g.gate l x)
    (fun h => if (m.tab h l x).ok then 1 else 0)
  stat z l x := (decode m z).elim (fun _ => 0)
    (fun h => (m.tab h l x).stat)
  val_digit z l x := by
    cases decode m z with
    | none => exact g.dig ..
    | some h => rw [Option.elim_some]; split; exact .one; exact .zero
  stat_le z l x i := by
    cases decode m z with
    | none => exact Nat.zero_le _
    | some _ => exact (m.tab ..).le i

abbrev Full (m : Log p Ω) (A B P : Type) := Plate p (m.V ⊕ A) (m.V ⊕ B) P

def left (z : Full m A B P) (x : z.Vars) : m.Mem :=
  fun vl => (x (.inl vl.1)).val vl.2

/-- A task shaped as a log task checks memory and total. -/
lemma factor_log (z : Full m A B P) (y) (x : z.Vars) (a)
    (s : Log.Spec p m.H m.V)
    (hd : z.header a = logTag m s.tag)
    (rf : ∀ i, z.ref a i = some (.inl (.inl (s.addr i))))
    (sh : z.shift a = s.shift) :
    z.factor g.lut y x a =
      if s.Good m.tab (left z x) ∧ s.sum m.tab (left z x) = z.total a then 1 else 0 := by
  have arg : (fun l r => z.words y x a r (s.shift r + l)) = s.args (left z x) := by
    funext l r; unfold Plate.words; rw [rf]; rfl
  rw [Plate.factor,hd,sh]
  unfold Plate.LUT.localFactor
  rw [arg]
  simp only [lut,decode_log,Option.elim_some]
  let out := s.out m.tab (left z x)
  change (if ∀ r, s.sum m.tab (left z x) r = z.total a r then
      (∏ l, if (out l).ok then (1 : ℚ) else 0) else 0) = _
  simp only [← funext_iff]
  split
  · rename_i e
    simp [e,Log.Spec.Good,out,Finset.prod_boole]
  · rename_i e; simp [e]


section
variable (ω : Ω) (cap : memBits p ≤ p.wordMax)

def atHistory (cap : memBits p ≤ p.wordMax) (x : g.Vars ω) : (g.plate ω).Vars
  | .inr v => x v
  | .inl v => ⟨fun l => m.mem ω (v,l), fun l => (m.size ..).trans_le cap,
      by simp [m.size,plate,bw,Params.Low,Params.q]⟩

lemma left_atHistory (x : g.Vars ω) :
    left _ (g.atHistory ω cap x) = m.mem ω := rfl

lemma inj_atHistory : Function.Injective (g.atHistory ω cap) :=
  fun _ _ h => funext fun v => congrFun h (.inr v)

lemma onto_atHistory (x : (g.plate ω).Vars) (hx : left _ x = m.mem ω) :
    x ∈ Set.range (g.atHistory ω cap) := by
  refine ⟨fun v => x (.inr v),funext ?_⟩
  rintro (v|v)
  · exact Subtype.ext (funext fun l => (congrFun hx (v,l)).symm)
  · rfl

variable (y : P → p.Bundle) (x : g.Vars ω)

lemma factor_inl (v : m.V) :
    (g.plate ω).factor g.lut y (g.atHistory ω cap x) (.inl v) = 1 := by
  rw [factor_log _ _ _ _ _ (m.spec ω v) rfl (fun _ => rfl) rfl, left_atHistory,
    _root_.ite_eq_left ⟨m.good ω v,rfl⟩]


lemma factor_inr (a : A) :
    (g.plate ω).factor g.lut y (g.atHistory ω cap x) (.inr a) =
      ∏ l, g.gate l (g.atPort ω y x a l) := by
  have arg : (fun l i => (g.plate ω).words y (g.atHistory ω cap x) (.inr a) i
      ((g.plate ω).shift (.inr a) i + l)) = g.atPort ω y x a := by
    funext l i
    dsimp [Plate.words, plate, atPort]
    rcases g.ref ω a i with _|((v|v)|z) <;> rfl
  rw [Plate.factor]
  unfold Plate.LUT.localFactor
  rw [arg]
  simp [plate,lut,decode_zero]

include cap
variable [Fintype A] [Fintype B] [Fintype m.V]

lemma eval_eq :
    g.eval ω y =
    ∑ x, if left (g.plate ω) x = m.mem ω
         then ∏ a, (g.plate ω).factor g.lut y x a else 0 := by
  apply Fintype.sum_of_injective _ (g.inj_atHistory ω cap)
  · intro x hx
    exact _root_.ite_eq_right (mt (g.onto_atHistory ω cap x) hx)
  · intro x
    rw [_root_.ite_eq_left (left_atHistory ..), Fintype.prod_sum_type]
    simp [factor_inl,factor_inr]

end


/-! ## Validity -/

/-- Communication charge, excluding log references. -/
def cost (ω : Ω) (a : A) (i : p.Port) : ℕ :=
  match g.ref ω a i with
  | some (.inl (.inr v)) => g.width ω v
  | _ => 0

def logCost (m : Log p Ω) (A : Type) :=
  Nat.card (m.V ⊕ A) * (p.portCount * bw p)

def SmallTasks (m : Log p Ω) (A : Type) :=
  Nat.card (m.V ⊕ A) * p.q * hpow p.n (15/100) ≤ p.T * p.P

variable [Fintype A]

structure Valid : Prop where
  tasks : SmallTasks m A
  tags : Nat.card m.H < 2^p.headerBits
  cap : memBits p ≤ p.wordMax
  width (ω v) : g.width ω v ≤ p.q * p.wordMax
  cover (ω v) : ∃ a i, g.ref ω a i = some (.inl (.inr v))
  pins (ω z) : ∃! ai : A × p.Port, g.ref ω ai.1 ai.2 = some (.inr z)
  cost (ω) : 2^(p.s + 5) * (logCost m A + ∑ a, ∑ i, g.cost ω a i) ≤ p.T * p.P

variable [Fintype m.V]

lemma traffic (ω) :
    (∑ a, ∑ i, (g.plate ω).traffic a i) ≤ logCost m A + ∑ a, ∑ i, g.cost ω a i := by
  let fee : m.V ⊕ A → p.Port → ℕ := Sum.elim (fun _ _ => 0) (g.cost ω)
  have pay (a) (i) : (g.plate ω).traffic a i ≤ bw p + fee a i := by
    cases a with
    | inl => exact Nat.le_add_right (bw p) _
    | inr a =>
      dsimp [Plate.traffic, plate, fee, cost]
      rcases g.ref ω a i with _|((v|v)|z) <;> simp
  refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun i _ => pay a i))).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp [logCost,Nat.card_eq_fintype_card,Params.Port,-Fintype.sum_sum_type]
  · simp [fee]


lemma valid (ω) (h : g.Valid) : (g.plate ω).Valid where
  tasks := by rw [← Nat.card_eq_fintype_card]; exact h.tasks
  width := by
    rintro (v|v)
    · exact Nat.mul_le_mul_left _ h.cap
    · exact h.width _ _
  header := by
    rintro (v|a)
    · exact Nat.lt_of_le_of_lt (num_lt (m.spec ω v).tag) h.tags
    · exact pow_pos (by decide) _
  total := by
    rintro (v|a) i
    · change (m.spec ω v).sum _ _ i ≤ _
      unfold Log.Spec.sum
      refine (Finset.sum_le_sum (fun _ _ => Log.Outcome.le _ i)).trans_eq ?_
      simp [Params.Low,Params.q]
    · exact Nat.zero_le _
  has_var := by
    rintro (v|v)
    · obtain ⟨i,hi⟩ := m.self_ref ω v
      exact ⟨.inl v,i,congrArg (fun w => some (Sum.inl (Sum.inl w))) hi⟩
    · obtain ⟨a,i,hr⟩ := h.cover ω v
      exact ⟨.inr a,i,hr⟩
  has_pin z := by
    obtain ⟨⟨a,i⟩,h₁,h₂⟩ := h.pins ω z
    refine ⟨(.inr a,i),h₁,?_⟩
    rintro ⟨v|a',i'⟩ he
    · cases he
    · exact congrArg (Prod.map Sum.inr id) (h₂ (a',i') he)
  traffic := le_trans (Nat.mul_le_mul_left _ (g.traffic ω)) (h.cost ω)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Payload
