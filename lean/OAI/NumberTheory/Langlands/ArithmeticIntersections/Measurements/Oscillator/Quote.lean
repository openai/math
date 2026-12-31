module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack

/-!
Quotes of component oscillator measurements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Optional damping threshold on power scores beyond the given cap.
Used by the proof of the vertical matrix bound. -/
abbrev Penalty := Var → Option ℕ

def noPenalty : Penalty := fun _ ↦ none

/-- Pair of cap assignments (input and output respectively). -/
abbrev Caps := (Var → ℕ) × (Var → ℕ)

abbrev Ix := Var →₀ ℕ

namespace Port

variable (r : Port)

def rowScore (x : ℝ) : ℝ := -r.bRow * x

def powerScore (d : Option ℕ) (x : ℝ) : ℝ :=
  match d with
  | none => r.bPower * x
  | some n => r.bPower * min x n + r.base * (x - min x n)

def inScore (d : Option ℕ) : ℝ → ℝ :=
  if r.rowFirst then r.rowScore else r.powerScore d

def outScore (d : Option ℕ) : ℝ → ℝ :=
  if r.rowFirst then r.powerScore d else r.rowScore

lemma rowScore_continuous : Continuous r.rowScore := by unfold rowScore; fun_prop

lemma powerScore_continuous (d : Option ℕ) : Continuous (r.powerScore d) := by
  cases d <;> unfold powerScore <;> simp only <;> fun_prop

lemma inScore_continuous (d : Option ℕ) : Continuous (r.inScore d) := by
  unfold inScore; split
  · exact r.rowScore_continuous
  · exact r.powerScore_continuous d

lemma outScore_continuous (d : Option ℕ) : Continuous (r.outScore d) := by
  unfold outScore; split
  · exact r.powerScore_continuous d
  · exact r.rowScore_continuous

end Port

namespace Frame

variable (f : Frame s)

abbrev space (n : ℕ) : Space s where
  grade := 1
  basis i := Fin (n * f.k i + 1)
  bound := by
    refine ⟨n+1, .of_forall fun i ↦ ?_⟩
    rw [Fintype.card_fin,pow_one,Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (f.k_le i)) (s.K_pos i)

/-- Normalized oscillator index. -/
def pos (i : s.ι) (j : ℕ) : ℝ := j / (f.k i : ℝ)

lemma pos_mem (n : ℕ) (i : s.ι) (j : Fin (n * f.k i + 1)) :
    f.pos i j ∈ Set.Icc (0 : ℝ) n := by
  constructor
  · unfold pos; positivity
  · rw [pos,div_le_iff₀ (Nat.cast_pos.mpr (f.k_pos i))]
    exact_mod_cast Nat.le_of_lt_succ j.isLt

def scores (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) : Scores (f.space n) where
  val i j := g (f.pos i j)
  bound := by
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := n)).image hg.abs).bddAbove
    exact ⟨C,.of_forall fun i j ↦ hC ⟨_,f.pos_mem n i j,rfl⟩⟩

def linear (n : ℕ) (c : ℝ) : Scores (f.space n) :=
  f.scores n (c * ·) (by fun_prop)

abbrev line (t c : ℝ) (n : ℕ) : Bundle s :=
  .leaf (f.space n) t (f.linear n c)

abbrev Indices (S : Finset Var) (n : Var → ℕ) (i : s.ι) :=
  ∀ o : S, Fin (n o * f.k i + 1)

abbrev lhs (M : Osc p L) (d : Penalty) (c : Caps) : Bundle s :=
  .split (fun o : M.dom ↦ f.space (c.1 o))
    (fun o ↦ (M.port o).lo)
    (fun o ↦ f.scores _ _ ((M.port o).inScore_continuous (d o)))

abbrev rhs (M : Osc p L) (d : Penalty) (c : Caps) : Bundle s :=
  .split (fun o : M.dom ↦ f.space (c.2 o))
    (fun o ↦ (M.port o).hi)
    (fun o ↦ f.scores _ _ ((M.port o).outScore_continuous (d o)))

def foot (S : Finset Var) (n : Var → ℕ) (i : s.ι) (a : f.Indices S n i) : Ix :=
  Finsupp.onFinset S (fun o ↦ if h : o ∈ S then (a ⟨o,h⟩).val else 0)
    fun _ h ↦ by contrapose! h; simp [h]

end Frame

namespace Osc

/-- The row multi-index, from output (= high endpoint) multi-index
`y` and input (= low endpoint) multi-index `x`. -/
def rowIx (M : Osc p L) (y x : Ix) : Ix :=
  x.filter (fun o ↦ (M.port o).rowFirst) + y.filter (fun o ↦ ¬(M.port o).rowFirst)

def powerIx (M : Osc p L) (y x : Ix) : Ix := M.rowIx x y

/-- Endpoint power factor. -/
def powers (M : Osc p L) (l : L) (j : Ix) : Poly p Var :=
  j.prod fun o n ↦ M.power o l ^ n

/-- Extraction against row index i and power index j. -/
def ex (M : Osc p L) (l : L) (i j : Ix) : Poly p Var →ₗ[QpBar p] QpBar p :=
  (MvPolynomial.lcoeff _ i).comp (LinearMap.mulRight _ (M.powers l j))

/-- Extraction against endpoints in output, input order. -/
def extract (M : Osc p L) (l : L) (y x : Ix) : Poly p Var →ₗ[QpBar p] QpBar p :=
  M.ex l (M.rowIx y x) (M.powerIx y x)

end Osc

/-- A packet of small legs with polynomial entries, and a rack (finite family)
of auxiliary input/output pairs with polynomial entries, to test a component. -/
structure Stamp (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  tag : Tag N
  val : L → tag.Val → s.ι → Poly p Var
  rack : Rack s p L

namespace Stamp

variable (T U : Stamp s p N L)

/-- Rack legality; and each small-leg entry is a product of factors with permissible
growth and chart support. -/
def Legal (M : Osc p L) : Prop :=
  T.rack.Legal M ∧ (∀ l t, M.Legal s l (T.val l t))

abbrev one : Stamp s p N L := ⟨.one, (fun _ _ _ ↦ 1), .nil⟩

abbrev single {I : Type} [Finite I] (x : Book N) (score : I → ℝ)
    (value : L → I → s.ι → Poly p Var) : Stamp s p N L :=
  ⟨.single x score, value, .nil⟩

abbrev pair : Stamp s p N L :=
  ⟨T.tag.pair U.tag, (fun l t ↦ T.val l t.1 * U.val l t.2), T.rack.join U.rack⟩

abbrev pull {L' : Type} (g : L' → L) : Stamp s p N L' :=
  ⟨T.tag, T.val ∘ g, T.rack.pull g⟩

abbrev rename (e : Equiv.Perm Var) : Stamp s p N L :=
  ⟨T.tag, (fun l t i ↦ MvPolynomial.rename e (T.val l t i)), T.rack.rename e⟩

abbrev move {N' : Type} (g : Book N → Book N') : Stamp s p N' L :=
  ⟨T.tag.map g, T.val, T.rack⟩

abbrev shift (c : ℝ) : Stamp s p N L := ⟨T.tag.shift c, T.val, T.rack⟩

/-- Combined entry before extraction. -/
def tile (l : L) (t : T.tag.Val) (i : s.ι) (y : T.rack.dst.Row i) (x : T.rack.src.Row i) :
    Poly p Var :=
  T.val l t i * T.rack.val l i y x

end Stamp

namespace Frame

variable {D : ProbeData.{1}}
variable (f : Frame s) (r : Reader s (QpBar p) N D) (M : Osc p L)

/-- Entrywise extractor for caps c. -/
def kernel (c : Caps) (l : L) (i : s.ι)
    (y : f.Indices M.dom c.2 i) (x : f.Indices M.dom c.1 i) :
    Poly p Var →ₗ[QpBar p] QpBar p :=
  M.extract l (f.foot _ _ _ y) (f.foot _ _ _ x)

abbrev src (d : Penalty) (c : Caps) (T : Stamp s p N L) : Bundle s :=
  f.lhs M d c ⊗ᵦ T.rack.src

abbrev dst (d : Penalty) (c : Caps) (T : Stamp s p N L) : Bundle s :=
  f.rhs M d c ⊗ᵦ T.rack.dst

def entries (c : Caps) (T : Stamp s p N L) (l : L) (t : T.tag.Val) (i : s.ι)
    (y : f.Indices M.dom c.2 i × T.rack.dst.Row i)
    (x : f.Indices M.dom c.1 i × T.rack.src.Row i) : QpBar p :=
  f.kernel M c l i y.1 x.1 (T.tile l t i y.2 x.2)

variable [Finite L]

/-- The measurement with fixed caps, optionally damped. -/
def cap (d : Penalty) (c : Caps) (T : Stamp s p N L) : Probe D L :=
  r.read (f.src M d c T) (f.dst M d c T) T.tag (f.entries M c T)

/-- The measurement (sup over caps), optionally damped. -/
def damp (d : Penalty) (T : Stamp s p N L) : Probe D L :=
  ⨆ c, f.cap r M d c T

/-- The measurement (sup over caps). -/
abbrev quote (T : Stamp s p N L) : Probe D L :=
  f.damp r M noPenalty T

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
