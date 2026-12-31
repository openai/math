module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space

/-!
# Detection tests and principal conclusion (detec:main)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

def suffixSum (w : Weight n) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.Ici j, w i

def phase (z : ℂ) := z / (‖z‖ : ℂ)

/-- Data for one comparison. `X` is the space at `q`, `Y` at `p`. -/
structure Trial (n : ℕ) where
  X : Space n
  Y : Space n
  Q : ℝ
  P : ℝ
  Q_pos : 0 < Q
  P_pos : 0 < P
  C : ℝ
  row : Y.V →ₗ[ℂ] ℂ
  ε : ℝ
  ε_pos : 0 < ε

/-- Candidate station (first component `l` for q; second `k` for p). -/
abbrev Stop (n : ℕ) := Lag n × Lag n

def prev (t : Weight n) (i : Fin n) : ℝ :=
  if i.val = 0 then 0 else t ⟨i.val-1, by omega⟩

def gap (t : Weight n) (i : Fin n) : ℝ := t i - prev t i

namespace Trial

variable (t : Trial n)

def time (s : Stop n) (i : Fin n) : ℝ := s.2 i * t.P

def δ (s : Stop n) (i : Fin n) : ℝ := t.time s i - s.1 i * t.Q

structure Station (s : Stop n) : Prop where
  nonneg_l : 0 ≤ s.1
  mono_l : Monotone s.1
  nonneg_k : 0 ≤ s.2
  mono_k : Monotone s.2
  close : ∀ i, |t.δ s i| < t.ε

abbrev Form := t.X.V →ₗ[ℂ] t.Y.V →ₗ[ℂ] ℂ

def adv (B : t.Form) (s : Stop n) : t.Form where
  toFun x := (B (t.X.step (-s.1) x)).comp (t.Y.step (-s.2))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma adv_apply (B : t.Form) (s) (x y) :
    t.adv B s x y = B (t.X.step (-s.1) x) (t.Y.step (-s.2) y) := rfl

@[simp] lemma adv_zero (B : t.Form) : t.adv B 0 = B := by
  ext; simp [adv_apply, Space.step_zero]

lemma adv_add (B : t.Form) (s h : Stop n) :
    t.adv B (s + h) = t.adv (t.adv B s) h := by
  ext; simp only [adv_apply, Prod.fst_add, Prod.snd_add, neg_add, Space.step_add]; rfl

def Small (B : t.Form) : Prop := ∀ x y, ‖B x y‖ ≤ t.C * ‖x‖ * ‖y‖

structure Meets (B : t.Form) (tests : List (Stop n)) : Prop where
  row : B t.X.z = t.row
  small : t.Small B
  bounds : ∀ s ∈ tests, t.Small (t.adv B s)

/-- Input (detec:tests) about all finite lists. -/
def Feasible : Prop :=
  ∀ tests, (∀ s ∈ tests, t.Station s) → ∃ B, t.Meets B tests

/-- The needed extreme-weight inequalities and nonzero row.
`A` is `A_q` on the left; `H` is `A_p` on the right (so we test row at `-H`). -/
structure Peak (A H : Weight n) (c : ℝ) : Prop where
  upper (a : t.X.Spec) (j : Fin n) :
    suffixSum (a.weight t.Q) j ≤ suffixSum A j
  lower (b : t.Y.Spec) (j : Fin n) :
    suffixSum (-H) j ≤ suffixSum (b.weight t.P) j
  pos : 0 < c
  large : c ≤ ‖t.row (t.Y.piece t.P (-H))‖

/-- Return with separated times. Phases required only at eigenvalues that occur. -/
structure Returns (L : Filter (Stop n)) : Prop where
  sep (i : Fin n) : Tendsto (fun s => gap (t.time s) i) L atTop
  close (i : Fin n) : Tendsto (fun s => t.δ s i) L (𝓝 0)
  phase_l (a : t.X.Spec) (i : Fin n) :
    Tendsto (fun s => phase (a i) ^ s.1 i) L (𝓝 1)
  phase_k (b : t.Y.Spec) (i : Fin n) :
    Tendsto (fun s => phase (b i) ^ s.2 i) L (𝓝 1)

/-- Desired conclusion (detec:principal) at one principal station. -/
def Forced (A : Weight n) (c : ℝ) (s : Stop n) (aux : List (Stop n)) : Prop :=
  (∀ r ∈ s :: aux, t.Station r) ∧
  ∀ B, t.Meets B (s :: aux) → c/2 < ‖t.adv B s (t.X.piece t.Q A) t.Y.z‖

/-- Number bound in `detec:count` (including the final 'can be omitted'). -/
def Few (A : Weight n) (D : ℕ) (aux : List (Stop n)) : Prop :=
  aux.length ≤ D + 1 ∧ (D = 0 → aux = []) ∧
  ((∀ b : t.Y.Spec, b.weight t.P = -A) → aux.length ≤ D)

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
