module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Deep

/-!
# Algebras with frequency projections, transport estimates, words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H


/-- The uniform Banach algebra at a center, with frequency projections. -/
structure BandAlg (K : Type) [NontriviallyNormedField K] where
  carrier : Type
  [instNCR : NormedCommRing carrier]
  [instNA : NormedAlgebra K carrier]
  [instUD : IsUltrametricDist carrier]
  [instNO : NormOneClass carrier]
  [instCS : CompleteSpace carrier]
  norm_pow (x : carrier) (n : ℕ) : ‖x^n‖ = ‖x‖^n
  pr : Prism carrier
  proj_norm_le (P : Page) (U : Cell) (x : carrier) :
    ‖pr.proj P U x‖ ≤ ‖x‖
  proj_smul (P : Page) (U : Cell) (c : K) (x : carrier) :
    pr.proj P U (c • x) = c • pr.proj P U x

variable {K : Type} [NontriviallyNormedField K]

instance : CoeSort (BandAlg K) Type := ⟨BandAlg.carrier⟩

attribute [instance]
  BandAlg.instNCR
  BandAlg.instNA
  BandAlg.instUD
  BandAlg.instNO
  BandAlg.instCS

namespace BandAlg

variable (A : BandAlg K)

lemma deep_proj (P : Page) (U : Cell) {x : A} {b : ℝ} (h : Deep b x) :
    Deep b (A.pr.proj P U x) := h.of_norm_le (A.proj_norm_le P U x)

instance : Nontrivial A := ⟨0,1, fun h ↦ by simpa using congrArg norm h⟩

lemma continuous_proj (P : Page) (U : Cell) : Continuous (A.pr.proj P U) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using A.proj_norm_le P U)

lemma deep_idem {x : A} (h : x*x = x) : Deep 0 x := by
  rw [Deep.zero_iff]
  have hh := A.norm_pow x 2
  rw [sq, h] at hh
  nlinarith

lemma deep_listen {L : Type} [Finite L] (e : (L → K) →ₐ[K] A) {f : L → K} {b : ℝ}
    (h : ∀ i, Deep b (f i)) : Deep b (e f) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  rw [← Finset.univ_sum_single f, map_sum]
  refine Deep.sum (fun i _ ↦ ?_)
  have hd := A.deep_idem (x := e (Pi.single i 1)) (by
    rw [← map_mul, ← Pi.single_mul, one_mul])
  have h0 : (Pi.single i (f i) : L → K) = f i • (Pi.single i 1 : L → K) := by
    ext; simp [Pi.single_apply]
  rw [h0, map_smul]
  simpa using (h i).smul hd

end BandAlg

/-- One-directional comparison under a change of center. A related pair of weight
`h` incurs a loss in valuation of at most `h`. -/
structure Shuttle (A B : BandAlg K) where
  Rel : ℝ → A → B → Prop
  mono {h h' : ℝ} {x : A} {y : B} : Rel h x y → h ≤ h' → Rel h' x y
  closed (h : ℝ) : IsClosed {p : A × B | Rel h p.1 p.2}
  zero (h : ℝ) : Rel h 0 0
  one : Rel 0 1 1
  smul (k : K) {h : ℝ} {x : A} {y : B} : Rel h x y → Rel h (k • x) (k • y)
  add {h : ℝ} {x x' : A} {y y' : B} : Rel h x y → Rel h x' y' → Rel h (x+x') (y+y')
  mul {h h' : ℝ} {x x' : A} {y y' : B} : Rel h x y → Rel h' x' y' → Rel (h+h') (x*x') (y*y')
  loss {h b : ℝ} {x : A} {y : B} : Rel h x y → Deep b x → Deep (b-h) y

namespace Shuttle

variable {A B : BandAlg K} (s : Shuttle A B) {h : ℝ} {x x' : A} {y y' : B}

lemma neg (r : s.Rel h x y) : s.Rel h (-x) (-y) := by simpa using s.smul (-1) r

lemma sub (r : s.Rel h x y) (r' : s.Rel h x' y') : s.Rel h (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact s.add r (s.neg r')

lemma pow (r : s.Rel h x y) (n : ℕ) : s.Rel (n*h) (x^n) (y^n) := by
  induction n with
  | zero => simpa using s.one
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, pow_succ]
    exact s.mul ih r

variable {ι : Type*} {t : Finset ι} {f : ι → A} {g : ι → B}

lemma sum (r : ∀ i ∈ t, s.Rel h (f i) (g i)) :
    s.Rel h (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.zero h
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at r
    exact s.add r.1 (ih r.2)

lemma prod {a : ι → ℝ} (r : ∀ i ∈ t, s.Rel (a i) (f i) (g i)) :
    s.Rel (∑ i ∈ t, a i) (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.one
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at r
    exact s.mul r.1 (ih r.2)

end Shuttle

/-- Words used to probe signals. -/
inductive Word (K α : Type)
| const (c : K)
| atom (i : α)
| add (u v : Word K α)
| mul (u v : Word K α)
| proj (P : Page) (U : Cell) (u : Word K α)

abbrev TestWord (K D : Type) := Word K (D → K)

namespace Word

variable {α β : Type}

def eval (A : BandAlg K) (f : α → A) : Word K α → A
  | const c => algebraMap K A c
  | atom i => f i
  | add u v => eval A f u + eval A f v
  | mul u v => eval A f u * eval A f v
  | proj P U u => A.pr.proj P U (eval A f u)

variable (A : BandAlg K) (f : α → A)

@[simp] lemma eval_const (c : K) : (const c).eval A f = algebraMap K A c := rfl
@[simp] lemma eval_atom (i : α) : (atom i).eval A f = f i := rfl
@[simp] lemma eval_add (u v : Word K α) : (add u v).eval A f = u.eval A f + v.eval A f := rfl
@[simp] lemma eval_mul (u v : Word K α) : (mul u v).eval A f = u.eval A f * v.eval A f := rfl
@[simp] lemma eval_proj (u : Word K α) (P : Page) (U : Cell) :
    (proj P U u).eval A f = A.pr.proj P U (u.eval A f) := rfl

def smul (c : K) (w : Word K α) := mul (.const c) w
def neg (w : Word K α) := smul (-1) w
def sub (u v : Word K α) := add u v.neg

@[simp] lemma eval_smul (c : K) (w : Word K α) :
    (smul c w).eval A f = c • w.eval A f := by simp [smul, Algebra.smul_def]
@[simp] lemma eval_neg (w : Word K α) : w.neg.eval A f = -(w.eval A f) := by simp [neg]

@[simp] lemma eval_sub (u v : Word K α) : (sub u v).eval A f = u.eval A f - v.eval A f := by
  simp [sub, sub_eq_add_neg]

def pow (w : Word K α) : ℕ → Word K α
  | 0 => .const 1
  | n+1 => (pow w n).mul w

@[simp] lemma eval_pow (w : Word K α) (n : ℕ) :
    (pow w n).eval A f = w.eval A f ^ n := by induction n <;> simp_all [pow, pow_succ]

def sum {ι : Type*} (s : Finset ι) (w : ι → Word K α) : Word K α :=
  s.toList.foldr (fun i u => (w i).add u) (.const 0)

@[simp] lemma eval_sum {ι : Type*} (s : Finset ι) (w : ι → Word K α) :
    (sum s w).eval A f = ∑ i ∈ s, (w i).eval A f := by
  simp only [sum]
  trans (s.toList.map (fun i ↦ (w i).eval A f)).sum
  · induction s.toList <;> simp_all
  simp

/-- Substitution. -/
def bind (g : α → Word K β) : Word K α → Word K β
  | .const c => .const c
  | .atom i => g i
  | .add u v => .add (bind g u) (bind g v)
  | .mul u v => .mul (bind g u) (bind g v)
  | .proj P U u => .proj P U (bind g u)

lemma eval_bind (w : Word K β) (g : β → Word K α) :
    (bind g w).eval A f = w.eval A (fun i ↦ (g i).eval A f) := by
  induction w <;> simp_all [bind]

def lower (p : α → ℝ) : Word K α → ℝ
  | .const c => -Real.log ‖c‖
  | .atom i => p i
  | .add u v => min (lower p u) (lower p v)
  | .mul u v => lower p u + lower p v
  | .proj _ _ u => lower p u

lemma lower_eval (w : Word K α) (p : α → ℝ) (hp : ∀ i, Deep (p i) (f i)) :
    Deep (w.lower p) (w.eval A f) := by
  induction w with
  | const c => exact Deep.algebraMap_iff.mpr (.of_log c)
  | atom i => exact hp i
  | add _ _ ih jh => exact (ih.mono (min_le_left ..)).add (jh.mono (min_le_right ..))
  | mul _ _ ih jh => exact ih.mul jh
  | proj _ _ _ ih => exact A.deep_proj _ _ ih

end Word

lemma exists_lower_testWord {D L : Type} [Finite L] (s : L → D) (w : TestWord K D) :
    ∃ b : ℝ, ∀ (A : BandAlg K) (e : (L → K) →ₐ[K] A),
      Deep b (w.eval A (fun f ↦ e (f ∘ s))) := by
  let := Fintype.ofFinite L
  refine ⟨w.lower (fun f ↦ -Real.log ‖f ∘ s‖), fun A e ↦ Word.lower_eval _ _ _ _
    (fun f ↦ A.deep_listen e (fun i ↦ ?_))⟩
  exact (Deep.of_log (f ∘ s)).of_norm_le (norm_le_pi_norm _ i)

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
