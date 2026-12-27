module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Telescope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet

open Common Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} (s : Springlet X)

/-- Compatibility of b with a crystalline splitting. -/
def Rays (b : DR (base p) X.V) : Prop :=
  ∃ d : s.E.DC, Cris.phi (base p) _ d = d ∧
    Cris.map (base p) s.proj.Vhom d = MatRep.trivCris p ∧
    Cris.toDR (base p) _ d - DR.map (base p) s.inj.Vhom b ∈ DR.fil _ _ 0

variable (j : ℤ)

/-- Inclusion in pole frames. -/
def screen : Matrix (ι ⊕ Unit) ι (AInf p) :=
  X.refract s.E j (.fromRows 1 0)

/-- Projection onto unit (unmodified unit frame). -/
def tint : Matrix Unit (ι ⊕ Unit) (AInf p) :=
  lens (s.E.frame j) 1 (.fromCols 0 1)

/-- Framed retraction. -/
def left : Matrix ι (ι ⊕ Unit) (AInf p) :=
  s.E.refract X j (.fromCols 1 0)

/-- Unit section matrix in frame. -/
def right : Matrix (ι ⊕ Unit) Unit (AInf p) :=
  s.E.shoot j *
    (Matrix.fromRows 0 1).map (algebraMap ℤ_[p] (AInf p))

/-- Unit section in frame. -/
def iris : ι ⊕ Unit → AInf p :=
  s.E.shoot j *ᵥ (algebraMap ℤ_[p] (AInf p) ∘ s.lift)

/-- Turn a kernel column into a lift of p^P. -/
def loan (P : ℕ) (x : ι → AInf p) : ι ⊕ Unit → AInf p :=
  s.screen j *ᵥ x + (p.val ^ P) • s.iris j

/-- loan formally hits a period through horizon N. -/
def Hit (N P : ℕ) (x : ι → AInf p) : Prop :=
  ∃ d : s.E.DC, Cris.phi (base p) _ d = d ∧
    s.E.Represents j (s.E.frame j) N d (s.loan j P x)

variable {j}

lemma right_one (j : ℤ) : s.right j *ᵥ (fun _ => 1) = s.iris j := by
  rw [right, iris, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  cases i <;> simp [Matrix.mulVec, dotProduct, lift]

variable {a : ℤ}

lemma focus_tint (w : s.E.DRWeights 0 a) (j : ℤ) :
    Focus (s.E.frame j) 1 (.fromCols 0 1) (s.tint j) :=
  s.proj.focus_lens (w.isDR.isFrame j) (.triv ..)

lemma focus_right (w : s.E.DRWeights 0 a) (j : ℤ) :
    Focus 1 (s.E.frame j) (.fromRows 0 1) (s.right j) := by
  simpa only [Matrix.one_mul, right] using
    (w.focus_shoot j).mul (MatRep.focus_etale
      (Matrix.fromRows 0 1 : Matrix _ Unit ℤ_[p]))

variable (x : X.DRWeights 0 a) (w : s.E.DRWeights 0 a)
include x w

lemma focus_screen (j : ℤ) :
    Focus (X.frame j) (s.E.frame j) (.fromRows 1 0) (s.screen j) :=
  s.inj.focus_refract x.isDR w.isDR j

lemma focus_left (j : ℤ) :
    Focus (s.E.frame j) (X.frame j) (.fromCols 1 0) (s.left j) :=
  ((x.isDR.isFrame j).splitting (w.isDR.isFrame j) (.triv ..)
      s.inj s.proj (.standard ..) w (.inl (.triv ..))).1.map_descend

/-- Framed splitting. -/
def split (x : X.DRWeights 0 a) (w : s.E.DRWeights 0 a) (j : ℤ) :
    Matrix.Splitting (s.screen j) (s.tint j) :=
  Focus.splitting (s.focus_screen x w j) (s.focus_tint w j) (.standard ..)
    (s.focus_left x w j) (s.focus_right w j)

lemma left_screen (j : ℤ) : s.left j * s.screen j = 1 := (s.split x w j).ri

lemma screen_shoot (j : ℤ) :
    s.screen j * X.shoot j =
      s.E.shoot j * (Matrix.fromRows 1 0).map (algebraMap ℤ_[p] (AInf p)) :=
  MatRep.shoot_focus x w (s.focus_screen x w j)

lemma left_shoot (j : ℤ) :
    s.left j * s.E.shoot j =
      X.shoot j * (Matrix.fromCols 1 0).map (algebraMap ℤ_[p] (AInf p)) :=
  MatRep.shoot_focus w x (s.focus_left x w j)

lemma tau_left {i : ℤ} (h : i ≤ j) :
    X.tau i j * s.left i = s.left j * s.E.tau i j :=
  ((x.focus_tau h).mul (s.focus_left x w i)).eq
    ((s.focus_left x w j).mul (w.focus_tau h)) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet
