module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Unhalved energy on intervals, and filtrations. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory
open scoped ENNReal

variable {L : Type} [Lattice L] [Ranked L] {J : Type}

/-- Integral kernel. -/
def kernel (d : L → ℝ) (U V : L) (t : ℝ) : ℝ :=
  if t ≤ 0 then back d U V t else win d U V t

/-- Twice raw energy of interval. -/
def rent (d : L → ℝ) (U V : L) : ℝ≥0∞ :=
  2 * ∫⁻ t, ENNReal.ofReal (kernel d U V t)

@[ext]
structure Parcel (J : Type) where
  size : ℝ
  due : J → ℝ
  cost : J → ℝ≥0∞

def parcel (d : J → L → ℝ) (U V : L) : Parcel J :=
  ⟨rk V - rk U, fun j => d j V - d j U, fun j => rent (d j) U V⟩

/-- Filtration with specified grade data in order first to last. -/
inductive File (d : J → L → ℝ) : L → L → List (Parcel J) → Prop where
  | empty (U) : File d U U []
  | single {U V} (h : U ≤ V) : File d U V [parcel d U V]
  | append {U V W P Q} (p : File d U V P) (q : File d V W Q) :
      File d U W (P ++ Q)

def costs (P : List (Parcel J)) (j : J) : ℝ≥0∞ :=
  (P.map (·.cost j)).sum

/-- Euler conclusion on an arbitrary filtration, with rebate per grade
(`r` will often be zero). -/
def Funded (P : List (Parcel J)) (detect a : J) (cross : ℝ → J) (r : Parcel J → ℝ) :
    Prop :=
  costs P detect ≠ ∞ →
    costs P a ≠ ∞ ∧
    (∀ t ∈ Set.Ioo 0 1,
      costs P (cross t) ≠ ∞ ∧
      (costs P a).toReal + 2 * t * (P.map r).sum ≤ (costs P (cross t)).toReal)

theorem File.le {d : J → L → ℝ} {U V P} (h : File d U V P) : U ≤ V := by
  induction h with
  | empty => exact le_rfl
  | single h => exact h
  | append _ _ p q => exact p.trans q

variable {M : Type} [Lattice M] [Ranked M] {d : J → L → ℝ} {e : J → M → ℝ}

/-- Comparison of calls when the kernel is unchanged. -/
theorem rent_same {d : L → ℝ} {e : M → ℝ} {U V U' V'}
    (w : ∀ t, win d U V t = win e U' V' t)
    (g : ∀ t, gain d t U V = gain e t U' V') :
    rent d U V = rent e U' V' := by
  unfold rent kernel back; simp_rw [w,g]

/-- Transport along an interval map preserving rank and degree differences. -/
theorem File.transport {U V P} (h : File d U V P) (f : L → M)
    (mono : Monotone f)
    (onto : ∀ a b, U ≤ a → a ≤ b → b ≤ V → ∀ c, f a ≤ c → c ≤ f b →
      ∃ x : L, a ≤ x ∧ x ≤ b ∧ f x = c)
    (size : ∀ a b, U ≤ a → a ≤ b → b ≤ V → rk (f b) - rk (f a) = rk b - rk a)
    (due : ∀ a b, U ≤ a → a ≤ b → b ≤ V → ∀ j, e j (f b) - e j (f a) = d j b - d j a) :
    File e (f U) (f V) P := by
  induction h with
  | empty => exact .empty _
  | @single A B ab =>
    have g (j t x) (l : A ≤ x) (r : x ≤ B) :
        gain (e j) t (f A) (f x) = gain (d j) t A x := by
      rw [gain_eq,gain_eq,size A x le_rfl l r,due A x le_rfl l r]
    have w j t : win (e j) (f A) (f B) t = win (d j) A B t := by
      unfold win
      apply congrArg sSup
      ext y
      constructor
      · rintro ⟨⟨z,l,r⟩,rfl⟩
        obtain ⟨x,l',r',rfl⟩ := onto A B le_rfl ab le_rfl z l r
        exact ⟨⟨x,l',r'⟩,(g j t x l' r').symm⟩
      · rintro ⟨⟨x,l,r⟩,rfl⟩
        exact ⟨⟨f x,mono l,mono r⟩,g j t x l r⟩
    have eqn : parcel e (f A) (f B) = parcel d A B :=
      Parcel.ext (size _ _ le_rfl ab le_rfl)
        (funext (due _ _ le_rfl ab le_rfl))
        (funext fun j => rent_same (w j) (fun t => g j t B ab le_rfl))
    rw [← eqn]
    exact .single (mono ab)
  | append p q hp hq =>
    refine .append (hp ?_ ?_ ?_) (hq ?_ ?_ ?_)
    all_goals intro a b l m r
    · exact onto a b l m (r.trans q.le)
    · exact size a b l m (r.trans q.le)
    · exact due a b l m (r.trans q.le)
    · exact onto a b (p.le.trans l) m r
    · exact size a b (p.le.trans l) m r
    · exact due a b (p.le.trans l) m r

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
