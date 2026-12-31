module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Script.Eval
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Params
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.BaseChange
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert

/-!
# Homogeneous lifts at a scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

structure Stage (ι T Atom A : Type) [Fintype ι] [Ring A] where
  p : Params ι
  s : Script ι T Atom A
  B : T → ι → ℝ × ℝ
  eqs : Set (Word T)
  extra : Set T
  valid : s.Valid B eqs extra p.C p.L p.r p.N (p.δ/2)
  k : T → ℕ
  pos : ∀ t, 0 < k t
  bound_k : ∀ t, k t ≤ p.L ^ p.C
  one : ∀ t ∉ extra, k t = 1
  formula : ∀ t, s.FormulaValid B p.C p.L p.N (p.δ/2) t (k t)

open AddMonoidAlgebra

variable {ι T Atom A : Type} [Fintype ι] [Ring A] (V : Stage ι T Atom A)

abbrev Stage.S := SE.Extras Atom V.extra

def Stage.j (a : Atom) : V.S := .inl a

def Stage.src : V.S → AddMonoidAlgebra A (ι → ℤ)
  | .inl a => V.s.act a
  | .inr t => V.s.letter t

def Stage.lvl : V.S → ℕ
  | .inl _ => V.p.h
  | .inr _ => V.p.n

def Stage.g (a : V.S) := actual (V.lvl a) (V.src a)

theorem Stage.lvl_pos (a) : 0 < V.lvl a := by
  cases a with
  | inl => simp [lvl, Params.h]
  | inr => exact V.p.n_pos

theorem Stage.src_exact (a) (x) (hx : x ∈ (V.src a).coeff.support) :
    Exact (V.lvl a) 0 x := by
  cases a with
  | inl a =>
    apply exact_of (V.valid.small _ _ hx)
    simp [lvl, Params.h]
  | inr t =>
    apply exact_of (V.valid.extra_small _ t.property _ hx)
    simp only [lvl, Params.n, K, add_mul, zero_add, mul_assoc]
    omega

theorem Stage.g_bound (a x) (hx : x ∈ (V.g a).coeff.support) :
    x ≠ 0 ∧ ∀ i, x i ≤ d ι * V.lvl a := by
  obtain ⟨y,hy,rfl⟩ := mem_map hx
  have h := V.src_exact a y hy
  exact ⟨h.nz (V.lvl_pos a), h.max⟩

theorem Stage.invert_g (a) :
    invert (V.g a) = single (allOnes (V.lvl a)) 1 * pullRatio (V.src a) :=
  actual_eq (V.src_exact a)

theorem Stage.covers : Covers V.s.act V.j V.p.h V.g := fun _ => V.invert_g _

theorem Stage.commute (a b) : Commute (V.g a) (V.g b) := by
  apply invert_inj
  rw [map_mul,map_mul,V.invert_g,V.invert_g]
  have s : Commute (V.src a) (V.src b) := by
    cases a <;> cases b
    · exact V.valid.commute ..
    · exact (V.valid.commute_left _ _).symm
    · exact V.valid.commute_left ..
    · exact V.valid.commute_both ..
  exact (single_comm _ _).mul_left ((single_comm _ _).symm.mul_right (s.map pullRatio))

abbrev Stage.Pol := Poly (Pos ι) V.S

def Stage.poly (t : T) : V.Pol :=
  formal V.j V.p.h (V.k t * V.p.n) (V.s.formula t)

open scoped Classical in
def Stage.letter (t : T) : V.Pol :=
  if h : t ∈ V.extra then Y (.inr ⟨t,h⟩) else V.poly t

theorem Stage.clear (t) : Clear V.p.h (V.k t * V.p.n) (V.s.formula t) :=
  fun x hx => let ⟨hz,hl⟩ := (V.formula t).small x hx; V.p.clear hl hz

theorem Stage.letter_extra (t : V.extra) : V.letter t = Y (.inr t) := dite_eq_left t.property
theorem Stage.direct (t) (ht : t ∉ V.extra) : V.letter t = V.poly t := dite_eq_right ht

theorem Stage.eval_poly (t) :
    invert (plug V.g (V.poly t)) =
      single (allOnes (V.k t * V.p.n)) 1 * pullRatio (V.s.letter t) ^ V.k t := by
  rw [poly,V.covers.eval (V.clear t), (V.formula t).eval _ V.s.eval_plug, map_pow]

theorem Stage.eval_letter (t) :
    invert (plug V.g (V.letter t)) =
      single (allOnes V.p.n) 1 * pullRatio (V.s.letter t) := by
  by_cases ht : t ∈ V.extra
  · rw [show V.letter t = _ from V.letter_extra ⟨_,ht⟩, plug_Y]
    exact V.invert_g _
  · rw [V.direct _ ht,V.eval_poly,V.one t ht,pow_one,one_mul]

theorem Stage.power (t : V.extra) :
    plug V.g (V.poly t) = V.g (.inr t) ^ V.k t := by
  apply invert_inj
  rw [V.eval_poly,map_pow,V.invert_g,(single_comm _ _).mul_pow,
    single_pow,one_pow]
  have e : V.k t • (allOnes V.p.n : All ι) = allOnes (V.k t * V.p.n) := by
    ext; simp [allOnes]
  rw [← e]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
