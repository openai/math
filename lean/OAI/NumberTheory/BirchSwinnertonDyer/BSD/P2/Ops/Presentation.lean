module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Box
public import Mathlib.Algebra.MvPolynomial.Variables


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

/-- A set of letters for commuting operators, each with a shift bound in `d`
coordinates, with rational polynomial equations between them. The set `uses e`
of letters syntactically used by the equation may be larger than `vars`, in
case of cancellations. -/
structure Presentation (d : Type) where
  Letter : Type
  shift : Letter → Box d
  EqIdx : Type
  uses : EqIdx → Finset Letter
  rel : EqIdx → MvPolynomial Letter ℚ
  vars (e : EqIdx) : (rel e).vars ⊆ uses e

namespace Presentation

variable {d : Type} (P : Presentation d)

abbrev Poly := MvPolynomial P.Letter ℚ

/-- A letter is live (available) in coordinates `D` if its shift vanishes
outside these coordinates. -/
def Live (D : Finset d) (l : P.Letter) : Prop :=
  ∀ i ∉ D, P.shift l i = 0

/-- An equation is live if all letters it uses are live. -/
def EqLive (D : Finset d) (e : P.EqIdx) : Prop :=
  ∀ l ∈ P.uses e, P.Live D l

/-- An equation between two polynomials is among the relations available. -/
def Relates (D : Finset d) (p q : P.Poly) : Prop :=
  ∃ e, P.EqLive D e ∧ P.rel e = p - q

@[simp]
lemma live_univ [Fintype d] (l : P.Letter) : P.Live Finset.univ l := by
  simp [Live]

@[simp]
lemma eqLive_univ [Fintype d] (e : P.EqIdx) : P.EqLive Finset.univ e :=
  fun l _ => live_univ P l

open MvPolynomial

/-- Kill the letters not live on a given set. -/
def mask (D : Finset d) : P.Poly →ₐ[ℚ] P.Poly := by
  classical
  exact aeval (fun l => if P.Live D l then X l else 0)

variable {P} {D T : Finset d} {l : P.Letter} {e : P.EqIdx} {p q : P.Poly}

lemma Live.mono (h : P.Live D l) (hle : D ⊆ T) : P.Live T l :=
  fun i hi => h i (mt (@hle i) hi)

lemma EqLive.mono (h : P.EqLive D e) (hle : D ⊆ T) : P.EqLive T e :=
  fun l hl => (h l hl).mono hle

lemma Relates.mono (h : P.Relates D p q) (hle : D ⊆ T) : P.Relates T p q :=
  let ⟨e,u,v⟩ := h
  ⟨e,u.mono hle,v⟩

lemma EqLive.vars (h : P.EqLive D e) (hl : l ∈ (P.rel e).vars) : P.Live D l :=
  h l (P.vars e hl)

@[simp] lemma mask_X (hl : P.Live D l) : P.mask D (X l) = X l := by
  simp [mask, hl]

@[simp] lemma mask_X_dead (hl : ¬ P.Live D l) : P.mask D (X l) = 0 := by
  simp [mask, hl]

lemma mask_eq_self (hp : ∀ l ∈ p.vars, P.Live D l) : P.mask D p = p :=
  hom_congr_vars (f₁ := (P.mask D).toRingHom) (f₂ := RingHom.id _) (RingHom.ext fun _ => (P.mask D).commutes _)
    (fun _ hl _ => mask_X (hp _ hl)) rfl

@[simp] lemma mask_rel (h : P.EqLive D e) : P.mask D (P.rel e) = P.rel e :=
  mask_eq_self (fun _ => h.vars)

end Presentation

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
