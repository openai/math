module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-!
# Sum of polynomial one-forms
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

variable {i j k n m : Type}

namespace Form

@[expose] def sum (A : Form i n) (B : Form i m) : Form i (n ⊕ m) :=
  fun u => fromBlocks (A u) 0 0 (B u)

lemma sum_atVec [Fintype i] (A : Form i n) (B : Form i m) (x v) :
    (A.sum B).atVec x v = fromBlocks (A.atVec x v) 0 0 (B.atVec x v) := by
  ext (a|a) (b|b) <;> simp [atVec, sum, Matrix.sum_apply]

@[expose] def pair (A : Form i n) (B : Form j m) (e : k ≃ (i ⊕ j)) : Form k (n ⊕ m) :=
  fun a => Sum.elim
    (fun u => fromBlocks ((A u).map (MvPolynomial.rename (e.symm ∘ Sum.inl))) 0 0 0)
    (fun u => fromBlocks 0 0 0 ((B u).map (MvPolynomial.rename (e.symm ∘ Sum.inr))))
    (e a)

lemma pair_atVec [Fintype i] [Fintype j] [Fintype k]
    (A : Form i n) (B : Form j m) (e : k ≃ (i ⊕ j)) (x v) :
    (A.pair B e).atVec x v = fromBlocks
      (A.atVec (x ∘ e.symm ∘ Sum.inl) (v ∘ e.symm ∘ Sum.inl)) 0 0
      (B.atVec (x ∘ e.symm ∘ Sum.inr) (v ∘ e.symm ∘ Sum.inr)) := by
  rw [atVec, ← e.symm.sum_comp, Fintype.sum_sum_type]

  ext (a|a) (b|b) <;>
    simp [pair, atVec, Matrix.sum_apply, MvPolynomial.eval_rename]

variable {A : Form i n} {B : Form j m} {C : Form i m}
variable {d : n → ℤ} {d' : m → ℤ} {E : IntermediateField ℚ ℂ}

lemma adapted.sum (h : A.adapted d) (t : C.adapted d') :
    (A.sum C).adapted (Sum.elim d d') := by
  rintro u (r|r) (c|c)
  · exact h u r c
  · intro; rfl
  · intro; rfl
  · exact t u r c

lemma over.sum (h : A.over E) (t : C.over E) : (A.sum C).over E := by
  rintro u (r|r) (c|c) p
  · exact h ..
  · simp [Form.sum]
  · simp [Form.sum]
  · exact t ..

lemma adapted.pair (h : A.adapted d) (t : B.adapted d') (e : k ≃ (i ⊕ j)) :
    (A.pair B e).adapted (Sum.elim d d') := by
  intro u
  unfold Form.pair
  rcases e u with a|a <;> rintro (r|r) (c|c) b <;> try rfl
  · simp [h a r c b]
  · simp [t a r c b]

lemma coeff_rename {f : i → k} (hf : Function.Injective f) {p : MvPolynomial i ℂ}
    (h : ∀ e, p.coeff e ∈ E) (b : k →₀ ℕ) :
    (MvPolynomial.rename f p).coeff b ∈ E := by
  rcases eq_or_ne ((MvPolynomial.rename f p).coeff b) 0 with e | e
  · rw [e]; exact E.zero_mem
  obtain ⟨a,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
  rw [MvPolynomial.coeff_rename_mapDomain _ hf]
  exact h _

lemma over.mono (h : A.over E) {D : IntermediateField ℚ ℂ} (hle : E ≤ D) :
    A.over D := fun u r c m => hle (h u r c m)

lemma over.pair (h : A.over E) (t : B.over E) (e : k ≃ (i ⊕ j)) :
    (A.pair B e).over E := by
  intro u
  unfold Form.pair
  rcases e u with a|a <;> rintro (r|r) (c|c) p <;> simp
  · exact coeff_rename (e.symm.injective.comp Sum.inl_injective) (h a r c) p
  · exact coeff_rename (e.symm.injective.comp Sum.inr_injective) (t a r c) p

@[expose] def degree (A : Form i n) (L : ℕ) : Prop :=
  ∀ u r c, (A u r c).totalDegree ≤ L

lemma degree.pair {L : ℕ} (h : A.degree L) (t : B.degree L) (e : k ≃ (i ⊕ j)) :
    (A.pair B e).degree L := by
  intro u
  unfold Form.pair
  rcases e u with a|a <;> rintro (r|r) (c|c) <;> simp
  · exact (MvPolynomial.totalDegree_rename_le ..).trans (h ..)
  · exact (MvPolynomial.totalDegree_rename_le ..).trans (t ..)

lemma degree.sum {L : ℕ} (h : A.degree L) (t : C.degree L) : (A.sum C).degree L := by
  rintro u (r|r) (c|c) <;> simp [Form.sum]
  · exact h ..
  · exact t ..

end Form

open KaehlerDifferential

variable [Fintype i] [Fintype j] [Fintype k]
variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

variable {H J : Hall} {V : Panel 2 H n} {W : Panel 2 H m}
    {x : i → H.A} {y : j → H.A} {A : Form i n} {B : Form j m} {C : Form i m}

lemma Gives.pull (ha : Gives V x A) (hv : V.Sound) (f : Pass J H) :
    Gives (V.pull f) (f.ψ ∘ x) A := by
  intro g
  rw [Panel.pull_conn hv]
  refine Eq.trans (Matrix.ext fun r c => f.hit g (V.conn r c)) ((ha (f.plot g)).trans ?_)
  refine congrArg₂ A.atVec ?_ ?_
  · exact funext fun u => DFunLike.congr_fun (f.eval_lift (g.pt 0)) (x u)
  · funext u
    rw [← f.hit, forms_D]
    rfl

lemma Gives.sum (ha : Gives V x A) (hc : Gives W x C) (hv : V.Sound) (hw : W.Sound) :
    Gives (V.sum W) x (A.sum C) := by
  intro g
  rw [Panel.sum_conn hv hw, fromBlocks_map, ha g, hc g, Form.sum_atVec]
  simp

lemma Gives.pair (ha : Gives V x A) (hb : Gives W y B)
    (hv : V.Sound) (hw : W.Sound) (e : k ≃ (i ⊕ j)) :
    Gives (V.sum W) (Sum.elim x y ∘ e) (A.pair B e) := by
  intro g
  rw [Panel.sum_conn hv hw, fromBlocks_map, ha g, hb g, Form.pair_atVec]
  simp [Function.comp_def]

lemma sound_sum (hv : V.Sound) (hw : W.Sound) : (V.sum W).Sound := by
  let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.holds
  exact hv.sum hw

end OAI.AlgebraicGeometry.ZilberPink.Period
