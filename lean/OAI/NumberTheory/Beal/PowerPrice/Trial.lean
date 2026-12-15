module

public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.Gauss.Trial

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]

abbrev Var (X : Type) (ι : S → Type) :=
  Sigma ι ⊕ S × Fin (Nat.card X)

/-- Extract signal variables. -/
def sig {C : Type} (z : Var X ι → C) (s : S) (i : ι s) :=
  z (.inl ⟨s, i⟩)

/-- Marker variable, replaced by 1 at index zero. -/
def mark {C : Type} [One C] (z : Var X ι → C) (s : S) (k : Fin (Nat.card X)) : C :=
  if k.val = 0 then 1 else z (.inr ⟨s, k⟩)

/-- Combine the two sets of weights. -/
def extend (X : Type) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) : Var X ι → ℝ :=
  Sum.elim (fun p => w p.1 p.2) (fun p => f p.1 p.2.val)

lemma smul_extend (w : ∀ s, ι s → ℝ) (g : ℝ) :
    g • extend X w 0 = extend X (g • w) 0 := by
  ext (p|p)
  · rfl
  · simp [extend]

variable [Fintype S] [∀ s, Fintype (ι s)]

def vars (X : Type) (a : Arena A B) (w : ∀ s, ι s → ℝ) :=
  sig (a.x (extend X w 0))

lemma av_vars {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (s : S) (i : ι s) :
    p.av (vars X a w s i) = Real.exp (-w s i) :=
  ha _ _

namespace Rig

variable (R : Rig A X ι) [Finite X] [Nonempty X]

def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (sig MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (intPoly_X _) (intPoly_C (R.integral s i x))

lemma trial_dim : R.trial.dim = (1 + Fintype.card S) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : S, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

lemma trial_scale (g : ℝ) : (R.scale g).trial = R.trial.scale g := by
  unfold Trial.scale trial
  simp only [scale, up_mul]
  rfl

lemma trial_eval (σ : A →+* B) (z : Var X ι → B) (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z (R.trial.coeff s k x) =
      mark z s k * R.signal σ (sig z) s x ^ k.val := by
  dsimp only [trial]
  rw [map_mul, map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp [signal, sig]

lemma trial_eval_gauss (a : Arena A B) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ)
    (s : S) (k : Fin (Nat.card X)) (x : X) :
    a.eval (extend X w f) (R.trial.coeff s k x) =
      mark (a.x (extend X w f)) s k * R.signal a.emb (vars X a w) s x ^ k.val :=
  R.trial_eval _ (a.x (extend X w f)) s k x

omit [Finite X] [Nonempty X] in
lemma av_mark {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) (s : S) (hf : f s 0 = 0)
    (k : Fin (Nat.card X)) :
    p.av (mark (a.x (extend X w f)) s k) = Real.exp (-f s k.val) := by
  unfold mark
  split
  · rename_i h
    rw [map_one, h, hf, neg_zero, Real.exp_zero]
  exact ha _ _

end Rig
end OAI.NumberTheory.Beal.PowerPrice
