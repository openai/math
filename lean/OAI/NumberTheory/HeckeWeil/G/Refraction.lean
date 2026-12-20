module
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.HeckeWeil.AR.Ref
public import OAI.NumberTheory.HeckeWeil.AR.ArithReg
public import OAI.NumberTheory.HeckeWeil.AR.EvalRegister

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {P : Type} {ν : P → ℝ}

/-- Arithmetic geometry of a register. -/
abbrev Stage.arch [RecognitionAPI.{1}] (T : Stage ν) (A : T.F) : Arith ν where
  X := T.X A
  Y v := T.Y v A
  R := T.R
  h := T.h
  arith := T.arith

/-- Evaluations. -/
structure Refraction (T : Stage ν) where
  /-- Space of evaluations at each place. -/
  Γ : P → EvalSpace.{1}
  /-- Local webs over evaluations. -/
  Y (v) : (Γ v).Ω → Web T.F
  [lat : ∀ v ω, Lat (Y v ω)]
  [tight : ∀ v ω, AllTight (Y v ω)]
  [center : ∀ v ω, TrivialCenter (Y v ω)]
  /-- Evaluated solar maps. -/
  R : ∀ {A} v ω, T.X A → Y v ω A
  solar {A} (v ω) : OrderedSolar (R (A := A) v ω)
  R_act {A B : T.F} (v ω) (g : A ⟶ᵍ B) (x : T.X A) :
    R v ω (g ▷ᵍ x) = g ▷ᵍ R v ω x
  R_ten {A B : T.F} (v ω) (x : T.X A) (y : T.X B) :
    R v ω (x ⊗ᵍ y) = R v ω x ⊗ᵍ R v ω y

  /-- Interpretation of bounded local points. -/
  read : ∀ {A} (v) (ω : (Γ v).Ω), Bnd (T.Y v A) → Y v ω A
  read_cont {A} (v) (x : Bnd (T.Y v A)) : Continuous (fun ω => len (read v ω x))
  read_mean {A} (v) (x : Bnd (T.Y v A)) :
    (∫ ω, len (read v ω x) ∂(Γ v).μ) = len x
  read_shift {A} (v ω) (x : Bnd (T.Y v A)) (t) :
    read v ω (shift x t) = shift (read v ω x) t
  read_inf {A} (v ω) (x y : Bnd (T.Y v A)) :
    read v ω (x ⊓ y) = read v ω x ⊓ read v ω y
  read_sup {A} (v ω) (x y : Bnd (T.Y v A)) :
    read v ω (x ⊔ y) = read v ω x ⊔ read v ω y
  read_solar {A} (v ω) (x : T.X A) (hx : Capped (T.R v x)) :
    read v ω ⟨T.R v x, hx⟩ = R v ω x
  read_act {A B : T.F} (v ω) (g : A ⟶ᵍ B) (x : Bnd (T.Y v A))
      (h : Capped (g ▷ᵍ x.val)) :
    read v ω ⟨g ▷ᵍ x.val, h⟩ = g ▷ᵍ read v ω x
  read_ten {A B : T.F} (v ω) (x : Bnd (T.Y v A)) (y : Bnd (T.Y v B))
      (h : Capped (x.val ⊗ᵍ y.val)) :
    read v ω ⟨x.val ⊗ᵍ y.val, h⟩ = read v ω x ⊗ᵍ read v ω y

  continuous {A} (v) (p q : Ref (T.X A)) :
    Continuous (fun ω => dist (p.eval (R v ω)) (q.eval (R v ω)))
  mean {A} (v) (p q : Ref (T.X A)) :
    (∫ ω, dist (p.eval (R v ω)) (q.eval (R v ω)) ^ 2 ∂(Γ v).μ) =
      dist (p.eval (T.R v)) (q.eval (T.R v)) ^ 2

attribute [instance] Refraction.lat Refraction.tight Refraction.center

namespace Refraction

variable {T : Stage ν} (D : Refraction T) {A : T.F}

lemma read_mono (v ω) : Monotone (D.read (A := A) v ω) := by
  intro x y h
  rw [← inf_eq_left, ← D.read_inf, inf_eq_left.mpr h]

lemma read_zero (v ω) : D.read (A := A) v ω 0 = 0 := by
  have hzero : T.R v (0 : T.X A) = 0 := (T.solar v).zero
  let x : Bnd (T.Y v A) := ⟨T.R v 0, by rw [hzero]; exact capped_zero⟩
  have e : x = 0 := Region.ext hzero
  rw [← e]
  exact (D.read_solar v ω 0 _).trans (D.solar v ω).zero

/-- Length valuation at an evaluation. -/
def val (v) (ω : (D.Γ v).Ω) : Val (Bnd (T.Y v A)) where
  eval x := len (D.read v ω x)
  mono := len_mono.comp (D.read_mono v ω)
  add := by intros; rw [D.read_inf, D.read_sup, len_val]

lemma val_eq (v ω) (x : Bnd (T.Y v A)) :
    D.val v ω x = len (D.read v ω x) := rfl

lemma gap_eq (v ω) (x y : Bnd (T.Y v A)) :
    (D.val v ω).gap x y = gap (D.read v ω x) (D.read v ω y) := by
  rw [Val.gap, D.val_eq, D.val_eq, D.read_inf, gap]

variable [RecognitionAPI.{1}] [AngleAPI.{1, 0}]

lemma read_spec (v ω) (x : Obj (T.X A)) (t : ℝ) :
    D.read v ω ((T.arch A).reg.spec v x t) = specialize (D.R v ω) x t :=
  D.read_solar ..

/-- Register with evaluations. -/
abbrev reg (A : T.F) : EvalRegister ν D.Γ where
  toRegister := (T.arch A).reg
  eval := D.val
  eval_cont v := D.read_cont v
  eval_mean v := D.read_mean v
  eval_shift v ω x s := by
    have e : rate (D.Y v ω A) = total (T.arch A).reg.L :=
      (D.solar v ω).rate.trans ((T.solar v).rate.symm.trans
        ((T.arch A).isSpec v).rate)
    rw [D.val_eq, D.read_shift, len_shift, e, D.val_eq]
  eval_spec v ω x _ ht := by
    rw [D.val_eq, D.read_spec, specialize, (D.solar v ω).len, ← (T.solar v).len]
    exact ((T.arch A).isSpec v).len x ht

lemma gap_spec (v ω) (x y : (D.reg A).L) (t : ℝ) :
    ((D.reg A).eval v ω).gap ((D.reg A).spec v x t) ((D.reg A).spec v y t) =
      gap (specialize (D.R v ω) x t) (specialize (D.R v ω) y t) := by
  change (D.val v ω).gap ((T.arch A).reg.spec ..) ((T.arch A).reg.spec ..) = _
  rw [D.gap_eq, D.read_spec, D.read_spec]

end Refraction

end OAI.NumberTheory.HeckeWeil.G
