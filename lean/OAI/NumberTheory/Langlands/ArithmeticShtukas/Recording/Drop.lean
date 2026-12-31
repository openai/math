module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable (r : Recording L D p)
variable {X : B.R.N}

def Drop (n : ℤ) (f : (L.prod Bool).Spec D) : Prop :=
  (∀ {X} (x : L.unary.pred X), f.sp (L.axis false x) = r.still x) ∧
  (∀ {X} (x : L.unary.pred X), f.sp (L.axis true x) = r.still (L.shift (r.F ^ n) x))

lemma exists_drop [L.CanFold] (n : ℤ) : ∃ f, r.Drop n f := by
  obtain ⟨f,hf⟩ := L.exists_places (fun b => cond b (r.F ^ n) 1)
  refine ⟨r.still.spec.comp f, fun x => ?_, fun x => congrArg _ (hf true x)⟩
  apply congrArg (r.still.app)
  rw [hf]
  exact L.unaryAct.act_one_app _

def lagPt (p : ℕ) [Fact p.Prime] (n : ℤ) : Cyc.Pt p :=
  ⟨_, Cyc.good_base p n⟩

variable {J : Type} [Finite J] [DecidableEq J] (a : J → T.Z)

lemma drop_solo {y : J} {k : J → ℤ} {g n h}
    (hg : r.Solo a y k g) (hh : r.Drop n h) :
    r.Lags a (Function.update k y n) (h.comp g) := by
  intro j X x
  change h.sp (g.sp _) = _
  rw [hg]
  by_cases hj : j = some y
  · subst j
    simp only [channel, liftTurn, ↓reduceIte, turn, Function.update_self, hh.2]
    rw [L.unaryAct.act_mul_app]
  · simp only [channel, liftTurn, hj, ↓reduceIte, hh.1]
    cases j with
    | none => rfl
    | some j =>
      have : j ≠ y := fun h => hj (congrArg some h)
      rw [turn, turn, Function.update_of_ne this]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
