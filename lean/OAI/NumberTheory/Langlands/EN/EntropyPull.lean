module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.KitFun.Functor

/-!
# Pullback of entropy geometries along repetitions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

noncomputable section

variable {K L : LabelKit} (G : Geo L) (F : KitFun K L)

attribute [local instance] Geo.metric Geo.zero

/-- The same state spaces, with action along the repeated labels. -/
def Geo.pull : Geo K where
  carrier A := G.carrier (F A)
  complete _ := G.complete _
  cat _ := G.cat _
  unit := by
    refine ⟨fun x y => ?_⟩
    have h := (G.dist_act F.unit.symm x y).symm
    rw [G.unit.elim (G.act _ x) (G.act _ y), dist_self] at h
    exact dist_eq_zero.mp h
  act e := G.act (F.gate e)
  prod x y := G.act (F.mul _ _) (G.prod x y)
  rate A := G.rate (F A)
  translate := G.translate
  longitude := G.longitude
  act_refl x := by rw [F.gate_refl, G.act_refl]
  act_trans _ _ x := by rw [F.gate_trans, G.act_trans]
  act_zero _ := G.act_zero _
  dist_act _ := G.dist_act _
  act_prod e d x y := by
    rw [← G.act_trans, ← F.mul_nat e d, G.act_trans, G.act_prod]
  act_assoc {A B C} x y z := by
    have h := congrArg (fun e => G.act e (G.prod (G.prod x y) z)) (F.assoc A B C)
    simpa only [G.act_trans, G.act_prod, G.act_refl, G.act_assoc] using h
  act_swap x y := by rw [← G.act_trans, F.swap, G.act_trans, G.act_swap]
  act_unit {A} x := by
    have h := congrArg (fun e => G.act e (G.prod x 0)) (F.prodUnit A)
    simpa only [G.act_trans, G.act_prod, G.act_refl, G.act_zero, G.act_unit] using h
  prod_zero _ _ := by rw [G.prod_zero, G.act_zero]
  dist_prod x x' y y' := by rw [G.dist_act, G.dist_prod]
  longitude_zero _ := G.longitude_zero _
  translate_add := G.translate_add
  dist_translate := G.dist_translate
  act_translate _ := G.act_translate _
  translate_prod x y t := by rw [← G.act_translate, G.translate_prod]
  anchor_control {A B} e he s t h := by
    let d := (F.mul A B).trans ((F.gate e).trans (F.mul A B).symm)
    have hd : ∀ a b, (d (a,b)).1 = a := by
      intro a b
      apply F.read_ext
      intro i
      simp [d, he]
    have he' : (F.mul A B).trans (F.gate e) = d.trans (F.mul A B) :=
      Gate.ext fun x => by simp [d]
    rw [← G.act_trans, he', G.act_trans, G.anchor_control d hd s t h]

instance [IsCone G] : IsCone (G.pull F) :=
  ⟨fun A => inferInstanceAs (CAT0Cone (State G (F A)))⟩

@[simp]
lemma Geo.rate_pull (A : Lab K) :
    rate (G.pull F) A = rate G (F A) := rfl

variable {G F} {A B : Lab K}

/-- Interpret the same state at the repeated label. Identity by definition. -/
def repeated (x : State (G.pull F) A) : State G (F A) := x

theorem repeated_inj : Function.Injective (repeated (G := G) (F := F) (A := A)) :=
  fun _ _ h => h

@[simp] theorem repeated_zero : repeated (0 : State (G.pull F) A) = 0 := rfl

@[simp]
theorem dist_repeated (x y : State (G.pull F) A) :
    dist (repeated x) (repeated y) = dist x y := rfl

@[simp]
theorem repeated_push (x : State (G.pull F) A) (e : Gate A B) :
    repeated (push e x) = push (F.gate e) (repeated x) := rfl

@[simp]
theorem repeated_tens (x : State (G.pull F) A) (y : State (G.pull F) B) :
    repeated (x ⊗ₑ y) = push (F.mul A B) (repeated x ⊗ₑ repeated y) := rfl

@[simp]
theorem repeated_warm (x : State (G.pull F) A) (t : ℝ) :
    repeated (warm x t) = warm (repeated x) t := rfl

@[simp] theorem repeated_anchor (t : ℝ) :
    repeated (anchor (G.pull F) A t) = anchor G (F A) t := rfl

@[simp] theorem lon_repeated (x : State (G.pull F) A) : lon (repeated x) = lon x := rfl

end

end OAI.NumberTheory.Langlands.EN
