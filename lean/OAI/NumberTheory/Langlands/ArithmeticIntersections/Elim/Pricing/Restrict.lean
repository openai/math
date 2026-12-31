module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import Mathlib.Topology.MetricSpace.Isometry

/-!
Restriction of pricing along any embedding of predicate systems.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

variable {C : Ac} [Tensor C] {S : Symbols C} {V W : WireSys C}

section
variable {A : C} (f : V.Emb W) (D : Degree (W.pred A))

/-- Restriction of one degree function. -/
def restrictDegree : Degree (V.pred A) where
  toFun p := D (f p)
  bot := by rw [f.app_bot, D.bot]
  top_ne_bot := by rw [f.app_top]; exact D.top_ne_bot
  bounded := by obtain ⟨c, hc⟩ := D.bounded; exact ⟨c, fun _ => hc _⟩
  supermod := by
    intro p q
    dsimp only
    rw [f.app_sup, f.app_inf]
    exact D.supermod _ _
  usc := by
    exact D.usc.comp (isometry_iff_dist_eq.mpr f.dist_app).continuous

@[simp] theorem restrictDegree_apply (p : V.pred A) :
    restrictDegree f D p = D (f p) := rfl
end

variable (P : Pricing S W) (f : V.Emb W)

/-- Pull back a pricing along an embedding. -/
def restrict : Pricing S V where
  degree x := restrictDegree f (P.degree x)
  same_rat x y p := P.same_rat x y (f p)
  degree_prod x y p q := by
    simp only [restrictDegree_apply, RawPP.prod, f.app_inf, f.app_pre]
    exact P.degree_prod ..
  degree_match h p := by simp only [restrictDegree_apply, f.app_map, P.degree_match h]
  le_cyl x y p h := by
    rw [restrictDegree_apply, restrictDegree_apply, restrictDegree_apply, f.app_cyl,
      f.mass_eq, ← f.rk_app p, f.app_top]
    exact P.le_cyl _ _ _ h

@[simp] theorem restrict_degree {A : C} (x : S.sym A) (p : V.pred A) :
    (P.restrict f).degree x p = P.degree x (f p) := rfl

@[simp] theorem restrict_rational {A : C} (p : V.pred A) :
    (P.restrict f).Rational p ↔ P.Rational (f p) := Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
