module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SamePush

/-!
# Probe test functors for the Fi comparison

Here `FiTest` evaluates Fi-projectives (at the plot index), changing
coefficients by projection to the given reduction.
We record compatibility of these functors (including their
action on vectors), with the projection from integral coefficients
and across the reduction tower.

The comparison formulas are
`same_FiTest_clear` and `same_FiTest_red`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Log

attribute [local instance] Vec.pushComp

lemma Log.RawOver.same_base_comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    {A : Subring R} {B : Subring S} {C : Subring T}
    {φ : R →+* S} {ψ : S →+* T} {ρ : R →+* T}
    {a : ∀ x ∈ A, φ x ∈ B} {b : ∀ y ∈ B, ψ y ∈ C} {c : ∀ x ∈ A, ρ x ∈ C}
    (h : ∀ x, ψ (φ x) = ρ x) :
    Vec.SamePush (RawOver.baseChange φ a ⋙ RawOver.baseChange ψ b)
      (RawOver.baseChange ρ c) := by
  have : ψ.comp φ = ρ := RingHom.ext h
  subst ρ
  exact .of_unit rfl .rfl

namespace Log

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
    {I : Type} {A : I → Subring R} {B : I → Subring S}
    {B' : Subring S} {C : Subring T}
    {φ : R →+* S} {ψ : S →+* T} {ρ : R →+* T}
    {i : I} {b : Budget I} {L : Plot R} {M : Plot S}

private lemma reassoc {P Q H N : Type*} [Category* P] [Category* Q] [Category* H] [Category* N]
    [HasVectors P] [HasVectors Q] [HasVectors H] [HasVectors N]
    (F : P ⥤ Q) (G : Q ⥤ H) (K : H ⥤ N) [Vec.Push F] [Vec.Push G] [Vec.Push K] :
    Vec.SamePush ((F ⋙ G) ⋙ K) (F ⋙ G ⋙ K) :=
  .of_unit rfl .rfl

private lemma same_eval_vp (f : PlotHom L M) (u : ∀ j x, x ∈ A j → f.f x ∈ B j) (i : I) :
    Vec.SamePush (f.vp (b := b) u ⋙ VP.evalOver i)
      (VP.evalOver i ⋙ RawOver.baseChange f.f (u i)) :=
  .of_unit rfl .rfl

lemma same_eval_comp
    {u : ∀ x ∈ A i, φ x ∈ B'} {v : ∀ y ∈ B', ψ y ∈ C} {w : ∀ x ∈ A i, ρ x ∈ C}
    (h : ∀ x, ψ (φ x) = ρ x) :
    Vec.SamePush
      ((VP.evalOver (L := L) (b := b) i ⋙ RawOver.baseChange φ u) ⋙ RawOver.baseChange ψ v)
      (VP.evalOver i ⋙ RawOver.baseChange ρ w) := by
  refine Vec.SamePush.trans ?_ (Vec.SamePush.comp
    (Vec.SamePush.refl (F := VP.evalOver (L := L) (b := b) i))
    (RawOver.same_base_comp (a := u) (b := v) h))
  exact reassoc _ _ _

lemma same_vp_eval
    (f : PlotHom L M) {u : ∀ j x, x ∈ A j → f.f x ∈ B j}
    {v : ∀ y ∈ B i, ψ y ∈ C} {w : ∀ x ∈ A i, ρ x ∈ C}
    (h : ∀ x, ψ (f.f x) = ρ x) :
    Vec.SamePush (f.vp (b := b) u ⋙ VP.evalOver i ⋙ RawOver.baseChange ψ v)
      (VP.evalOver i ⋙ RawOver.baseChange ρ w) := by
  refine Vec.SamePush.trans ?_ (same_eval_comp (u := u i) (v := v) (w := w) h)
  exact (reassoc (f.vp (b := b) u) (VP.evalOver i)
    (RawOver.baseChange ψ v)).symm.trans ((same_eval_vp f u i).comp .refl)

end Log

namespace P4.WX

open P2

variable {C : Context} (W : WX C)

scoped notation "probe% " W:max p:max i:max n:max => (Sonde.mk i p n : Probe W)

variable (p : Nat.Primes) (i : W.α) (n : ℕ)

@[instance_reducible] def FiTest :
    W.vpG (.towerIntPlus _ p) ⥤ (probe% W p i n).sense.P :=
  VP.evalOver i ⋙ RawOver.baseChange (C.R.redF p n)
    (fun _ hx => (C.R.mem_paletteFiPlus_live p _).mp hx n)

instance : (W.FiTest p i n).Additive := by unfold FiTest; infer_instance
instance : Vec.Push (W.FiTest p i n) := Vec.pushComp _ _
instance : Vec.SpanPush (W.FiTest p i n) := Vec.spanPush_comp ..

local notation "SAME " f:max g:max =>
  @Vec.SamePush _ _ _ _ _ _ f (@inferInstance (Vec.Push f) _) g (@inferInstance (Vec.Push g) _)

lemma same_FiTest_red {m} (h : m ≤ n) :
    SAME (W.FiTest p i n ⋙ (probe% W p i n).sense.redOver h)
      (W.FiTest p i m) := by
  exact same_eval_comp (C.R.red_redF p h)

lemma same_FiTest_clear :
    SAME ((Glass.towerIntPlus _ p).pushVP W ⋙ W.FiTest p i n)
      (probe% W p i n).change := by
  exact same_vp_eval (Glass.towerIntPlus C.R p).map (fun _ => C.R.redF_afi p _ _)

end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
