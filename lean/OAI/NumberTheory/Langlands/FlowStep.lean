module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance.Descent
public import OAI.NumberTheory.Langlands.GameDance
public import OAI.NumberTheory.Langlands.Harmonic.GeoTime
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicTransfer

/-!
# Deck ingredients for the field curve and time quotient

For `Harmonic.GeoTime` and `Harmonic.GeoField`, provide the quotient-site actions
and coefficient pairings for which those modules are using model
cohomology. Thus `Album.Dance.Descent` applies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.FieldCast

open Analysis.Langlands

open FundamentalCurve.Context Kernel _root_.CategoryTheory TimeGroup
open scoped HilbRep

variable {K : Type} [Group K] [TopologicalSpace K]
  (B : OpenSubgroup K) {n : ℕ}

/-- Action on permissions for the field quotient in one variable. -/
def field : (Fin 1 → B) →* End (Permission.single (TimeGroup K)) :=
  Permission.loudAction _ ⟨⟨roll B, roll_one B⟩, roll_mul B⟩

/-- Action on permissions for the time quotient. -/
def time : TimeGroup B →* End (Permission.single (TimeGroup K)) where
  toFun z := Permission.ofLabel ⟨0, incl B z⟩
  map_one' := Permission.hom_ext (by
    rw [map_one]
    apply hom_ext
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)
  map_mul' z w := Permission.hom_ext (by rw [map_mul]; rfl)

/-- Right coefficient in a leg. -/
abbrev here {B : OpenSubgroup K} (E : HilbRep (TimeGroup B))
    [FiniteDimensional ℂ E] (i : Fin n) : Twist (Fin n → B) where
  space := E
  act := atLeg E i
  one := atLeg_one ..
  mul := atLeg_mul E i

/-- Trivial coefficient. -/
abbrev white (Γ : Type) [Group Γ] : Twist Γ where
  space := ℂ
  act _ := .id _ _
  one := rfl
  mul _ _ := rfl

/-- Inverse orientation for time. -/
abbrev weight : Twist (TimeGroup B) where
  space := ℂ
  act z := timeExp 1 (z⁻¹).1 • .id _ _
  one := by simp
  mul _ _ := ContinuousLinearMap.ext fun _ => by
    rw [mul_inv_rev, Prod.fst_mul, map_mul]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, mul_smul]

/-- Include the field deck in time. -/
def includeField : (Fin 1 → B) →* TimeGroup B where
  toFun r := atZero (r 0)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (mul_one 1).symm rfl

/-- Include the field deck for a larger field. -/
def narrow {B C : OpenSubgroup K} (h : C ≤ B) : (Fin 1 → C) →* (Fin 1 → B) where
  toFun r i := openIncl h (r i)
  map_one' := rfl
  map_mul' _ _ := rfl

variable {B} (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

abbrev compact : Twist (Fin 1 → B) := here E 0

abbrev twist : Twist (TimeGroup B) where
  space := E
  act z := E.ρ z⁻¹
  one := by rw [inv_one, map_one]; rfl
  mul _ _ := by rw [mul_inv_rev, map_mul]; rfl

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)]

lemma field_eval :
    Twist.Product (compact E) (compact E.dual) (white _) (evaluate E) :=
  fun _ _ _ => (evaluate_natural ..).symm

lemma time_eval (s : ℂ) :
    Twist.Product (twist (E.timeTwist s)) (twist (E.dual.timeTwist (1-s)))
      (weight B) (evaluate E) :=
  fun z x y => (Harmonic.time_evaluate E s z⁻¹ x y).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.FieldCast

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open _root_.CategoryTheory HeckeLFunctions Lift Kernel FieldCast TimeGroup
open Sites Forms Album.Dance
open scoped HilbRep

variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {w : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y w)
  {B C : OpenSubgroup G.K}
  (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

abbrev fieldDance (B : OpenSubgroup G.K) := l.dance (field B)

abbrev timeDance (B : OpenSubgroup G.K) := l.dance (time B)

/-- Restriction of classes under field extension. -/
def fieldStep (h : C ≤ B) : (l.fieldDance C).Step (l.fieldDance B) :=
  l.step _ _ (narrow h) (𝟙 _) (fun _ => by
    rw [Permission.id_sub, Category.id_comp, Category.comp_id]
    rfl)

lemma fieldAllow (h : C ≤ B) :
    (l.fieldStep h).Allow (E := compact (E.fieldRes h)) (F := compact E)
      (.id _ _) :=
  fun _ => rfl

lemma fieldOut (h : C ≤ B) (i x) :
    (Step.out (l.fieldAllow E h) i x).val = x.val := by
  change H.pullRE (𝟙 _) (.id ℂ E) x.val = _
  rw [H.pullRE_id]; rfl

/-- Flow equivariance as a deck map. -/
def shiftStep (z : TimeGroup B) : (l.fieldDance B).Step (l.fieldDance B) :=
  l.step _ _ (conjug z) (time B z) (roll_shift z)

lemma shiftAllow (z : TimeGroup B) :
    (l.shiftStep z).Allow (E := compact E) (F := compact E)
      (E.ρ z⁻¹) :=
  atLeg_shift E z

lemma shiftOut (z : TimeGroup B) (i x) :
    (Step.out (l.shiftAllow E z) i x).val = H.shiftE E z x.val := rfl

/-- Restriction of time-equivariant classes. -/
def timeStep (B : OpenSubgroup G.K) : (l.fieldDance B).Step (l.timeDance B) :=
  l.step _ _ (includeField B) (𝟙 _) (fun _ => by
    rw [Permission.id_sub, Category.id_comp, Category.comp_id]
    exact roll_unary ..)

lemma timeAllow (s : ℂ) :
    (l.timeStep B).Allow (E := compact E) (F := twist (E.timeTwist s))
      (.id _ _) := by
  intro g
  let z := atZero (g 0)
  have : E.ρ z⁻¹ = (E.timeTwist s).ρ z⁻¹ := by
    rw [HilbRep.timeTwist_ρ]
    simp [z, atZero]
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun this x

lemma timeOut (s : ℂ) (i x) :
    (Step.out (l.timeAllow E s) i x).val = x.val := by
  change H.pullRE (𝟙 _) (.id ℂ E) x.val = _
  rw [H.pullRE_id]; rfl

/-- Field and time models are the flow and exponent space. -/
abbrev fieldIso (d : Fin 3) : H.flow d B E ≃L[ℂ]
    (l.fieldDance B).Out (compact E) d.val :=
  H.flowEquiv E d

abbrev timeIso (d : Fin 3) (s : ℂ) : (H.flow d B E).exponent s ≃L[ℂ]
    (l.timeDance B).Out (twist (E.timeTwist s)) d.val :=
  H.timeEquiv E d s

lemma to_field (s : ℂ) (d : Fin 3) (x) :
    Step.out (l.timeAllow E s) _ (l.timeIso E d s x) =
      l.fieldIso E d x.val :=
  Subtype.ext (l.timeOut E s _ _)

lemma flow_action (z : TimeGroup B) (d : Fin 3) (x) :
    Step.out (l.shiftAllow E z) _ (l.fieldIso E d x) =
      l.fieldIso E d ((H.flow d B E).ρ z.1 x) :=
  Subtype.ext (H.shiftE_flowIn E d z x)

/-- Pairing as evaluation product and normalized top coordinate,
computed on flow spaces. -/
lemma field_pd (d : Fin 3) (n x y) :
    H.topScalar n
      ((l.fieldDance B).prod (field_eval E)
        (l.fieldIso E d x) (l.fieldIso E.dual d.rev y)).val =
      H.pd d B E n x.val y.val :=
  H.pairE_flowIn E n d x y

lemma time_pd (d : Fin 3) (s n x y) :
    H.topScalar n
      ((l.timeDance B).prod (time_eval E s)
        (l.timeIso E d s x) (l.timeIso E.dual d.rev (1-s) y)).val =
      H.pd d B E n x.val.val y.val.val :=
  H.pairE_flowIn E n d x.val y.val

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves
