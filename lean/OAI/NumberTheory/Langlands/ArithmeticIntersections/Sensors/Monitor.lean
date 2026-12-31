module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Query
public import OAI.NumberTheory.Langlands.GradeDefs
public import OAI.NumberTheory.Langlands.EN.Defect
import OAI.NumberTheory.Langlands.EN.DefectCalc
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.Clear

/-!
# Monitoring on one output factor and a difference triangle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

abbrev Display := ALab finiteKit

/-- Output factor first; use this for projection. -/
abbrev Panel (V : Display) (A : Letter) := V.lab.prod A

variable (V : Display) {A C : Letter} {G : Geo finiteKit}

private def leftSubGate : Gate (Panel V V.lab) (Panel V V.lab) :=
  let f (p : Panel V V.lab) : Panel V V.lab := (p.1, (p.1 : V) - p.2)
  let h : Function.Involutive f := fun _ => Prod.ext rfl (sub_sub_cancel _ _)
  ⟨h.toPerm, trivial⟩

/-- Reading the second minus the first display. -/
def diffDisplay (V : Display) (A C : Letter) :
    Piece ((Panel V A).prod (Panel V C)) V.lab :=
  (diffPiece V (.fst ..)).comp ((Piece.all _).prod (.fst ..))

lemma diffDisplay_apply (p : (Panel V A).prod (Panel V C)) :
    diffDisplay V A C p = (p.2.1 : V) - p.1.1 := by
  rw [diffDisplay, Piece.comp_apply, diffPiece_apply]
  rfl

private lemma triangle (f g : Map A V.lab) (i : Piece A V.lab)
    (h : ∀ a, i a = (g a : V) - f a) (x : State G A) (m : State G V.lab) :
    entropy i x - lon m ≤
      entropy (diffPiece V f) (x ⊗ₑ m) + entropy (diffPiece V g) (x ⊗ₑ m) := by
  let e : Gate (A.prod V.lab) (V.lab.prod (i.rest.prod V.lab)) :=
    (diffPiece V f).coord.trans ((Gate.refl _).prod i.compl.coord)
  let R := (Piece.all V.lab).prod (Piece.snd i.rest V.lab)
  have low : entropy i x - lon m ≤ entropy R (push e (x ⊗ₑ m)) := by
    have st := entropy_strong (push e (x ⊗ₑ m))
    rw [lon_push, lon_tens,
      entropy_push_of e (i.comp (.fst ..)) _ (fun _ _ => Iff.rfl), entropy_comp_fst,
      entropy_push_of e (.fst ..) (.snd ..), entropy_fst] at st
    · change _ ≤ entropy ((Piece.all _).prod _) _
      linarith
    · intro a b
      exact (i.compl.coord.toEquiv.injective.eq_iff (a := a.1) (b := b.1)).symm
  apply low.trans
  let P := R.relabel (leftSubGate V)
  rw [← entropy_relabel R (leftSubGate V)]
  have val (p : A.prod V.lab) :
      (P (e p)).2 = diffPiece V g p := by
    change (diffPiece V f p : V) - i p.1 = _
    rw [diffPiece_apply, h, diffPiece_apply]
    exact sub_sub_sub_cancel_right _ _ _
  apply (entropy_subadd P _).trans
  rw [entropy_push_of e (diffPiece V f) _ (fun _ _ => Iff.rfl),
      entropy_push_of e (diffPiece V g)]
  intro a b
  simp only [Piece.comp_apply,Piece.snd_apply,val]

def difference (x : State G (Panel V A)) (y : State G (Panel V C)) :=
  entropy (diffDisplay V A C) (x ⊗ₑ y)

private def contrast (x : State G (Panel V A)) (m : State G V.lab) :=
  entropy (diffPiece V (.fst ..)) (x ⊗ₑ m)

private lemma triangle_panel (x : State G (Panel V A)) (y : State G (Panel V C))
    (m : State G V.lab) :
    difference V x y - lon m ≤ contrast V x m + contrast V y m := by
  have calc1 := triangle V ((Map.fst ..).comp (.fst ..))
    ((Map.fst ..).comp (.snd ..)) (diffDisplay V A C)
    (diffDisplay_apply V) (x ⊗ₑ y) m
  have dx := defect_fst V (.fst ..) x m y
  have dy := defect_snd V (.fst ..) y m x
  rw [defect_eq, defect_eq, add_left_inj] at dx dy
  rwa [dx, dy] at calc1

private lemma grade_first [IsCone G] (z : State G (A.prod C)) {B : Letter} (p : Piece A B) :
    entropy p (gradeAt z 2).1 ≤ entropy (p.comp (.fst ..)) z := by
  let q := p.prod (.empty C)
  have h : entropy q ((gradeAt z 2).1 ⊗ₑ (gradeAt z 2).2) ≤ entropy q z := by
    rw [entropy_eq_neg_pairing, entropy_eq_neg_pairing, neg_le_neg_iff]
    apply pairing_le_gradeAt z (by norm_num)
    exact ⟨_,_,tag_prod ..⟩
  rw [entropy_prod, entropy_empty, add_zero] at h
  refine h.trans_eq (entropy_eq _ _ (fun a b => ?_) _)
  exact ⟨fun h => (Prod.ext_iff.mp h).1, fun h => Prod.ext h rfl⟩

/-- Monitor projected on the display; fixed heating parameter 2. -/
def watch (x : State G (Panel V A)) := (gradeAt x 2).1

private lemma contrast_self [IsCone G] [Split G] (x : State G (Panel V A)) :
    contrast V x (watch V x) ≤ difference V x x := by
  let z := push (Gate.assoc (Panel V A) V.lab A).symm (x ⊗ₑ x)
  have e : (gradeAt z 2).1 = x ⊗ₑ watch V x :=
    congrArg Prod.fst ((splitRetraction_gradeAt G (by norm_num : (0:ℝ) ≤ 2)).prepend_fst x x)
  unfold contrast
  rw [← e]
  apply (grade_first z _).trans_eq
  apply entropy_push_of
  exact fun _ _ => Iff.rfl

lemma watch_triangle [IsCone G] [Split G] (x : State G (Panel V A)) (y : State G (Panel V C)) :
    difference V x y ≤ difference V x x + difference V y y -
      entropy (.fst ..) x + dist (watch V x) (watch V y) * √(G.rate V.lab)
      + dist x 0 ^ 2 / 4 := by
  have dx := norm_drop_gradeAt x (by norm_num : (0:ℝ) ≤ 2)
  have lip : contrast V y (watch V x) - contrast V y (watch V y) ≤
      dist (watch V x) (watch V y) * √(G.rate V.lab) := by
    rw [← dist_tens_tens_left y]
    exact (abs_le.mp (abs_entropy_sub ..)).2
  have a := triangle_panel V x y (watch V x)
  have b := contrast_self V x
  have c := contrast_self V y
  unfold watch at *
  linarith [sq_nonneg (dist (gradeAt x 2).1 0), sq_nonneg (dist (gradeAt x 2).2 0)]

lemma watch_dist (x y : State G (Panel V A)) :
    dist (watch V x) (watch V y) ≤ dist x y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (dist_gradeAt_sq_le x y 2)) dist_nonneg

lemma watch_zero :
    watch V (0 : State G (Panel V A)) = 0 := by
  rw [watch, ← zero_tens_zero, gradeAt_tens _ _ (by norm_num)]

lemma watch_push (x : State G (Panel V A)) (e : Gate A C) :
    watch V (push ((Gate.refl _).prod e) x) = watch V x := by
  rw [watch, gradeAt_push_prod, push_refl]; rfl

def append (x : State G (Panel V A)) (u : State G C) : State G (Panel V (A.prod C)) :=
  push (.assoc ..) (x ⊗ₑ u)

lemma watch_append [Split G] (x : State G (Panel V A)) (u : State G C) :
    watch V (append V x u) = watch V x :=
  congrArg Prod.fst ((splitRetraction_gradeAt G (by norm_num : (0:ℝ) ≤ 2)).append_snd x u)

def heatTag (G : Geo finiteKit) (A : Letter) : State G (Panel V A) :=
  anchor G V.lab 2 ⊗ₑ 0

def after (x : State G (Panel V A)) :=
  coneAdd x (heatTag V G A)

lemma watch_after [IsCone G] (x : State G (Panel V A)) :
    watch V x = warm (split (after V x)).1 (-2) := by
  rw [watch, gradeAt, heat_eq_coneAdd_readLine _ _ (by norm_num), readLine_fst]
  rfl

variable {F : GField} {W : WorldF F} [Standard W]
open WorldLaw

lemma free_heatTag :
    W.height (heatTag V W.gen A) = 0 := by
  simp [heatTag,height_tens,height_anchor,height_zero]

lemma height_after (x : State W.gen (Panel V A)) :
    W.height (after V x) ≤ W.height x :=
  le_trans (height_coneAdd_le ..) (by simp [free_heatTag])

lemma height_watch (x : State W.gen (Panel V A)) :
    W.height (watch V x) ≤ W.height x := by
  rw [watch_after, height_warm]
  exact le_trans (le_add_of_nonneg_right (height_nonneg _)) <|
    (height_split ..).trans (height_after V x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
