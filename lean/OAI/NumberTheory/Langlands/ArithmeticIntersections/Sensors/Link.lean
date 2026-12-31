module

import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Apart
public import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CapMetric

/-!
# Power link via panel embeddings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

/-- Properties required of local comparison embeddings. -/
structure PanelMap (G : Geo finiteKit) (V : Display) (A B : Letter) where
  p : State G (Panel V A) → State G (Panel V B)
  iso : Isometry p
  showOnly (x : State G V.lab) : p (x ⊗ₑ 0) = x ⊗ₑ 0
  project x : splitProj (p x) = p (splitProj x)
  shown x : (split (p x)).1 = (split x).1

namespace PanelMap

variable {G : Geo finiteKit}

def trans (r : PanelMap G V A B) (s : PanelMap G V B C) : PanelMap G V A C where
  p x := s.p (r.p x)
  iso := s.iso.comp r.iso
  showOnly x := by rw [r.showOnly,s.showOnly]
  project x := by rw [s.project,r.project]
  shown x := by rw [s.shown,r.shown]

lemma zero (r : PanelMap G V A B) : r.p 0 = 0 := by
  rw [← zero_tens_zero G V.lab A, r.showOnly, zero_tens_zero]

lemma split (r : PanelMap G V A B) {x} (h : IsSplit x) : IsSplit (r.p x) := by
  rw [← h.splitProj_eq, ← r.project]
  exact isSplit_splitProj _

def move (e : Gate A B) : PanelMap G V A B where
  p := route V e
  iso := isometry_iff_dist_eq.mpr fun _ _ => dist_push ..
  showOnly x := by rw [route,push_prod,push_zero,push_refl]
  project x := splitProj_push_prod ..
  shown x := by rw [route, split_push_prod,push_refl]

def grow [Split G] (C : Letter) : PanelMap G V A (A.prod C) where
  p x := extend V x C
  iso := isometry_iff_dist_eq.mpr (by
    intro x y; rw [extend,extend,append,append,dist_push,dist_tens_tens_right])
  showOnly x := by rw [extend,append,push_assoc,zero_tens_zero]
  shown x := congrArg Prod.fst ((splitRetraction_split G).append_snd x 0)
  project x := by
    unfold extend append splitProj
    rw [(splitRetraction_split G).append_snd,push_assoc]

end PanelMap

/-- Marker tag for the added noise coordinate. -/
def marker (G : Geo finiteKit) (V : Display) (A B : Letter) (t : ℝ) :
    State G (Panel V (A.prod B)) :=
  0 ⊗ₑ 0 ⊗ₑ anchor G B t

def Query.plus (Q : Query W) (s : Sample F V) (I : Band) (z : B → 𝓞 F) :=
  message V (fun p : s.A.prod B => s.hash p.1) (Q.q (pad s.y z) I) 1

/-- Comparing at local scale t on inputs augmented by noise. -/
def Query.Link (Q : Query W) (s u : Sample F V) (I J : Band) (z : B → 𝓞 F)
    (w : FinPlace F) (t ε : ℝ) : Prop :=
  ∃ (z' : B → 𝓞 F) (D : Letter)
    (p : PanelMap (W.loc w) V (s.A.prod B) D)
    (q : PanelMap (W.loc w) V (u.A.prod B) D),
    dist (p.p (flow w t (Q.plus s I z))) (q.p (flow w t (Q.plus u J z'))) ≤ t*(6*√ε) ∧
    p.p (marker _ _ _ _ t) = q.p (marker _ _ _ _ t)

private lemma marker_line (G : Geo finiteKit) (t : ℝ) :
    marker G V A B t = 0 ⊗ₑ readLine G (.snd A B) t := by rw [readLine_snd,marker]

private lemma extend_line (G : Geo finiteKit) (V : Display) (p : Piece A B) (t) (C : Letter) :
    extend V (0 ⊗ₑ readLine G p t) C = 0 ⊗ₑ readLine G (p.comp (.fst ..)) t := by
  rw [extend,append,push_assoc,readLine_comp]
  simp [Piece.fst]
  rfl

variable [Standard W] {w : FinPlace F} {t : ℝ}

lemma flow_warm (x : State W.gen A) (r : ℝ) (ht : 0 ≤ t) :
    flow w t (warm x r) = warm (flow w t x) (t*r) := by
  unfold flow; rw [dilate_warm _ _ ht, Solar.map_warm]

lemma flow_plus (s : Sample F V) (I : Band) (z : B → 𝓞 F) (ht : 0 ≤ t) :
    flow w t (Q.plus s I z) =
      message V (fun p : s.A.prod B => s.hash p.1) (flow w t (Q.q (pad s.y z) I)) t := by
  rw [Query.plus,message,flow_warm _ _ ht,flow_plate _ _ _ ht,mul_neg,mul_one,message]

lemma flow_low {x : State W.gen A} (low : LowAll x 0) (ht : 0 ≤ t) :
    LowAll (flow w t x) 0 := by
  intro B f
  have e := ((low B f).dilate ht).solar (W.sun w)
  rwa [mul_zero] at e

lemma flow_dist (x y : State W.gen A) (ht : 0 ≤ t) :
    dist (flow w t x) (flow w t y) ≤ t * dist x y :=
  ((W.sun w).dist_le ..).trans_eq (dist_dilate x y ht)

private def inserted (y : A.prod C → 𝓞 F) (z : B → 𝓞 F) (p : (A.prod B).prod C) :=
  y (p.1.1,p.2) + z p.1.2

open PanelMap

variable [ReadingComparisonResults]

private lemma link_bridge (k : Q.Laws) (hu : Lit u.y J)
    {y : s.A.prod C → 𝓞 F} {z z' : B → 𝓞 F}
    (m : (s.expand C y).Match u ε)
    (l : Lit (inserted y z') J) (ht : 0 ≤ t)
    (digit : flow w t (Q.q (inserted y z') J) =
      flow w t (Q.q (pad s.y z) I) ⊗ₑ anchor (W.loc w) C t) :
    Q.Link s u I J z w t ε := by
  obtain ⟨D,E,e,i,j,h,a,b⟩ := m
  let g : Gate ((s.A.prod C).prod D) (u.A.prod E) := ⟨e,trivial⟩
  let pre := ((Gate.swap23 s.A B C).prod (.refl D)).trans (.swap23 ..)
  let e₁ := (pre.trans (g.prod (.refl _))).trans (.swap23 ..)
  let read := (Piece.fst ..).pull pre
  have su := hu.pad z'
  have small := k.align l su e₁ (ε := ε) (by
    have eq : (fun p => inserted y z' p.1 - pad u.y z' (e₁ p).1) =
        (fun q => y q.1 - u.y (g q).1) ∘ read := funext fun _ => add_sub_add_right_eq_sub ..
    rwa [eq,ent_comp])
  refine ⟨z',_,(grow C).trans ((grow D).trans (move e₁)),grow E,?_,?_⟩
  · rw [flow_plus _ _ _ ht, flow_plus _ _ _ ht]
    simp only [PanelMap.trans, move, grow]
    rw [extend_message _ _ _ _ C, ← digit]
    refine le_trans (stable_message V (sun_stable (W.sun w) Standard.hasRate)
      e₁ i j (ε := ε) ?_ ?_ (flow_low (k.low l) ht) (flow_low (k.low su) ht) ht) ?_
    · exact (ent_comp read (fun q => i q.2 - j (g q).2)).trans_le b
    · exact (ent_comp read (fun q => s.hash q.1.1 - u.hash (g q).1)).trans_le a
    · have f := (flow_dist (w := w) _ _ ht).trans (mul_le_mul_of_nonneg_left small ht)
      rw [flow_push,flow_tens,flow_tens,flow_zero,flow_zero] at f
      refine (add_le_add_left f (t*(4*√ε))).trans_eq ?_
      ring
  · simp only [PanelMap.trans, move,grow]
    rw [marker_line,marker_line,extend_line,extend_line,extend_line,route,push_prod,push_zero]
    apply congrArg (fun x => 0 ⊗ₑ x)
    exact push_readLine _ _ _ _ (fun _ _ => Iff.rfl) ht

lemma power_link (k : Q.Laws) (hu : Lit u.y J)
    {a : ℕ} {z : B → 𝓞 F} (σ : w.Split)
    (pw : s.Power u I.len B z w a ε)
    (lh : 0 ≤ I.len) (lo : J.lo = I.lo) (hi : J.hi = I.hi + a * log w.q)
    (ht : t ∈ Set.Icc 0 (log w.q * exp I.hi)) :
    Q.Link s u I J z w t ε := by
  obtain ⟨C,y,z',α,β,b,card,m,val,rule,le,_,even⟩ := pw
  have lh' : J.len ≤ (b + a : ℕ) * log w.q := by
    unfold Band.len at *
    rw [lo,hi,Nat.cast_add]
    linarith
  have h : Witness w (inserted y z') J (b+a) := ⟨σ,hu.len,lh',even⟩
  apply link_bridge k hu m h.lit ht.1
  exact k.digit h (ReadsDigit.of_val σ val β (fun p => rule p.1 p.2)) card lh lo hi ht

omit [ReadingComparisonResults] in
lemma transmit (k : Q.Laws) (l : Lit s.y I) (z : B → 𝓞 F) :
    coneAdd (Q.plus s I z) (marker W.gen V s.A B 1) = extend V (Q.report s I) B := by
  let hash (p : s.A.prod B) := s.hash p.1
  have ma : marker W.gen V s.A B 1 = message V hash (0 ⊗ₑ anchor W.gen B 1) 0 := by
    rw [message, neg_zero,warm_zero, ← plate_append V s.hash, append, plate,
        anchor_zero, zero_tens_zero, push_zero,
        ← zero_tens_zero W.gen V.lab s.A, push_assoc]; rfl
  rw [ma, Query.plus, Query.report, extend_message]
  unfold message plate hash
  rw [coneAdd_warm, ← push_coneAdd,coneAdd_tens,k.pad _ l,anchor_zero]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
