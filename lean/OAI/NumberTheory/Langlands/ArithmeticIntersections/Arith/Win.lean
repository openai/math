module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge.GoodSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Window passage operations via a good model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


private theorem shortWindow (w : S.Place) (a b : ℝ) :
    ShortExactA (w.step (min a b) b) (w.windowProj a b) := by
  refine ⟨w.step_monic (min_le_right ..),ExactA.iff_range.mpr ?_,w.windowProj_epic a b⟩
  rw [w.ker_windowProj, Place.relation]
  split
  · rename_i h
    rw [min_eq_left h]
  · rename_i h
    rw [min_eq_right (le_of_not_ge h), Place.step_self]
    simp

theorem Place.short_proj_min (w : S.Place) (a b : ℝ) (X : S.C) [IsBundle X] :
    ShortExactA (w.trans (min a b) b X) (w.proj a b X) :=
  (S.exact_left X) (shortWindow w a b)

private theorem sandwich_proj (w : S.Place) (a b : ℝ) (X : S.C) [IsBundle X]
    (V : Sb (w.reduce a b X)) :
    ∃ (f : Mor (w.shift (min a b) X) ((w.proj a b X).pull V).obj)
      (g : Mor ((w.proj a b X).pull V).obj (w.shift b X)),
      (S.η.map f).Epic ∧ g.Monic := by
  have h := w.short_proj_min a b X
  let Y := (w.proj a b X).pull V
  have hy : (w.trans (min a b) b X).range ≤ Y :=
    h.exact.range.trans_le <| by simpa [Y] using
      (Mor.pull_mono (w.proj a b X)) (bot_le (a := V))

  refine ⟨Y.lift _ hy, Y.incl, ?_, Y.incl_monic⟩
  intro y
  have epi : (S.η.map (w.trans (min a b) b X)).Epic :=
    (S.exact h).exact.epic_iff.mpr (IsZeroA.eq_to IsTorsion.zero _)
  obtain ⟨x,hx⟩ := epi (S.η.map Y.incl y)
  refine ⟨x,(S.exact.map_monic Y.incl_monic) ?_⟩
  rwa [← Mor.seq_apply, ← S.η.map_seq, Sb.lift_incl]

namespace PlaceBridge

variable {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)

theorem mor_step (a b : ℝ) :
    (br.line a).mor (br.line b) (fun i => (v i).step a b) = w.step a b := by
  by_cases h : a ≤ b
  · apply (w.lineBundle a).map_injective (w.lineBundle b)
    rw [w.map_step h]
    have hg := (br.line a).GenMor_mor (br.line b) (fun i => (v i).step a b)
    simp only [Place.map_step _ h] at hg
    have hh := (br.unit a).seq hg
    simp only [Mor.aid_seq] at hh
    exact hh.unique (br.unit b)
  · simp only [Place.step, ite_eq_right h]
    exact (br.line a).mor_zero _

variable (m : GoodModel p)

include br in
theorem good_window (a b : ℝ) : Good U (fun i => (v i).window a b) :=
  ⟨_,_,(br.line (min a b)).ui,(br.line b).ui,.of_forall fun i => ⟨_,_,shortWindow (v i) a b⟩⟩

theorem exists_windowFrame (a b : ℝ) :
    ∃ g : GoodBridge m (fun i => (v i).window a b) (w.window a b),
      ((br.line b).good m).mor g (fun i => (v i).windowProj a b) = w.windowProj a b := by
  let g := m.bridge (br.good_window a b)
  have h := ((br.line (min a b)).good m).mor_short ((br.line b).good m) g
    (.of_forall fun i => shortWindow (v i) a b)
  rw [Bridge.good_mor, mor_step] at h
  have h' := shortWindow w a b
  refine ⟨g.via (h.epic.iso h'.epic (h.exact.range.symm.trans h'.exact.range)), ?_⟩
  rw [GoodBridge.via_mor_right]
  exact Mor.Epic.iso_hom ..

def windowFrame (a b : ℝ) :
    GoodBridge m (fun i => (v i).window a b) (w.window a b) :=
  (br.exists_windowFrame m a b).choose

theorem mor_windowProj (a b : ℝ) :
    ((br.line b).good m).mor (br.windowFrame m a b) (fun i => (v i).windowProj a b)
      = w.windowProj a b :=
  (br.exists_windowFrame m a b).choose_spec

def reduceFrame (q : Bridge p A B) (a b : ℝ) :
    GoodBridge m (fun i => (v i).reduce a b (A i).obj) (w.reduce a b B.obj) :=
  (q.good m).tensor (br.windowFrame m a b)

variable (q : Bridge p A B)

theorem reduce_tor (a b : ℝ) : (br.reduceFrame m q a b).Tor :=
  Filter.Eventually.of_forall fun _ => inferInstance

theorem mor_proj (a b : ℝ) :
    ((q.tensor (br.line b)).good m).mor (br.reduceFrame m q a b)
        (fun i => (v i).proj a b (A i).obj) = w.proj a b B.obj := by
  rw [Bridge.good_tensor]
  exact ((q.good m).mor_tMap _ _ _ (fun i => aid _) (fun i => (v i).windowProj a b)).trans (by
    rw [GoodBridge.mor_aid, mor_windowProj]; rfl)

include br q in
theorem win_ui (a b : ℝ) (V : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    UI U (fun i => Bridge.subBundle ((A i).tensor ((v i).lineBundle b))
      (((v i).proj a b (A i).obj).pull (V i))) := by
  have := p.coherent_src
  exact UI.sandwich (q.tensor (br.line (min a b))).ui (q.tensor (br.line b)).ui
    (.of_forall fun i => sandwich_proj (v i) _ _ _ _)

private theorem bridge_sub (V : ∀ i, Sb (A i).obj)
    (h : UI U (fun i => Bridge.subBundle (A i) (V i))) :
    q.sub V = (q.good m).sub V := by
  rw [Bridge.sub, dite_eq_left h, ← Bridge.good_mor _ _ m]
  exact ((q.good m).sub_monic ((p.bridge h).good m) (m.closed.of_ui h)
    (.of_forall fun _ => ⟨Sb.incl_monic _, Sb.range_incl _⟩)).symm


private theorem win_pull' (a b : ℝ) (V : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    (q.tensor (br.line b)).sub (fun i => ((v i).proj a b (A i).obj).pull (V i)) =
      (w.proj a b B.obj).pull ((br.reduceFrame m q a b).sub V) := by
  rw [bridge_sub m _ _ (br.win_ui q _ _ _), ← br.mor_proj m q a b]
  exact GoodBridge.sub_pull_good _ _ _ ((br.reduce_tor m q a b).good _)
    (m.closed.of_ui (br.win_ui q a b V))

theorem win_eq (a b : ℝ) (V : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    br.win q a b V = (br.reduceFrame m q a b).sub V := by
  rw [win, br.win_pull' m]
  exact (w.proj_epic _ _ _).push_pull _

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

variable [GoodModelAPI]

/-- Arbitrarily selected extension to good coherent families, used for convenience. -/
def Passage.model (p : Passage U R S) : GoodModel p :=
  (GoodModelAPI.model p).some

namespace PlaceBridge

variable {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {C E : ∀ i, (R i).Bundle} {D F : S.Bundle}
  (q : Bridge p A B) (r : Bridge p C D) (z : Bridge p E F)
  {a b c d e f : ℝ}
  {X Y : ∀ i, Sb ((v i).reduce a b (A i).obj)}

local notation "X₁" i:max => Place.reduce (v i) a b (Bundle.obj (A i))
local notation "X₂" i:max => Place.reduce (v i) c d (Bundle.obj (C i))
local notation "X₃" i:max => Place.reduce (v i) e f (Bundle.obj (E i))

/-- Pass a family of arrows between windows. -/
def mor (g : ∀ i, Mor (X₁ i) (X₂ i)) : Mor (w.reduce a b B.obj) (w.reduce c d D.obj) :=
  (br.reduceFrame p.model q a b).mor (br.reduceFrame p.model r c d) g

private theorem win_def :
    br.win q a b = (br.reduceFrame p.model q a b).sub :=
  funext (br.win_eq p.model q a b)

theorem mor_congr {g h : ∀ i, Mor (X₁ i) (X₂ i)} (hh : ∀ᶠ i in U.f, g i = h i) :
    br.mor q r g = br.mor q r h :=
  GoodBridge.mor_congr _ _ hh

theorem mor_aid :
    br.mor q q (fun i => aid (X₁ i)) = aid _ :=
  GoodBridge.mor_aid _

theorem mor_zero :
    br.mor q r (fun i => (0 : Mor (X₁ i) (X₂ i))) = 0 :=
  GoodBridge.mor_zero _ _

theorem mor_add (g h : ∀ i, Mor (X₁ i) (X₂ i)) :
    br.mor q r (fun i => g i + h i) = br.mor q r g + br.mor q r h :=
  GoodBridge.mor_add _ _ g h

theorem mor_neg (g : ∀ i, Mor (X₁ i) (X₂ i)) :
    br.mor q r (fun i => -g i) = -br.mor q r g :=
  GoodBridge.mor_neg _ _ g

theorem mor_seq (g : ∀ i, Mor (X₁ i) (X₂ i)) (h : ∀ i, Mor (X₂ i) (X₃ i)) :
    br.mor q z (fun i => g i ≫ₐ h i) = br.mor q r g ≫ₐ br.mor r z h :=
  GoodBridge.mor_seq _ (br.reduceFrame p.model r c d) _ g h

theorem mor_reduce (g : ∀ i, Mor (A i).obj (C i).obj) :
    br.mor q r (fun i => ((v i).reduce a b).map (g i)) = (w.reduce a b).map (q.mor r g) := by
  let t := br.windowFrame p.model a b
  exact ((q.good p.model).mor_tMap t (r.good p.model) t g (fun _ => aid _)).trans (by
    rw [GoodBridge.mor_aid,Bridge.good_mor]; rfl)

theorem win_bot : br.win q a b (fun _ => ⊥) = ⊥ := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_bot

theorem win_top : br.win q a b (fun _ => ⊤) = ⊤ := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_top

theorem win_sup (V W : ∀ i, Sb (X₁ i)) :
    br.win q a b (fun i => V i ⊔ W i) = br.win q a b V ⊔ br.win q a b W := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_sup V W

theorem win_inf (V W : ∀ i, Sb (X₁ i)) :
    br.win q a b (fun i => V i ⊓ W i) = br.win q a b V ⊓ br.win q a b W := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_inf V W

theorem win_congr (h : ∀ᶠ i in U.f, X i = Y i) :
    br.win q a b X = br.win q a b Y := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_congr h

theorem win_mono (h : ∀ᶠ i in U.f, X i ≤ Y i) : br.win q a b X ≤ br.win q a b Y := by
  rw [← inf_eq_left, ← win_inf]
  exact win_congr _ _ (h.mono fun _ hi => inf_eq_left.mpr hi)

theorem win_range (g : ∀ i, Mor (X₁ i) (X₂ i)) :
    br.win r c d (fun i => (g i).range) = (br.mor q r g).range := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_range (br.reduce_tor ..) g

theorem win_ker (g : ∀ i, Mor (X₁ i) (X₂ i)) :
    br.win q a b (fun i => (g i).ker) = (br.mor q r g).ker := by
  rw [win_def]
  exact (br.reduce_tor ..).sub_ker _ g

theorem win_push (g : ∀ i, Mor (X₁ i) (X₂ i)) (V : ∀ i, Sb (X₁ i)) :
    br.win r c d (fun i => (g i).push (V i)) = (br.mor q r g).push (br.win q a b V) := by
  rw [win_def, win_def]
  exact (br.reduce_tor ..).sub_push (br.reduce_tor ..) g V

theorem win_pull (g : ∀ i, Mor (X₁ i) (X₂ i)) (V : ∀ i, Sb (X₂ i)) :
    br.win q a b (fun i => (g i).pull (V i)) = (br.mor q r g).pull (br.win r c d V) := by
  rw [win_def, win_def]
  exact (br.reduce_tor ..).sub_pull (br.reduce_tor ..) g V

theorem tendsto_deg_win (V : ∀ i, Sb (X₁ i)) :
    Tendsto (fun i => (R i).deg (V i).obj) U.f (𝓝 (S.deg (br.win q a b V).obj)) := by
  rw [win_def]
  exact GoodBridge.tendsto_deg_sub _ ((br.reduce_tor p.model q a b).good _)

theorem tendsto_len_win (V : ∀ i, Sb (X₁ i)) :
    Tendsto (fun i => (v i).len (V i).obj) U.f (𝓝 (w.len (br.win q a b V).obj)) :=
  (br.tendsto_deg_win q V).div br.weight w.weight_pos.ne'

end PlaceBridge

omit [GoodModelAPI] in
theorem Place.exists_range_reduce (w : S.Place) (B : S.Bundle) (a b : ℝ)
    (V : Sb (w.reduce a b B.obj)) :
    ∃ (D : S.Bundle) (f : Mor D.obj B.obj), ((w.reduce a b).map f).range = V := by
  let X := (w.proj a b B.obj).pull V
  let D : S.Bundle := ⟨w.shift (-b) X.obj, S.η _, .refl _, inferInstance⟩
  let i : IsoA (w.shift b D.obj) X.obj :=
    (w.shiftMul (neg_add_cancel b) X.obj).trans (w.shiftUnit X.obj)
  obtain ⟨f,hf⟩ := w.shift_full b (i.hom ≫ₐ X.incl)
  refine ⟨D,f,?_⟩
  rw [← (w.proj_epic a b D.obj).range_seq, ← Place.proj_nat,hf,Mor.range_seq,
    i.hom_epic.range_seq,X.range_incl]
  exact (w.proj_epic _ _ _).push_pull _


theorem PlaceBridge.win_surjective {s : Map S L} {l : ALim U R s}
    {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge l.pass v w)
    (q : Bridge l.pass A B) (a b : ℝ) :
    Function.Surjective (br.win q a b) := by
  intro V
  obtain ⟨D,f,hf⟩ := w.exists_range_reduce B a b V
  obtain ⟨E,e,g,hg⟩ := q.lift_arrow (D := D) f
  refine ⟨fun i => (((v i).reduce a b).map (g i)).range, ?_⟩
  rw [br.win_range e, br.mor_reduce, hg, hf]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
