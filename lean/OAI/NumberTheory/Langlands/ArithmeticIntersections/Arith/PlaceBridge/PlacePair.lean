module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlaceBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIThin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.GenMorForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

/-!
# Place pairing in a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


namespace PlaceBridge

private theorem path_unit (w : S.Place) (a) :
    S.unit.Integral (w.lineBundle a) (aid _) ∨
    (w.lineBundle a).Integral S.unit (aid _) := by
  rw [← Bundle.integral_form, ← Form.le_iff, ← Bundle.integral_form, ← Form.le_iff,
    w.form_lineBundle, ← w.path_zero]
  rcases le_total 0 a with h|h
  · exact .inl (w.path_mono h)
  · exact .inr (w.path_mono h)

private theorem pair_path (p : Passage U R S) (v : ∀ i, (R i).Place) {c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun i => (v i).weight) U.f (𝓝 c))
    (path : ℝ → Form (tUnit S.G))
    (line : ∀ a, Bridge p (fun i => (v i).lineBundle a) (path a).rep)
    (pass : ∀ a, p.unit.GenMor (line a) (fun _ => aid _) (aid _)) :
    ∃ w, Nonempty (PlaceBridge p v w) := by
  have back (a) : (line a).GenMor p.unit (fun _ => aid _) (aid _) :=
    (pass a).inverse (.of_forall fun i => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
      (Mor.aid_seq _) (Mor.aid_seq _)
  have mono : Monotone path := by
    intro a b hab
    have t := (back a).seq (pass b)
    simp only [Mor.aid_seq] at t
    rw [Form.le_iff]
    exact t.integral (.of_forall fun i => (Form.le_iff ..).mp ((v i).path_mono hab))
  have zero : path 0 = S.unit.form := by
    apply le_antisymm
    · rw [← (path 0).form_rep, Form.le_iff, Bundle.integral_form]
      apply (back 0).integral
      exact .of_forall fun i => by
        rw [← Bundle.integral_form, ← Form.le_iff,(v i).form_lineBundle, (v i).path_zero]
    · rw [← (path 0).form_rep, Form.le_iff, Bundle.integral_form]
      apply (pass 0).integral
      exact .of_forall fun i => by
        rw [← Bundle.integral_form, ← Form.le_iff,(v i).form_lineBundle, (v i).path_zero]
  have add (a b) : path (a+b) = ((path a).tensor (path b)).reframe (tLUnit _) := by
    have g : ((line a).tensor (line b)).GenMor (line (a+b))
        (fun _ => (tLUnit _).hom) (tLUnit _).hom := by
      have g := (((back a).tMap (back b)).seq p.unit.GenMor_tLUnit).seq (pass (a+b))
      simp only [tMap_aid, Mor.seq_aid] at g
      rw [← Mor.aid_seq (tLUnit (path b).rep.gen).hom]
      exact g.congr (.of_forall fun _ => Mor.aid_seq _)
    have t := g.reframe_eq (.of_forall fun i => by
      rw [← Bundle.tensor_form, (v i).form_lineBundle, (v i).form_lineBundle,
        (v i).form_lineBundle, (v i).path_add]
      rfl)
    rw [← Bundle.tensor_form] at t
    simp only [Form.form_rep] at t
    exact t.symm

  have deg (a) : (path a).deg = c * a :=
    tendsto_nhds_unique (line a).tendsto_deg
      ((h.mul_const a).congr (fun i => ((v i).path_deg a).symm))
  exact ⟨⟨path, c, hc, mono, zero, add, deg⟩, ⟨⟨h,line,pass⟩⟩⟩


/-- Pairing a family of places of converging weights with a place of the
target, including a coherent bridge on each line. -/
theorem paired (p : Passage U R S) (v : ∀ i, (R i).Place) {c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun i => (v i).weight) U.f (𝓝 c)) :
    ∃ w, Nonempty (PlaceBridge p v w) := by
  have := p.coherent_src
  have ui (a : ℝ) : UI U (fun i => (v i).lineBundle a) :=
    UI.lineBound _ _ ⟨_,((h.mul_const a).abs).eventually_le_const (lt_add_one _)⟩
  have key (a : ℝ) : ∃ (L : Form (tUnit S.G)) (b : Bridge p (fun i => (v i).lineBundle a) L.rep),
      p.unit.GenMor b (fun _ => aid _) (aid _) :=
    p.unit.comparable_form (ui a) (fun _ => .refl _) (.of_forall fun i => path_unit (v i) a)
  choose path line pass using key
  exact pair_path p v hc h path line pass

theorem coprime [GoodModelAPI] {v w v' w'}
    (br : PlaceBridge p v w) (br' : PlaceBridge p v' w')
    (h : ∀ᶠ i in U.f, (v i).Coprime (v' i)) : w.Coprime w' := by
  intro a b a' b'
  let q := (br.windowFrame p.model a b).tensor (br'.windowFrame p.model a' b')
  unfold IsZeroA
  rw [← q.mor_aid, ← q.mor_zero q]
  exact q.mor_congr q (h.mono fun _ hi => hi a b a' b')

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
