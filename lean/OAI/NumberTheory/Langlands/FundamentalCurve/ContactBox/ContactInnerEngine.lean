module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactGluePanel

/-!
# From synchronized boards to an engine
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Combinatorics.Langlands


open Filter _root_.Topology

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] {I C : Type} [Group K] [BorelSpace K] [IsTopologicalGroup K]

lemma Stage.PadScores.pre {J D : Type} {X Y : Stage K I C} {Z : Stage K J D}
    {f g} {a b : I → TimeGroup K}
    (p : X.PadScores Y (.refl _) (.refl _) a) (q : Y.PadScores Z f g b) :
    X.PadScores Z f g (a*b) := by
  have right (A : Light K) (u v) : (A.right u).right v = A.right (u*v) := by
    ext; simp [mul_assoc]
  have e : padKey f g b ∘ padKey (.refl _) (.refl _) a = padKey f g (a*b) := by
    funext k
    cases k with
    | bot => rfl
    | top => rfl
    | lit g =>
      cases g <;>
        simp [padKey,Seed.byPad,right,TimeGroup.scale_mul]
      ring
  intro x
  rw [p,q,LatExpr.map_map,e]

variable [CompactSpace K] [SecondCountableTopology K] {S : Site K}
    {Ω : Type} {l : Filter Ω} {U : UFrame Ω} [U.CI]

namespace Board

variable {B : Ω → Board K I C} {w : Shape I} {v : Magazine C}

structure Outcome (U : UFrame Ω) (B : Ω → Board K I C) extends Stage K I C where
  small : toStage.Small
  limit : Stage.Limit U.f (fun n => (B n).raw) toStage

lemma Good.outcome [HasRoll] (h : Good l B w v S) : Nonempty (Outcome U B) := by
  obtain ⟨Z⟩ := Stage.Cast.exists_cast (U := U) fun n => (h.sound n).basic
  exact ⟨⟨_,Z.small_core,Z.limit.core⟩⟩

namespace Outcome

variable (X : Outcome U B) (hu : U.f ≤ l) (h : Good l B w v S)
include hu h

section
omit [U.CI]

lemma activated (i) : Stage.Limit U.f (fun n => (B n).active i) X.toStage :=
  X.limit.also _ fun x => (h.coalesces i x).mono_left hu

lemma counts : X.Counts w v S where
  upper i j c A F hf hd := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact le_of_tendsto ((X.activated hu h j)
      (Script.packet i c A ⊓ Script.packet j c F)) (hu (h.upper _ _ _ _ _ hf hd _ hr))
  beam i c A F Y ha hf hy he := (X.activated hu h i).le
    (Script.packet i c A ⊓ Script.axis i _) (.packet i c F)
    fun n => h.beam n i c A F Y ha hf hy he

lemma glue [Fintype I] [Fintype C] : X.Glue w v :=
  fun _ _ _ hp m hw hz _ hM _ _ e _ _ hl hr =>
    (X.activated hu h m.i).glues fun n =>
      Stage.glues ((h.sound n).activated m.i)
        ((h.sound n).screen m.i).some hw hz hp hM e hl hr

end

lemma eye [HasRoll] (i j : I) (ne : i ≠ j) :
    ∃ Y, Nonempty (X.Extension Y) ∧ Nonempty (Y.Eye w v S i j) := by
  obtain ⟨P,hP⟩ := h.slit i j ne
  obtain ⟨Z⟩ := Stage.Cast.exists_cast (U := U) fun n => (h.sound n).activated j
  exact ⟨_,(X.activated hu h j).extension Z.limit X.small,
    Z.eye P (fun F hf => (hP F hf).mono_left hu)⟩

end Outcome
end Board

namespace Source

variable [HasRoll] (s : Source l S)

section

variable [Fintype I] [Fintype C]

def result (U : UFrame Ω) [U.CI] (w : Shape I) (v : Magazine C) :
    Board.Outcome U (s.board w v) := (s.good w v).outcome.some

variable (hu : U.f ≤ l)
include hu

lemma pads
    (w : Shape I) (v : Magazine C)
    {J D : Type} [Fintype J] [Fintype D] (w' : Shape J) (v' : Magazine D)
    (f : I ↪ J) (g : C ↪ D) (a : I → TimeGroup K)
    (ha : ∀ i, a i ∈ S.D)
    (hw : ∀ i, w' (f i) = TimeGroup.scale (a i) * w i) (hv : ∀ c, v'.label (g c) = v.label c) :
    (s.result U w v).PadScores (s.result U w' v').toStage f g a := by
  classical
  suffices ∀ t : Finset I, (∀ i, i ∉ t → a i = 1) →
      (s.result U w v).PadScores (s.result U w' v').toStage f g a from
    this Finset.univ (by simp)
  intro t
  induction t using Finset.induction_on generalizing w a with
  | empty =>
    intro e
    have : a = 1 := funext fun i => e i (by simp)
    subst a
    exact (s.result ..).limit.pad (s.result ..).limit
      (s.pad _ _ _ _ f g (by simpa using hw) hv)
  | @insert i t hi ih =>
    intro e
    let b j := if j = i then a j else 1
    let c j := if j = i then 1 else a j
    let u : Shape I := ⟨fun j => TimeGroup.scale (b j) * w j,
      fun _ => mul_pos (TimeGroup.scale_pos _) (w.pos _)⟩
    rw [show a = b*c by funext j;by_cases hj : j = i <;> simp [b,c,hj]]
    refine (((s.result ..).activated hu (s.good ..) i).pad
      ((s.result ..).activated hu (s.good ..) i)
      (s.turn w u v i b (by simpa [b] using ha i) (by simp +contextual [b])
        (fun _ => rfl))).pre (ih u c ?_ ?_ ?_)
    · intro j; dsimp only [c]; split; exact S.D.one_mem; exact ha _
    · intro j; rw [hw]; by_cases hj : j = i <;> simp [u,b,c,hj]
    · intro j hj; dsimp only [c]; split; rfl; exact e j (by simp_all only [Finset.mem_insert];tauto)

end

def engine (hu : U.f ≤ l) : Engine S where
  stage w v := (s.result U w v).toStage
  basic w v := (s.result ..).limit.basic fun n => ((s.good w v).sound n).basic
  small _ _ := (s.result ..).small
  counts w v := (s.result ..).counts hu (s.good w v)
  glue w v := (s.result ..).glue hu (s.good w v)
  eye w v := (s.result ..).eye hu (s.good w v)
  slice w v u R := (s.result ..).small.slice
    (((s.result ..).activated hu (s.good ..) R.i).slice
      ((s.result ..).activated hu (s.good ..) R.i)
      (s.slice u w v R))
  pad w v _ _ _ _ w' v' f g a ha hw hv :=
    (s.result ..).small.pad (s.pads hu w v w' v' f g a ha hw hv)

end Source

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
