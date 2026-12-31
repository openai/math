module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Step.Stage.StepPay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor

/-!
# Coordinating finite-step score tilts in passages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac _root_.Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


open Step

abbrev wheel (R : I → Arith) (S : Arith) : Option I → Arith
| none => S
| some i => R i

instance coherent_wheel [∀ i, Coherent (R i)] [Coherent S] (k : Option I) :
    Coherent (wheel R S k) := by cases k; exact ‹Coherent S›; exact ‹∀ i, Coherent (R i)› _

/-- Index the terms of a Bridge by a single type (Option I). -/
structure Spoke (p : Passage U R S) where
  side (k : Option I) : (wheel R S k).Bundle
  bridge : Bridge p (fun i => side (some i)) (side none)

namespace Spoke

variable (a b : Spoke p)

def of (b : Bridge p A B) : Spoke p where
  side
    | some i => A i
    | none => B
  bridge := b

def tensor : Spoke p where
  side k := (a.side k).tensor (b.side k)
  bridge := a.bridge.tensor b.bridge

abbrev Knot := ∀ k, (a.side k).Cut

variable [∀ i, Coherent (R i)] [Coherent S]

def pin (k) : CompleteLatticeHom a.Knot (a.side k).Cut where
  toFun f := f k
  map_sSup' _ := by simp [sSup_apply,sSup_image,iSup_subtype]
  map_sInf' _ := by simp [sInf_apply,sInf_image,iInf_subtype]

def stage : Stage a.Knot where
  ok x := a.bridge.Cut (fun i => x (some i)) (x none)
  bot := a.bridge.Cut_bot
  top := a.bridge.Cut_top
  sup := Bridge.Cut.sup
  inf := Bridge.Cut.inf

abbrev Flags := List a.stage.Flag

def flags (fs : a.Flags) (k) := Stage.send fs (a.pin k)

theorem fin (fs : a.Flags) (k) : ∀ F ∈ a.flags fs k, F.FiniteStep :=
  Stage.sendFinite fs _

def knotScore (F : ∀ k, Score (a.side k).Cut) : Score a.Knot where
  ge t k := (F k).ge t
  ge_eq t := by funext k; simp only [iInf_apply]; exact (F k).ge_eq _
  iSup_ge_eq_top := by funext k; simp
  iInf_ge_eq_bot := by funext k; simp

theorem tensorFlag (F : a.stage.Flag) (G : b.stage.Flag) :
    ∃ H : (a.tensor b).stage.Flag, ∀ k, TensorScore (proj F.val (a.pin k))
      (proj G.val (b.pin k)) (proj H.val ((a.tensor b).pin k)) := by
  let h k := (proj F.val (a.pin k)).tensor (proj G.val (b.pin k))
  let H := (a.tensor b).knotScore h
  have e k : proj H ((a.tensor b).pin k) = h k := Score.ext rfl
  refine ⟨⟨H,?_⟩, fun k => ?_⟩
  · let Θ (x : a.Knot) (y : b.Knot) : (a.tensor b).Knot := fun k => (x k).tensor (y k)
    let f (p : ℝ × ℝ) := Θ (F.val.ge p.1) (G.val.ge p.2)
    have valid : (a.tensor b).stage.Valid f := by
      refine ⟨(Set.Finite.image2 Θ F.2.1 G.2.1).subset ?_,
        fun p => Bridge.Cut.tensor (F.2.2 _) (G.2.2 _)⟩
      rintro _ ⟨p,rfl⟩
      exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)

    have g : H.gt = fun t => ⨆ p, ⨆ (_ : t < p.1 + p.2), f p := by
      funext t k
      simp only [Score.gt, iSup_apply, iSup_prod]
      exact tensorScore (proj F.val (a.pin k)) (proj G.val (b.pin k)) t
    apply Stage.ge
    rw [g]
    exact Stage.iSup _ valid _
  · dsimp only; erw [e]; exact tensorScore _ _

def Onto (k : Option I) : Prop := ∀ y, ∃ x, a.stage.ok x ∧ a.pin k x = y

theorem tensorList (k) (ha : a.Onto k) (hb : b.Onto k)
    {fs : List (Score (a.side k).Cut)} {gs : List (Score (b.side k).Cut)} {hs}
    (l : TensorList fs gs hs)
    (hf : ∀ F ∈ fs, F.FiniteStep) (hg : ∀ G ∈ gs, G.FiniteStep) :
    ∃ (x : a.Flags) (y : b.Flags) (z : (a.tensor b).Flags),
      a.flags x k = fs ∧ b.flags y k = gs ∧ (a.tensor b).flags z k = hs ∧
        ∀ j, TensorList (a.flags x j) (b.flags y j) ((a.tensor b).flags z j) := by
  induction l with
  | nil => exact ⟨[],[],[],rfl,rfl,rfl,fun _ => .nil⟩
  | @cons F G H fs gs hs e l ih =>
    rw [List.forall_mem_cons] at hf hg
    obtain ⟨x,y,z,rfl,rfl,rfl,h⟩ := ih hf.2 hg.2
    obtain ⟨X,vx,rfl⟩ := a.stage.lift _ ha hf.1
    obtain ⟨Y,vy,rfl⟩ := b.stage.lift _ hb hg.1
    obtain ⟨Z,hz⟩ := tensorFlag a b ⟨X,vx⟩ ⟨Y,vy⟩
    exact ⟨⟨X,vx⟩ :: x,⟨Y,vy⟩ :: y,Z :: z,rfl,rfl,
      congrArg (fun F => F :: _) ((hz k).eq.trans e.eq.symm),
      fun j => .cons (hz j) (h j)⟩


def stitch (x : ∀ i, (a.side (some i)).Cut) (y : (a.side none).Cut) : a.Knot
| some i => x i
| none => y

theorem onto_none [Coherent T] {l : ALim U R s} (x : Spoke l.pass) : x.Onto none := by
  intro y
  obtain ⟨z,h⟩ := x.bridge.exists_Cut y
  exact ⟨x.stitch z y,h,rfl⟩

end Spoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
