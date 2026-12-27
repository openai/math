module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Constants

/-!
# Joint control in both disjoint pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Collar
open scoped _root_.Matrix ComplexConjugate

section
variable {I : Type} {R : Type*} [Ring R] {L : Plot R}
  {a b : I → Log.Shape}
local notation "u" => (1 : Log.Shape)

variable {p : Budget I}

private lemma good_tap {e : ∀ i, Matrix u (a i * b i : Log.Shape) R}
    {y : ∀ i, Matrix (a i) u R}
    (he : L.Good p e) (hy : L.Good p y) (hb : p.Fits b) :
    L.Good p (fun i => tap (e i) (y i)) :=
  .test he.row hb fun r l k =>
    ((he.mul (hy.kron (.one hb))).comp r).entry l (fun i => ((),k i))

private lemma good_lift {d : ∀ i, Matrix (a i * b i : Log.Shape) u R}
    {y : ∀ i, Matrix u (a i) R}
    (hd : L.Good p d) (hy : L.Good p y) (hb : p.Fits b) :
    L.Good p (fun i => liftCol (d i) (y i)) :=
  .test hb hd.col fun r l k =>
    (((hy.kron (.one hb)).mul hd).comp r).entry (fun i => ((),l i)) k

end

open Proj.Hom

variable {C : Context}
local notation "Good" => C.R.W.plotAQ.Good (Budget.basic (fun _ : Pool C => 0))
local notation "T" => Primary.tate

private lemma showsQ {X Y : Pool C → Raw C.R.A} {f : ∀ P, X P ⟶ Y P}
    (h : Pool.Shows C f) :
    Good (fun P => (f P).rational.matrix) :=
  (h.map C.R.W.aAQHom (S' := fun _ => ⊤) (fun _ _ _ => trivial)).good

variable (C) (A : AV ℚ)
open TwoPack
local notation "B" => A.dual
local notation "X" => A.primary
local notation "Y" => A.dual.primary
local notation "Test" => C.R.W.plotAQ.Good (Budget.basic (fun _ : Duo C => 0))

lemma concert :
    ∃ l : ∀ z : Duo C, Lyric z.P z.Q A,
      (∀ v, Test (fun z => ((l z).row v).matrix)) ∧
      (∀ w, Test (fun z => ((l z).col w).matrix)) := by
  obtain ⟨m,k,h⟩ := Pool.couples C Y X T (cord A)
  obtain ⟨n,k',h'⟩ := Pool.decouples C Y X T (coil A)
  have j := Pool.shows_lie C (B).emptyMotive
  have i := (showsQ (Pool.shows_incF C X)).comp Duo.Q
  refine ⟨fun z => ⟨z.apart,m z,n z,k z,k' z⟩, fun v => ?_, fun w => ?_⟩
  · have e := ((tone_inv C).good.comp Duo.Q).mul h
    have y := ((showsQ (Pool.shows_incJ C Y)).mul (j.col v).good).comp Duo.P
    exact (good_tap e y i.row).mul i
  · have d := h'.mul ((tone_hom C).good.comp Duo.Q)
    have y := ((j.row w).good.mul (showsQ (Pool.shows_projJ C Y))).comp Duo.P
    exact ((showsQ (Pool.shows_projF C X)).comp Duo.Q).mul (good_lift d y i.row)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
