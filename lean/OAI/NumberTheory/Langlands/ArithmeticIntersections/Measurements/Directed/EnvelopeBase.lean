module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Erase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Ports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Product
import OAI.NumberTheory.Langlands.AcBasic

/-!
# The core price laws for scored prices
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


/-- Bundle a priced job. -/
abbrev Allowed.job {L : Type} [Finite L] {F : Format (H × ℝ) L} {s f}
    (_ : Allowed good A B F s f) : Job H A B :=
  ⟨L, F, s, f⟩

namespace Price.Raw

variable (hp : p.Raw good)
include hp

lemma scored_base : p.score.BaseRules good where
  good_unit := hp.good_unit
  good_tensor := hp.good_tensor
  unit := (hp.score_unscored (F := .triv) (L := Unit)
    (f := fun _ => aid (tUnit C))
    ⟨.one, .one, .const _, fun _ => .id _⟩).trans hp.unit
  zero a b s := hp.score_zero a b s
  tensor a b := hp.score_tensor (x := a.job) (y := b.job) a b
  seq a b := hp.score_seq (x := a.job) (y := b.job) a b
  rewire a := hp.score_rewire (x := a.job) a
  structural f a b ha hb hf :=
    (hp.score_unscored ⟨a, b, .const _, fun _ => .instant ha hb _⟩).trans_le
      (hp.structural f a b ha hb hf)
  erase a G t r hr ht h := by
    simpa [Job.val] using hp.score_erase (x := a.job)
      (y := ⟨_, G, t, _⟩) a hr rfl ht 0 (by simpa using h)

lemma score_diag {L : Type} [Finite L] [Nonempty L] (w) (h) :
    p.score.val .one .one (.diag w h) 0 (fun _ : L => aid (tUnit C)) =
      ↑(p.width w * Real.log (Nat.card L)) :=
  (hp.score_unscored ⟨.one, .one, .const _, fun _ => .id _⟩).trans (hp.diag w h)

lemma score_size_id {Z} (h : good Z) (c) :
    p.score.size c c (aid Z) ≤ 0 := by
  have e : (Format.triv : Format (H × ℝ) Unit) = .single (0, 0) :=
    Format.ext (by rintro _ ⟨⟩ ⟨⟩; simp)
  unfold Price.size Price.cost
  rw [e]
  exact hp.scored_base.structural (A := .leaf Z 0 c) (B := .leaf Z 0 c)
    (fun _ : Unit => .refl Z)
    (.leaf h) (.leaf h) .leaf .leaf (fun _ => .refl _)

end Price.Raw

lemma Fuses.refl (A : Ports C) : Fuses A A (.refl _) := by
  induction A using Ports.induction with
  | one => exact .instant (t := 0) (c := 0) .one .one (.refl _)
  | leaf => exact .instant .leaf .leaf (.refl _)
  | pair _ _ i j => simpa using i.tensor j

namespace Price.BaseRules

variable (hp : p.BaseRules good)
include hp

lemma fuse_input {L : Type} [Finite L] {F : Format (H × ℝ) L} {s f t c}
    (a : Allowed good (A ⊗ₚ X) B F s f) (hx : X.At t c) :
    p.val (A ⊗ₚ .leaf X.obj t c) B F s f = p.val (A ⊗ₚ X) B F s f := by
  simpa using hp.via a
    (.pair a.source.left (.leaf (hp.good_obj a.source.right))) a.target
    ((Fuses.refl A).tensor (.instant .leaf hx (.refl _))) (.refl B)

lemma fuse_output {L : Type} [Finite L] {F : Format (H × ℝ) L} {s f t c}
    (a : Allowed good A (B ⊗ₚ X) F s f) (hx : X.At t c) :
    p.val A (B ⊗ₚ .leaf X.obj t c) F s f = p.val A (B ⊗ₚ X) F s f := by
  simpa using hp.via a a.source
    (.pair a.target.left (.leaf (hp.good_obj a.target.right)))
    (.refl A) ((Fuses.refl B).tensor (.instant hx .leaf (.refl _)))

end Price.BaseRules

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
