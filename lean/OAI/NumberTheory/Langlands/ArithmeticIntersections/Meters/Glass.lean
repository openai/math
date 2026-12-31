module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReedPlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand

/-!
# Patches through one port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Patchwork
open scoped Ac

variable {C : Ac.{0}} {K : Canvas C} {A B : Space C}

def plain (A B : Space C) (f : Mor A.port B.port) : Mat A B := fun _ _ => f

lemma jump_plain (h : ∀ a b : B.abc, a = b) (e : A.abc → B.abc) (f : Mor A.port B.port) :
    Mat.jump e f = plain A B f := by
  funext i j
  rw [Mat.jump, ite_eq_left (h _ _)]
  rfl

lemma plain_seq (A B D : Space C) [Unique B.abc] (f : Mor A.port B.port) (g : Mor B.port D.port) :
    plain A B f ≫ₛ plain B D g = plain A D (f ≫ₐ g) := by
  funext i j
  simp [Mat.seq_apply, plain]

/-- Invertible lens data with bare panel. -/
structure Glass (K : Canvas C) (A : Space C) where
  panel : Panel K
  g : IsoA panel.space.port A.port

namespace Glass

variable (x : Glass K A) (y : Glass K B)

structure Clear (x : Glass K A) (t : ℝ) : Prop where
  domain : Nonempty (Unique A.abc)
  edge : Nonempty (Unique x.panel.space.abc)
  score (i) : x.panel.score i = t
  state : x.panel.state = ⊥

@[instance_reducible] def patch : Patch K A :=
  ⟨x.panel, x.panel, plain _ _ x.g.hom, plain _ _ x.g.inv⟩


@[instance_reducible] def shift (t : ℝ) : Glass K A := ⟨x.panel.shift t, x.g⟩

@[instance_reducible] def tensor [Tensor C] : Glass K (A * B) :=
  ⟨x.panel * y.panel, x.g.tensor y.g⟩

lemma patch_shift (t : ℝ) : (x.shift t).patch = x.patch.shift t := rfl

lemma patch_tensor [Tensor C] : (x.tensor y).patch = x.patch.tensor y.patch := rfl

variable {x y} {s t : ℝ}

lemma Clear.shift (hx : x.Clear s) (t : ℝ) : (x.shift t).Clear (s + t) where
  domain := hx.domain
  edge := hx.edge
  score i := congrArg (· + t) (hx.score i)
  state := hx.state

private lemma both {X Y : Type} (a : Unique X) (b : Unique Y) : Nonempty (Unique (X × Y)) :=
  ⟨⟨⟨(a.default,b.default)⟩,fun _ => Prod.ext (a.uniq _) (b.uniq _)⟩⟩

lemma Clear.tensor [Tensor C] (hx : x.Clear s) (hy : y.Clear t) :
    (x.tensor y).Clear (s + t) where
  domain := both hx.domain.some hy.domain.some
  edge := both hx.edge.some hy.edge.some
  score i := congrArg₂ (· + ·) (hx.score i.1) (hy.score i.2)
  state := by
    change (x.panel * y.panel).state = ⊥
    rw [Panel.mul_state, hx.state, hy.state]
    simp

lemma move (hx : x.Clear s) (hy : y.Clear t)
    (f : Mor A.port B.port) (hf : K.allows (x.g.hom ≫ₐ f ≫ₐ y.g.inv) (t-s)) :
    x.patch.Move (plain _ _ f) y.patch 1 := by
  let := hx.domain.some
  let := hy.domain.some
  let := hx.edge.some
  let := hy.edge.some
  have w : Strand x.panel y.panel (plain _ _ (x.g.hom ≫ₐ f ≫ₐ y.g.inv)) := {
    row := fun _ _ => Subsingleton.elim ..
    col := fun _ _ => Subsingleton.elim ..
    cost := fun i j => by rw [hy.score, hx.score]; exact hf
    state := fun _ _ _ => by rw [hx.state, hy.state]; simp
  }
  unfold patch
  refine ⟨⟨_,w.weave,?_⟩, ⟨_,w.weave,?_⟩⟩ <;>
    change plain _ _ _ ≫ₛ plain _ _ _ = plain _ _ _ ≫ₛ plain _ _ _
  · rw [plain_seq, plain_seq]; simp
  · rw [plain_seq, plain_seq]; simp

end Glass
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
