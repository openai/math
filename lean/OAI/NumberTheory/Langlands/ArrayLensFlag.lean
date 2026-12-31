module

public import OAI.NumberTheory.Langlands.Score.ArrayMotion
public import OAI.NumberTheory.Langlands.ArrayLens.ArrayLensMat

/-!
# Flags through a lens

Embedding along a lens is functorial, equivariant, fixed on
complementary factors and preserves the normalized distances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

namespace ArrayLens

variable (p : ArrayLens I J) (F G : Score (Sb (copies I E)))

def flag : Score (Sb (copies J E)) := F.tile p.cut

@[simp]
theorem mem_flag (t : ℝ) (x : J → El E) :
    tuple x ∈ (p.flag F).ge t ↔ ∀ j, tuple (fun i => x (p.put j i)) ∈ F.ge t := by
  rw [flag, Score.ge_tile, Sb.mem_tile]
  constructor
  · intro h j; exact h (p.rest j)
  · rintro h ⟨_, j, rfl⟩; exact h j

theorem flag_trans (q : ArrayLens J K) :
    (p.trans q).flag F = q.flag (p.flag F) := by
  apply Score.ext_array
  intro t x
  simp only [mem_flag, trans_put]
  constructor
  · intro h k j; simpa using h (q.put k j)
  · intro h k; exact h k _

theorem flag_ofEquiv [Nonempty I] (e : I ≃ J) :
    (ofEquiv e).flag F = F.reindex e := by
  have : Nonempty J := Nonempty.map e inferInstance
  apply Score.ext_array
  simp

@[simp] theorem flag_whole [Nonempty I] : (whole I).flag F = F := by
  apply Score.ext_array
  simp

theorem flag_split [Nonempty I] (e : J ≃ K × I) :
    (split e).flag F = F.tile e := by
  apply Score.ext_array
  intro t x
  simp only [mem_flag, put_split, Score.ge_tile, Sb.mem_tile]
  constructor
  · intro h k; simpa using h (e.symm (k, Classical.ofNonempty))
  · intro h j; exact h _

theorem flag_right [Nonempty I] :
    (right J I).flag F = F.replicate J :=
  flag_split F (Equiv.refl _)

theorem flag_left [Nonempty I] :
    (left I J).flag F = F.tile (Equiv.prodComm ..) :=
  flag_split F (Equiv.prodComm ..)

@[simp] theorem nd2_flag [Nonempty J] :
    (p.flag F).nd2 (p.flag G) = F.nd2 G :=
  Score.nd2_tile ..

theorem flag_add : p.flag (F + G) = p.flag F + p.flag G :=
  Score.tile_add ..

theorem flag_scale (a : ℝ) : p.flag (F.scale a) = (p.flag F).scale a :=
  Score.tile_scale ..

variable [QLinear C]

theorem act_flag (g : MatIso I I) : (p.mat g).act (p.flag F) = p.flag (g.act F) :=
  MatIso.kronecker_act_tile ..

theorem moved2_flag [Nonempty J] (g : MatIso I I) :
    (p.flag F).moved2 (p.mat g) = F.moved2 g := by
  simp only [Score.moved2, act_flag, nd2_flag]

theorem Apart.fixed [Nonempty I] {p : ArrayLens I K} {q : ArrayLens J K} (h : q.Apart p)
    (g : MatIso J J) : (q.mat g).act (p.flag F) = p.flag F := by
  suffices (h.pair.mat ((left J I).mat g)).act (h.pair.flag ((right J I).flag F)) =
      h.pair.flag ((right J I).flag F) by
    rwa [← mat_trans, ← flag_trans, h.left_pair, h.right_pair] at this
  rw [act_flag, mat_left, flag_right, MatIso.kronecker_act_replicate, MatIso.one_act]

end ArrayLens

namespace Score

variable {F : Score (Sb (copies I E))}

theorem InRange.flag {a b : ℝ} (h : F.InRange a b) (p : ArrayLens I J) :
    (p.flag F).InRange a b :=
  h.tile _

theorem L2.flag (h : F.L2) (p : ArrayLens I J) : (p.flag F).L2 := h.tile _
theorem Bounded.flag (h : F.Bounded) (p : ArrayLens I J) : (p.flag F).Bounded := h.tile _

end OAI.NumberTheory.Langlands.Score
