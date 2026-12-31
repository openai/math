module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Stencil.Masking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Send

/-!
Label and background transport for stencils.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {τ : ℝ} {J : Type} [Fintype J]

variable {L' : Type} [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]
variable (κ') (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n))
variable {X : Raw p Ls} {R : Rack J}

lemma Clause.Late.copy {s : Clause} {m} (h : s.Late w a m X) :
    s.Late (pullWorld κ' f Q w) a m (Raw.pull f X) := by
  intro u hu ε k
  obtain ⟨b,hb⟩ := h u hu ε k
  refine ⟨b,(pull_afford κ' f Q hb).subset fun n => ?_⟩
  dsimp only
  rw [Stage.varStep,Stage.varStep,Stage.step,Stage.step,Set.image_singleton,
    Offer.pull_step]
  exact le_rfl

def Rig.copy (T : Rig w a R) : Rig (pullWorld κ' f Q w) a R :=
  ⟨⟨T.c.span,T.c.name,T.c.good,T.c.grows,T.c.fresh⟩,T.m⟩

lemma Rig.fee_copy (T : Rig w a R) : (T.copy κ' f Q).c.fee = T.c.fee := rfl

lemma Rig.over_copy (T : Rig w a R) : pullWorld κ' f Q (T.c.over 0) ≤ (T.copy κ' f Q).c.over 0 := by
  refine .of_forall fun n => ?_
  change Kit.Sub (((T.c.over 0).k n).pull (f n)) _
  rw [Cloth.over_k_zero,Cloth.over_k_zero,Pad.pull_over]
  exact Kit.Sub.refl _

theorem Stencil.Ready.copy {s : Stencil} {T : Rig w a s.rack}
    (h : s.Ready X T) : s.Ready (Raw.pull f X) (T.copy κ' f Q) := by
  refine ⟨?_,⟨h.rig.fast,fun j => ((h.rig.late j).copy κ' f Q).extend (T.over_copy κ' f Q)⟩,?_⟩
  · have r := (pullSend κ' f Q).relay w
    exact ⟨fun _ k => r.val (h.input.left _ k),fun _ k => r.val (h.input.right _ k)⟩
  · have k := (h.late.copy κ' f Q).extend (T.over_copy κ' f Q)
    rw [tail,map_sub,map_sum] at k
    exact k

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
