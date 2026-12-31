module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.Biscore.BiscoreOps

/-!
# Change lattice for a biscore
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : Biscore L) (f : RankHom L M)

def push : Biscore M :=
  ⟨f.mapScore P.pos, f.mapScore P.neg, by rw [← f.mapScore_add, P.opp, f.mapScore_zero]⟩

@[simp] theorem push_pos : (P.push f).pos = f.mapScore P.pos := rfl
@[simp] theorem push_neg : (P.push f).neg = f.mapScore P.neg := rfl

@[simp] theorem push_zero : (0 : Biscore L).push f = 0 := by ext <;> simp
@[simp] theorem push_flip : (-P).push f = -(P.push f) := rfl
@[simp] theorem push_scale (t) : (P.scale t).push f = (P.push f).scale t := by ext <;> simp
@[simp] theorem push_id : P.push (.id L) = P := by ext <;> simp
@[simp] theorem push_comp (g : RankHom M N) : P.push (g.comp f) = (P.push f).push g := by
  ext <;> simp

variable {P}

theorem Splits.push {x} (h : P.Splits x) : (P.push f).Splits (f x) := by
  intro t
  simp only [push_pos, push_neg, f.ge_mapScore, f.gt_mapScore, ← map_inf, ← map_sup, h t]

theorem Respects.push {F} (h : P.Respects F) : (P.push f).Respects (f.mapScore F) :=
  fun _ => (h _).push f

theorem Comm.push {Q} (h : P.Comm Q) : (P.push f).Comm (Q.push f) :=
  ⟨h.1.push f, h.2.push f⟩

end Biscore

end OAI.NumberTheory.Langlands
