module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Task
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Term

/-!
# Mesh expansions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

def scrap (w : Weights) (u v : Poly μ) (r a b : ℚ) :=
    tag (chargeCell w u v r a b) + (dye u a + dye v (r - b))

lemma Frame.mesh (F : Frame g mass) (z : Mark μ) (w : Weights)
    {u v : Poly μ} (hu : Good u) (hv : Good v) (hn : u + v ≠ 0)
    {r : ℚ} (hr : 0 ≤ r) (P : Partition r) :
    F.atMark (z + dye (u + v) r) ≤
      (Finset.range P.n).sup (fun i =>
        F.atMark (z + scrap w u v r (P.time i) (P.time (i + 1)))) := by
  induction z with
  | _ s =>
  rcases s with ⟨p, t⟩
  change F.box (p + 0, t + _) ≤ _
  rw [add_zero]
  refine (F.obey (Req.mesh p t w hu hv hn hr P)).trans ?_
  rw [Term.eval_fan]
  refine (Finset.sup_congr rfl (fun i _ => ?_)).le
  change F.box (_, t + _) =
    F.box (p + (_ + (0 + 0)), t + (0 + (_ + _)))
  simp [marks]
  rfl

def flat : Weights :=
  ⟨1, 0, zero_le_one, le_rfl, by simpa using Real.add_one_le_exp (1 : ℝ)⟩

namespace SplitSpec
variable (s : SplitSpec μ)

def partition : Partition s.r where
  n := s.d + 2
  time := s.lo
  pos := Nat.succ_pos _
  mono := monotone_nat_of_le_succ (fun _ => by rw [s.lo_succ]; exact le_add_of_nonneg_right s.step_pos.le)
  zero := by simp [lo]
  last := s.last

lemma cell_mark (i) :
    mark (s.cell i) = tag s.toll + (dye s.u (s.lo i) + dye s.v (s.hi i)) := by
  unfold dye; simp only [tag, AddMonoidHom.coe_comp, Function.comp_apply, ← map_add]
  refine congrArg mark ?_
  simp [cell, press, post, Prod.mk_add_mk]

lemma mesh (F : Frame g mass) (z) :
    F.atMark (z + dye s.x s.r) ≤ s.span F z (Finset.range (s.d + 2)) := by
  refine (F.mesh z flat s.hu s.hv s.hn s.pos.le s.partition).trans ?_
  unfold span
  change (Finset.range (s.d + 2)).sup (fun i =>
    F.atMark (_ + scrap _ _ _ _ (s.lo i) (s.lo (i + 1)))) ≤ _
  refine (Finset.sup_congr rfl (fun i _ => ?_)).le
  rw [cell_mark, scrap, s.hi_eq]
  simp [chargeCell, flat, s.lo_succ, toll]

end SplitSpec
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
