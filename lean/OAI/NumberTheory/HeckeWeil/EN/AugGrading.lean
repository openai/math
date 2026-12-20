module
public import OAI.NumberTheory.HeckeWeil.EN.Charge
public import OAI.NumberTheory.HeckeWeil.EN.GradeGeometry
public import OAI.NumberTheory.HeckeWeil.AR.Height

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter AR

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

-- Restating with S.R for easier rewriting.
lemma good (A) : GoodHeight ν (S.R (A := A)) S.h := S.good A

variable (V : Finset ι) (p : ∀ v, S.L v A) (q : ∀ v, S.L v B)

lemma aug_grade (f : S.G A) (g : S.G B) (x : S.G (A ×ₑ B)) :
    aug ν S.R S.h V p f (grade x).1 + aug ν S.R S.h V q g (grade x).2 ≤
      aug ν S.R S.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g) x := by
  rw [← S.aug_tensor]
  let c := aug ν S.R S.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
  have hc : ConeCost c := (good S _).aug_cost ..
  refine (hc.lsc.isClosed_preimage (c x)).mem_of_tendsto
    ((continuous_tensor.tendsto _).comp (tendsto_grade x)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have k : c ((split (heat x t)).1 ⊗ₑ (split (heat x t)).2) ≤
      c x + c (anchor t ⊗ₑ (0 : S.G B)) := by
    apply le_trans (S.aug_split V p q f g (heat x t))
    rw [heat_eq_flow, flow_eq_cadd, readDir_apply _ _ _ ht]
    exact hc.cadd ..
  change c (shift (split (heat x t)).1 (-t) ⊗ₑ (split (heat x t)).2) ≤ c x
  unfold c at k ⊢
  rw [S.aug_tensor, S.aug_tensor, ((good S _).aug_cost ..).zero, add_zero, anchor,
    (good S _).aug_shift, ((good S _).aug_cost ..).zero, zero_add, WT.le_slide] at k
  rwa [S.aug_tensor, (good S _).aug_shift, neg_mul, add_right_comm]

lemma aug_grade' (x : S.G (A ×ₑ B)) :
    aug ν S.R S.h V p 0 (grade x).1 + aug ν S.R S.h V q 0 (grade x).2 ≤
      aug ν S.R S.h V (fun v => p v ⊗ₑ q v) 0 x := by
  simpa only [tensor_zero] using aug_grade S V p q 0 0 x

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
