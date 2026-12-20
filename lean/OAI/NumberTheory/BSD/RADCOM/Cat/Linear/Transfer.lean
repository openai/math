module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Inverse
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-!
# Linearity and semilinearity under transfer of functors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob
universe u v w

variable {C D E : Sheet} {K : Type u} [Field K] {L : Type v} [Field L]
  {R : Type w} [Field R]

namespace Trans.IsIso
variable {F G : C.Map D} {η : F.Trans G}

theorem semiLinear [C.Linear K] [D.Linear L] {σ : K →+* L}
    (i : η.IsIso) (h : G.SemiLinear σ) : F.SemiLinear σ := by
  intro X d a
  rwₒ [← i.model_arr (by wt : X.sca a :ₒ X ⟶ X)]
  simpa only [i.src_model d, i.tgt_model d] using h.link_sca (i.model X) a

variable (K)
theorem linear [C.Linear K] [D.Linear K] [G.Linear K]
    (i : η.IsIso) : F.Linear K :=
  F.linear_iff.mpr (i.semiLinear (G.semiLinear_id K))
end Trans.IsIso

section
variable (F : C.Map D) (J : D.Map E) [J.Faithful]

theorem semiLinear_of_comp [C.Linear K] [D.Linear L] [E.Linear R]
    {σ : K →+* L} {τ : L →+* R}
    (w : ∀ X, F.Dom X → J.Dom (F.ob X))
    (j : J.SemiLinear τ) (h : (J.comp F).SemiLinear (τ.comp σ)) : F.SemiLinear σ := by
  intro X d a
  have := w _ d
  rwₒ [← J.arr_inj, j.arr_sca]
  exact h X (by wt) a

theorem linear_of_comp [C.Linear K] [D.Linear K] [E.Linear K] [J.Linear K]
    (w : ∀ X, F.Dom X → J.Dom (F.ob X))
    (h : (J.comp F).Linear K) : F.Linear K :=
  F.linear_iff.mpr
    (F.semiLinear_of_comp J w (J.semiLinear_id K) ((J.comp F).linear_iff.mp h))
end

namespace LiftData
variable {F : C.Map E} {J : D.Map E} [J.Full] [J.Faithful] (s : F.LiftData J)

theorem semiLinear [C.Linear K] [D.Linear L] [E.Linear R]
    {σ : K →+* L} {τ : L →+* R}
    (j : J.SemiLinear τ) (h : F.SemiLinear (τ.comp σ)) : s.lift.SemiLinear σ :=
  s.lift.semiLinear_of_comp J (by intros; wt) j (s.isIso_compare.semiLinear h)

instance [C.Linear K] [D.Linear K] [E.Linear K] [J.Linear K] [F.Linear K] :
    s.lift.Linear K :=
  s.lift.linear_of_comp J (by intros; wt) (s.isIso_compare.linear K)

end LiftData

instance (F : C.Map D) [F.Total] [F.ObBijective] [F.Full] [F.Faithful]
    [C.Linear K] [D.Linear K] [F.Linear K] : F.inverse.Linear K :=
  inferInstanceAs (F.inverseData.lift.Linear K)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
