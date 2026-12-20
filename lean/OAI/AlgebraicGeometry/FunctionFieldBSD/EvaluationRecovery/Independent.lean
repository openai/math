module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Readers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Koszul
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotBasic

/-! Independence of evaluated symbol vectors at every thickness. -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}


variable [Panel.ExpansionLaw]
variable (s : B.Symbols A) {m : ι → ℤ} {w : ℕ}

private lemma lift_cut (fit : Fits m (q*A) w) (hn : n ≤ q)
    {x} (hx : x ∈ inside m)
    (rel : tip m w x ∈ B.horSide m w E ⊔ vertSide m w ⊔ (s.stage T w).fil n) :
    let h := Nat.mul_le_mul_right A hn
    cutVec h x ∈ B.vrel (B.thin h E) := by
  intro h
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp rel
  rw [s.fil_eq T w hn, LinearMap.mem_ker] at hz
  apply (B.tip_mem_sup (B.thin h E) (fit.thin h) (cutVec_inside h hx)).mp
  rw [← cutVec_tip, ← e, map_add, hz, add_zero]
  obtain ⟨a,⟨u,⟨hu,hi⟩,rfl⟩,b,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, cutVec_tip, cutVec_tip]
  exact Submodule.add_mem_sup ⟨_,⟨B.mer_cut h hu, cutVec_inside h hi⟩,rfl⟩
    ⟨_,cutVec_vertical h hv,rfl⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Panel.PrincipalLaw]

lemma Readers.independent (D : B.Readers A T E σ) (fit : Fits m (q*A) w)
    (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ q) (c : s.Z → σ → k)
    (rel : (∑ z, ∑ a, c z a • (Jet.paint w (s.ζ z) • D.label m w a)) ∈
      B.horSide m w E ⊔ vertSide m w ⊔ (s.stage T w).fil n) :
    ∀ z, s.wt z < n → ∀ a, c z a = 0 := by
  obtain ⟨hx,tip_eq⟩ := D.combine_expand_tip s fit.lo w c
  rw [← tip_eq] at rel
  let h := Nat.mul_le_mul_right A hn
  have cut := lift_cut s fit hn hx rel
  intro z hz a
  let f := s.expand (fun z => c z a)
  suffices Jet.cut h f ∈ B.srel (n*A) 0 by
    rw [B.srel_zero] at this
    exact s.ind n h1 hn (fun z => c z a) this z hz
  refine ScalarGood.detect D.eval.scalar (Nat.le_mul_of_pos_left A h1) h ?_ ?_
  · rw [B.positive_iff, Jet.cut_cut, s.expand_cut]
    exact zero_mem _
  · intro t
    have e := D.probe_cut h t a cut
    rwa [D.probe_combine, map_mul, Jet.cut_mu] at e

end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
