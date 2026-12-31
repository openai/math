module

public import OAI.NumberTheory.Langlands.Bose.ProfileMap
public import OAI.NumberTheory.Langlands.AffineEnd
public import OAI.NumberTheory.Langlands.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Clause and lens profiles are PL -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Clause.isAffSup (c : Clause E) : IsAffSup c.profile := by
  let : Finite {e // e ∈ c.endpoints} := c.endpoints.finite_toSet
  exact IsAffSup.iSup (u := fun e : {e // e ∈ c.endpoints} => aff e.val) (fun _ => .aff _)

theorem Clause.pl (c : Clause E) : IsPL c.profile := c.isAffSup.isPL

theorem Mask.pl (m : Mask E) : IsPL m.profile := by
  induction m with
  | base c => exact c.pl
  | clip m c ih => exact ih.min c.pl

theorem Lens.pl (l : Lens E) {f : E → ℝ} (hf : IsPL f) : IsPL (l.profile f) := by
  rcases l with ⟨l⟩
  induction l with
  | nil => exact hf
  | cons m l ih => exact m.pl.max ih

theorem continuous_aff (e : AffineEnd E) : Continuous (aff e) := by unfold aff; fun_prop

theorem Clause.Steep.near {c : Clause E} (h : c.Steep) :
    c.profile =ᶠ[𝓝 0] aff c.o := by
  have he (e) (he : e ∈ c.more) : ∀ᶠ z in 𝓝 0, aff e z < aff c.o z :=
    (isOpen_lt (continuous_aff _) (continuous_aff _)).mem_nhds
      (by simpa using h e he)
  filter_upwards [(eventually_all_finite c.more.finite_toSet).mpr he] with z hz
  refine le_antisymm (profile_le fun e he => ?_) (c.le_profile c.mem_endpoints z)
  rcases List.mem_cons.mp he with rfl|he
  · exact le_rfl
  · exact (hz _ he).le

variable [FiniteDimensional ℝ E]

theorem Mask.Valid.near {m : Mask E} {c : Clause E} (h : (m.clip c).Valid) :
    ∀ᶠ z in 𝓝 0, m.profile z < c.profile z ∧ c.profile z = aff c.o z := by
  obtain ⟨_, hm, hc⟩ := Mask.valid_clip.mp h
  exact Eventually.and ((isOpen_lt m.pl.continuous c.pl.continuous).mem_nhds
    (show m.profile 0 < c.profile 0 by rwa [hc.at_zero])) hc.near

end OAI.NumberTheory.Langlands.Bose
