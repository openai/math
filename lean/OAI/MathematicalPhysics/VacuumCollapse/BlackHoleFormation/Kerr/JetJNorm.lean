module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm
import Mathlib.Data.Set.Finite.List

/-!
# Budget through coordinate partials ↔ jet norm
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

public section

open SmoothBranching

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {b : Bool} {r : Hy ℝ}

theorem jnorm_iff_pds {n : ℕ} {f : Hy (V n → E)} {x : Hy (V n)}
    (hf : Ev (ContDiffAt ℝ k f x)) :
    (jnorm k f x ≲{b} r) ↔
    ∀ l : List (Fin n), l.length ≤ k → ‖pds l f x‖ ≲{b} r := by
  refine ⟨fun h l hl => Rel.norm_le (hf.mono fun hf => norm_pds_le_jnorm hf hl) h, ?_⟩
  let s := (List.finite_length_le (α := Fin n) k).toFinset
  have mem {l : List (Fin n)} : l ∈ s ↔ l.length ≤ k := Set.Finite.mem_toFinset _
  intro h
  have hsum : (∑ l ∈ s, ‖pds l f x‖) ≲{b} r :=
    Rel.sum fun l hl => h l (mem.mp hl)
  refine Rel.pre (.of_at (max 1 (Fintype.card (Fin n) : ℝ) ^ k) ?_) hsum
  filter_upwards [hf] with i hf
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_le_of_pds hf fun l hl => (Finset.single_le_sum
    (fun i _ => norm_nonneg (pds i f x)) (mem.mpr hl)).trans (le_abs_self _)

namespace Jet

variable {z : Zone} {x : ∀ [UIdx], z.Loc} {f : Jet z E}

theorem pcap_iff_jnorm {g : Hy (V 4 → E)} (hg : Ev (Zone.Represents f.run g)) :
    PCap x k b f r ↔ jnorm k g x.val ≲{b} r := by
  have cd : Ev (ContDiffAt ℝ k g x.val) :=
    hg.mono fun hg => (hg.cd x).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [jnorm_iff_pds cd]
  refine ⟨fun h l hl => Rel.norm_evEq (hg.mono fun hg => (hg.Ps l).eq x) (h l hl), ?_⟩
  exact fun h l hl => Rel.norm_evEq (hg.mono fun hg => ((hg.Ps l).eq x).symm) (h l hl)

theorem pcap_iff_jnorm_rep :
    PCap x k b f r ↔ jnorm k f.rep x.val ≲{b} r :=
  pcap_iff_jnorm (.of_forall f.represents)

end Jet

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
