module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrbitMove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified

open P2 Common NumberField
open Raw Stars Guard
variable {S : Finset Nat.Primes} {F E L : Level} {v : Place ℚ}

open Level P4 Rx Filter

-- On an orbit here: the F-color forces the times to agree;
-- unramifiedness then forces the E-color to agree.
private lemma clash (f : F ≤ L) (e : E ≤ L)
    (h : Suitable S F)
    (w : FPlace L)
    (k : (belowF e w).inertiaOver ℚ = ⊥)
    (x y : TimeAxis)
    (c : F.res x.g = F.res y.g)
    (t : |y.t - x.t| < Real.log 3)
    (ho : SameOrbit w (L.resTime x) (L.resTime y)) :
    E.res x.g = E.res y.g := by
  have a := ho.restr f
  have b := ho.restr e
  rw [restrTime_resTime,restrTime_resTime] at a b
  have eq := a.eq_of_color c (lt_of_lt_of_le t (Real.log_le_log (by norm_num)
    (by exact_mod_cast h.norm_lb _)))
  have ht : x.t = y.t := congrArg (fun z : F.Time => z.t) eq
  rw [sameOrbit_iff_of_eq (show (E.resTime x).t = (E.resTime y).t from ht), k,
    Subgroup.mem_bot, inv_mul_eq_one] at b
  exact b

private lemma color {γ : F.G} {w : Window} (x : TimeAxis)
    (hx : 0 < Spoke.single F γ w x.g x.t) : F.res x.g = γ := by
  by_contra e; simp [Spoke.single,e] at hx

theorem tint (h : Suitable S F) (k : Extension F E v) (γ : F.G)
    (W : Window) (s : Span (Real.log 3) W) :
    Tint E v (Spoke.single F γ W) 0 := by
  intro c u z hu hz uW zW uc zc
  have apart (x y : TimeAxis) (hx : 0 < u.profile x) (hy : 0 < z.profile y) :
      F.res x.g = F.res y.g ∧ |y.t - x.t| < Real.log 3 ∧ E.res x.g ≠ E.res y.g := by
    rw [hu.apply] at hx
    rw [hz.apply] at hy
    have a := hx.trans_le (uW _ _)
    have b := hy.trans_le (zW _ _)
    refine ⟨(color x a).trans (color y b).symm, ?_, fun e => ?_⟩
    · obtain ⟨_,_,r,g⟩ := s.single (γ:=γ)
      obtain ⟨_,_⟩ := g _ _ a
      obtain ⟨_,_⟩ := g _ _ b
      rw [abs_lt]; constructor <;> linarith
    · by_cases m : E.res x.g = c
      · simp [zc y.g (e.symm.trans m)] at hy
      · simp [uc x.g m] at hx
  obtain ⟨L,f,e,lu,lz⟩ := ((eventually_ge_atTop F).and ((eventually_ge_atTop E).and
    (((ofSeam u.profile).eventually_atLevel).and (ofSeam z.profile).eventually_atLevel))).exists
  have fin : FiniteCosts L (ofSeam u.profile) (ofSeam z.profile) :=
    finiteCosts_gap one_pos u.profile_nonneg z.profile_nonneg u.compact z.compact fun x y hx hy g =>
      ((apart x y hx hy).2.2 (congrArg _ g)).elim
  refine ⟨_,le_of_eq (leastUniformGuard_zero ?_),fin.guards_uniform lu lz⟩
  rintro (w|w) rfl
  · apply cost_fin_zero
    intro x y hx hy ho
    obtain ⟨a,b,d⟩ := apart (L.liftTime x) (L.liftTime y) hx hy
    apply d
    apply clash f e h w (k _ ((p_belowF _ _).trans (FPlace.p_below ℚ w).symm)) _ _ a b
    rwa [resTime_liftTime,resTime_liftTime]
  · change E = F at k
    subst E
    apply cost_arch_zero
    intro x y hx hy _
    obtain ⟨a,_,d⟩ := apart (L.liftTime x) (L.liftTime y) hx hy
    exact d a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified
