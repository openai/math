module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shuttle
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Hem
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Tangent

/-!
# Finish the mixed single pair theory

Enlarge the horizontal width to gain vertical discount on an extended
range. Then shorten back down, and deduce the touch formula.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Set Single

variable {D : Cell} {P : Price} {a c d : ℝ}

private theorem enlarge (ha : 0 < a) (hc : 0 < c) (hp : P.Valid D.band)
    (small : VerticalSmall P d D a) :
    ∃ C, RatReal C ∧ c < C ∧ TangentSmall P .vert d D a C := by
  let A (x : ℝ × ℝ) := Real.exp x.1 * a
  let f (x : ℝ × ℝ) := P.q x + Real.exp x.1 * d
  have pos x (hx : x ∈ D.closed) : 0 < A x - 2 * f x := by
    unfold A f
    linarith only [small x hx]
  have cont : ContinuousOn (fun x => A x * (2 * f x) / (A x - 2 * f x)) D.closed := by
    have a' : Continuous A := by unfold A; fun_prop
    have f' : Continuous f := hp.q.add (by fun_prop)
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact fun x hx => (pos x hx).ne'
  obtain ⟨z,b⟩ := D.compact_closed.bddAbove_image cont
  obtain ⟨C,hC⟩ := exists_rat_gt (max c z)
  obtain ⟨cc,zc⟩ := max_lt_iff.mp hC
  refine ⟨C,⟨C,rfl⟩,cc, fun x hx => ?_⟩
  change f x ≤ harm (A x) ↑C / 2
  rw [le_div_iff₀ (by norm_num), harm,
    le_div_iff₀ (add_pos (mul_pos (Real.exp_pos _) ha) (hc.trans cc))]
  have le := (div_le_iff₀ (pos x hx)).mp ((b (mem_image_of_mem _ hx)).trans zc.le)
  linarith only [le]

public theorem threadTheory : ThreadTheory where
  law := by
    intro W _ _ Ps s Λ _ v z a c w rc hc
    have steady := w.steady rc hc
    refine ⟨steady.direct,steady.rank, fun _ hA _ hp _ => steady.generate hA hp,
      fun _ hD _ hp _ g _ => steady.tangent hD hp g, ?_⟩
    intro D hD P hp g d hd small
    obtain ⟨C,rC,le,big⟩ := enlarge steady.a_pos hc hp small
    have hC := hc.trans le
    obtain ⟨i,ne⟩ := exists_ne g
    obtain ⟨f,hem⟩ := w.hem rC hC (rC.sub rc) (sub_nonneg.mpr le.le) (sub_lt_self _ hc) i
    rw [sub_sub_cancel] at hem
    have discount : ∀ u ∈ Icc 0 d, (v.frame (z c)).Discount D P .vert g u :=
      fun u hu => hem.inherit_discount hD hp ne.symm
        ((w.steady rC hC).tangent hD hp g hu.1 (big.mono hu.2 le_rfl)).2.2
    exact ⟨discount d ⟨hd,le_rfl⟩, fun bal => steady.touchRank_of_discount hD hp g hd bal
      (big.depth steady.a_pos hC) discount⟩

end OAI.NumberTheory.BSD.RADCOM.Cones
