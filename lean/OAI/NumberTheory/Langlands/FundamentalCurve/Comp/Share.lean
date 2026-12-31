module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Station
import Mathlib.Tactic.Linarith

/-!
# Uniform rank shares on a stable cut

Compare stencils. All sites give same share at depth x, by a
two-point stencil with a common partner. Use doubling mod width
to amplify any discrepancy from x/width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric Shutter
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
variable {X : C} {ι : Type} [Fintype ι]

instance : Infinite Station := by
  let f (n : ℕ) := Station.unit (n+1) (by positivity) 1
  refine Infinite.of_injective f (fun m n h => ?_)
  have k : (m : ℚ)+1 = n+1 := congrArg Station.rad h
  exact_mod_cast add_right_cancel k

lemma site_injective : Function.Injective Station.s := fun _ _ => Station.ext

theorem many_sites : Infinite Site := Infinite.of_injective _ site_injective

attribute [local instance] many_sites

namespace MDS
variable {a : MDS X} {U : Sb X}

private def excess (a : MDS X) (U) (P x) :=
  rk (a.pkt P x ⊓ U) - a.rel x * rk U

namespace Stable
variable (h : a.Stable U)
include h

private lemma zero (s : Stencil a.w ι) :
    ∑ i, excess a U (s.pt i) (s.d i) = 0 := by
  unfold excess
  rw [ Finset.sum_sub_distrib, a.sum_share]
  exact sub_eq_zero.mpr ((a.tiles s).rk_sum (h s))

omit h in private lemma exc_clip (P x) :
    excess a U P (a.clip x) = excess a U P x := by
  rw [excess,a.pkt_clip,rel,a.clip_eq (a.clip_nn _) (a.clip_le _)]
  rfl

private lemma two {P Q : Site} (k : P ≠ Q) (x) :
    excess a U P x + excess a U Q (a.w-x) = 0 := by
  simpa [pair,exc_clip, add_comm] using h.zero (a.pair k x)

private lemma same (P Q) (x) : excess a U P x = excess a U Q x := by
  classical
  obtain ⟨R,k⟩ := Infinite.exists_notMem_finset ({P,Q} : Finset Site)
  simp only [Finset.mem_insert,Finset.mem_singleton, not_or] at k
  exact add_right_cancel ((h.two (Ne.symm k.1) x).trans (h.two (Ne.symm k.2) x).symm)

private lemma opp (P x) : excess a U P x + excess a U P (a.w-x) = 0 := by
  obtain ⟨Q,k⟩ := exists_ne P
  rw [h.same P Q (a.w-x)]
  exact h.two k.symm _

private lemma twice (P) {x} (lo : 0 ≤ x) (hi : x+x ≤ a.w) :
    excess a U P x + excess a U P x = excess a U P (x+x) := by
  let φ : Option Bool ↪ Site := (Encodable.encode' _).trans (Infinite.natEmbedding _)
  let s : Stencil a.w (Option Bool) :=
    ⟨φ,φ.injective,fun i => i.elim (a.w-(x+x)) (fun _ => x),
      by rintro (_|i); exact sub_nonneg.mpr hi; exact lo,
      by simp [Fintype.sum_option,two_mul]⟩
  have z : ∑ i, excess a U P (s.d i) = 0 :=
    (Finset.sum_congr rfl (fun _ _ => h.same ..)).trans (h.zero s)
  rw [Fintype.sum_option, Fintype.sum_bool] at z
  change excess a U P (a.w-(x+x)) + (excess a U P x + excess a U P x) = 0 at z
  linarith only [z,h.opp P (x+x)]

private lemma double (P x) : ∃ y, 2 * excess a U P x = excess a U P y := by
  rw [←exc_clip]
  let t := a.clip x
  rcases le_total (t+t) a.w with k|k
  · exact ⟨_, (two_mul _).trans (h.twice P (a.clip_nn x) k)⟩
  let z := a.w-t
  refine ⟨a.w-(z+z),?_⟩
  have l := h.twice P (show 0 ≤ z from sub_nonneg.mpr (a.clip_le x))
    (by unfold z; linarith only [k])
  change 2 * excess a U P t = _
  have m : excess a U P t + excess a U P z = 0 := h.opp P t
  linarith only [m,l,h.opp P (z+z)]

lemma share (P x) : rk (a.pkt P x ⊓ U) = a.rel x * rk U := by
  have k : BddAbove (Set.range (excess a U P)) := by
    use rk U
    rintro _ ⟨y,rfl⟩
    exact sub_le_self _ (mul_nonneg (div_nonneg (a.clip_nn _) a.pos.le)
      (rk_nonneg _)) |>.trans (rk_mono inf_le_right)
  have ub : iSup (excess a U P) ≤ iSup (excess a U P) / 2 := by
    refine ciSup_le (fun x => ?_)
    obtain ⟨y,m⟩ := h.double P x
    linarith only [m,le_ciSup k y]
  apply sub_eq_zero.mp
  change excess a U P x = 0
  linarith only [ub,h.opp P x,le_ciSup k x,le_ciSup k (a.w-x)]

lemma tiny (δ : ℝ) (pos : 0 < δ) :
    U ≤ ⨆ P : Station, a.pkt P.s δ ⊓ U := by
  obtain ⟨n,k⟩ := exists_nat_gt (a.w/δ)
  have np := (div_pos a.pos pos).trans k
  let f : Fin n ↪ Station := (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let s : Stencil a.w (Fin n) :=
    ⟨Station.s ∘ f,site_injective.comp f.injective,fun _ => a.w/n,
      fun _ => div_nonneg a.pos.le np.le,by simp [mul_div_cancel₀ _ np.ne']⟩
  have l : a.w/n < δ := by rwa [div_lt_iff₀ np,mul_comm,←div_lt_iff₀ pos]
  refine ((a.tiles s).pieces (h s)).ge.trans (iSup_le fun i => le_iSup_of_le (f i) ?_)
  exact inf_le_inf (a.mono _ l.le) le_rfl

end Stable

open Filter _root_.Topology

lemma stretch (a : MDS X) (P x) :
    a.pkt P x ≤ ⨆ t : {t // t < x}, a.pkt P t := by
  let f t := rk (a.pkt P t)
  have c : Continuous f := by
    simp only [f,a.mass]
    fun_prop
  refine (eq_of_le_of_rk_ge (iSup_le fun t => a.mono _ t.2.le) ?_).ge
  refine le_of_tendsto ((c.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Iio x)] with t ht
  exact rk_mono (le_iSup (fun t : {t // t < x} => a.pkt P t) ⟨t,ht⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
