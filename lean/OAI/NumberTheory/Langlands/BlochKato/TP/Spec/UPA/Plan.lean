module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Num
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Trials: small losses

For small u, can afford to
* impose the requested gaps (pay a rectangle with fixed charge per request)
* impose all target tests even paying a slightly enlarged rectangle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

open Filter Topology

variable {ι T : Type}

@[expose] def larger (w : Window) (Q : Rect ι) : Rect ι :=
  ⟨Q.lo,Q.hi+w.u,Q.pos,Q.le.trans (le_add_of_nonneg_right w.pos.le),Q.box+pad w.u⟩

variable [Fintype ι] (b : T → Plain ι) (D : Test ι T True)

@[expose] def strip (w : Window) (r : Request T D.s.index) (h : w.u < r.b) : Rect ι :=
  ⟨r.b-w.u,r.b+w.u,sub_pos.mpr h,
    (sub_le_self _ w.pos.le).trans (le_add_of_nonneg_right w.pos.le),
    charge b (fun i => bound (D.k i)) (pad (1/2)) r.term r.k⟩

structure Plan (J : Finset (Request T D.s.index)) extends Roots (fun i => (D.k i).P) where
  small : ∀ j : J, toWindow.u < j.val.b
  lt :
    (∑ j : J, (strip b D toWindow j (small j)).mass) + (∑ j, (larger toWindow (D.Q j)).mass) <
      ∑ i, (D.k i).P.mass

private def mass (x y : ℝ) (p : Plain ι) :=
  let d := Fintype.card ι
  ((x ^ d)⁻¹ - (y ^ d)⁻¹) / d * ∏ i, max ((p i).1 + (p i).2) 0

private theorem continuous_mass {x y : ℝ → ℝ} {p : ℝ → Plain ι}
    (hx : ContinuousAt x 0) (hy : ContinuousAt y 0)
    (nx : 0 < x 0) (ny : 0 < y 0)
    (hp : ∀ i, ContinuousAt (fun u => (p u i).1 + (p u i).2) 0) :
    ContinuousAt (fun u => mass (x u) (y u) (p u)) 0 :=
  (((hx.pow _).inv₀ (pow_pos nx _).ne' |>.sub ((hy.pow _).inv₀ (pow_pos ny _).ne')).div_const _).mul
    (tendsto_finsetProd _ fun i _ => (hp i).max continuousAt_const)

private theorem larger_limit (Q : Rect ι) :
    Tendsto (fun u => mass Q.lo (Q.hi+u) (Q.box+pad u)) (𝓝 0) (𝓝 Q.mass) := by
  have h : ContinuousAt (fun u => mass Q.lo (Q.hi+u) (Q.box+pad u)) 0 :=
    continuous_mass continuousAt_const (continuousAt_const.add continuousAt_id)
      Q.pos (by simpa using Q.pos.trans_le Q.le)
      (fun _ => (continuousAt_const.add continuousAt_id).add (continuousAt_const.add continuousAt_id))
  simpa only [add_zero, show (pad 0 : Plain ι) = 0 from rfl, mass, Rect.mass] using h.tendsto

private theorem strip_limit {r : ℝ} (hr : 0 < r) (p : Plain ι) :
    Tendsto (fun u => mass (r-u) (r+u) p) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun u => mass (r-u) (r+u) p) 0 :=
    continuous_mass (continuousAt_const.sub continuousAt_id)
      (continuousAt_const.add continuousAt_id) (by simpa) (by simpa)
      (fun _ => continuousAt_const)
  simpa [mass] using h.tendsto

theorem plan (J : Finset (Request T D.s.index)) {u₀ : ℝ} (h : 0 < u₀) :
    ∃ p : Plan b D J, p.u ≤ u₀ := by
  let cost (u : ℝ) :=
    (∑ j : J, mass (j.val.b-u) (j.val.b+u)
      (charge b (fun i => bound (D.k i)) (pad (1/2)) j.val.term j.val.k)) +
    ∑ j, mass (D.Q j).lo ((D.Q j).hi+u) ((D.Q j).box+pad u)
  have lim : Tendsto cost (𝓝 0) (𝓝 ((∑ _ : J, 0) + ∑ j, (D.Q j).mass)) :=
    (tendsto_finsetSum _ fun j _ => strip_limit j.val.pos _).add
      (tendsto_finsetSum _ fun _ _ => larger_limit _)
  rw [Finset.sum_const_zero,zero_add] at lim
  have small : ∀ᶠ u in 𝓝 0, ∀ j : J, u < j.val.b :=
    eventually_all.mpr (fun j => gt_mem_nhds j.val.pos)
  have tiny : ∀ᶠ u : ℝ in 𝓝 0, u^2 < 1/2 :=
    (tendsto_id.pow 2).eventually_lt_const (by simp)
  obtain ⟨u,hu,le,ht,hs,hcost⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
      (eventually_nhdsWithin_of_eventually_nhds
        (Eventually.and (gt_mem_nhds h) (tiny.and (small.and (lim.eventually_lt_const D.lt)))))).exists
  obtain ⟨c,rfl⟩ := roots (fun i => (D.k i).P) hu ht.le
  exact ⟨⟨c,hs,hcost⟩,(show _ < _ from le).le⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
