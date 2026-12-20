module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Path
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-! Elementary calculations with score grids. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

open MeasureTheory

variable {t : Levels} {T : F L}

lemma charge_loss (ht : t.Supports T) (U) :
    (charges t T).loss U = t.hi * len U - pair T (indic U) := by
  rw [ht.pair_ind_eq]
  simp only [charges, Pens.loss, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, jumps, inf_comm U]
  ring

lemma charge_obj (ht : t.Supports T) (d : Deg L ℝ) (k U) :
    d.pObj (charges t T) (t.hi - k) U = (d.charge T 1).score k U := by
  rw [Deg.pObj, charge_loss ht]
  simp only [Deg.score, Deg.charge, Deg.plus, smul_eq_mul]
  ring

lemma grid_expect (ht : t.Supports T) (f : ℝ → ℝ) :
    (∫ r, f r ∂displ 0 T) = total L * f t.lo +
      ∑ i : Fin t.n, len (cut T (t i.succ)) * (f (t i.succ) - f (t i.castSucc)) := by
  let g (i : Fin t.n) := (Set.Ici (t i.succ)).indicator
    (fun _ => f (t i.succ) - f (t i.castSucc))
  have hg (i) : Integrable (g i) (displ 0 T) :=
    (integrable_const _).indicator measurableSet_Ici
  have e (i) : f (t i) = f t.lo + ∑ j, g j (t i) := by
    let h j := f (min (t i) (t j))
    have hj (j : Fin t.n) : g j (t i) = (-h j.castSucc) - (-h j.succ) := by
      rw [neg_sub_neg]
      simp only [g, Set.indicator_apply, Set.mem_Ici, h]
      split
      next le =>
        rw [min_eq_right le, min_eq_right ((t.lt_succ j).le.trans le)]
      next le =>
        have l := lt_of_not_ge le
        have hlt := t.strictMono.lt_iff_lt.mp l
        have hh : i ≤ j.castSucc := Nat.le_of_lt_succ hlt
        rw [min_eq_left l.le, min_eq_left (t.strictMono.monotone hh), sub_self]
    simp_rw [hj, sum_down (fun i => -h i), neg_sub_neg]
    change f (t i) = _ + (f (min _ t.hi) - f (min _ t.lo))
    rw [min_eq_left (t.le_hi _), min_eq_right (t.lo_le _)]
    ring
  have eq : f =ᵐ[displ 0 T] fun r => f t.lo + ∑ i, g i r := by
    filter_upwards [ht.ae_mem] with r hr
    obtain ⟨i,rfl⟩ := hr
    exact e i
  rw [integral_congr_ae eq, integral_add (integrable_const _)
    (integrable_finsetSum _ fun _ _ => hg _),
    integral_const, displ_mass, rate_F,
    integral_finsetSum _ (fun _ _ => hg _)]
  simp only [g, integral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul, tail_displ]

lemma grid_size (ht : t.Supports T) :
    size T ^ 2 = total L * t.lo^2 +
      ∑ i, t.jump i * ((t i.succ + t i.castSucc) * len (cut T (t i.succ))) := by
  have e := grid_expect ht (fun r => r^2)
  rw [displ_area, area_bt, dist_origin_left] at e
  rw [e]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intros
  rw [Levels.jump]; ring

/-- Quadratic-distance objective on a score grid, as a sum of cut objectives. -/
lemma grid_obj (ht : t.Supports T) (d : Deg L ℝ) (hb : d.deg ⊥ = 0)
    (F : F L) (u a : ℝ) :
    d.fd T + u * len T - a * dist F T ^ 2 =
      t.lo * d.deg ⊤ + u * (t.lo * total L) -
        a * (size F ^ 2 + total L * t.lo ^ 2 - 2 * (t.lo * len F)) +
      ∑ i, t.jump i * (d.charge F (2*a)).score (a * (t i.succ + t i.castSucc) - u)
        (cut T (t i.succ)) := by
  change spread _ _ + _ - _ = _
  rw [dist_sq_eq, grid_size ht, ht.spread_eq hb, ht.len_eq, rate_F,
    pair_comm F T, ht.pair_eq]
  simp_rw [pair_comm _ F]
  have split (r w : ℝ) (U : L) :
      w * (d.charge F (2*a)).score (a*r-u) U =
      w * d.deg U + u * (w * len U) -
        a * (w * (r * len U) - 2 * (w * pair F (indic U))) := by
    simp only [Deg.score, Deg.charge, Deg.plus, smul_eq_mul]; ring
  simp only [split, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma spread_round (q : L → ℝ) (hb : q ⊥ = 0)
    (hl : cut T t.lo = ⊤) (hr : cut T t.hi = ⊥) :
    spread q (t.round T) =
    ∑ i : Fin t.n, t i.castSucc * (q (cut T (t i.castSucc)) - q (cut T (t i.succ))) := by
  have s := sum_down (fun i => t i * q (cut T (t i)))
  change _ = t.lo * q (cut T t.lo) - t.hi * q (cut T t.hi) at s
  rw [hl, hr, hb, mul_zero, sub_zero] at s
  rw [(t.supports_round T).spread_eq hb, ← s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Levels.jump, Levels.cut_round]
  ring

namespace Plan.Valid
variable {s : Plan L D} (h : s.Valid)
include h

lemma sum_score :
    ∑ i, s.score i * (s.inc i).quad s.x =
    (s.c.probe s.x).fd (s.g.round s.P) := by
  have hb : (s.c.probe s.x).deg ⊥ = 0 := by
    change (s.c.d.deg ⊥).quad _ = 0
    simp [h.base.ebase.deg_bot]
  change _ = spread (s.c.probe s.x).deg (s.g.round s.P)
  rw [spread_round _ hb h.top h.bot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inc, HMat.sub_quad]; rfl

end Plan.Valid
end OAI.NumberTheory.BSD.RADCOM.Variation
