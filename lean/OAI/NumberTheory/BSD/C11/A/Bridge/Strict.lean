module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Pi
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint

/-! Strict prefix through pressure-preserving maps. -/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

namespace C11.Escort

variable {L M : Type*} [RankLat L] [RankLat M]
  {D : Degree L} {E : Degree M} {f : L → M}
  (h : Escort f D E) {a b : L}
include h

public lemma callBetween (hd : D.RegularUSC) (he : E.RegularUSC)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b) (s : ℝ) :
    E.callBetween (f a) (f b) s = D.callBetween a b s := by
  have ha' := (h.agree a ha).1
  have hb' := (h.agree b hb).1
  have r := tendsto_nhds_unique_of_eventuallyEq
    (E.tendsto_pressure_pair ha' (h.embed.mono hab) hb' (he _ ha') (he _ hb') (-s))
    (D.tendsto_pressure_pair ha hab hb (hd _ ha) (hd _ hb) (-s))
    (.of_forall fun R => by
      simp only [← h.pressure, Penalty.add_push, Penalty.one_push, h.embed.len_eq, one_mul])
  rw [neg_neg, h.embed.len_eq, one_mul, (h.agree a ha).2] at r
  exact add_left_cancel r

public lemma strictBetween (hd : D.Closed) (he : E.Closed)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b) (s : ℝ) :
    f (D.strictBetween a b s) = E.strictBetween (f a) (f b) s := by
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by rw [h.embed.dist_eq, one_mul]
  refine tendsto_nhds_unique ((hf.continuous.tendsto _).comp (hd.tendsto_strictBetween_right ha hab s))
    (he.tendsto_optBetween_right (h.agree a ha).1 (h.embed.mono hab) (fun t => ?_) s)
  have ho := hd.opt_strictBetween ha hab t
  refine ⟨(h.agree _ ho.reg).1, h.embed.mono ho.lo, h.embed.mono ho.hi, ?_⟩
  simp only [Function.comp_apply, h.callBetween hd.regularUSC he.regularUSC ha hb hab]
  rw [h.embed.len_eq, h.embed.len_eq, one_mul, one_mul,
    (h.agree a ha).2, (h.agree _ ho.reg).2, ho.eqBetween]

end C11.Escort

namespace Degree

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
  (D : ∀ i, Degree (L i)) {a b x : LatPi L}

public lemma optBetween_pi {s : ℝ}
    (hx : ∀ i, (D i).OptBetween (a i) (b i) s (x i)) :
    (pi D).OptBetween a b s x := by
  have hx' : (pi D).reg x := fun i => (hx i).reg
  refine .of_max hx' (fun i => (hx i).lo) (fun i => (hx i).hi) fun y hy hay hyb => ?_
  rw [d_pi D hy, d_pi D hx']
  simpa [WProd.len_eq, Finset.mul_sum, Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i).max (hy i) (hay i) (hyb i))

public lemma strictBetween_pi (hc : ∀ i, (D i).Closed) (ha : (pi D).reg a)
    (hab : a ≤ b) (s : ℝ) :
    (pi D).strictBetween a b s =
      WProd.mk fun i => (D i).strictBetween (a i) (b i) s := by
  exact tendsto_nhds_unique ((closed_pi D hc).tendsto_optBetween_right ha hab
    (X := fun t => WProd.mk fun i => (D i).strictBetween (a i) (b i) t)
    (fun t => optBetween_pi D (fun i => (hc i).opt_strictBetween (ha i) (hab i) t)) s)
    (WProd.tendsto_iff.mpr fun i => (hc i).tendsto_strictBetween_right (ha i) (hab i) s)

end Degree
end OAI.NumberTheory.BSD
