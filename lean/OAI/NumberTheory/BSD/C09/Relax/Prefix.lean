module

public import OAI.NumberTheory.BSD.C09.Relax.WeakDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.BSD.C09.Relax.Weak

/-!
# Passing optimizers to a weak limit

In the `Degree.WeakLim` setting. Consider an interval with both endpoints
recovered. Given strikes also converging:

* `callBetween_of_tendsto`: calls converge.
* `optBetween`, `optBetween_of_near`: sequences of optimizers (or just
  near-optimizers) limit to optimizers and recover.
* `rec_strictBetween`, `lim_strictBetween`: when stages are closed, the strict
  prefixes recover (their limit); if the two prefixes in the limit degree
  agree, the limit of strict prefixes must be this prefix.

Here of course convergence of calls includes scaling by k.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Degree

open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]

namespace WeakLim
variable {U : Ultrafilter I} {k : I → ℝ} {D : ∀ i, Degree (L i)} {E : Degree M}
variable {q : (∀ i, L i) → M}
variable (h : WeakLim U k D E q)
variable {a b x : ∀ i, L i}
variable (ha : Recovers U k D E a (q a))
variable (hb : Recovers U k D E b (q b))
variable (hab : ∀ᶠ i in U, a i ≤ b i)
variable {s : I → ℝ} {t : ℝ} (hs : Tendsto s U (𝓝 t))

include h ha hb hs

include hab in
lemma callBetween_of_tendsto :
    Tendsto (fun i => k i * (D i).callBetween (a i) (b i) (s i))
      U (𝓝 (E.callBetween (q a) (q b) t)) := by
  apply (h.callBetween ha hb hab t).congr_dist
  have H := ((h.tendsto_len b).sub (h.tendsto_len a)).mul (tendsto_const_nhds.dist hs (a := t))
  rw [dist_self, mul_zero] at H
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ H
  filter_upwards [ha.eventually_reg, hab, h.nonneg] with i hai hi hk
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk, ← mul_sub, mul_assoc,
    ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left
    (((D i).lipschitzWith_callBetween hai hi).dist_le_mul t (s i)) hk

lemma optBetween_of_near {r : I → ℝ} (hr : Tendsto (fun i => k i * r i) U (𝓝 0))
    (hx : ∀ᶠ i in U, (D i).NearBetween (a i) (b i) (s i) (x i) (r i)) :
    E.OptBetween (q a) (q b) t (q x) ∧ Recovers U k D E x (q x) := by
  have hc := h.callBetween_of_tendsto ha hb (hx.mono fun _ p => p.lo.trans p.hi) hs
  have hlo := h.lim_mono (hx.mono fun _ p => p.lo)
  have hhi := h.lim_mono (hx.mono fun _ p => p.hi)
  have hp : Pays U k D x (E.callBetween (q a) (q b) t + E.d (q a) +
      t * (len (q x) - len (q a))) := by
    have tend := ((hc.add ha.tendsto).add
      (hs.mul ((h.tendsto_len x).sub (h.tendsto_len a)))).sub hr
    rw [sub_zero] at tend
    intro w hw
    filter_upwards [hx, h.nonneg, tend.eventually (le_mem_nhds hw)] with i hi hk hwi
    refine ⟨hi.reg, hwi.trans ?_⟩
    have hi' := hi.loss_le
    unfold lossBetween at hi'
    linear_combination (k i) * hi'
  have opt : E.OptBetween (q a) (q b) t (q x) := by
    refine .of_ge (h.upperLim.reg hp) hlo hhi ?_
    linear_combination h.upperLim.le_d hp
  refine ⟨opt, h.upperLim.rec_of_pays (hp.weaken ?_)⟩
  rw [← opt.eqBetween]
  exact le_of_eq (by ring)

lemma optBetween (hx : ∀ᶠ i in U, (D i).OptBetween (a i) (b i) (s i) (x i)) :
    E.OptBetween (q a) (q b) t (q x) ∧ Recovers U k D E x (q x) :=
  h.optBetween_of_near ha hb hs (r := fun _ => 0) (by simp)
    (hx.mono fun _ p => p.near)

variable (hc : ∀ᶠ i in U, (D i).Closed)
include hab hc

lemma rec_strictBetween :
    let p i := (D i).strictBetween (a i) (b i) (s i)
    E.OptBetween (q a) (q b) t (q p) ∧ Recovers U k D E p (q p) := by
  refine h.optBetween ha hb hs ?_
  filter_upwards [hc, ha.eventually_reg, hab] with i hci hai hi
  exact hci.opt_strictBetween hai hi _

lemma lim_strictBetween
    (he : E.strictBetween (q a) (q b) t = E.weakBetween (q a) (q b) t) :
    q (fun i => (D i).strictBetween (a i) (b i) (s i)) = E.strictBetween (q a) (q b) t := by
  have opt := (h.rec_strictBetween ha hb hab hs hc).1
  exact le_antisymm (opt.le_weakBetween.trans_eq he.symm) opt.strictBetween_le

lemma rec_weakBetween :
    let p i := (D i).weakBetween (a i) (b i) (s i)
    E.OptBetween (q a) (q b) t (q p) ∧ Recovers U k D E p (q p) := by
  refine h.optBetween ha hb hs ?_
  filter_upwards [hc, ha.eventually_reg, hab] with i hci hai hi
  exact hci.opt_weakBetween hai hi _

lemma lim_weakBetween
    (he : E.strictBetween (q a) (q b) t = E.weakBetween (q a) (q b) t) :
    q (fun i => (D i).weakBetween (a i) (b i) (s i)) = E.weakBetween (q a) (q b) t := by
  have opt := (h.rec_weakBetween ha hb hab hs hc).1
  exact le_antisymm opt.le_weakBetween (he.ge.trans opt.strictBetween_le)

end WeakLim
end OAI.NumberTheory.BSD.Degree
