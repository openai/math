module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimit
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI

/-!
# Limits at the boundary; tightness

* With uniform EI bounds, moving a positive test by a little moves the
  underlying optimizer by a little.
* Thus tightness at fixed tests implies tightness at moving tests.
  And for energy limits, the slope convergence statement at moving
  positive definite tests implies the corresponding statement at
  arbitrary moving positive tests. The latter implication also works
  with recovering charges throughout.
* For a tight limit we can then pass EI by flag recovery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy
variable {B : Blocks} {v : Dims B}
variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
variable {e : ι → Euler v} {E : Euler v}

variable {J : Type*} [Fintype J]
variable {X : ι → Form v} {Y : Form v}

private def loss (c k tr cross : ℝ) := √(2 * (k * (c * tr) + (c * tr)^2 / 2 - cross))

private lemma tendsto_loss (c k : ℝ) {tr cr : ι → ℝ} {t r}
    (ht : Tendsto tr l (𝓝 t)) (hr : Tendsto cr l (𝓝 r)) :
    Tendsto (fun i => loss c k (tr i) (cr i)) l (𝓝 (loss c k t r)) :=
  (((((ht.const_mul c).const_mul k).add
    (((ht.const_mul c).pow 2).div_const 2)).sub hr).const_mul 2).sqrt

@[simp] private lemma loss_zero (c k) : loss c k 0 0 = 0 := by simp [loss]

private lemma dist_side {g : J → F M} {a : Side v J} {c k : ℝ}
    (h : D.EI E) (hc : D.EBound c) (hk : (D.side g a).EBound k)
    (hg : ∀ j, D.Adm (g j)) (ha : 0 ≤ a) (hy : 0 ≤ Y) :
    dist (D.side g (a + (Y,0))).opt (D.side g a).opt ≤
      loss c k (Y.dot 1) (D.cross E g a (Y,0)) := by
  have hd := h.dist_add_side_sq hg ha (b := (Y,0)) ⟨hy,le_rfl⟩ zero_le_one
  rw [one_smul, mul_one, side_test, one_mul] at hd
  have hb := hc.test hy
  refine Real.le_sqrt_of_sq_le (hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact sub_le_sub_right (add_le_add (mul_le_mul hk.sigma_le hb.sigma_le
    (sigma_nonneg _) hk.nonneg) hb.s_le) _

private lemma dist_test {A : Form v} {c k : ℝ}
    (h : D.EI E) (hc : D.EBound c) (hk : (D.test A).EBound k)
    (ha : 0 ≤ A) (hy : 0 ≤ Y) :
    dist (D.test (A+Y)).opt (D.test A).opt ≤ loss c k (Y.dot 1) (E A Y) := by
  simpa only [side_empty,cross_empty,Prod.fst_add] using
    dist_side (g := fun _ : Empty => 0) (a := (A,0)) h hc (by rwa [side_test])
      (fun j => nomatch j) ⟨ha,le_rfl⟩ hy

namespace EINet
variable (h : EINet l d e E)
include h

private lemma dist_test_add
    (hx : Tendsto X l (𝓝 Y)) (hn : ∀ᶠ i in l, 0 ≤ X i)
    {Z : ι → Form v} (hz : Tendsto Z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 ≤ Z i) :
    Tendsto (fun i => dist ((d i).test (X i + Z i)).opt ((d i).test (X i)).opt) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.net
  obtain ⟨k,hk⟩ := h.net.test hx hn
  have ht := tendsto_loss c k (Form.tendsto_dot hz (tendsto_const_nhds (x := 1)))
    (Euler.tendsto_apply h.tendsto hx hz)
  simp only [map_zero, LinearMap.zero_apply, loss_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [h.ei,hc,hk,hn,hp] with _ h hc hk hn hp using dist_test h hc hk hn hp

theorem tendsto_dist_test
    (hx : Tendsto X l (𝓝 Y)) (hn : ∀ᶠ i in l, 0 ≤ X i)
    {W : ι → Form v} (hw : Tendsto W l (𝓝 Y)) (hp : ∀ᶠ i in l, 0 ≤ W i) :
    Tendsto (fun i => dist ((d i).test (X i)).opt ((d i).test (W i)).opt) l (𝓝 0) := by
  let Z i := ‖W i - X i‖ • (1 : Form v)
  have hsub : Tendsto (fun i => W i - X i) l (𝓝 0) := by simpa using hw.sub hx
  have hz : Tendsto Z l (𝓝 0) := by simpa using hsub.norm.smul_const (1 : Form v)
  have hz' := hz.sub hsub
  rw [sub_zero] at hz'
  have ht := (h.dist_test_add hx hn hz
    (Eventually.of_forall fun _ => smul_nonneg (norm_nonneg _) zero_le_one)).add
    (h.dist_test_add hw hp hz'
      (Eventually.of_forall fun _ => sub_nonneg.mpr (Form.le_norm_one _)))
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [show W i + (Z i - (W i - X i)) = X i + Z i by abel]
  exact dist_triangle_left ..

end EINet

/-- Tightness persists under o(1) changes of optimal flags. -/
theorem ETight.of_dist_opt
    {d d' : ∀ i, Deg (L i) ℝ} (h : ETight l d)
    (hd : ∀ᶠ i in l, (d i).EFin) (hd' : ∀ᶠ i in l, (d' i).EFin)
    (ht : Tendsto (fun i => dist (d' i).opt (d i).opt) l (𝓝 0)) : ETight l d' := by
  obtain ⟨c,hc⟩ := h.total hd
  refine SLaw.UI2.mk ⟨c, (hd'.and hc).mono fun _ hi => hi.1.slope_mass.trans_le hi.2⟩
    (hd'.mono fun _ hi => hi.slope_square) fun ε hε => ?_
  obtain ⟨r,hr,he⟩ := h.ui2.tails (show 0 < ε/3 by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [hd,hd',he,(ht.pow 2).eventually
    (ge_mem_nhds (show (0 : ℝ)^2 < ε/3 by linarith))] with i hd hd' he ht
  rw [hd'.slope_eq]
  rw [hd.slope_eq] at he
  refine (flagLaw.tailReal_dist _ (d i).opt hr).trans ?_
  linarith

namespace EITight
variable (h : EITight l d)
include h

theorem fixed (hd : ∀ᶠ i in l, (d i).EGrowth) (hy : 0 ≤ Y) :
    ETight l (fun i => (d i).test Y) := by
  obtain ⟨p,rfl⟩ := Form.exists_sum_probe hy
  refine (Finset.sum_induction (fun j => (p j).sq)
    (fun A => 0 ≤ A ∧ ETight l (fun i => (d i).test A)) ?_ ?_
      (fun j _ => ⟨(p j).sq_nonneg,h (p j)⟩)).2
  · rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    simp only [test_add]
    exact ⟨add_nonneg ha hb, ha'.add hb' (hd.mono fun _ hi => hi.test ha)
      (hd.mono fun _ hi => hi.test hb)⟩
  · obtain ⟨p,hp⟩ := Form.exists_sq_probe_zero v
    rw [← hp]
    exact ⟨le_rfl,h p⟩

theorem eiNet (hd : ∀ᶠ i in l, (d i).EI (e i)) (he : Tendsto e l (𝓝 E)) :
    EINet l d e E := by
  have ht := h.fixed (hd.mono fun _ hi => hi.toEGrowth) zero_le_one
  obtain ⟨b,hb⟩ := eNet_iff.mp (ht.net (hd.mono fun _ hi => hi.test zero_le_one))
  exact EINet.of_pd hd he tendsto_const_nhds Form.pd_one (hb.mono fun _ => And.right)

variable [l.NeBot]

theorem test (hd : EINet l d e E)
    (hx : Tendsto X l (𝓝 Y)) (hn : ∀ᶠ i in l, 0 ≤ X i) :
    ETight l (fun i => (d i).test (X i)) := by
  have hy := ge_of_tendsto hx hn
  exact (h.fixed (hd.ei.mono fun _ hi => hi.toEGrowth) hy).of_dist_opt
    (hd.ei.mono fun _ hi => hi.test hy) (hd.net.test hx hn).fin
    (hd.tendsto_dist_test hx hn tendsto_const_nhds (Eventually.of_forall fun _ => hy))

theorem side (hd : EINet l d e E)
    {f : ∀ i, J → F (L i)} (hf : ∀ j, RankCone.Uniform l (fun i => f i j))
    {a : ι → Side v J} {A} (ha : Tendsto a l (𝓝 A)) (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ETight l (fun i => (d i).side (f i) (a i)) :=
  (h.test hd ha.fst_nhds (hn.mono fun _ hi => hi.1)).charges
    (hd.net.test ha.fst_nhds (hn.mono fun _ hi => hi.1)).fin hf (hn.mono fun _ hi => hi.2)
    ha.snd_nhds.isBoundedUnder_le

end EITight

lemma EFin.H_dist {d d' : Deg M ℝ} (h : d.EFin) (h' : d'.EFin) (s) :
    dist (d.H s) (d'.H s) ≤ √(total M) * dist d.opt d'.opt := by
  rw [← h.slope_call, ← h'.slope_call, h.slope_eq, h'.slope_eq,
    Real.dist_eq, ← rate_F]
  exact (flagLaw.call_dist ..).trans (d1_le ..)

private lemma squeeze
    {x : ι → ℝ} {r : ℝ} {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (he : ∀ t > 0, ∃ bi : ι → ℝ, Tendsto bi l (𝓝 (b t)) ∧
      ∀ᶠ i in l, dist (x i) r ≤ bi i) :
    Tendsto x l (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,hε⟩ := (eventually_mem_nhdsWithin.and (hb.eventually (gt_mem_nhds hε))).exists
  obtain ⟨bi,hb,he⟩ := he t ht
  filter_upwards [he, hb.eventually (gt_mem_nhds hε)] with _ he hε using he.trans_lt hε

section side

variable {f : ∀ i, J → F (L i)} {g : J → F M}
variable {a b : ι → Side v J} {A Z : Side v J}

lemma FlagRec.tendsto_cross [l.NeBot] {C : RankCone l L M}
    (hf : ∀ j, FlagRec C d D (fun i => f i j) (g j)) (he : Tendsto e l (𝓝 E))
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 Z)) :
    Tendsto (fun i => (d i).cross (e i) (f i) (a i) (b i)) l (𝓝 (D.cross E g A Z)) :=
  tendsto_payment he (fun j => (hf j).lim) (fun j k => (hf j).rep.pair (hf k).rep) ha hb

lemma ENet.side [l.NeBot] {C : RankCone l L M} (h : ENet l d)
    (hf : ∀ j, C.BRep (fun i => f i j) (g j))
    (ha : Tendsto a l (𝓝 A)) (hn : ∀ᶠ i in l, 0 ≤ a i) :
    ENet l (fun i => (d i).side (f i) (a i)) :=
  (h.test ha.fst_nhds (hn.mono fun _ hi => hi.1)).charges_real
    hf ha.snd_nhds (hn.mono fun _ hi => hi.2)

lemma VRecover.side [l.NeBot] {C : RankCone l L M} {xs x}
    (hx : VRecover l C.Rep d D xs x)
    (hf : ∀ j, C.BRep (fun i => f i j) (g j))
    (ha : Tendsto a l (𝓝 A)) :
    Recover l C.Rep (fun i => (d i).side (f i) (a i)) (D.side g A) xs x :=
  (recover_charges hf ha.snd_nhds).mpr ⟨hx.rep,hx.reg,hx.ev,Form.tendsto_dot ha.fst_nhds hx.lim⟩

namespace EILimit
variable {C : RankCone u L M} (h : EILimit C d D e E)
include h

theorem sidePD
    (hf : ∀ j, C.BRep (fun i => f i j) (g j))
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i) (hp : A.1.PD) :
    ELimit C (fun i => (d i).side (f i) (a i)) (D.side g A) :=
  (h.testPD ha.fst_nhds hp).charges hf ha.snd_nhds (hn.mono fun _ hi => hi.2)

/-- Charged boundary call convergence via interior approximation.
The EI inequality supplies uniform control of moving interior to
boundary in the approximating systems. In the limit itself EI is
not assumed: one-sided ray continuity suffices. -/
theorem side_flow
    (hf : ∀ j, FlagRec C d D (fun i => f i j) (g j))
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i) :
    Flow u (fun i => (d i).side (f i) (a i)) (D.side g A) := by
  have hu := h.net.side (fun j => (hf j).rep) ha hn
  have hA := ge_of_tendsto ha hn
  refine Flow.of_H hu (h.growth.side g hA) ?_
    (h.top.side (fun j => (hf j).rep) ha).lim (fun s => ?_)
  · exact C.tendsto_total'
  obtain ⟨c,hc⟩ := h.net
  obtain ⟨k,hk⟩ := hu
  let Y (t : ℝ) := t • (1 : Form v)
  let P (t : ℝ) : Side v J := (Y t, 0)
  have hp (t) (ht : 0 < t) : 0 ≤ P t := ⟨smul_nonneg ht.le zero_le_one,le_rfl⟩
  let R := (D.side g A).H s
  let b (t : ℝ) :=
    √(total M) * loss c k ((Y t).dot 1) (D.cross E g A (P t)) +
    dist ((D.side g (A+P t)).H s) R
  refine squeeze (b := b) ?_ ?_
  · have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hY : Tendsto Y (𝓝[>] 0) (𝓝 0) := by simpa using ht.smul_const (1 : Form v)
    have hP : Tendsto P (𝓝[>] 0) (𝓝 0) := hY.prodMk_nhds tendsto_const_nhds
    have ho := h.growth.tendsto_opt_side_above g hA
      (l := 𝓝[>] 0) (a' := fun t => A + P t)
      (eventually_mem_nhdsWithin.mono fun t ht => le_add_of_nonneg_right (hp _ ht))
      (by simpa using hP.const_add A)
    have hd : Tendsto (fun t => dist ((D.side g (A+P t)).H s) R) (𝓝[>] 0) (𝓝 0) := by
      have hd := (ho.dist (tendsto_const_nhds (x := (D.side g A).opt))).const_mul (√(total M))
      rw [dist_self,mul_zero] at hd
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact (h.growth.side g (add_nonneg hA (hp _ ht))).H_dist (h.growth.side g hA) s
    have hx := ((D.cross E g A).continuous_of_finiteDimensional.tendsto 0).comp hP
    have hb := ((tendsto_loss c k (Form.tendsto_dot hY (tendsto_const_nhds (x := 1)))
      hx).const_mul (√(total M))).add hd
    simpa using hb
  · intro t ht
    have han := hn.mono fun _ hi => add_nonneg hi (hp t ht)
    have hp' : (A+P t).1.PD :=
      Form.pd_iff.mpr ⟨t,ht, le_add_of_nonneg_left hA.1⟩
    have hl := h.sidePD (fun j => (hf j).rep) (ha.add_const (P t)) han hp'
    have hx := FlagRec.tendsto_cross hf h.tendsto ha (tendsto_const_nhds (x := P t))
    refine ⟨_, (C.tendsto_total'.sqrt.mul
      (tendsto_loss c k (tendsto_const_nhds (x := (Y t).dot 1)) hx)).add
        ((hl.flow.tendsto_H (tendsto_const_nhds (x := s))).dist (tendsto_const_nhds (x := R))),?_⟩
    filter_upwards [h.ei,hc,hk,hn,hl.net.fin,eventually_all.mpr fun j => (hf j).ev]
      with i hi hc hk ha hfin hf
    exact (dist_triangle_left ..).trans (add_le_add
      ((hfin.H_dist hk.eFin _).trans
        (mul_le_mul_of_nonneg_left (dist_side hi hc hk (fun j => hi.adm (hf j)) ha (hp t ht).1)
          (Real.sqrt_nonneg _))) le_rfl)

theorem test_flow (hx : Tendsto X u (𝓝 Y)) (hn : ∀ᶠ i in u, 0 ≤ X i) :
    Flow u (fun i => (d i).test (X i)) (D.test Y) := by
  simpa only [side_empty] using h.side_flow (f := fun _ (_ : Empty) => 0) (g := fun _ => 0)
    (fun i => nomatch i) (hx.prodMk_nhds (tendsto_const_nhds (x := 0)))
    (hn.mono fun _ hi => ⟨hi,le_rfl⟩)

/-- Charged energies converge with the uncharged escape. -/
theorem tendsto_s_side_escape
    (hf : ∀ j, FlagRec C d D (fun i => f i j) (g j))
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i) :
    Tendsto (fun i => ((d i).side (f i) (a i)).s) u
      (𝓝 ((D.side g A).s +
        escape u (fun i => (d i).test (a i).1) (D.test A.1))) := by
  have ht := h.test_flow ha.fst_nhds (hn.mono fun _ hi => hi.1)
  have hs := h.side_flow hf ha hn
  rw [← ht.escape_charges hs (fun j => (hf j).rep.uniform)
    (hn.mono fun _ hi => hi.2) ha.snd_nhds.isBoundedUnder_le]
  exact hs.tendsto_s_escape

theorem tendsto_s_side
    (hf : ∀ j, FlagRec C d D (fun i => f i j) (g j))
    (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
    (ht : ETight u (fun i => (d i).test (a i).1)) :
    Tendsto (fun i => ((d i).side (f i) (a i)).s) u (𝓝 ((D.side g A).s)) := by
  have hz := (h.test_flow ha.fst_nhds (hn.mono fun _ hi => hi.1)).tight_iff_escape.mp ht
  simpa only [hz, add_zero] using h.tendsto_s_side_escape hf ha hn

theorem ineq_escape {P : Side v J} {k : ℝ}
    (hg : ∀ j, D.FinReg (g j)) (hc : Compatible A Z P k) :
    (D.side g A).s + escape u (fun i => (d i).test A.1) (D.test A.1) +
      D.adjust E g A Z P k ≤
    (D.side g (A+Z)).s + escape u (fun i => (d i).test (A+Z).1) (D.test (A+Z).1) := by
  choose ff hf using fun j => h.flagRec (hg j)
  let f i j := ff j i
  have hadj : Tendsto (fun i => (d i).adjust (e i) (f i) A Z P k) u
      (𝓝 (D.adjust E g A Z P k)) :=
    (FlagRec.tendsto_cross (f := f) hf h.tendsto tendsto_const_nhds tendsto_const_nhds).sub
      ((FlagRec.tendsto_cross (f := f) hf tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds).const_mul k)
  refine le_of_tendsto_of_tendsto
    ((h.tendsto_s_side_escape (f := f) hf tendsto_const_nhds
      (Eventually.of_forall fun _ => hc.left)).add hadj)
    (h.tendsto_s_side_escape (f := f) hf tendsto_const_nhds
      (Eventually.of_forall fun _ => add_nonneg hc.left hc.right)) ?_
  filter_upwards [h.ei, eventually_all.mpr fun j => (hf j).ev] with i hi hf
  exact hi.ineq_s (fun j => hi.adm (hf j)) hc

theorem ineq_s {P : Side v J} {k : ℝ}
    (hg : ∀ j, D.FinReg (g j)) (hc : Compatible A Z P k)
    (ht : ETight u (fun i => (d i).test (A+Z).1)) :
    (D.side g A).s + D.adjust E g A Z P k ≤ (D.side g (A+Z)).s := by
  have ha := (h.test_flow tendsto_const_nhds
    (Eventually.of_forall fun _ => hc.left.1)).escape_nonneg
  have hz := (h.test_flow (Y := (A+Z).1) tendsto_const_nhds
    (Eventually.of_forall fun _ => (add_nonneg hc.left hc.right).1)).tight_iff_escape.mp ht
  linarith [h.ineq_escape hg hc]

theorem ineq {P : Side v J} {k : ℝ}
    (hg : ∀ j, D.FinReg (g j)) (hc : Compatible A Z P k)
    (ht : ETight u (fun i => (d i).test (A+Z).1)) :
    (D.side g A).energy + (D.adjust E g A Z P k : EReal) ≤ (D.side g (A+Z)).energy := by
  rw [← (h.growth.side _ hc.left).coe_s,
    ← (h.growth.side _ (add_nonneg hc.left hc.right)).coe_s, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact h.ineq_s hg hc ht

end EILimit
end side

theorem EINet.symm [l.NeBot] (h : EINet l d e E) : E.IsSymm :=
  fun _ _ => tendsto_nhds_unique
    (Euler.tendsto_apply h.tendsto tendsto_const_nhds tendsto_const_nhds)
    ((Euler.tendsto_apply h.tendsto tendsto_const_nhds tendsto_const_nhds).congr'
      (h.ei.mono fun _ hi => hi.symm _ _))

namespace EILimit
variable {C : RankCone u L M} (h : EILimit C d D e E)
include h

theorem ei_limit (ht : EITight u d) : D.EI E where
  toEGrowth := h.growth
  symm := h.toEINet.symm
  ineq hf _ _ _ _ hc := h.ineq hf hc (ht.fixed (h.ei.mono fun _ hi => hi.toEGrowth)
    (add_nonneg hc.left hc.right).1)

theorem good [FreeUl u] (ht : EITight u d) : D.EIGood E :=
  ⟨h.ei_limit ht, h.system.closed⟩

end EILimit

end OAI.NumberTheory.BSD.RADCOM.Deg
