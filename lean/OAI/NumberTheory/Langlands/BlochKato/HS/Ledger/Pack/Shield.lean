module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Pack.Balance
public import OAI.NumberTheory.Langlands.Surplus
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Guard at any point controlled by taxed slope

First at points generated with extra penalty, by taking finer grids
through the optimizer. Then apply with that penalty centered at an
arbitrary regular point of the taxed objective and let the penalty
grow. This argument allows unbounded inputs throughout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Pack

open Langlands

open scoped NNReal InnerProductSpace
open _root_.Filter Topology

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Paid (P : Pack L H) (z : Score2 L) (r : ℝ) : Prop :=
  ∀ (l : H) (p q : Score2 L), p ∈ P.pair.h.dom → q ∈ P.pair.v.dom →
    (P.a:ℝ)*P.b * Guard.credit P.pair (layer P.d) P.c P.α P.β z l ≤
      Guard.joint P.pair P.a P.b P.τ P.x z -
      Guard.side P.pair.h P.a P.α P.x z p -
      Guard.side P.pair.v P.b P.β P.x z q + r

lemma Paid.mono {P : Pack L H} {z s r} (h : P.Paid z s) (e : s ≤ r) : P.Paid z r :=
  fun l p q hp hq => (h l p q hp hq).trans (add_le_add le_rfl e)

private lemma val_limit {f : Concave (Score2 L)}
    {ι : Type*} {v : Filter ι} [v.NeBot] {z} {u : ι → Score2 L}
    (hu : Tendsto u v (𝓝 z)) {s}
    (he : ∀ᶠ i in v, f.SlopeLe (u i) s) :
    Tendsto (fun i => f (u i)) v (𝓝 (f z)) := by
  have hz := Concave.slopeLe_of_tendsto hu tendsto_const_nhds he
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_iff_dist_tendsto_zero.mp hu).const_mul s
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
  filter_upwards [he] with i hi
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [hi.le hz.mem], by rw [dist_comm]; exact hz.le hi.mem⟩

private lemma dual (v l : H) {m : ℝ} (hm : 0 < m) (s : ℝ) :
    ⟪s • v,l⟫_ℝ ≤ ‖v‖^2 / m / 2 + ‖l‖^2 * (m * (s*s)) / 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ← sq, ← sq_abs s]
  field_simp
  nlinarith only [sq_nonneg (‖v‖ - |s| * m*‖l‖)]

variable [CompleteSpace H]
private lemma layer_cost (P : Pack L H) {n} (C : FlagChain L n) {s} (hs : Antitone s) (l) :
    ⟪layer P.d (C.point s),l⟫_ℝ ≤
      pathEnergy P.d C / 2 + ‖l‖^2 * dist (C.point s) 0 ^ 2 / 2 := by
  rw [layer_point C hs P.valid.d_bot, sum_inner,
    ← pairing_self, Score2.pairing_eq, C.pair_point hs hs, pathEnergy, Finset.mul_sum,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (C.le i).eq_or_lt with e|e
  · simp [FlagChain.mass, e]
  · exact dual _ _ (C.mass_pos.mpr e) _

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma paid_grid {P : Pack L H} {ρ y} {n} {C : FlagChain L n} {s η}
    (h : P.Near ρ y C s η) : P.Paid (C.point s) (P.fee ρ y η) := by
  intro l p q hp hq
  apply le_trans _ (budget h hp hq)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Guard.credit, pair, Degree.pairWith_h, Degree.pairWith_v]
  linarith only [layer_cost P C h.score l]


lemma closed (P : Pack L H)
    {ι : Type*} {v : Filter ι} [v.NeBot] {z} {u : ι → Score2 L}
    (hu : Tendsto u v (𝓝 z)) {s}
    (he : ∀ᶠ i in v, P.F.SlopeLe (u i) s)
    {w : ι → ℝ} {r} (hw : Tendsto w v (𝓝 r))
    (h : ∀ᶠ i in v, P.Paid (u i) (w i)) : P.Paid z r := by
  have ha : (0:ℝ)<P.a := P.apos
  have hb : (0:ℝ)<P.b := P.bpos
  have ht := P.layer_tendsto hu tendsto_const_nhds he
  have hj := val_limit (f := P.pair.mix P.a P.b) hu he
  have b := he.mono fun i hi => P.valid.reserve.error.slopeLe ha hb hi
  have hh := val_limit hu (b.mono fun i hi => hi.1)
  have hv := val_limit hu (b.mono fun i hi => hi.2)
  intro l p q hp hq
  have nm := (hu.dist (tendsto_const_nhds (x := 0))).pow 2
  have side (f : Concave (Score2 L)) (a b) (t) :
      Tendsto (fun i => Guard.side f a b P.x (u i) t) v
        (𝓝 (Guard.side f a b P.x z t)) :=
    (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu.pairing tendsto_const_nhds)))).sub
      tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ?_ ?_ (h.mono fun i hi => hi l p q hp hq)
  · exact tendsto_const_nhds.mul
      ((((((hh.const_mul _).const_sub _).sub (hv.const_mul _)).add (nm.const_mul _)).add
        (ht.inner tendsto_const_nhds)).sub ((nm.const_mul _).div_const _))
  · exact (((hj.sub (nm.const_mul _)).sub
      (((tendsto_const_nhds.dist hu).pow 2).div_const 2)).sub
      (side _ _ _ _)).sub (side _ _ _ _) |>.add hw


variable (P : Pack L H)

private lemma step (ρ : ℝ≥0) (y : Score2 L) {r} (hr : P.F.SlopeLe (P.z ρ y) r)
    {ε} (hε : 0 < ε) :
    ∃ x, dist x (P.z ρ y) < ε ∧ P.F.SlopeLe x r ∧ P.Paid x (P.fee ρ y ε) := by
  obtain ⟨n,C,s,hs,hc,hd⟩ := Degree.GridAPI.samples_point (P.z ρ y) hε
  refine ⟨_, hd, ?_, paid_grid ?_⟩
  · have f := P.D.sf P.l2
    have g := (f.grid_iff _ hr.nonneg).mp (P.same.slopeLe hr) C hc
    exact P.same.symm.slopeLe (f.point_le C hs.antitone hr.nonneg g)
  · let A := P.A ρ y
    have ha := P.Al2 ρ y
    have hc' : C.Samples A.hn := by
      rw [← A.hn2_eq ha]; exact hc
    have f := A.gf ha C
    refine ⟨hε.le,hs.antitone,(A.ef.grid_finite C).mp ?_,?_⟩
    · rw [f.hn_grid hc']
      exact A.energy_lt_top.mpr ha
    · apply le_trans _ (pow_le_pow_left₀ dist_nonneg hd.le 2)
      rw [dist_comm, Axial.point_dist C hs.antitone]
      change ∑ i, dist (A.slice' (C.le i)).hn2 _ ^ 2 ≤
        ∑ i, dist (A.hn2.slice2 (C.le i)) _ ^ 2
      simp only [f.hn_slice hc',le_refl]


lemma paid_z (ρ : ℝ≥0) (y : Score2 L) :
    P.Paid (P.z ρ y) (P.speed ρ y ^ 2 / 2) := by
  obtain ⟨e,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx sx px using fun i => P.step ρ y (P.slope ρ y) (he i)
  have h : Tendsto x atTop (𝓝 (P.z ρ y)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hx i).le) ht)
  refine P.closed h (.of_forall sx) ?_ (.of_forall px)
  have := ((((ht.const_mul ((P.k ρ:ℝ)+ρ)).const_add (P.speed ρ y)).pow 2).div_const 2)
  simpa only [fee, mul_zero, add_zero] using this

lemma paid_slope {y e} (h : P.obj.SlopeLe y e) : P.Paid y (e^2/2) := by
  let u t := P.obj.prox t y
  have hu := P.obj.tendsto_prox_zero h.mem
  let r := e + P.τ*dist 0 y + dist P.x y
  have hg : Tendsto (fun t => e + P.τ*dist 0 (u t) + dist P.x (u t))
      (𝓝[>] (0:ℝ)) (𝓝 r) :=
    (((tendsto_const_nhds.dist hu).const_mul _).const_add _).add
      (tendsto_const_nhds.dist hu)
  suffices c : ∀ᶠ t in 𝓝[>] (0:ℝ), P.F.SlopeLe (u t) (r+1) ∧ P.Paid (u t) (e^2/2) from
    P.closed hu (c.mono fun _ h => h.1) tendsto_const_nhds (c.mono fun _ h => h.2)

  filter_upwards [self_mem_nhdsWithin, hg.eventually (ge_mem_nhds
    (show r < r+1 by linarith))] with t (ht : 0 < t) k
  let ρ : ℝ≥0 := ⟨t⁻¹,(inv_pos.mpr ht).le⟩
  have i : P.z ρ y = u t := by
    rw [P.prox ρ y (show 0 < t⁻¹ from inv_pos.mpr ht),
      show (ρ:ℝ) = t⁻¹ from rfl, inv_inv]
  have s : P.speed ρ y ≤ e := by
    rw [speed, i, mul_comm]
    exact h.speed_le ht
  rw [← i]
  refine ⟨(P.slope ρ y).mono ?_, (P.paid_z ρ y).mono ?_⟩
  · exact (add_le_add (add_le_add s le_rfl) le_rfl).trans (by rw [i]; exact k)
  · gcongr
    unfold speed
    positivity


theorem shield (R : Ledger L H) (hR : R.Valid) (w : Score2 L → H)
    (hw : ∀ a b : ℝ, 0 < a → 0 < b → ∀ z, (R.pair.mix a b).Regular z →
      w z = layer R.d z) :
    Guard R.pair w R.c := by
  intro a b u v ha hb ht x z e hz he slope l p q hp hq
  let Q : Pack L H := ⟨⟨R,⟨a,ha.le⟩,⟨b,hb.le⟩,ha,hb,hR⟩,u,v,ht,x⟩
  have h : Q.obj.SlopeLe z e :=
    ⟨hz,he, fun y hy => by rw [obj_apply,obj_apply]; exact slope y hy⟩
  have g := Q.paid_slope h l p q hp hq
  unfold obj at h
  have hz' := ((h.undebit (show 0 ≤ Q.τ from ht)).undebit zero_le_one).regular
  rw [Guard.credit, hw a b ha hb z hz']
  exact g
