module

public import OAI.NumberTheory.BSD.C10.Variation.Dual
public import OAI.NumberTheory.BSD.C11.B.Surge
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.C09.Quaternion.Sums
import OAI.NumberTheory.BSD.C10.Variation.SamplerExists
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Dual variation transfer by spectators

An abstract criterion for dual variation. A sequence of enlarged
systems at each m supplies dual variation. Original lattice embeds in
each of these. Probes lifted as in `Surge`. Assume two kinds of pressure
stability and a bound on the original-vs-enlarged error terms.

Horizontal probes tilted from x via
`z = x + (1+t²) u`, for noise u independent of m.
This normalization means to lift the dual-variation derivative term,
the drift in u needed is independent of m.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Surge

open Filter HeckeWeil.AR C10 DualVariation QHerm
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section
/-- One lattice with vertical degree, pressure and error biform. -/
structure Stop (ι : Type) [Fintype ι] where
  L : Type 1
  [rank : RankLat L]
  D : QDegree ι L
  W : QCol ι → ℝ → Penalty L → ℝ
  e : Biform ι

attribute [instance] Stop.rank

variable {ι : Type} [Fintype ι]

def Stop.Pressured (S : Stop ι) : Prop :=
  ∀ p : Penalty S.L, (∀ U ∈ p, S.D.reg U) →
    Continuous (fun v : QCol ι × ℝ => S.W v.1 v.2 p)

def Stop.dual (S : Stop ι) (a : ℝ) : Prop :=
  DualVariation a S.D S.W S.e

structure Ramp (ι : Type) [Fintype ι] where
  low : Stop ι
  up (m : ℕ) : Stop (big m ι)
  lift (m : ℕ) : BoundedLatticeHom low.L (up m).L

lemma trace_pile {J : Type} [Fintype J] (y : J → QCol ι) :
    (pile y).trace = ∑ i, ‖y i‖ ^ 2 := by
  classical
  rw [← inner_one,pile,sum_inner]
  simp

namespace Ramp

variable (R : Ramp ι)

def d (y : ι → QCol ι) := R.low.D.scalar (pile y) (pile_nonneg y)

def dUp (m : ℕ) (y : ι → QCol ι) := (R.up m).D.scalar (high m y) (high_nonneg m y)

/-- Duals upstairs, compatibility of embedding and stability of pressure
on the two kinds of probes. -/
structure Sound (a : ℝ) : Prop where
  dual (m) : (R.up m).dual a
  pc : R.low.Pressured
  pcUp (m) : (R.up m).Pressured
  len (m U) : len (R.lift m U) = len U
  reg (m) {U} : R.low.D.reg U → (R.up m).D.reg (R.lift m U)
  value (m y) {U} : R.low.D.reg U → (R.dUp m y).d (R.lift m U) = (R.d y).d U
  vert (y s) (p : Penalty R.low.L) : (∀ U ∈ p, R.low.D.reg U) →
    Tendsto (fun m => (R.dUp m y).pressure s (p.push (R.lift m)))
      atTop (𝓝 ((R.d y).pressure s p))
  horiz (p : Penalty R.low.L) : (∀ U ∈ p, R.low.D.reg U) →
    ∃ C, ∀ m x z s,
      |(R.up m).W (tilt m x z) s (p.push (R.lift m)) - R.low.W x s p| ≤ C * t m * ‖z‖^2
  raw (y : ι → QCol ι) : ∃ ρ : QCol ι → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧ ∀ m x z,
    R.low.e (rankOne x) (pile y) + t m ^ 6 * R.low.e (rankOne z) (pile y) - ρ (x-z) ≤
      (R.up m).e (rankOne (tilt m x z)) (high m y)

end Ramp

end

namespace Ramp

variable {ι : Type} [Fintype ι]

abbrev Dom (ι : Type) := QCol ι × ℝ
abbrev Duo (ι : Type) := Dom ι × QCol ι

def blur (s : ℝ) (p : Duo ι) := p.1.1 + (1+s^2) • p.2

def takeOff (m : ℕ) (p : Duo ι) : Dom (big m ι) :=
  (tilt m p.1.1 (blur (t m) p), p.1.2)

lemma continuous_takeOff (m : ℕ) : Continuous (takeOff (ι := ι) m) := by
  let f : Duo ι →ₗ[ℝ] Dom (big m ι) := {
    toFun := takeOff m
    map_add' x y := by simp [takeOff,tilt_add,blur,add_add_add_comm]
    map_smul' c x := by simp [takeOff,tilt_smul,blur,smul_comm _ c x.2] }
  exact f.continuous_of_finiteDimensional

def push (μ : Sampler (Dom ι)) (ν : Sampler (QCol ι)) (m : ℕ) : Sampler (Dom (big m ι)) :=
  (μ.prod ν).push (takeOff m) (continuous_takeOff m)

structure Echo (f : Dom ι → ℝ) (g : (m : ℕ) → Dom (big m ι) → ℝ) : Prop where
  cf : Continuous f
  cg (m) : Continuous (g m)
  conv (K : Set (Duo ι)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m p => g m (takeOff m p)) (fun p => f p.1) atTop K

variable {a : ℝ} {f f' : Dom ι → ℝ} {g g' : (m : ℕ) → Dom (big m ι) → ℝ}
variable {μ : Sampler (Dom ι)} {ν : Sampler (QCol ι)}

omit [Fintype ι] in
lemma Echo.sub (h : Echo f g) (k : Echo f' g') :
    Echo (fun w => f w - f' w) (fun m w => g m w - g' m w) where
  cf := h.cf.sub k.cf
  cg m := (h.cg m).sub (k.cg m)
  conv K hK := (h.conv K hK).sub (k.conv K hK)

lemma Echo.mean (h : Echo f g) (μ : Sampler (Dom ι)) (ν : Sampler (QCol ι)) :
    Tendsto (fun m => (push μ ν m).mean (g m)) atTop (𝓝 (μ.mean f)) := by
  simpa [push, Sampler.push_mean, Sampler.prod_mean] using
    (μ.prod ν).bound.tendsto (h.conv _ (μ.prod ν).compact)

lemma drift_lift (m : ℕ) (a : ℝ) (y : ι → QCol ι) (v : QCol ι) (p : Duo ι) (c : ℝ) :
    takeOff m (p + c • (drift a (pile y) v, -(drift a (pile y) v).1)) =
      takeOff m p + c • drift a (high m y) (attach m v 0) := by
  apply Prod.ext
  · simp only [takeOff, drift, blur, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      high_multiply, plus_tilt, tilt_smul, tilt_add]
    congr 1
    module
  · simp [takeOff,drift,high_eval]


set_option backward.isDefEq.respectTransparency false in
lemma Echo.der (h : Echo f g) (y : ι → QCol ι) (v : QCol ι)
    (hd : μ.Derivable (drift a (pile y) v)) (hν : ∀ u, ν.Derivable u) :
    Tendsto
      (fun m => (push μ ν m).D (drift a (high m y) (attach m v 0)) (g m))
      atTop (𝓝 (μ.D (drift a (pile y) v) f)) := by
  have hv := hν (-(drift a (pile y) v).1)
  have hp := hd.prod hv
  have conv := hp.hasD.bound.tendsto (h.conv _ (μ.prod ν).compact)
  rw [hd.prod_D hv (h.cf.comp' continuous_fst)] at conv
  simp only [Sampler.D_const, Sampler.mean_const, add_zero] at conv
  exact conv.congr' (Eventually.of_forall fun m =>
    (hp.push_D _ (drift_lift m a y v) (h.cg m)).symm)



def offer {L : Type*} [RankLat L] (d : Degree L) (f : ℝ) (p : Penalty L) (U : L) : ℝ :=
  d.d U + f * len U + p.sum (fun S => len (U ⊓ S))

lemma offer_eq {L : Type*} [RankLat L] (d : Degree L) (f : ℝ) (p : Penalty L) (U : L) :
    offer d f p U = d.d U + (f + p.mass) * len U - p.cost U := by
  rw [offer, Penalty.cost, show gap U = (fun S => len U - len (U ⊓ S)) from rfl,
    Penalty.sum_sub, Penalty.sum_const]
  ring

variable (R : Ramp ι) (y : ι → QCol ι)

def ask (m : ℕ) (b : Bid ι R.low.L) : Bid (big m ι) (R.up m).L where
  v := attach m b.v 0
  f := b.f
  reward := b.reward.push (R.lift m)
  cost :=
    let s := b.f + b.reward.mass
    b.cost + ((R.dUp m y).pressure s (b.reward.push (R.lift m)) -
      (R.d y).pressure s b.reward)

namespace Sound

variable {R} (h : R.Sound a)
include h

lemma regular (m) (p : Penalty R.low.L) (hp : ∀ U ∈ p, R.low.D.reg U)
    (V) (hV : V ∈ p.push (R.lift m)) : (R.up m).D.reg V := by
  obtain ⟨U,hU,rfl⟩ := p.mem_push .. |>.mp hV
  exact h.reg m (hp U hU)


lemma valid (m) {A b} (hA : R.low.D.reg A)
    (hb : Valid a R.low.D (pile y) μ A b) (hν : ∀ u, ν.Derivable u) :
    Valid a (R.up m).D (high m y) (push μ ν m) (R.lift m A) (R.ask y m b) where
  reg := h.regular m _ hb.reg
  bound U hU := by
    let q := b.reward.push (R.lift m)
    let s := b.f + b.reward.mass
    have low : (R.d y).pressure s b.reward ≤ b.cost + offer (R.d y) b.f b.reward A := by
      refine Degree.pressure_le _ fun V hV => ?_
      rw [show s = _ from rfl, ← offer_eq]
      have hb' := hb.bound V hV
      rw [inner_sub_left, Penalty.sum_sub] at hb'
      rw [offer, offer, d, QDegree.d_scalar, QDegree.d_scalar]
      cash only [hb']
    have hi : offer (R.dUp m y) b.f q U ≤ (R.dUp m y).pressure s q := by
      rw [offer_eq, show q.mass = b.reward.mass from Penalty.mass_push ..]
      exact Degree.le_pressure _ hU s q
    have eq : offer (R.dUp m y) b.f q (R.lift m A) = offer (R.d y) b.f b.reward A := by
      simp only [offer, h.value m y hA, q, Penalty.push_sum, ← map_inf (R.lift m), h.len]
    rw [inner_sub_left, Penalty.sum_sub]
    dsimp only [ask]
    rw [← eq, offer, dUp, QDegree.d_scalar] at low
    rw [offer, dUp, QDegree.d_scalar] at hi
    dsimp only [q,s,dUp] at low hi ⊢
    cash only [low,hi]
  der := (hb.der.prod (hν _)).push _ (drift_lift m a y b.v)

lemma echo (p : Penalty R.low.L) (hp : ∀ U ∈ p, R.low.D.reg U)
    (c : ℝ → ℝ) (hc : Continuous c) :
    Echo (fun w => R.low.W w.1 (c w.2) p)
      (fun m w => (R.up m).W w.1 (c w.2) (p.push (R.lift m))) where
  cf := (h.pc p hp).comp (continuous_fst.prodMk (hc.comp continuous_snd))
  cg m := (h.pcUp m _ (h.regular m p hp)).comp (continuous_fst.prodMk (hc.comp continuous_snd))
  conv K hK := by
    obtain ⟨C,hC⟩ := h.horiz p hp
    have k : Continuous (fun p : ℝ × Duo ι => C * p.1 * ‖blur p.1 p.2‖^2) := by
      unfold blur; fun_prop
    have h0 : TendstoUniformlyOn (fun m w => C * t m * ‖blur (t m) w‖^2) (fun _ => 0) atTop K := by
      refine SFunc.uniform hK continuousOn_const fun w _ => ?_
      simpa [Function.comp_def] using (k.tendsto (0,w)).comp
        ((t_tendsto.comp tendsto_fst).prodMk_nhds
          ((tendsto_snd (f := atTop (α := ℕ))).mono_right (nhdsWithin_le_nhds (s := K))))
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 ε hε] with m hm w hw
    rw [dist_comm, Real.dist_eq]
    apply lt_of_le_of_lt (hC m w.1.1 _ _)
    simp only [dist_zero_left, Real.norm_eq_abs] at hm
    exact lt_of_le_of_lt (le_abs_self _) (hm w hw)

lemma term_tendsto {A B b} (hA : R.low.D.reg A) (hB : R.low.D.reg B)
    (hb : Valid a R.low.D (pile y) μ A b) (hν : ∀ u, ν.Derivable u)
    (N lo hi : ℝ) :
    Tendsto
      (fun m => term (R.up m).W a (high m y) (push μ ν m)
        N (R.lift m A) (R.lift m B) lo hi (R.ask y m b))
      atTop
      (𝓝 (term R.low.W a (pile y) μ N A B lo hi b)) := by
  have δ (z : ℝ) := h.echo (charge N A B z)
    (by simp [charge, hA,hB]) (N+·) (by fun_prop)
  have ed :
      Echo (delta R.low.W N A B lo hi)
        (fun m => delta (R.up m).W N (R.lift m A) (R.lift m B) lo hi) := by
    simpa only [charge, Penalty.add_push, Penalty.one_push] using! (δ lo).sub (δ hi)
  apply Tendsto.sub
  · refine Tendsto.add (Tendsto.add (Tendsto.mul tendsto_const_nhds (ed.mean μ ν)) ?_)
      (ed.der y b.v hb.der hν)
    simp only [ask, Penalty.push_sum]
    refine Penalty.tendsto_sum _ fun S hS => ?_
    have hq : R.low.D.reg (clamp A B S) :=
      R.low.D.reg_sup hA (R.low.D.reg_inf (hb.reg S hS) hB)
    have hd := h.echo (viaCharge N A B lo hi (clamp A B S))
      (by simp [viaCharge,hq,hA,hB]) (N+·) (by fun_prop)
    simpa [viaCharge,charge,clamp] using! (hd.sub (δ hi)).mean μ ν
  · apply Tendsto.mul tendsto_const_nhds
    exact add_zero b.cost ▸ (tendsto_const_nhds.add
      (tendsto_sub_nhds_zero_iff.mpr (h.vert y _ _ hb.reg)))

lemma boundary_tendsto (μ : Sampler (Dom ι)) (ν : Sampler (QCol ι)) (N : ℝ) :
    Tendsto (fun m => (push μ ν m).mean (boundary (R.up m).W N)) atTop
      (𝓝 (μ.mean (boundary R.low.W N))) := by
  have total (m) : total (R.up m).L = total R.low.L := by simpa using h.len m ⊤
  unfold boundary; simp only [SFunc.sub, SFunc.add, total]
  refine Tendsto.sub (Tendsto.add
    ((h.echo 0 (by simp) (· - N) (by fun_prop)).mean μ ν)
    ((h.echo 0 (by simp) (N + ·) (by fun_prop)).mean μ ν)) ?_
  simp [push,Sampler.push_mean,Sampler.prod_mean,takeOff]

omit h in
lemma trace_tendsto :
    Tendsto (fun m => (high m y).trace) atTop (𝓝 (pile y).trace) := by
  simp only [high,trace_pile]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp only [plus, norm_attach_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← pow_mul, show 4*2 = 6+2 from rfl, pow_add, ← mul_assoc, count_t]
  simpa using (t_tendsto.pow 2).mul_const (‖y i‖^2) |>.const_add (‖y i‖^2)

set_option backward.isDefEq.respectTransparency false in
/-- In the tilted biform term we can replace the enlarged term,
after averaging, by something converging to the desired term up to
arbitrarily small `ε`. -/
lemma payoff (μ : Sampler (Dom ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν : Sampler (QCol ι)) (_ : ∀ u, ν.Derivable u)
      (g : ℕ → ℝ) (g₀ : ℝ),
      Tendsto g atTop (𝓝 g₀) ∧
      (μ.mean fun w => R.low.e (rankOne w.1) (pile y)) - ε ≤ g₀ ∧
      (∀ m, g m ≤ (push μ ν m).mean fun w =>
        (R.up m).e (rankOne w.1) (high m y)) := by
  obtain ⟨ρ,c,h0,hh⟩ := h.raw y
  obtain ⟨ν,supp,der⟩ := Sampler.exists_derivable
    (show {u | |ρ (-u)| ≤ ε} ∈ 𝓝 (0 : QCol ι) from
      ((c.comp' continuous_neg).abs.tendsto 0).eventually (ge_mem_nhds (by simpa [h0])))
  let f (s : ℝ) (p : Duo ι) :=
    R.low.e (rankOne p.1.1) (pile y) +
    s ^ 6 * R.low.e (rankOne (blur s p)) (pile y) -
    ρ (p.1.1 - blur s p)
  have cf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry blur
    simp only [← LinearMap.flip_apply R.low.e]
    fun_prop
  refine ⟨ν,der,_,_,(((μ.prod ν).continuous cf).tendsto 0).comp t_tendsto,?_,?_⟩
  · have k := ν.abs_mean_le (f := fun u => ρ (-u)) (fun u hu => supp hu)
    simp [Sampler.prod_mean, f, blur, SFunc.sub]
    cash only [k]
  · intro m
    rw [push, Sampler.push_mean]
    refine (μ.prod ν).mean_mono
      ((cf.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (Continuous.continuousOn ?_) (fun p _ => hh ..)
    simp only [← LinearMap.flip_apply (R.up m).e]
    exact (LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_rankOne.comp (continuous_takeOff m).fst)

lemma path (m : ℕ) {I : Type} [Fintype I] {A B : I → R.low.L}
    (hp : CutPath R.low.D A B) :
    CutPath (R.up m).D (R.lift m ∘ A) (R.lift m ∘ B) where
  regA i := h.reg m (hp.regA i)
  regB i := h.reg m (hp.regB i)
  le i := OrderHomClass.mono _ (hp.le i)
  tele g := by simpa [Function.comp_def] using hp.tele (g ∘ R.lift m)

/-- Dual upgrade from a sound ramp. -/
public theorem upgrade : R.low.dual a where
  small {Y} hY μ {I _ A B} hp {J _ N lo hi} hg b hb := by
    obtain ⟨y,rfl⟩ : ∃ y : ι → QCol ι, Y = pile y := exists_sum_rankOne hY
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ν,hν,g,g₀,hg₀,hpay,hgᵤ⟩ := h.payoff y μ hε
    rw [← sub_le_iff_le_add, add_sub_right_comm]
    apply le_trans (add_le_add_left hpay _)
    refine le_of_tendsto_of_tendsto'
      (hg₀.add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        h.term_tendsto y (hp.regA i) (hp.regB i) (hb i j) hν N (lo j) (hi j)))
      (((trace_tendsto y).const_mul a).mul (h.boundary_tendsto μ ν N))
      (fun m => ?_)
    exact (add_le_add_left (hgᵤ m) _).trans
      ((h.dual m).small (high_nonneg m y) _ (h.path m hp) hg _
        (fun i j => h.valid y m (hp.regA i) (hb i j) hν))

end Sound
end Ramp

end OAI.NumberTheory.BSD.C11.Surge
