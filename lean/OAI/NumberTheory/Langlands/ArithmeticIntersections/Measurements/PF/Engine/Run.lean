module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Behind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Inputs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.StageForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
public import Mathlib.Order.Filter.Curry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Expand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.Leak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# From raw implementations to probes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Filter Mask Wide _root_.MeasureTheory

abbrev Index := ℕ × ℕ × ℕ
abbrev Index.band (z : Index) := Band.grow z.1
abbrev Index.k (z : Index) := z.2.1
abbrev Index.n (z : Index) := z.2.2

abbrev runs : Filter Index := atTop.curry (atTop.curry atTop)

variable {I J W L : Type} {K : GField}
variable {s : OC.Scale} {f : Oscillator.Frame s}
variable {N : Type} [Nontrivial N] [VerticalSystem]

variable [Finite L]

namespace Job

variable (j : Job I J W L K)

def normale (B : Samples N) (a : Apt N) (t : ℝ) :=
  listen B a (includeY K j.y) j.m t 0

def center [Fintype I] (B : Samples N) (a : Apt N) (δ : ℝ) :=
  listen B a (includeY K j.y) j.m j.t (fun i => -δ * j.o.d i) *
    B.score 0 id (fun l => -δ * j.o.levy l)

def measured (B : Samples N) (a : Apt N) :=
  B.mix fun q => j.normale B a (j.γ q)

end Job

namespace Plan

variable (p : Plan I J W L K)
variable (X : Framed f N) (a : Apt N)
variable [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W]

def billUnit (f : Oscillator.Frame s) (z : Index) :=
  p.unitFee z.band f.m z.n

def implementation (x : Node K) (z : Index) :=
  p.raw X a z.band z.k z.n x


private def receive {q} (i : X.sample q) (t : ℝ) (g : I → Plane → ℝ) :=
  sense (X.samples.loc q i) a (p.tape.map (X.embed K q i)).y (fun j => t • p.m.w j) g

namespace Valid
variable {p} (hp : p.Valid)
include hp

variable {q : Nat.Primes}

section
omit [Nonempty J] [Fintype W] [Nonempty W]

private lemma record (i : X.sample q) (t g) :
    (X.samples.loc q i).D.record 0 id ≤ p.receive X a i t g := by
  apply le_sup_of_le_left
  obtain ⟨j,hj⟩ := hp.model.zero_mem
  exact le_iSup_of_le j (by simp [hj])

private lemma record_mul (i : X.sample q) (t g) :
    (p.receive X a i t g).val * (X.samples.loc q i).D.score 0 id 0 =
      (p.receive X a i t g).val := by
  exact (State.val_sup _ _).symm.trans
    (congrArg State.val (sup_eq_left.mpr (hp.record X a i t g)))

lemma center_zero :
    p.center X.samples a 0 = p.normale X.samples a p.t := by
  simp only [Job.center,neg_zero,zero_mul]
  funext q i
  exact hp.record_mul X a i p.t (p.profile p.t 0)

end

variable [TestAPI]

omit [Nonempty J] in
private lemma behind_receive (i : X.sample q)
    {g h} (hg : ∀ j, IsDepth (g j)) (hh : ∀ j, IsDepth (h j))
    {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (loss : p.loss t g h ≤ ENNReal.ofReal e) :
    Behind (p.receive X a i t g).val (p.receive X a i t h).val e :=
  (Probe.gap_le_ofReal_iff he).mp
    ((sense_gap hp.model _ _ _ ht hh hg).trans loss)

private lemma behind_upper (i : X.sample q)
    {B t d} (ht : 0 ≤ t) (hv : (p.stage B t 0 d).Valid)
    {e} (he : 0 ≤ e)
    (hl : p.loss t (p.stage B t 0 d).trunc (p.profile t 0) ≤ ENNReal.ofReal e) :
    Behind ((p.stage B t 0 d).target (p.tape.map (X.embed K q i)) a (X.samples.loc q i) 0)
      (p.normale X.samples a t q i) e := by
  change Behind ((p.receive X a i t _).val * (X.samples.loc q i).D.score 0 id 0)
    (p.receive X a i t (p.profile t 0)).val _
  rw [hp.record_mul X a]
  exact hp.behind_receive X a i hv.trunc_lsc (fun _ => p.m.isDepth _ _ _) ht he hl

private lemma behind_drift (i : X.sample q) :
    Behind (p.center X.samples a p.δ q i)
      ((p.receive X a i p.t p.midProfile).val * (X.samples.loc q i).D.score 0 id p.ticket)
      (∑ j, p.drift j) := by
  have h j : -p.δ * p.o.d j ≤ p.t * p.η j := by
    linarith [hp.offset j,hp.b_pos j,hp.collar j]
  refine Behind.mul ?_ _
  refine le_trans (listen_contact X.samples a (includeY K p.y) hp.model hp.t_pos p.shift
    _ hp.gap h q i) (Probe.shift_mono le_rfl (EReal.coe_le_coe ?_))
  apply Finset.sum_le_sum
  intro j _
  rw [shift, show -p.δ * p.o.d j - -p.δ * p.θ j = p.δ * (p.θ j - p.o.d j) by ring]
  have eq (x : ℝ) : (p.δ * x)⁺ = p.δ * x⁺ := by simp [posPart,mul_max_of_nonneg _ _ hp.δ_pos.le]
  rw [eq, mul_assoc, mul_comm ((p.θ j - p.o.d j)⁺)]
  exact mul_le_mul_of_nonneg_left (hp.contact j) hp.δ_pos.le


variable [Mask.API]

lemma mid_step [PressureLemma] (hq : q ∈ p.o.good) (i : X.sample q) {ε} (he : 0 < ε) :
    ∀ᶠ z in runs,
      Behind (p.center X.samples a p.δ q i)
        (p.implementation X a .mid z q i)
        (-(p.t * p.billUnit f z) + ((∑ j, p.drift j) + ∑ j, p.charge j) + ε) := by
  let σ := X.embed K q i
  let c := X.samples.loc q i
  have ee := half_pos he
  refine eventually_curry_iff.mpr ?_
  filter_upwards [hp.mid_loss.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr ee))] with N hN
  let B := Band.grow N
  have hv := hp.mid_valid B
  have gm := API.guarantee hv (hp.tape_mid B σ hq) a
  refine eventually_curry_iff.mpr ?_
  filter_upwards [gm.penalty (hp.reserve_mid B σ hq) _ ee,
    PressureLemma.pressure hp B a q σ c] with k h pen
  filter_upwards [h] with n hk
  have h₁ : Behind ((p.receive X a i p.t p.midProfile).val * c.D.score 0 id p.ticket)
      ((p.mid B).target (p.tape.map σ) a c p.ticket) (ε/2) :=
    (hp.behind_receive X a i (fun _ => p.m.isDepth _ _ _) hv.trunc_lsc hp.t_pos.le ee.le hN).mul _

  have h₂ : Behind ((p.mid B).target (p.tape.map σ) a c p.ticket)
      (p.implementation X a .mid (N,k,n) q i)
      (-(p.mid B).fee f.m n + ε/2 + ∑ j, p.charge j) :=
    hk c p.ticket _ pen.1 _ pen.2
  refine ((hp.behind_drift X a i).trans (h₁.trans h₂)).mono ?_
  rw [mid, p.fee_flat _ hp.t_pos.le,
    show p.billUnit f (N,k,n) = p.unitFee B f.m n by rfl]
  linarith

lemma left_step (hq : q ∈ p.o.good) (i : X.sample q) {ε} (he : 0 < ε) :
    ∀ᶠ z in runs,
      Behind (p.implementation X a .left z q i)
        (p.center X.samples a 0 q i)
        (p.t * p.billUnit f z + (∑ j, p.leak j) + ε) := by
  rw [hp.center_zero X a]
  let σ := X.embed K q i
  let c := X.samples.loc q i
  have ee := half_pos he
  refine eventually_curry_iff.mpr ?_
  filter_upwards [hp.left_loss.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr ee)),
    ((tendsto_const_nhds (x := 4 * p.C)).div_atTop Band.grow_far).eventually
      (ge_mem_nhds hp.e_pos)] with N hN hfar
  let B := Band.grow N
  have hv := hp.left_valid B
  have gm := API.guarantee hv (hp.tape_left B σ hq) a
  refine eventually_curry_iff.mpr ?_
  filter_upwards [gm.approx _ ee] with k h
  filter_upwards [h] with n hk
  have h₁ : Behind (p.implementation X a .left (N,k,n) q i)
      ((p.left B).target (p.tape.map σ) a c 0)
      ((p.left B).fee f.m n + ε/2) := (hk c 0).1
  refine (h₁.trans (hp.behind_upper X a i hp.t_pos.le hv ee.le hN)).mono ?_
  rw [show p.billUnit f (N,k,n) = p.unitFee B f.m n by rfl]
  linarith [hp.fee_left B hfar f.m n]


lemma measure_step [ZeroLemma] (hq : q ∈ p.r.E) {ε} (he : 0 < ε) :
    ∀ᶠ z in runs, ∀ i,
      Behind (p.implementation X a (.meas q) z q i) (p.measured X.samples a q i)
        (p.γ q * p.billUnit f z + ε) := by
  rcases (hp.γ_nonneg q hq).eq_or_lt with hg | hg
  · refine Eventually.of_forall fun z i => Behind.of_le ?_ (by simpa [← hg] using he.le)
    refine (ZeroLemma.raw_zero hp X a q i hg.symm z.band z.k z.n).trans ?_
    exact hp.record X a i _ _
  have ee := half_pos he
  refine eventually_curry_iff.mpr ?_
  filter_upwards [(hp.base_loss hg).eventually
    (ge_mem_nhds (ENNReal.ofReal_pos.mpr ee))] with N hN
  let B := Band.grow N
  let cfg := p.base B (p.γ q)
  have hv : cfg.Valid := hp.base_valid B hg
  -- Common steps and spans across all embeddings
  have unif : ∀ᶠ z in atTop.curry atTop,
      ∀ (σ : K →+* QpBar q) (c : LocalScene q _),
        Behind (cfg.raw (p.tape.map σ) a c z.1 z.2 0 0)
          (cfg.target (p.tape.map σ) a c 0) (cfg.fee c.frame.m z.2 + ε/2) := by
    refine eventually_all.mpr fun σ => eventually_curry_iff.mpr ?_
    have gm := API.guarantee hv (hp.tape_measure B σ hq hg) a
    filter_upwards [gm.approx _ ee] with k h
    filter_upwards [h] with n hk
    exact fun c => (hk c 0).1

  filter_upwards [unif] with z hz
  intro i
  let c := X.samples.loc q i
  let σ := X.embed K q i
  have h₁ : Behind (p.implementation X a (.meas q) (N,z) q i)
      (cfg.target (p.tape.map σ) a c 0) (cfg.fee f.m z.2 + ε/2) := hz σ c
  refine (h₁.trans (hp.behind_upper X a i hg.le hv ee.le hN)).mono ?_
  rw [show p.billUnit f (N,z) = p.unitFee B f.m z.2 by rfl]
  unfold cfg
  rw [p.fee_base _ hg.le]
  linarith

end Valid
end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
