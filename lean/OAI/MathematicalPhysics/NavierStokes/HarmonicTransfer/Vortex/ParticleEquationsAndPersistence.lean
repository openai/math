module

public import OAI.Analysis.AsymptoticField.Stress.Drift
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.Analysis.AsymptoticField.Flow.Regularity
public import OAI.Analysis.AsymptoticField.Flow.Param
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Stress.Bounds

/-!
# Particle equations and persistence

On each slice (fixed stress), the tangent and weight are
transported. So too is the vorticity where the weight vanishes.
Along a stable trajectory the state being nonzero persists, and
then the flow has determinant one.

At zero stress, vorticity is transported everywhere; and by
varying the stress we can carry seeds as well. We verify the
`Passage` guarantees (`Evolving.passage`); and propagate circle
geometry (`Passage.frame`).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Vortex

open Set Analysis.AsymptoticField Material Function Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-! ## Slice equations -/

structure Drift (I : Set 𝓡) (f : 𝓡 → Raw)
    (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (τ : 𝓡 → 𝓡) : Prop
    extends Raw.Rides I f u where
  ord : I.OrdConnected
  vel : RegularOn (uncurry u) (I ×ˢ univ)
  solenoidal : ∀ s ∈ I, ∀ x, f s x ≠ 0 → cdiv univ (u s) x = 0
  curl : ∀ s ∈ I, ∀ x, τ s = 0 ∨ (f s).a x = 0 →
    moves s (u s) (fun t => (f t).ω) x

def wind (L : Vortex) (H : 𝓡 × 𝓡 → AsymptoticVector3 → AsymptoticVector3) (p : 𝓡 × 𝓡) :=
  (L p).vel (H p) 1

section

variable [NearlyInternal.ColKernelTheory]
  {B H τ L} (h : Evolving B H τ L)
include h

theorem Evolving.reg_wind : RegularOn (uncurry (L.wind H)) (B ×ˢ univ) :=
  h.ambient.add ((RegularOn.const 1).smul h.reg_b)

theorem Evolving.div_wind_eq {p} (hp : p ∈ B) (x) :
    cdiv univ (L.wind H p) x = cdiv univ (H p) x := by
  have ra : RegularAt (H p) x := (h.ambient.holdLeft hp).regAt univ_mem
  have rb : RegularAt (L.b p) x := (h.reg_b.holdLeft hp).regAt univ_mem
  refine (ra.cdiv_add ((RegularAt.const (1 : 𝓡)).smul rb)).trans ?_
  rw [cdiv_smul_post, h.cdiv_b hp, Pi.zero_apply, smul_zero, add_zero]

omit [NearlyInternal.ColKernelTheory] in
private theorem curl_force {p x} (hp : p ∈ B) (ha : (L p).a x = 0) :
    ccurl univ (L p).force x = 0 := by
  obtain ⟨_, hr, safe⟩ := h.safe
  obtain ⟨u, reg, eq⟩ := Raw.Proof.factor_force h.isOpen h.reg hr safe
  have r : RegularAt (L p).a x := ((h.reg.holdLeft hp).regAt univ_mem).snd.snd
  have s : RegularAt (fun y => u (p, y)) x := (reg.holdLeft hp).regAt univ_mem
  rw [funext (eq _ hp), curl_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [sq]
  rw [(r.mul r).cdr.dirDerivWithin_smul s.cdr, r.cdr.dirDerivWithin_mul r.cdr]
  simp [ha]

theorem Evolving.drift {I : Set 𝓡} (ho : IsOpen I) (hi : I.OrdConnected)
    {σ} (hs : ∀ t ∈ I, (t, σ) ∈ B) :
    Drift I (fun t => L (t, σ)) (fun t => L.wind H (t, σ)) (fun t => τ (t, σ)) := by
  have m : I ×ˢ (univ : Set AsymptoticVector3) ⊆ {t | (t, σ) ∈ B} ×ˢ univ :=
    prod_mono hs Subset.rfl
  have fr : RegularOn (uncurry (fun t => L (t, σ))) (I ×ˢ univ) :=
    (Proof.restrictBase h.reg).mono m
  have vr : RegularOn (uncurry (fun t => L.wind H (t, σ))) (I ×ˢ univ) :=
    (Proof.restrictBase h.reg_wind).mono m
  have sol {p x} (hp : p ∈ B) (hx : L p x ≠ 0) :=
    (h.div_wind_eq hp x).trans (h.harmonic _ hp _ hx).1
  refine ⟨.shader ho fr (fun _ ht => h.shader _ (hs _ ht)), hi, vr,
    fun t ht _ => sol (hs t ht), ?_⟩
  intro t ht x hz
  have hp := hs t ht
  have rf : RegularAt (L (t, σ)).force x := (h.reg_force.holdLeft hp).regAt univ_mem
  have ru : RegularAt (L.wind H (t, σ)) x := (vr.holdLeft ht).regAt univ_mem
  have romega : RegularAt (uncurry (fun t => (L (t, σ)).ω)) (t, x) :=
    fr.fst.regAt ((ho.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  have e := (vort_iff ru romega (h.div _ hp _) ((RegularAt.const _).smul rf)).mp
    ((h.shader _ hp).vort x)
  have z : cdiv univ (L.wind H (t, σ)) x • (L (t, σ)).ω x = 0 := by
    by_cases hw : L (t, σ) x = 0
    · simp [Raw.ω, hw]
    · rw [sol hp hw, zero_smul]
  rw [rateTwo, ccurl_smul_post, z, add_zero] at e
  refine sub_eq_zero.mp (e.trans ?_)
  rcases hz with hz | hz
  · rw [hz, mul_zero, zero_smul]
  · rw [curl_force h hp hz, smul_zero]

end

/-! ## Transport on a slice -/

namespace Drift

variable {I : Set 𝓡} {f : 𝓡 → Raw} {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {τ : 𝓡 → 𝓡}
  (h : Drift I f u τ) {a b : 𝓡} (hab : uIcc a b ⊆ I) {x : AsymptoticVector3}

variable (hs : StableFlow u a b x)
include h hab hs

private theorem good : GoodFlow u a b x :=
  hs.good (h.vel.mono (prod_mono hab (Subset.refl _)))

private theorem weight_eq : (f b).a (cflow u a b x) = (f a).a x := by
  simpa only [cflow_self] using h.weight_traj hab (h.good hab hs).traj

private theorem chart :
    ∃ U, x ∈ U ∧ CFlowChart u (cflow u a) (uIcc a b) U := by
  have v := h.vel.mono (prod_mono hab (Subset.refl _))
  have r := RegOn.flowRegularity h.vel h.ord
  have ha := hab left_mem_uIcc
  let U := (fun y => (a, b, y)) ⁻¹' stableDom u I
  have ho : IsOpen U :=
    (r.isOpen h.isOpen).preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have s {y} (hy : y ∈ U) : StableFlow u a b y := hy.2.2
  refine ⟨U, ⟨ha, hab right_mem_uIcc, hs⟩, RegOn.chart v ?_ ho ?_⟩
  · exact r.reg.comp (.prod (.const a) .id)
      (fun _ hp => ⟨ha, hab hp.1, (s hp.2).left hp.1⟩)
  · exact fun _ hy => ((s hy).good v).traj.deriv

private theorem push {W : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (r : RegularOn (uncurry W) (I ×ˢ univ))
    (m : ∀ t ∈ uIcc a b, moves t (u t) W (cflow u a t x)) :
    W b (cflow u a b x) = dirDerivWithin univ (W a x) (cflow u a b) x := by
  obtain ⟨_, hx, hc⟩ := h.chart hab hs
  have j := hc.jacobian ordConnected_uIcc hx (W a x)
  have g := h.good hab hs
  obtain ⟨_, hl⟩ := hs.canonical g
  rw [dirDerivWithin_univ]
  refine hl.unique (CTraj.moves_traj g.traj h.isOpen hab r m) j ?_
  rw [show cflow u a a = id from funext fun _ => cflow_self]
  simp

private theorem tangent_eq :
    (f b).W (cflow u a b x) = dirDerivWithin univ ((f a).W x) (cflow u a b) x :=
  h.push hab hs (W := fun t => (f t).W) h.reg.snd.fst
    fun t ht => h.tangent t (hab ht) _

private theorem vort_eq (hw : (f a).a x = 0 ∨ ∀ t ∈ uIcc a b, τ t = 0) :
    (f b).ω (cflow u a b x) = dirDerivWithin univ ((f a).ω x) (cflow u a b) x := by
  refine h.push hab hs (W := fun t => (f t).ω) h.reg.fst
    fun t ht => h.curl t (hab ht) _ (hw.symm.imp (fun e => e t ht) ?_)
  intro ha
  exact (h.weight_eq (h.ord.uIcc_subset (hab left_mem_uIcc) (hab ht))
    (hs.left ht)).trans ha

omit h hab hs in
private theorem dirDerivWithin_inj {g : AsymptoticVector3 → AsymptoticVector3}
    (h : (jacobianWithin univ g x).det ≠ 0)
    {d : AsymptoticVector3} (hz : dirDerivWithin univ d g x = 0) : d = 0 := by
  apply (bijective_fderiv_of_det h).1
  rw [map_zero, ← dirDerivWithin_univ, hz]

private theorem nonzero_of_regular (hw : f a x ≠ 0)
    (hd : (jacobianWithin univ (cflow u a b) x).det ≠ 0) :
    f b (cflow u a b x) ≠ 0 := by
  intro hz
  have ha := (h.weight_eq hab hs).symm.trans (congrArg (fun v => v.2.2) hz)
  have hW := (h.tangent_eq hab hs).symm.trans (congrArg (fun v => v.2.1) hz)
  have hv := (h.vort_eq hab hs (.inl ha)).symm.trans (congrArg Prod.fst hz)
  exact hw (Prod.ext (dirDerivWithin_inj hd hv) (Prod.ext (dirDerivWithin_inj hd hW) ha))

/-- The determinant equation runs even along a hypothetical loss of rank.
Where the determinant isn't zero, transport of a nonzero state guarantees
current velocity still solenoidal. So the derivative vanishes everywhere. -/
private theorem det (hw : f a x ≠ 0) :
    (jacobianWithin univ (cflow u a b) x).det = 1 := by
  obtain ⟨_, hx, hc⟩ := h.chart hab hs
  refine (hc.det_eq_of ordConnected_uIcc hx ?_ left_mem_uIcc right_mem_uIcc).trans ?_
  · exact fun t ht hn => h.solenoidal t (hab ht) _
      (h.nonzero_of_regular (h.ord.uIcc_subset (hab left_mem_uIcc) (hab ht))
        (hs.left ht) hw hn)
  · rw [show cflow u a a = id from funext fun _ => cflow_self, jacobianWithin_id, Matrix.det_one]

private theorem nonzero (hw : f a x ≠ 0) : f b (cflow u a b x) ≠ 0 :=
  h.nonzero_of_regular hab hs hw (by rw [h.det hab hs hw]; exact one_ne_zero)

private theorem spark (hw : (f a).a x ≠ 0 ∨ (f a).ω x ≠ 0) :
    (f b).a (cflow u a b x) ≠ 0 ∨ (f b).ω (cflow u a b x) ≠ 0 := by
  rw [h.weight_eq hab hs]
  by_cases ha : (f a).a x = 0
  · right
    have hv := hw.resolve_left (not_not_intro ha)
    have hz := h.det hab hs (fun e => hv (congrArg Prod.fst e))
    rw [h.vort_eq hab hs (.inl ha)]
    exact fun e => hv (dirDerivWithin_inj (by rw [hz]; exact one_ne_zero) e)
  exact .inl ha

end Drift

/-! ## Seed propagation -/

section
variable [NearlyInternal.ColKernelTheory]
  {B H τ L} (h : Evolving B H τ L)
include h

variable
  {I : Set 𝓡} (hi : I.OrdConnected) (ho : IsOpen I)
  (box : ∃ S ∈ 𝓝 0, I ×ˢ S ⊆ B)
include hi ho box

local notation "air" => fun t => H (t, 0)

private theorem persists_support {s t x}
    (hab : uIcc s t ⊆ I)
    (st : StableFlow (L.current air) s t x) (hx : L.Seed s x) :
    L.Seed t (L.sail air s t x) ∧
      (L.Spark s x → L.Spark t (L.sail air s t x)) ∧
      (jacobianWithin univ (L.sail air s t) x).det = 1 := by
  by_cases e : s = t
  · subst t
    have e : L.sail air s s = id := funext fun _ => cflow_self
    simpa [e, jacobianWithin_id] using hx
  obtain ⟨S₀, h₀, sub⟩ := box
  obtain ⟨S, hS, op, hz⟩ := mem_nhds_iff.mp h₀
  let w : ParamODE 𝓡 AsymptoticVector3 := {
    S := S
    star := .of_isOpen op
    unique := op.uniqueDiffOn
    a := s
    b := t
    ne := e
    v := fun σ r => L.wind H (r, σ)
    reg := h.reg_wind.comp (f := fun q : 𝓡 × 𝓡 × AsymptoticVector3 => ((q.1, q.2.1), q.2.2))
      ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
      (fun _ hp => ⟨sub ⟨hab hp.1, hS hp.2.1⟩, trivial⟩) }
  have dom : (0, x) ∈ w.dom := ⟨hz, st⟩
  have nb := w.dom_nhds dom
  have ow : IsOpen w.S := op
  rw [(ow.prod isOpen_univ).nhdsWithin_eq ⟨dom.1, trivial⟩] at nb
  have r := w.endpoint_reg.regAt nb
  have c : Tendsto (fun z => (z.1, w.endpoint z)) (𝓝 (0, x)) (𝓝 (0, L.sail air s t x)) :=
    continuousAt_id.fst.prodMk r.diff.continuousAt
  have d {σ} (hσ : σ ∈ S) := h.drift ho hi (σ := σ)
    (fun _ hr => sub ⟨hr, hS hσ⟩)
  have n := eventually_mem_set.mpr nb
  refine ⟨c.frequently (hx.mp (n.mono fun _ hz => (d hz.1).nonzero hab hz.2)),
    fun hw => c.frequently (hw.mp (n.mono fun _ hz => (d hz.1).spark hab hz.2)), ?_⟩
  have dc := (spatial_jacobianWithin (W := curry w.endpoint) r).det.diff.continuousAt
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (hx.mp (n.mono fun _ hz => (d hz.1).det hab hz.2)) dc

theorem Evolving.passage {A} (ht : ∀ s ∈ I, τ (s, 0) = 0)
    (hc : L.Carries A air I) :
    L.Passage air I := by
  have mem (s) (hs : s ∈ I) : (s, 0) ∈ B := by
    obtain ⟨_, hs', hm⟩ := box
    exact hm ⟨hs, mem_of_mem_nhds hs'⟩
  have d := h.drift ho hi mem
  have r : RegularOn (uncurry (L.current air)) (I ×ˢ univ) := d.vel
  have st {s t x} (a : s ∈ I) (b : t ∈ I) (hx : L.Seed s x) :
      StableFlow (L.current air) s t x := by
    obtain ⟨y, tr, e, hl⟩ := hc (hi.uIcc_subset a b) hx
    exact ⟨y, tr, e, A, hl⟩
  have gd {s t x} (a : s ∈ I) (b : t ∈ I) (hx : L.Seed s x) :=
    (st a b hx).good (r.mono (prod_mono (hi.uIcc_subset a b) (Subset.refl _)))
  have pers {s t x} (a : s ∈ I) (b : t ∈ I) (hx : L.Seed s x) :=
    persists_support h hi ho box (hi.uIcc_subset a b) (st a b hx) hx
  have hr := RegOn.flowRegularity r hi
  have dom {s t x} (a : s ∈ I) (b : t ∈ I) (hx : L.Seed s x) :
      (s, t, x) ∈ stableDom (L.current air) I := ⟨a, b, st a b hx⟩
  refine ⟨hi, r, gd, ?_, ?_, ?_, ?_⟩
  · intro s t x a b hx
    have sub := hi.uIcc_subset a b
    have e := st a b hx
    obtain ⟨seed, spark, det⟩ := pers a b hx
    exact ⟨seed, spark, det, d.weight_eq sub e, d.tangent_eq sub e,
      d.vort_eq sub e (.inr fun _ hw => ht _ (sub hw))⟩
  · intro s t x a b hx
    have tr := (gd a b hx).traj
    rw [uIcc_comm] at tr
    exact ((gd b a (pers a b hx).1).eq tr rfl right_mem_uIcc).symm.trans cflow_self
  · exact fun a b hx => hr.speed ho (dom a b hx)
  · intro s a
    refine ⟨Prod.mk s ⁻¹' stableDom (L.current air) I,
      (hr.isOpen ho).preimage (continuous_const.prodMk continuous_id),
      fun _ hx => dom a hx.1 hx.2, ?_⟩
    exact hr.reg.comp (.prod (.const s) .id) fun _ => id

end

/-! ## Frame propagation

In particular the divergence-free constraint propagates by
volume preservation (Piola identity).
-/

open Matrix

private theorem cdiv_zero {W : AsymptoticVector3 → AsymptoticVector3} (r : Regular W)
    (h : ∀ x, W x ≠ 0 → cdiv univ W x = 0) (x : AsymptoticVector3) :
    cdiv univ W x = 0 := by
  by_contra hx
  have hz : W =ᶠ[𝓝 x] fun _ => 0 :=
    ((r.regAt univ_mem).cdiv.diff.continuousAt.eventually_ne hx).mono
      fun y hy => not_ne_iff.mp fun n => hy (h y n)
  rw [cdiv_congr hz, cdiv_const] at hx
  exact hx rfl

private theorem ring_weight {g : Raw} (r : Regular g) (hf : (Asymptotic.Raw.Frame g))
    {q : 𝓡 → AsymptoticVector3} (hq : Regular q)
      (d : ∀ t, dirDerivWithin univ 1 q t = g.W (q t)) (t) :
    g.a (q t) = g.a (q 0) := by
  have h : Regular g.a := r.snd.snd
  have m : Regular (fun s => g.a (q s)) := h.after hq
  refine (m.ni.mono (subset_univ _)).eq_of_deriv_zero fun s _ => ?_
  have e : dirDerivWithin univ 1 (fun s => g.a (q s)) s = 0 := by
    rw [(h.regAt univ_mem).cdr.dirDerivWithin_after (hq.regAt univ_mem).cdr, d, hf.along]
  rw [← e, dirDerivWithin_univ]
  exact (m.regAt univ_mem).diff.hasFDerivAt.hasDerivAt.hasDerivWithinAt

/-- Propagate a material frame with the flow. -/
theorem Passage.frame {L : Vortex} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I}
    (p : L.Passage v I) {s t} (hs : s ∈ I) (ht : t ∈ I)
    (rs : Regular (L.base s)) (rt : Regular (L.base t)) (hf : (Asymptotic.Raw.Frame (L.base s))) :
    (Asymptotic.Raw.Frame (L.base t)) := by
  let F := L.sail v t s
  have r : Regular (L.base t).W := rt.snd.fst
  have seeds {x} (hx : (L.base t).W x ≠ 0) : ∀ᶠ y in 𝓝 x, L.Seed t y :=
    ((r.regAt univ_mem).diff.continuousAt.eventually_ne hx).mono fun _ => seed_of_W
  refine { rings := ?_, div := ?_, along := ?_ }
  · intro x hx
    have a := (spark_of_a hx).seed
    have hn : (L.base s).a (F x) ≠ 0 := (p.arrival ht hs a).weight ▸ hx
    obtain ⟨q, hq, e, per, d⟩ := hf.rings _ hn
    have path u : L.Seed s (q u) :=
      (spark_of_a (by rw [ring_weight rs hf hq d u, e]; exact hn)).seed
    refine ⟨fun u => L.sail v s t (q u),
      ((p.travels hs).holdLeft ht).comp hq (fun u _ => path u), ?_, per.comp _, ?_⟩
    · dsimp
      rw [e]
      exact p.back ht hs a
    · intro u
      rw [(p.smooth hs ht (path u)).cdr.dirDerivWithin_after (hq.regAt univ_mem).cdr, d]
      exact (p.arrival hs ht (path u)).tangent.symm
  · apply cdiv_zero r
    intro x hx
    have hp : (L.base t).W =ᶠ[𝓝 x]
        fun y => (jacobianWithin univ F y).adjugate *ᵥ (L.base s).W (F y) := by
      refine (seeds hx).mono fun y hy => ?_
      have h := p.arrival ht hs hy
      dsimp only [F]
      rw [h.tangent, ← jacobianWithin_mulVec, mulVec_mulVec, adjugate_mul,
        h.det, one_smul, one_mulVec]
    have hr : RegularAt (L.base s).W (F x) := (rs.regAt univ_mem).snd.fst
    rw [cdiv_congr hp, cdiv_pull (p.smooth ht hs (seed_of_W hx)) hr, hf.div, mul_zero]
  · intro x
    by_cases hx : (L.base t).W x = 0
    · rw [hx, dirDerivWithin_zero_dir]
    have a := seed_of_W hx
    have ha : (L.base t).a =ᶠ[𝓝 x] fun y => (L.base s).a (F y) :=
      (seeds hx).mono fun _ hy => (p.arrival ht hs hy).weight.symm
    have hr : RegularAt (L.base s).a (F x) := (rs.regAt univ_mem).snd.snd
    rw [dirDerivWithin_congr_near ha, hr.cdr.dirDerivWithin_after (p.smooth ht hs a).cdr,
      ← (p.arrival ht hs a).tangent, hf.along]

end HarmonicTransfer.Vortex

end

end OAI.MathematicalPhysics.NavierStokes
