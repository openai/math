module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ramping

Also defines power norm bookkeeping for a grid: see `Fund`, `Paid`, `Ramping`.

Multiply fields by a cutoff rising during the target window of the
last cycle. This preserves the final reset and annihilates the initial
data. Its commutator with the cycle operator is local even in presence
of the delayed signals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Short.Cycle PDE Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ
open scoped Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Pair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Mat4 × High.Lower E

section Algebra
variable [FiniteDimensional ℝ E]

private def adv : X →L[ℝ] Jet1 E →L[ℝ] E :=
  bundle₂ (fun z j => ∑ i, z i • j.2 i)
    (by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum])
    (by intros; simp only [Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib])
    (by
      intro z c j
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm (z i) c _)

private def bump : X →L[ℝ] Jet1 E →L[ℝ] Jet1 E :=
  bundle₂ (fun z j => (0, fun i => z i • j.1))
    (fun z w _ => Prod.ext (zero_add _).symm (funext fun i => add_smul (z i) (w i) _))
    (fun z c _ => Prod.ext (smul_zero c).symm (funext fun i => mul_smul c (z i) _))
    (fun z j k => Prod.ext (zero_add _).symm (funext fun i => smul_add (z i) j.1 k.1))
    (fun z c _ => Prod.ext (smul_zero c).symm (funext fun i => smul_comm (z i) c _))

private def impulse (d : X × Hess ℝ) (c : Pair E) : High.Lower E :=
  (2 : ℝ) • adv (c.1 *ᵥ d.1) + boxJetL ℝ c.1 d.2 • ContinuousLinearMap.fst ℝ _ _
    - c.2.comp (bump d.1)

private lemma braid {G : Type} [AddCommGroup G] (a b c d e f : G) :
    (a + b) + (c + d) - (e + f) = a+c-e + (b+d-f) := by abel

open ContinuousLinearMap in
private def impulseL : (X × Hess ℝ) →L[ℝ] Pair E →L[ℝ] High.Lower E := by
  refine bundle₂ impulse ?_ ?_ ?_ ?_
  · intros
    simp only [impulse, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, map_add,
      comp_add, add_smul, smul_add]
    exact braid ..
  · intros
    simp only [impulse, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, map_smul,
      comp_smul, smul_sub, smul_add, smul_assoc]
    rw [smul_comm (2:ℝ)]
  · intros
    simp only [impulse, Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, map_add,
      add_apply, add_comp, add_smul, smul_add]
    exact braid ..
  · intros
    simp only [impulse, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, map_smul,
      smul_apply, smul_comp, smul_sub, smul_add, smul_assoc]
    rw [smul_comm (2:ℝ)]

namespace Grid

variable (s : Grid)

def ramp (x : X) : ℝ :=
  Real.smoothTransition ((x 0 - s.o/4) / (s.o/4))

variable (E)

def hammer (x : X) : Pair E →L[ℝ] High.Lower E :=
  impulseL (grad s.ramp x, grad (grad s.ramp) x)

variable {E}

@[expose] def drift (c : X → Pair E) (x : X) : High.Lower E :=
  s.hammer E x (c x)

@[expose] def kick (c : X → Pair E) (u : X → E) (x : X) : E :=
  s.drift c x (j1 u x)

lemma ramp_cd : ContDiff ℝ ∞ s.ramp :=
  Real.smoothTransition.contDiff.comp (((contDiff_apply ℝ ℝ 0).sub contDiff_const).div_const _)

lemma ramp_reg : Regular s.I s.ramp :=
  ⟨fun _ _ _ _ => rfl, s.ramp_cd.contDiffOn⟩

variable (E) in
lemma hammer_reg : Regular s.I (s.hammer E) := by
  have d := s.ramp_reg.grad s.open_I
  exact (d.prodMk (d.grad s.open_I)).clm (F := Pair E →L[ℝ] High.Lower E) impulseL

variable {x : X} {c c' : X → Pair E} {u w : X → E}

lemma drift_reg (r : Regular s.I c) : Regular s.I (s.drift c) :=
  reg_app (s.hammer_reg E) r

lemma kick_reg (r : Regular s.I c) (ru : Regular s.I u) : Regular s.I (s.kick c u) :=
  reg_app (s.drift_reg r) (reg_jet s.open_I ru)

namespace Ok

variable {s} (v : s.Ok)
include v

lemma ramp₀ (ht : x 0 < s.o/4) : s.ramp =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [((continuous_apply 0).tendsto x).eventually (gt_mem_nhds ht)] with y h
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by rarith [v.o]))

lemma ramp₁ (ht : s.o/2 < x 0) : s.ramp =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [((continuous_apply 0).tendsto x).eventually (lt_mem_nhds ht)] with y h
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (by rarith [v.o])).mpr (by rarith [h])

lemma kick_off (hx : x 0 ∉ Icc (s.o/4) (s.o/2)) :
    s.kick c u =ᶠ[𝓝 x] 0 := by
  have : ∃ a, s.ramp =ᶠ[𝓝 x] fun _ => a := by
    rcases lt_or_ge (x 0) (s.o/4) with h|h
    · exact ⟨_, v.ramp₀ h⟩
    · exact ⟨_, v.ramp₁ (lt_of_not_ge fun hf => hx ⟨h,hf⟩)⟩
  obtain ⟨a, ha⟩ := this
  have hr : grad s.ramp =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ha.eventually_nhds] with _ hy
    rw [grad_congr hy, grad_const]
  filter_upwards [hr, hr.eventually_nhds] with y hy he
  have z : s.hammer E y = 0 := by
    rw [hammer, grad_congr he, grad_const, hy]
    exact map_zero _
  rw [kick, drift, z]
  rfl

omit [FiniteDimensional ℝ E] in
lemma ramp_late (ht : s.o/2 < x 0) : s.ramp • u =ᶠ[𝓝 x] u := by
  filter_upwards [v.ramp₁ ht] with y hy
  rw [Pi.smul_apply', hy, one_smul]

section
omit [FiniteDimensional ℝ E]

lemma ramp_init (u : X → E) : state (s.ramp • u) 0 = 0 := by
  refine Eq.trans (state_congr ?_) (state_zero _)
  intro y
  filter_upwards [v.ramp₀ (x := tx 0 y) (by rw [tx_zero]; rarith [v.o])] with z hz
  rw [Pi.smul_apply', hz, zero_smul, Pi.zero_apply]

lemma ramp_reset (u : X → E) : s.reset (s.ramp • u) = s.reset u :=
  congrArg (cut s.χ) (state_congr (t := s.T) fun y =>
    v.ramp_late (by rw [tx_zero]; rarith [v.o, v.period]))
end

variable {m : ℕ} {P : ℝ} {L : Op E}

omit [FiniteDimensional ℝ E] in
private lemma ramp_signal (g : Good s.toSpec L m P) (ru : Regular s.I u) (hx : x ∈ slab s.I) :
    L.signal (s.ramp • u) x = s.ramp x • L.signal u x := by
  have late : ∀ y ∈ slab (Ioo s.o s.T), j1 (s.ramp • u) y = j1 u y :=
    fun _ hy => j1_congr (v.ramp_late (by rarith [hy.1, v.o]))
  rw [g.signal_eq v.toValid (s.ramp_reg.smul ru) ru
    ⟨v.T_pos.le, le_rfl⟩ (fun y hy _ => late y hy) hx (by rarith [hx.2, v.o])]
  rcases lt_or_ge (s.o/2) (x 0) with h|h
  · rw [(v.ramp₁ h).eq_of_nhds, one_smul]
  · rw [g.signal_start v.toValid ru hx (by rarith [h, v.o]), smul_zero]

omit v in
private lemma kick_eq :
    s.kick c u x =
      (2 : ℝ) • fderiv ℝ u x ((c x).1 *ᵥ grad s.ramp x) +
      wavePrincipal (c x).1 s.ramp x • u x -
      (c x).2 (bump (grad s.ramp x) (j1 u x)) := by
  have d : ContDiffAt ℝ 2 s.ramp x := s.ramp_cd.contDiffAt.of_le (by decide)
  rw [kick, drift, hammer, ← hess_grad d, ← sum_smul_grad]
  rfl

omit v in
private lemma ramp_jet (du : DifferentiableAt ℝ u x) :
    j1 (s.ramp • u) x =
      s.ramp x • j1 u x + bump (grad s.ramp x) (j1 u x) :=
  Prod.ext (add_zero _).symm (grad_smul (s.ramp_cd.differentiable (by simp) x) du)

lemma ramp_apply (g : Good s.toSpec L m P) (ru : Regular s.I u) :
    EqOn (L.apply (s.ramp • u))
      (s.kick (fun y => (L.a y, L.b y)) u + s.ramp • L.apply u) (slab s.I) := by
  intro x hx
  have d : ContDiffAt ℝ 2 u x := ru.cd (m := 2) s.open_I hx
  have pr := wavePrincipal_smul _ (g.symm x hx)
    (s.ramp_reg.cd (m := 2) s.open_I hx) d
  change wavePrincipal _ (s.ramp • u) x = _ at pr
  rw [L.apply_jet, Pi.add_apply, Pi.smul_apply', L.apply_jet,
    v.ramp_signal g ru hx, ramp_jet (d.differentiableAt (by decide)),
    pr, map_add, map_smul, smul_sub, smul_add, kick_eq]
  exact reorder ..
where
  reorder (a b c d e f : E) : a+b+c-(d+e+f) = b+c-e+(a-(d+f)) := by abel

end Ok

end Grid
end Algebra

namespace Grid
open SmoothBranching.Extensions
open MeasureTheory

/-! ## Power bookkeeping for the norm estimates -/

structure Fund (s : Grid) (h : ℝ) (m : ℕ) : Prop where
  ok : s.Ok
  tiny : Tiny h
  emb : Bill h emb 1
  pw : Bill h (2^m) 1
  vol : Bill h (Real.sqrt (volume.real s.J)) 1

/-- Regularity plus an integral bound on slices. -/
structure Paid (s : Grid) (h : ℝ) (m : ℕ) (u : X → E) (a : ℝ) : Prop where
  ok : s.Ok
  tiny : Tiny h
  reg : Regular s.I u
  le : full s.J m u ≤ fee h a

variable {s : Grid} {m k : ℕ} {h a b : ℝ} {u v : X → E}

lemma Ok.fund (v : s.Ok) (m : ℕ) : ∀ᶠ h in 𝓝[>] 0, s.Fund h m := by
  filter_upwards [tiny, bill emb_pos.le, bill (by positivity : (0:ℝ) ≤ 2^m),
    bill (Real.sqrt_nonneg (volume.real s.J))] with h t e p v₀
  exact ⟨v,t,e,p,v₀⟩

lemma Fund.lower (f : s.Fund h m) (hk : k ≤ m) : s.Fund h k :=
  ⟨f.ok, f.tiny, f.emb,
    f.pw.of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk), f.vol⟩

lemma Paid.pointwise (o : s.Ok) (t : Tiny h) (ru : Regular s.I u)
    (bd : ∀ x ∈ slab s.J, jnorm m u x ≤ fee h a) :
    s.Paid h m u a :=
  ⟨o, t, ru, full_le_bound ⟨_,o.zero_mem_J⟩ bd⟩

namespace Paid

variable (p : s.Paid h m u a)
include p

lemma cost : Bill h (full s.J m u) a := ⟨p.tiny, full_nonneg .., p.le⟩

lemma up (he : a ≤ b) : s.Paid h m u b :=
  { p with le := p.cost.pay he }

lemma lower (hk : k ≤ m) : s.Paid h k u a :=
  { p with le := (p.reg.full_mono p.ok.range hk).trans p.le }

lemma sup {M} (f : s.Fund h M) (hk : k+2 ≤ m) :
    ∀ x ∈ slab s.J, jnorm k u x ≤ fee h (1+a) :=
  fun _ hx => (p.reg.jnorm_le p.ok.range hx hk).trans (f.emb.mul p.cost).le

lemma sob {M} (f : s.Fund h M) {J} (hJ : J ⊆ slabReps s.J) :
    Sob J m u (fee h (1+a)) :=
  (p.ok.sob p.reg hJ m).mono (f.vol.mul p.cost).le

lemma add (q : s.Paid h m v b) : s.Paid h m (u+v) (max a b + 1) :=
  ⟨p.ok, p.tiny, p.reg.add q.reg, (p.reg.full_add q.reg p.ok.range m).trans
    (p.cost.add q.cost).le⟩

lemma sub (q : s.Paid h m v b) : s.Paid h m (u-v) (max a b + 1) :=
  ⟨p.ok, p.tiny, p.reg.sub q.reg, (p.reg.full_sub q.reg p.ok.range m).trans
    (p.cost.add q.cost).le⟩

lemma smul {c} (hc : Bill h c b) : s.Paid h m (c • u) (b+a) := by
  refine ⟨p.ok, p.tiny, p.reg.const_smul _, ?_⟩
  rw [p.reg.full_const_smul p.ok.range, abs_of_nonneg hc.nn]
  exact (hc.mul p.cost).le

lemma gradient (hk : k+1 ≤ m) : s.Paid h k (grad u) a :=
  ⟨p.ok, p.tiny, p.reg.grad s.open_I,
    (p.reg.full_grad p.ok.range k).trans (p.lower hk).le⟩

lemma spatial (hk : k+1 ≤ m) : s.Paid h k (gradSp u) a :=
  ⟨p.ok, p.tiny, p.reg.gradSp s.open_I,
    (p.reg.full_gradSp p.ok.range k).trans (p.lower hk).le⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {w : X → F}

lemma pair (q : s.Paid h m w b) : s.Paid h m (fun x => (u x, w x)) (max a b + 1) :=
  ⟨p.ok, p.tiny, p.reg.prodMk q.reg,
    (p.reg.full_prodMk q.reg p.ok.range m).trans (p.cost.add q.cost).le⟩

lemma jet (hk : k+1 ≤ m) : s.Paid h k (j1 u) (a+1) :=
  ((p.lower (by omega : k ≤ m)).pair (p.gradient hk)).up (by fee_arith)

lemma bilinear (q : s.Paid h m w b) (L : E →L[ℝ] F →L[ℝ] G) (hn : ‖L‖ ≤ 1)
    (f : s.Fund h m) (hm : 3 ≤ m) :
    s.Paid h m (fun x => L (u x) (w x)) (3+a+b) := by
  have l := f.tiny.one.of_le (norm_nonneg _) hn
  have two : Bill h 2 1 := ⟨f.tiny, by norm_num, f.tiny.fee_two⟩
  exact ⟨p.ok, p.tiny, p.reg.bilinear q.reg L,
    (p.reg.full_bilinear q.reg L p.ok.range hm).trans
      (((((l.mul f.pw).mul (two.mul f.emb)).mul p.cost).mul q.cost).pay (by rarith))⟩

omit p in
lemma app {A : X → F →L[ℝ] G} (r : s.Paid h m A a) (q : s.Paid h m w b)
    (f : s.Fund h m) (hm : 3 ≤ m) :
    s.Paid h m (fun x => A x (w x)) (3+a+b) :=
  r.bilinear q (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le f hm

omit p in
lemma mul {A : X → ℝ} (r : s.Paid h m A a) (q : s.Paid h m w b)
    (f : s.Fund h m) (hm : 3 ≤ m) :
    s.Paid h m (A • w) (3+a+b) :=
  r.bilinear q (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le f hm

end Paid

variable {x : X}

lemma nat_le_infty (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma jet_limit (cd : ContDiffAt ℝ ∞ u x) (hk : k+1 ≤ m) :
    jnorm k (j1 u) x ≤ jnorm m u x := by
  have d : ContDiffAt ℝ (k+1) u x := cd.of_le (by simp)
  unfold j1
  rw [jnorm_prodMk (cd.of_le (nat_le_infty _)) (d.grad le_rfl)]
  exact max_le (jnorm_mono (by omega)) ((jnorm_grad d).trans (jnorm_mono hk))

private lemma localized {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X → E →L[ℝ] F}
    (f : s.Fund h m) (hm : 4 ≤ m)
    (p : s.Paid h m A a)
    (q : s.Paid h (m-1) u b)
    (r : Sob s.target m u (fee h b)) :
    Sob s.target m (fun x => A x (u x)) (fee h (a+b+4)) := by
  have o := f.ok
  have t := f.tiny
  have tgt : s.target ⊆ slabReps s.J := o.target_cyl.trans o.cylinder_reps
  have pa := p.sob f tgt
  refine (r.scale_pair pa o.target_compact.measurableSet
    (t.fee_pos (1+(1+a))).le (t.fee_pos (1+(1+b))).le ?_).mono ?_
  · intro x hx
    have hj := o.target_slab hx
    have hi : x ∈ slab s.I := o.J_sub hj
    refine (jnorm_bilinear_tame (ContinuousLinearMap.id ℝ _) (p.reg.cd s.open_I hi)
      (q.reg.cd s.open_I hi) (show m ≤ 2 + (m-3) + 1 by omega)
      (p.sup f (by omega) x hj) (q.sup f (by omega) x hj)).trans ?_
    rw [mul_add, ← mul_assoc _ _ (jnorm m u x), ← mul_assoc _ _ (jnorm m A x)]
    have id := t.one.of_le (norm_nonneg _)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] F))
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (((id.mul f.pw).mul (t.rate _)).pay (by rarith))
        (jnorm_nonneg ..)
    · exact mul_le_mul_of_nonneg_right (((id.mul f.pw).mul (t.rate _)).pay (by rarith))
        (jnorm_nonneg ..)
  · exact (((t.rate _).mul (t.rate _)).add ((t.rate _).mul (t.rate _))).pay (by fee_arith)

variable [FiniteDimensional ℝ E]

variable (E) in
structure Ramping (s : Grid) (h : ℝ) (m : ℕ) : Prop extends s.Fund h m where
  ramp : s.Paid h m s.ramp 1
  hammer : ∀ x ∈ slab s.J, jnorm m (s.hammer E) x ≤ fee h 1

variable (E) in
lemma Ok.ramping (v : s.Ok) (m : ℕ) : ∀ᶠ h in 𝓝[>] 0, s.Ramping E h m := by
  obtain ⟨C, b⟩ := (s.hammer_reg E).bound v.range m
  filter_upwards [v.fund m, bill (full_nonneg s.J m s.ramp), absorb C zero_lt_one]
    with h f r t
  exact ⟨f, ⟨v, f.tiny, s.ramp_reg, r.le⟩, fun x hx => (b x hx).trans t⟩

lemma Ok.kick_foot {c : X → Pair E} (o : s.Ok)
    (hc : Sob s.target m (s.kick c u) b) : Sob s.foot m (s.kick c u) b :=
  hc.extend o.target_compact.measurableSet o.foot_compact.measurableSet
    (fun _ hx hn => o.kick_off fun ht => hn (o.target_foot hx ht))

namespace Ramping

variable (r : s.Ramping E h m)
include r

lemma lower (hk : k ≤ m) : s.Ramping E h k :=
  ⟨r.toFund.lower hk, r.ramp.lower hk, fun x hx => (jnorm_mono hk).trans (r.hammer x hx)⟩

variable {c : X → Pair E}

lemma pay_drift (hm : 3 ≤ m) (p : s.Paid h m c a) :
    s.Paid h m (s.drift c) (4+a) := by
  have z := Paid.pointwise r.ok r.tiny (s.hammer_reg E) r.hammer
  exact (z.app p r.toFund hm).up (by rarith)

lemma pay_kick (hm : 3 ≤ m) (p : s.Paid h m c a) (q : s.Paid h k u b) (hk : m+1 ≤ k) :
    s.Paid h m (s.kick c u) (a+b+8) :=
  ((r.pay_drift hm p).app (q.jet hk) r.toFund hm).up (by rarith)

lemma kick_rough (hm : 4 ≤ m) (p : s.Paid h m c a) (q : s.Paid h m u b)
    (hk : m+1 ≤ k) (z : Sob s.target k u (fee h b)) :
    Sob s.foot m (s.kick c u) (fee h (a+b+9)) := by
  have cd := r.ok.nice q.reg
  have js : Sob s.target m (j1 u) (fee h (b+1)) :=
    (z.dom r.ok.target_compact.measurableSet
      (fun x hx => jet_limit (cd x (r.ok.target_slab hx)) hk)).mono (r.tiny.mono (by rarith))
  have j := localized r.toFund hm (r.pay_drift (by omega) p)
    (q.jet (by omega : m-1+1 ≤ m)) js
  exact r.ok.kick_foot (j.mono (r.tiny.mono (by rarith)))

/-- If the solution is small one order down, and observed small through
the top order on the target, then it is small (top-order data) after
reset. This form is for the rough high-frequency argument. -/
lemma observe {P C loss : ℝ} {L : Op E} (hm : 4 ≤ m) (meq : m = k-1)
    (g : Good s.toSpec L k P) (out : Out s.toSpec L)
    (est : Estimates s.toSpec L k C loss) (hl : 0 ≤ loss)
    (ha : 0 ≤ a) (p : s.Paid h m (fun x => (L.a x, L.b x)) a)
    (q : s.Paid h m u b) (z : Sob s.target k u (fee h b))
    (f : s.Paid h m (L.apply u) b) :
    energy k (s.reset u) ≤ loss * fee h (a+b+10) := by
  have a₁ := r.kick_rough hm p q (by omega) z
  have a₂ := r.ramp.mul f r.toFund (by omega)
  have a₃ := a₂.sob r.toFund r.ok.foot_subset_slabReps
  have ms := r.ok.foot_compact.measurableSet
  have plus := a₁.add a₃ ms (r.ok.foot_nice (s.kick_reg p.reg q.reg))
    (r.ok.foot_nice a₂.reg)
  have app : Sob s.foot m (L.apply (s.ramp • u)) (fee h (a+b+10)) := by
    refine (plus.congr ms (fun x hx => (r.ok.ramp_apply g q.reg).eventuallyEq_of_mem ?_)).mono ?_
    · exact mem_of_superset (r.ok.J_nhds hx.1) (fun _ hy => r.ok.J_sub hy)
    · exact ((r.tiny.rate _).add (r.tiny.rate _)).pay (by fee_arith [ha])
  rw [← r.ok.ramp_reset u]
  refine (est.interior out _ (s.ramp_reg.smul q.reg) ?_).trans ?_
  · intro y _
    rw [r.ok.ramp_init]
    exact ⟨rfl, rfl⟩
  · rw [← meq]
    exact mul_le_mul_of_nonneg_left app.le hl

end Ramping

section Sharp
omit [FiniteDimensional ℝ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : X → E →L[ℝ] F}

lemma Sharp.lower (p : s.Sharp h a m u) (hk : k ≤ m) : s.Sharp h a k u :=
  fun i hi => p i (hi.trans hk)

lemma Sharp.up (p : s.Sharp h a m u) (t : Tiny h) (hab : a ≤ b) : s.Sharp h b m u :=
  fun i hi x hx => (p i hi x hx).trans (t.mono (by rarith [hab]))

lemma Sharp.pair {z : X → F}
    (p : s.Sharp h a m u) (q : s.Sharp h a m z)
    (cu : High.Nice (slab s.J) u) (cz : High.Nice (slab s.J) z) :
    s.Sharp h a m (fun x => (u x, z x)) := by
  intro i hi x hx
  rw [jnorm_prodMk ((cu _ hx).of_le (nat_le_infty _)) ((cz _ hx).of_le (nat_le_infty _))]
  exact max_le (p _ hi _ hx) (q _ hi _ hx)

lemma Sharp.app
    (p : s.Sharp h a m A) (q : s.Sharp h b m u)
    (c : High.Nice (slab s.J) A) (d : High.Nice (slab s.J) u)
    (f : s.Fund h m) :
    s.Sharp h (1+a+b) m (fun x => A x (u x)) := by
  intro k hk x hx
  apply jnorm_le_iff.mpr
  intro i hi
  refine (norm_iteratedFDeriv_bilinear_le (ContinuousLinearMap.id ℝ _)
    ((c _ hx).of_le (nat_le_infty i)) ((d _ hx).of_le (nat_le_infty i))).trans ?_
  have sum : ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  refine le_trans (b := 1 * (2^i * fee h (a+b+i))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
        (mul_nonneg (by positivity) (f.tiny.fee_pos _).le))
    rw [←sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hji := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc]
    have z := (f.tiny.rate _).of_le (norm_nonneg _)
      ((iteratedFDeriv_le_jnorm le_rfl).trans (p j (by omega) x hx))
    have w := (f.tiny.rate _).of_le (norm_nonneg _)
      ((iteratedFDeriv_le_jnorm le_rfl).trans (q (i-j) (by omega) x hx))
    exact mul_le_mul_of_nonneg_left ((z.mul w).pay (by rw [Nat.cast_sub hji]; rarith))
      (Nat.cast_nonneg _)
  · rw [one_mul]
    exact ((f.lower (hi.trans hk)).pw.mul (f.tiny.rate _)).pay
      (by rarith [show (i:ℝ) ≤ k by exact_mod_cast hi])

lemma Sharp.jet
    (p : s.Sharp h a (m+1) u) (c : High.Nice (slab s.J) u) (t : Tiny h) :
    s.Sharp h (a+1) m (j1 u) := by
  intro i hi x hx
  refine (jet_limit (c x hx) le_rfl).trans ((p (i+1) (by omega) x hx).trans ?_)
  exact t.mono (by push_cast; rarith)

end Sharp

variable {c d : X → Pair E}

lemma Ok.active (o : s.Ok) (hx : x 0 ∈ Icc (s.o/4) (s.o/2)) : x ∈ slab s.J :=
  ⟨by rarith [hx.1, o.o], by rarith [hx.2, o.o, o.period]⟩

lemma Ok.pulse_supp (o : s.Ok) (hx : s.kick c u x ≠ 0) :
    x 0 ∈ Icc (s.o/8) (s.o/2) := by
  have ht : x 0 ∈ Icc (s.o/4) (s.o/2) :=
    not_not.mp fun hn => hx (o.kick_off hn).eq_of_nhds
  exact ⟨by rarith [o.o, ht.1], ht.2⟩

lemma Ok.pulse_cd (o : s.Ok) (rc : Regular s.I c) (cu : High.Nice (slab s.J) u) :
    ContDiff ℝ ∞ (s.kick c u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases ht : x 0 ∈ Icc (s.o/4) (s.o/2)
  · have hx := o.active ht
    exact (o.nice (s.drift_reg rc) x hx).clm_apply (j1_cd (cu x hx) le_rfl)
  · exact contDiffAt_const.congr_of_eventuallyEq (o.kick_off ht)

namespace Ramping

variable (r : s.Ramping E h m)
include r

lemma sharp_drift (rc : Regular s.I c) (p : s.Sharp h a m c) :
    s.Sharp h (2+a) m (s.drift c) := by
  have w : s.Sharp h 1 m (s.hammer E) := fun i hi x hx =>
    (jnorm_mono hi).trans ((r.hammer x hx).trans
      (r.tiny.mono (by rarith [Nat.cast_nonneg (α := ℝ) i])))
  exact (w.app p (r.ok.nice (s.hammer_reg E)) (r.ok.nice rc) r.toFund).up r.tiny (by rarith)

lemma pulse_bound (rc : Regular s.I c) (p : s.Sharp h a m c)
    (cu : High.Nice (slab s.J) u) (q : s.Sharp h b (m+1) u) :
    ∀ i ≤ m, ∀ x, jnorm i (s.kick c u) x ≤ fee h (a+b+4+i) := by
  have w := (r.sharp_drift rc p).app (q.jet cu r.tiny)
    (r.ok.nice (s.drift_reg rc)) (fun x hx => j1_cd (cu x hx) le_rfl) r.toFund
  intro i hi x
  by_cases ht : x 0 ∈ Icc (s.o/4) (s.o/2)
  · exact (w i hi x (r.ok.active ht)).trans (r.tiny.mono (by rarith))
  · rw [jnorm_congr (r.ok.kick_off ht), jnorm_zero_fun]
    exact (r.tiny.fee_pos _).le

lemma kick_typed (rc : Regular s.I c) (p : s.Sharp h a m c)
    (cu : High.Nice (slab s.J) u)
    (hk : m+1 ≤ k) (z : Sob s.target k u (fee h b)) :
    Sob s.foot m (s.kick c u) (fee h (a+m+3+b)) := by
  apply r.ok.kick_foot
  refine (z.scale r.ok.target_compact.measurableSet (r.tiny.fee_pos (a+m+3)).le ?_).mono
    ((r.tiny.rate _).mul (r.tiny.rate _)).le
  intro x hx
  have hy := r.ok.target_slab hx
  refine (jnorm_clm_apply ((r.ok.nice (s.drift_reg rc) x hy).of_le (nat_le_infty m))
    ((j1_cd (cu x hy) le_rfl).of_le (nat_le_infty m))).trans ?_
  have bound := (r.tiny.rate _).of_le (jnorm_nonneg ..) (r.sharp_drift rc p m le_rfl x hy)
  exact mul_le_mul ((r.pw.mul bound).pay (by rarith)) (jet_limit (cu x hy) hk)
    (jnorm_nonneg ..) (r.tiny.fee_pos _).le

omit r in
private lemma diff (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    s.kick c u x - s.kick d v x =
      s.kick (c-d) u x + s.kick d (u-v) x := by
  simp only [kick, drift, Pi.sub_apply, jet_sub hu hv, map_sub, sub_apply]
  exact (sub_add_sub_cancel _ _ _).symm

lemma pitch {L : Op E} {P dcost vcost}
    (hm : 3 ≤ m) (hk : m+1 ≤ k)
    (g : Good s.toSpec L k P) (hu : Hom s.toSpec L u)
    (pu : s.Paid h k u a)
    (rc : Regular s.I c) (pc : s.Sharp h b m c)
    (err : s.Paid h m ((fun x => (L.a x, L.b x)) - c) dcost)
    (cv : ContDiff ℝ ∞ v) (z : Sob s.target k (u-v) (fee h vcost)) :
    Sob s.foot m (L.apply (s.ramp • u) - s.kick c v)
      (fee h (max (1+(dcost+a+8)) (b+m+3+vcost)+1)) := by
  have cu := r.ok.nice pu.reg
  have nc : High.Nice (slab s.J) (u-v) := fun x hx => (cu x hx).sub cv.contDiffAt
  have sm := r.ok.pulse_cd rc nc
  have near := r.kick_typed rc pc nc hk z
  have far := r.pay_kick hm err pu hk
  have ms := r.ok.foot_compact.measurableSet
  have plus := (far.sob r.toFund r.ok.foot_subset_slabReps).add near ms
    (r.ok.foot_nice far.reg) (fun _ _ => sm.contDiffAt)
  refine (plus.congr ms ?_).mono ((r.tiny.rate _).add (r.tiny.rate _)).le
  intro x hx
  filter_upwards [r.ok.J_nhds hx.1] with y hy
  rw [Pi.sub_apply, r.ok.ramp_apply g hu.reg (show y ∈ slab s.I from r.ok.J_sub hy),
    Pi.add_apply, Pi.smul_apply', hu.eqn hy, Pi.zero_apply, smul_zero, add_zero]
  exact diff ((cu y hy).differentiableAt (by simp)) (cv.differentiable (by simp) y)

end Ramping

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run
