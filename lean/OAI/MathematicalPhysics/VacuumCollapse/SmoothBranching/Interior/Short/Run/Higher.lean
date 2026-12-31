module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Short
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle.Cycle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run.Reproduce
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Excluding runaway in the nonlinear tail

We finish the Short API. Here we propagate *qualitative* bounds through
all high orders, for trajectories that already have good decay through
the basic order.

If there is runaway at the next order, we apply the scanner to a log-length
strip, with a field renormalized by a record high norm. This is in the
"rough" regime: we should see no high norm of the renormalized field on
the scanner target. By outflow, the target observes the whole energy
after the next reset. Thus the record could not have been set.

To make the rough regime applicable, the system we scan is one
spatial prolongation of the actual system. Sensory and forcing terms of
low enough order are harmless here: before renormalization they may
have arbitrary polynomial growth.

The record argument is first done for a chain of unspecified linear systems
with rough coefficients and no delayed terms. Then we check its hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Short.Cycle PDE Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Grid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Grid}
  {h D : ℝ} {k : ℕ} {c : Chain E}

/-- A cycle in a rough track. We assume bounds only one order below
the energy level where we must exclude runaway. -/
structure Slot (s : Grid) (k : ℕ) (D h : ℝ) (g : X → Mat4) (c : Chain E) (i : ℕ) :
    Prop where
  a : s.Paid h k (c.a i) D
  b : s.Paid h k (c.b i) D
  u : s.Paid h k (c.u i) D
  f : s.Paid h k (c.f i) D
  low_a : ∀ x ∈ slab s.J, jnorm 20 (c.a i) x ≤ s.B
  low_b : ∀ x ∈ slab s.J, jnorm 20 (c.b i) x ≤ s.B
  symm : ∀ x ∈ slab s.I, (c.a i x).IsSymm
  compact : MapsTo (c.a i) (slab s.J) s.K
  close : s.Close g h i (c.a i)
  equation : ∀ x ∈ slab s.I, wavePrincipal (c.a i x) (c.u i) x =
    c.b i x (c.u i x, grad (c.u i) x) + c.f i x

structure Transition (s : Grid) (k : ℕ) (D h : ℝ) (c : Chain E) (i : ℕ) : Prop where
  a : s.Join (c.a i) (c.a (i+1))
  b : s.Join (c.b i) (c.b (i+1))
  u : s.Join (c.u i) (c.u (i+1))
  f : s.Join (c.f i) (c.f (i+1))
  energy_le : energy (k+1) (state (c.u (i+1)) 0) ≤
    energy (k+1) (s.reset (c.u i)) + fee h D

structure Track (s : Grid) (k : ℕ) (D Q h : ℝ) (l n : ℕ) (g : X → Mat4)
    (c : Chain E) : Prop where
  rays : s.Rays l n g h 1 Q
  slots : ∀ i ∈ Icc l n, s.Slot k D h g c i
  transitions : ∀ i ∈ Ico l n, s.Transition k D h c i

def Chain.op (c : Chain E) (i : ℕ) : Op E := ⟨c.a i,c.b i,fun _ => 0⟩

lemma Slot.good {g i} (u : s.Slot k D h g c i) :
    Good s.toSpec (c.op i) (k+1) (fee h D) where
  reg_a := u.a.reg
  reg_b := u.b.reg
  symm := u.symm
  compact := u.compact
  low_a := fun x hx => (jnorm_mono (by decide)).trans (u.low_a x hx)
  low_b := fun x hx => (jnorm_mono (by decide)).trans (u.low_b x hx)
  high_a := u.a.le
  high_b := u.b.le
  reg := fun _ => Regular.zero
  sub := fun _ _ _ _ => (sub_self _).symm
  smul := fun _ b _ _ => (smul_zero b).symm
  delay := trivialDelay _ _ (le_trans zero_le_one u.a.ok.bound)
  delay_high := trivialDelay _ _ (u.a.tiny.fee_pos D).le
where
  trivialDelay (k P) (p : 0 ≤ P) : Delay s.toSpec (c.op i) k P := by
    intro _ _ _ _ _ nn _ x _ _
    change jnorm k (0 : X → E) x ≤ _
    rw [jnorm_zero_fun]
    exact mul_nonneg p nn

lemma Join.map {A B : Type} {x y : X → A} (p : s.Join x y) (f : A → B) :
    s.Join (f ∘ x) (f ∘ y) :=
  fun z hz => (p z hz).fun_comp f

def Chain.shrink (c : Chain E) (r : ℝ) : Chain E :=
  ⟨c.a, c.b, fun i => r • c.u i, fun i => r • c.f i⟩

lemma Slot.shrink {g i r} (u : s.Slot k D h g c i) :
    EqOn ((c.op i).apply ((c.shrink r).u i))
      ((c.shrink r).f i) (slab s.I) := by
  intro x hx
  have e : (c.op i).apply (c.u i) x = c.f i x := by
    simp only [Op.apply,Chain.op,u.equation x hx, Pi.zero_apply,add_zero,add_sub_cancel_left]
  exact (u.good.apply_smul u.u.reg r hx).trans (congrArg (r • ·) e)

variable [FiniteDimensional ℝ E]

/-- Putative normalized record. -/
structure Spike (s : Grid) (k : ℕ) (D Q h : ℝ) (l n : ℕ) (g : X → Mat4)
    (c : Chain E) (r C L A : ℝ) (start N : ℕ) : Prop extends s.Track k D Q h l (n+1) g c where
  duration : Duration start h l n
  order : 10 ≤ k
  one : 1 ≤ D
  outward : s.Outward h
  ramp : s.Ramping E h k
  est : ∀ i ∈ Icc l (n+1), Estimates s.toSpec (c.op i) (k+1) C (fee h L)
  loss : 0 ≤ L
  precision : 2 * L + D + 20 ≤ A
  scan : s.Scan E (k+1) start A D D 1 Q 0 N h
  shrink : Bill h r (-(D+A+N))
  norm : ∀ i ∈ Icc l (n+1), full s.J (k+1) ((c.shrink r).u i) ≤ 1
  last : full s.J (k+1) ((c.shrink r).u (n+1)) = 1

namespace Spike

variable {Q : ℝ} {l n : ℕ} {g : X → Mat4} {r C L A : ℝ} {start N : ℕ}
  (p : s.Spike k D Q h l n g c r C L A start N) {i : ℕ}

local notation "d" => c.shrink r

include p

lemma ok : s.Ok := p.ramp.ok

lemma tiny : Tiny h := p.ramp.tiny

lemma penultimate : n ∈ Icc l (n+1) := ⟨p.duration.1, Nat.le_succ _⟩

lemma final : n+1 ∈ Icc l (n+1) := ⟨p.penultimate.1.trans p.penultimate.2, le_rfl⟩

lemma nn : 0 ≤ A := by rarith [p.one, p.precision, p.loss]

lemma pay_u (hi : i ∈ Icc l (n+1)) :
    s.Paid h k ((d).u i) (-A-N) :=
  ((p.slots i hi).u.smul p.shrink).up (by rarith)

lemma pay_f (hi : i ∈ Icc l (n+1)) :
    s.Paid h k ((d).f i) (-A-N) :=
  ((p.slots i hi).f.smul p.shrink).up (by rarith)

lemma cell (hi : i ∈ Icc l (n+1)) : s.CellOK (k+1) h D g d i := by
  have slot := p.slots i hi
  refine ⟨slot.low_a,slot.low_b,fun x hx => slot.symm x (p.ok.range.slab hx),
    slot.close, ?_,(p.norm i hi).trans (p.tiny.one.pay (by rarith [p.one]))⟩
  intro x hx
  have e := slot.shrink (r:=r) (p.ok.range.slab hx)
  simp only [Op.apply,Chain.op,Pi.zero_apply,add_zero] at e
  exact sub_eq_iff_eq_add'.mp e

lemma observe : Sob s.target (k+1) ((d).u n) (fee h (-A)) := by
  have hi : Icc l n ⊆ Icc l (n+1) := Icc_subset_Icc le_rfl (Nat.le_succ _)
  have seam : Ico l n ⊆ Ico l (n+1) := Ico_subset_Ico le_rfl (Nat.le_succ _)
  have train : s.Train (k+1) l n h D D g d := {
    cells := fun _ h => p.cell (hi h)
    init := (p.cell (hi (left_mem_Icc.mpr p.duration.1))).bound
    a := ⟨fun i h => (p.slots i (hi h)).a.reg, fun i h => (p.transitions i (seam h)).a⟩
    b := ⟨fun i h => (p.slots i (hi h)).b.reg, fun i h => (p.transitions i (seam h)).b⟩
    u := ⟨fun _ h => (p.pay_u (hi h)).reg, fun i h => (p.transitions i (seam h)).u.map (r • ·)⟩
    f := ⟨fun _ h => (p.pay_f (hi h)).reg, fun i h => (p.transitions i (seam h)).f.map (r • ·)⟩ }
  have cheap : -A-N ≤ -(N : ℝ) := by rarith [p.nn]
  exact (p.scan l n g d p.duration
    (p.ok.restrict p.rays le_rfl (Nat.le_succ _)) train).2 {
      a := fun i h => (p.slots i (hi h)).a.le
      b := fun i h => (p.slots i (hi h)).b.le
      u := fun _ h => (p.pay_u (hi h)).cost.pay cheap
      f := fun _ h => (p.pay_f (hi h)).cost.pay cheap }

lemma err (hi : i ∈ Icc l (n+1)) :
    s.Paid h k ((c.op i).apply ((d).u i)) (-A) := by
  have slot := p.slots i hi
  have paid := p.pay_f hi
  have reg := slot.good.reg_apply (p.pay_u hi).reg
  refine ⟨p.ok, p.tiny, reg, ?_⟩
  rw [full_congr (v := (d).f i)]
  · exact paid.cost.pay (sub_le_self _ (Nat.cast_nonneg _))
  · intro x hx
    filter_upwards [(isOpen_slab s.open_I).mem_nhds (p.ok.range.slab hx)] with y hy
    exact slot.shrink hy

lemma reset :
    Bill h (energy (k+1) (s.reset ((d).u n))) (-L-8) := by
  have slot := p.slots n p.penultimate
  have coeff := (slot.a.pair slot.b).up (b:=D+1) (by rw [max_self])
  have out := Outward.out p.outward p.ok p.rays p.penultimate slot.good slot.close
  have est := p.ramp.observe (le_trans (by decide) p.order) rfl slot.good out
    (p.est n p.penultimate) (p.tiny.fee_pos L).le (by rarith [p.one]) coeff
    ((p.pay_u p.penultimate).up (sub_le_self _ (Nat.cast_nonneg _)))
    p.observe (p.err p.penultimate)
  exact ⟨p.tiny, energy_nonneg .., est.trans
    (((p.tiny.rate L).mul (p.tiny.rate _)).pay (by rarith [p.precision]))⟩

lemma ini :
    Bill h (energy (k+1) (state ((d).u (n+1)) 0)) (-L-7) := by
  refine ⟨p.tiny, energy_nonneg .., ?_⟩
  rw [show (d).u (n+1) = r • c.u (n+1) by rfl, state_const_smul,
    (p.ok.init (p.slots _ p.final).u.reg).energy_smul, abs_of_nonneg p.shrink.nn]
  refine (mul_le_mul_of_nonneg_left
    (p.transitions n ⟨p.duration.1,Nat.lt_succ_self _⟩).energy_le p.shrink.nn).trans ?_
  have w := p.reset
  rw [show (d).u n = r • c.u n by rfl, Spec.reset_smul,
    (p.ok.reset (p.slots _ p.penultimate).u.reg).energy_smul, abs_of_nonneg p.shrink.nn] at w
  rw [mul_add]
  exact (w.add (p.shrink.mul (p.tiny.rate D))).pay (by
    fee_arith [p.precision, p.loss, p.one, Nat.cast_nonneg (α:=ℝ) N])

lemma impossible : False := by
  have low : 1 ≤ fee h (-1) := by
    refine le_trans p.last.ge ?_
    refine ((p.est _ p.final).estimate (p.pay_u p.final).reg).trans ?_
    exact ((p.tiny.rate L).mul (p.ini.add (p.err p.final).cost)).pay (by
      fee_arith [p.precision, p.loss, p.one])
  rw [fee_neg,Real.rpow_one] at low
  exact p.tiny.lt_one.not_ge low

end Spike

lemma span_le_back {l n : ℕ} (t : Tiny h)
    (reach : (span h)^2 ≤ ((n-l : ℕ) : ℝ)) : l < n := by
  have pos : (0 : ℝ) < ↑(n-l : ℕ) :=
    lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le t.span) 2) reach
  exact Nat.sub_pos_iff_lt.mp (Nat.cast_pos.mp pos)

lemma duration {l n start : ℕ} (t : Tiny h) (large : start + 1 ≤ span h)
    (reach : (span h)^2 ≤ ((n+1-l : ℕ) : ℝ)) :
    ∃ i ≥ l, Duration start h i n := by
  have le : l ≤ n := Nat.le_of_lt_succ (span_le_back t reach)
  rw [Nat.succ_sub le, Nat.cast_succ] at reach
  have nn := le_trans zero_le_one t.span
  have bound : start * span h ≤ ((n-l : ℕ) : ℝ) := by rarith [large * nn, reach, t.span]
  let d := ⌈start * span h⌉₊
  have dd : d ≤ n-l := Nat.ceil_le.mpr bound
  refine ⟨n-d, by omega, Nat.sub_le .., ?_⟩
  rw [Nat.sub_sub_self (show d ≤ n by omega)]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg _) nn)).le.trans (by rarith [t.span])⟩

omit [FiniteDimensional ℝ E] in
lemma Track.mono (ok : s.Ok) {i l n Q g} (p : s.Track k D Q h l n g c) (le : l ≤ i) :
    s.Track k D Q h i n g c :=
  ⟨ok.restrict p.rays le le_rfl, fun a ha => p.slots a (Icc_subset_Icc le le_rfl ha),
    fun a ha => p.transitions a (Ico_subset_Ico le le_rfl ha)⟩

lemma inverse_bill {x a : ℝ} (t : Tiny h) (b : fee h a < x) : Bill h x⁻¹ (-a) := by
  refine ⟨t, (inv_pos.mpr ((t.fee_pos _).trans b)).le, ?_⟩
  rw [← one_div]
  exact (one_div_le_one_div_of_le (t.fee_pos _) b.le).trans_eq (by
    rw [fee_neg,fee,Real.rpow_neg t.pos.le,one_div,inv_inv])

variable {Q : ℝ}

omit [FiniteDimensional ℝ E] in
def size (s : Grid) (k : ℕ) (c : Chain E) (i : ℕ) := full s.J (k+1) (c.u i)

/-- The size if setting a record is itself polynomially bounded. -/
theorem guard [Theory] (ok : s.Ok) (order : 10 ≤ k) (scanner : s.Scanner E (k+1))
    (one : 1 ≤ D) (pos : 0 < Q) :
    ∃ M ≥ D, ∀ᶠ h in 𝓝[>] 0, ∀ l n g (c : Chain E),
      (span h)^2 ≤ ((n-l : ℕ) : ℝ) → s.Track k D Q h l n g c →
      (∀ i ≤ n, s.size k c i ≤ s.size k c n) →
      s.size k c n ≤ fee h M := by
  obtain ⟨C, -, m, est⟩ := Theory.estimates E _ ok.toValid (k+1) (by omega)
  let L := D * m
  let A := 2*L+D+20
  have d : 0 < D := zero_lt_one.trans_le one
  have loss : 0 ≤ L := mul_nonneg d.le (Nat.cast_nonneg _)
  have a : 0 < A := by unfold A; positivity
  obtain ⟨start, -, spec⟩ := scanner A a D d
  obtain ⟨N,run⟩ := spec D d 1 ⟨zero_lt_one,le_rfl⟩ Q pos 0
  refine ⟨D+A+N, by rarith [a, Nat.cast_nonneg (α:=ℝ) N], ?_⟩
  filter_upwards [tiny, ok.outward, ok.ramping E k, run,
    scale.eventually (eventually_ge_atTop (start + 1 : ℝ))] with h t out ramp scan lg
  intro l n g c reach track record
  obtain _|n := n
  · exact ((span_le_back t reach).not_ge (Nat.zero_le _)).elim
  obtain ⟨i,il,time⟩ := duration t lg reach
  have part := track.mono ok il
  let r := (s.size k c (n+1))⁻¹
  by_contra! b
  have v := inverse_bill t b
  have norm (j) (hj : j ∈ Icc i (n+1)) :
      full s.J (k+1) ((c.shrink r).u j) = r * s.size k c j := by
    rw [show (c.shrink r).u j = r • c.u j by rfl,
      (part.slots j hj).u.reg.full_const_smul ok.range,
      abs_of_nonneg (show 0 ≤ r from v.nn)]
    rfl
  have cancel : r * s.size k c (n+1) = 1 := inv_mul_cancel₀ ((t.fee_pos _).trans b).ne'
  refine Spike.impossible (show s.Spike k D Q h i n g c r C L A start N from {
    toTrack := part
    duration := time
    order := order
    one := one
    outward := out
    ramp := ramp
    est := ?_
    loss := loss
    precision := le_rfl
    scan := scan
    shrink := v
    norm := ?_
    last := (norm _ (right_mem_Icc.mpr (Nat.le_succ_of_le time.1))).trans cancel })
  · unfold L
    rw [t.fee_pow]
    exact fun j hj => est _ (t.fee_two.trans (t.mono one)) _ (part.slots j hj).good
  · intro j hj
    rw [norm j hj, ← cancel]
    exact mul_le_mul_of_nonneg_left (record j hj.2) v.nn

end Grid

lemma fee_anti {h g a : ℝ} (t : Tiny h) (le : h ≤ g) (nn : 0 ≤ a) :
    fee g a ≤ fee h a :=
  Real.rpow_le_rpow_of_nonpos t.pos le (neg_nonpos.mpr nn)

lemma tail_mono {h : ℕ → ℝ} (mono : ∀ᶠ n in atTop, h (n+1) ≤ h n) :
    ∀ᶠ n in atTop, ∀ i ≥ n, h i ≤ h n := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 mono
  filter_upwards [eventually_ge_atTop j] with n hn i hi
  exact antitoneOn_nat_Ici_of_succ_le hj hn (hn.trans hi) hi

lemma prefix_max (f : ℕ → ℝ) (n) : ∃ i ≤ n, ∀ j ≤ n, f j ≤ f i := by
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using (Finset.range (n+1)).exists_max_image f
    ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩

lemma via_records {f h : ℕ → ℝ} (t : Tendsto h atTop (𝓝[>] 0))
    (mono : ∀ᶠ n in atTop, h (n+1) ≤ h n) {M} (pos : 0 < M)
    (records : ∀ᶠ n in atTop, (∀ i ≤ n, f i ≤ f n) → f n ≤ fee (h n) M) :
    ∀ᶠ n in atTop, f n ≤ fee (h n) M := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (records.and (tail_mono mono))
  obtain ⟨i,-,hi⟩ := prefix_max f j
  filter_upwards [t.eventually tiny, t.eventually (absorb (f i) pos)] with n tn small
  obtain ⟨l,le,hl⟩ := prefix_max f n
  refine (hl n le_rfl).trans ?_
  rcases le_total l j with a|a
  · exact (hi l a).trans small
  · obtain ⟨rec',slow⟩ := hj l a
    exact (rec' fun k hk => hl k (hk.trans le)).trans (fee_anti tn (slow n le) pos.le)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jet_dist {x : X} {u v : X → E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    jnorm 1 (u-v) x = dist (u x, fderiv ℝ u x) (v x, fderiv ℝ v x) := by
  rw [jnorm_succ', jnorm_zero, fderiv_sub hu hv, dist_eq_norm,Prod.norm_def]
  rfl

lemma jet_lip [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K)
    {f : E → F} (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y) (D : ℝ) :
    ∃ C ≥ 0, ∀ (u v : X → E) x, u x ∈ K → v x ∈ K →
      DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      jnorm 1 u x ≤ D → jnorm 1 v x ≤ D →
      jnorm 1 (f ∘ u - f ∘ v) x ≤ C * jnorm 1 (u-v) x := by
  let K' := K ×ˢ Metric.closedBall (0 : X →L[ℝ] E) D
  let g (z : E × (X →L[ℝ] E)) := (f z.1, (fderiv ℝ f z.1).comp z.2)
  have lip : LocallyLipschitzOn K' g := by
    intro z hz
    have j := hf z.1 hz.1
    have dot := (j.fderiv_right (m:=∞) (by decide)).comp z contDiffAt_fst
    have c : ContDiffAt ℝ ∞ g z :=
      (j.comp z contDiffAt_fst).prodMk (dot.clm_comp contDiffAt_snd)
    obtain ⟨C,t,ht,w⟩ := (c.of_le (by decide)).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,w⟩
  obtain ⟨C,v⟩ := lip.exists_lipschitzOnWith_of_compact (hk.prod (isCompact_closedBall ..))
  refine ⟨C,C.coe_nonneg,fun u w x ux wx du dw a b => ?_⟩
  have p := (hf _ ux).differentiableAt (by decide)
  have q := (hf _ wx).differentiableAt (by decide)
  have mem (u : X → E) (hu : u x ∈ K) (j : jnorm 1 u x ≤ D) :
      (u x,fderiv ℝ u x) ∈ K' :=
    ⟨hu, mem_closedBall_zero_iff.mpr ((fderiv_le_jnorm le_rfl).trans j)⟩
  rw [jet_dist (p.comp x du) (q.comp x dw), jet_dist du dw,
    fderiv_comp x p du, fderiv_comp x q dw]
  exact v.dist_le_mul _ (mem _ ux a) _ (mem _ wx b)

variable {s : Grid}

lemma Grid.Join.pair {A B : Type} {u u' : X → A} {v v' : X → B}
    (p : s.Join u u') (q : s.Join v v') :
    s.Join (fun x => (u x,v x)) (fun x => (u' x,v' x)) :=
  fun y hy => (p y hy).prodMk (q y hy)

lemma Grid.Join.gradient {u u' : X → E} (p : s.Join u u') : s.Join (grad u) (grad u') := by
  intro y hy
  filter_upwards [(p y hy).eventually_nhds] with x hx
  exact (grad_congr hx).trans (grad_translate ..)

lemma Grid.Join.spatial {u u' : X → E} (p : s.Join u u') : s.Join (gradSp u) (gradSp u') :=
  p.gradient.map fun f (i : Fin 3) => f i.succ

lemma Grid.Paid.succ {k : ℕ} {u : X → E} {h a b}
    (p : s.Paid h 0 u a) (q : s.Paid h k (grad u) b) :
    s.Paid h (k+1) u (max a (2+b)+1) := by
  have t : Bill h 2 1 := ⟨p.tiny,by rarith,p.tiny.fee_two⟩
  have four : Bill h 4 2 := by convert t.mul t using 1 <;> norm_num
  exact ⟨p.ok,p.tiny,p.reg,(p.reg.full_succ p.ok.range k).trans
    (p.cost.add (four.mul q.cost)).le⟩

def cost (k : ℕ) (a : ℝ) : ℝ := 1 + (max 0 a + 1) * (k+1 : ℕ)

def CompFee (s : Grid) (h : ℝ) (k : ℕ) (K : Set E) (f : E → F) : Prop :=
  ∀ a (u : X → E), s.Paid h k u a → MapsTo u (slab s.J) K →
    Regular s.I (f ∘ u) → s.Paid h k (f ∘ u) (cost k a)

lemma comp_fee {K : Set E} (hk : IsCompact K)
    {f : E → F} (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y) (s : Grid) {k} (order : 3 ≤ k) :
    ∀ᶠ h in 𝓝[>] 0, CompFee s h k K f := by
  obtain ⟨C,pos,est⟩ := full_comp hk (fun y hy => (hf y hy).of_le toInfty) order
  filter_upwards [bill pos.le] with h t
  intro a u p hu reg
  exact ⟨p.ok,p.tiny,reg,(est p.ok.range p.reg hu).trans
    (t.mul ((p.tiny.one.add p.cost).pow (k+1))).le⟩

end

/-! ## Algebra for the actual prolongation -/

namespace Tail

open Prolong WJ

abbrev V₁ := Sp Z
abbrev Input (P : Type) := (P × Z) × (Sp P × (Fin 4 → Z))

namespace Maps

variable (H : Hardware P)

def a (z : Input P) := Rig.inverse H z.1

def da (z : Input P) (i : Fin 3) :=
  fderiv ℝ (Rig.inverse H) z.1 (z.2.1 i,z.2.2 i.succ)

def arg (z : Input P) : Parts.Input P := (z.1,z.2.2)

def rhs (z : Input P) := H.W.F (arg z)

def b (z : Input P) : High.Lower V₁ :=
  drift (a H z) (da H z) (Parts.field H (arg z))

def par (z : Input P) (i : Fin 3) : Z := Parts.param H (arg z) (z.2.1 i)

def f (z : Input P) : V₁ :=
  par H z - viaSource (a H z) (da H z) (rhs H z)

def lift (z : Input P) := recover (E:=Z) (a H z)

variable {z : Input P}

lemma a_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (a H) z :=
  (Rig.inverse_cd H hz).comp z contDiffAt_fst

lemma nz (hz : z.1 ∈ H.W.dom) : a H z 0 0 ≠ 0 :=
  (dual_neg (Rig.inverse_dual H hz)).ne

lemma dp_cd (z : Input P) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun y : Input P => y.2.1 i) z :=
  contDiffAt_pi.mp (contDiffAt_snd (p:=z)).fst i

lemma da_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (da H) z :=
  contDiffAt_pi.mpr fun i =>
    (((Rig.inverse_cd H hz).fderiv_right (by decide)).comp z contDiffAt_fst).clm_apply
      ((dp_cd z i).prodMk (contDiffAt_pi.mp (contDiffAt_snd (p:=z)).snd i.succ))

lemma arg_cd (z : Input P) : ContDiffAt ℝ ∞ arg z :=
  contDiffAt_fst.prodMk contDiffAt_snd.snd

lemma rhs_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (rhs H) z :=
  (Parts.smooth H (z:=arg z) hz).comp z (arg_cd z)

lemma b_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (b H) z :=
  drift_cd (nz H hz) (a_cd H hz) (da_cd H hz)
    ((Parts.field_cd H (z:=arg z) hz).comp z (arg_cd z))

lemma par_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (par H) z :=
  contDiffAt_pi.mpr fun i =>
    ((Parts.param_cd H (z:=arg z) hz).comp z (arg_cd z)).clm_apply (dp_cd z i)

lemma f_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (f H) z :=
  (par_cd H hz).sub
    ((viaSource_cd (nz H hz) (a_cd H hz) (da_cd H hz)).clm_apply (rhs_cd H hz))

lemma lift_cd (hz : z.1 ∈ H.W.dom) : ContDiffAt ℝ ∞ (lift H) z :=
  (recover_cd Z (nz H hz)).comp z (a_cd H hz)

end Maps

structure Segment (P : Type) where
  par : X → P
  w : X → Z

namespace Segment

variable (c : Segment P) (H : Hardware P)

def z (x) := (c.par x,c.w x)

def input (x : X) : Input P := (c.z x,gradSp c.par x,grad c.w x)

def v := gradSp c.w

def a := Maps.a H ∘ c.input

def b := Maps.b H ∘ c.input

def f := Maps.f H ∘ c.input

def rhs := Maps.rhs H ∘ c.input

def lift := Maps.lift H ∘ c.input

structure Solution (s : Grid) : Prop where
  par : Regular s.I c.par
  w : Regular s.I c.w
  dom : ∀ x ∈ slab s.I, c.z x ∈ H.W.dom
  eqn : ∀ x ∈ slab s.I, wavePrincipal (c.a H x) c.w x = c.rhs H x

namespace Solution

variable {H c} {s : Grid} (u : c.Solution H s) {x : X}

include u

lemma reg_z : Regular s.I c.z := u.par.prodMk u.w

lemma reg : Regular s.I c.input :=
  u.reg_z.prodMk ((u.par.gradSp s.open_I).prodMk (u.w.grad s.open_I))

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Input P → E}
    (cd : ∀ {z : Input P}, z.1 ∈ H.W.dom → ContDiffAt ℝ ∞ g z) :
    Regular s.I (g ∘ c.input) :=
  u.reg.comp fun x hx => cd (u.dom x hx)

lemma nz (hx : x ∈ slab s.I) : c.a H x 0 0 ≠ 0 := Maps.nz H (z:=c.input x) (u.dom x hx)

lemma symm (x) (hx : x ∈ slab s.I) : (c.a H x).IsSymm :=
  (dual_lorentz (Rig.inverse_dual H (u.dom x hx))).isSymm

lemma dz (hx : x ∈ slab s.I) (i : Fin 4) :
    pd i c.z x = (pd i c.par x,pd i c.w x) :=
  pd_prodMk (u.par.diff s.open_I hx) (u.w.diff s.open_I hx)

lemma da (hx : x ∈ slab s.I) :
    gradSp (c.a H) x = Maps.da H (c.input x) := by
  funext i
  have d := Rig.inverse_cd H (u.dom x hx)
  change pd i.succ (Rig.inverse H ∘ c.z) x = _
  rw [pd_comp (d.differentiableAt (by decide)) (u.reg_z.diff s.open_I hx), u.dz hx]
  rfl

lemma drhs (hx : x ∈ slab s.I) (i : Fin 3) :
    pd i.succ (c.rhs H) x =
      Parts.field H (Maps.arg (c.input x)) (pd i.succ (j1 c.w) x)
        + Maps.par H (c.input x) i := by
  have d := u.reg_z.diff s.open_I hx
  have v := u.w.diff s.open_I hx
  have g := (u.w.grad s.open_I).diff s.open_I hx
  have sm := Parts.smooth H (z:=Maps.arg (c.input x)) (u.dom x hx)
  change pd i.succ (H.W.F ∘ fun y => (c.z y, grad c.w y)) x =
    Parts.field H _ (pd i.succ (fun y => (c.w y,grad c.w y)) x) + _
  rw [pd_comp _ (d.prodMk g), pd_prodMk d g, u.dz hx, pd_prodMk v g]
  · exact Parts.split ..
  · exact sm.differentiableAt (by decide)

lemma equation (x) (hx : x ∈ slab s.I) :
    wavePrincipal (c.a H x) c.v x = c.b H x (j1 c.v x) + c.f H x := by
  have e : (fun y => wavePrincipal (c.a H y) c.w y) =ᶠ[𝓝 x] c.rhs H := by
    filter_upwards [(isOpen_slab s.open_I).mem_nhds hx] with y hy
    exact u.eqn y hy
  have ra : Regular s.I (c.a H) := u.smooth (Maps.a_cd H)
  have v := Prolong.spatial _ _
    ((u.w.cdAt s.open_I hx).of_le (by decide)) (ra.diff s.open_I hx)
    (u.nz hx) e (u.drhs hx)
  rw [u.da hx] at v
  exact v

lemma recover (hx : x ∈ slab s.I) :
    grad (grad c.w) x = c.lift H x (grad c.v x,c.rhs H x) := by
  rw [← u.eqn x hx]
  exact (recover_grad ((u.w.cdAt s.open_I hx).of_le (by decide)) (u.nz hx)).symm

end Solution
end Segment

/-! ## Compact control of low prolonged coefficients -/

section

variable (r : Rig P)

def baseK : Set (P × Z) := (fun p => (p,0)) '' r.f.compact

def expanded (σ) := Metric.cthickening σ (baseK r)

def low := r.f.low + 1

def bounds (σ : ℝ) : Set (Input P) := expanded r σ ×ˢ Metric.closedBall 0 (low r)

structure Setup (B σ : ℝ) : Prop extends r.Ready B where
  margin : 0 < σ
  domain : expanded r σ ⊆ r.H.W.dom
  transform : ∀ (z : X → Input P) x, z x ∈ bounds r σ → ContDiffAt ℝ ∞ z x →
    jnorm 20 z x ≤ low r →
    jnorm 20 (Maps.a r.H ∘ z) x ≤ B ∧ jnorm 20 (Maps.b r.H ∘ z) x ≤ B

variable {r}

lemma base_compact (w : r.Ok) : IsCompact (baseK r) :=
  w.valid.compact.image (continuous_id.prodMk continuous_const)

variable [FiniteDimensional ℝ P]

lemma expanded_compact (w : r.Ok) (σ) : IsCompact (expanded r σ) :=
  (base_compact w).cthickening

lemma bounds_compact (w : r.Ok) (σ) : IsCompact (bounds r σ) :=
  (expanded_compact w σ).prod (isCompact_closedBall ..)

lemma setup (w : r.Ok) : ∃ B σ, Setup r B σ := by
  have sub : baseK r ⊆ r.H.W.dom := by rintro _ ⟨z,hz,rfl⟩; exact w.valid.dom z hz
  obtain ⟨σ,pos,dom⟩ := (base_compact w).exists_cthickening_subset_open r.H.W.open_dom sub
  have lvl : 1 ≤ low r := by unfold low; rarith [w.valid.low]
  have hk := bounds_compact w σ
  obtain ⟨A,ca⟩ := jet_compact hk (fun _ hz => Maps.a_cd r.H (dom hz.1)) lvl 20
  obtain ⟨D,cb⟩ := jet_compact hk (fun _ hz => Maps.b_cd r.H (dom hz.1)) lvl 20
  refine ⟨max r.baseline (max A D), σ, ⟨w, le_max_left ..⟩, pos, dom, ?_⟩
  intro z x hx cd b
  exact ⟨le_max_of_le_right (le_max_of_le_left (ca z x hx (cd.of_le toInfty) b)),
    le_max_of_le_right (le_max_of_le_right (cb z x hx (cd.of_le toInfty) b))⟩

end

/-! ## Tail bookkeeping -/

structure Trial (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  r : Rig P
  B : ℝ
  σ : ℝ
  u : Load P
  j : ℕ
  Q : ℝ
  h : ℕ → ℝ
  back : ℕ → ℕ
  k : ℕ
  path : Plant.Path

namespace Trial

variable (t : Trial P)

abbrev p := t.r.plant t.j t.u
abbrev s := t.r.grid t.B
abbrev H := t.r.H

abbrev c (i : ℕ) : Segment P :=
  ⟨t.p.param i (t.path.lam i) (t.path.w i), t.path.w i⟩

def chain : Grid.Chain V₁ where
  a i := (t.c i).a t.H
  b i := (t.c i).b t.H
  u i := (t.c i).v
  f i := (t.c i).f t.H

def center (i) (x) := (t.p.base i x,(0:Z))

def Lip (C : ℝ) : Prop :=
  ∀ (u v : X → P × Z) x,
    u x ∈ expanded t.r t.σ → v x ∈ expanded t.r t.σ →
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    jnorm 1 u x ≤ low t.r → jnorm 1 v x ≤ low t.r →
    jnorm 1 (Rig.inverse t.H ∘ u - Rig.inverse t.H ∘ v) x ≤ C * jnorm 1 (u-v) x

def Cut (C : ℝ) : Prop :=
  ∀ w : X → Z, Regular t.s.I w →
    energy (t.k+1) (gradState (t.s.reset w)) ≤
      energy (t.k+1) (t.s.reset (gradSp w)) + C * full t.s.J (t.k+1) w

def Fee (h) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Input P → E) :=
  CompFee t.s h t.k (bounds t.r t.σ) g

structure Calib (h : ℝ) : Prop extends Rig.Focus t.r t.B h where
  setup : Setup t.r t.B t.σ
  order : 10 ≤ t.k
  fund : t.s.Fund h t.k
  near : fee h (-3) ≤ t.σ
  lip : ∃ C, Bill h C 1 ∧ t.Lip C
  cut : ∃ C, Bill h C 1 ∧ t.Cut C
  a_fee : t.Fee h (Maps.a t.H)
  b_fee : t.Fee h (Maps.b t.H)
  f_fee : t.Fee h (Maps.f t.H)
  rhs_fee : t.Fee h (Maps.rhs t.H)
  lift_fee : t.Fee h (Maps.lift t.H)

variable {t}

section
variable [FiniteDimensional ℝ P]

lemma set_fee (w : Setup t.r t.B t.σ) (order : 10 ≤ t.k)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Input P → E} (cd : ∀ {z : Input P}, z.1 ∈ t.H.W.dom → ContDiffAt ℝ ∞ g z) :
    ∀ᶠ h in 𝓝[>] 0, t.Fee h g :=
  comp_fee (bounds_compact w.toOk t.σ) (fun _ hz => cd (w.domain hz.1)) t.s
    (le_trans (by decide) order)

lemma calib (w : Setup t.r t.B t.σ) (order : 10 ≤ t.k) :
    ∀ᶠ h in 𝓝[>] 0, t.Calib h := by
  obtain ⟨C,nc,lip⟩ := jet_lip (expanded_compact w.toOk t.σ)
    (fun _ hz => Rig.inverse_cd t.H (w.domain hz)) (low t.r)
  obtain ⟨D,pd,cut⟩ := w.grid.gradSp_bound (E:=Z) (Nat.succ_pos t.k)
  filter_upwards [w.focus, w.grid.fund t.k,
    (decay (show (0:ℝ) < 3 by rarith)).eventually (ge_mem_nhds w.margin),
    bill nc, bill pd.le,
    set_fee w order (Maps.a_cd t.H),
    set_fee w order (Maps.b_cd t.H),
    set_fee w order (Maps.f_cd t.H),
    set_fee w order (Maps.rhs_cd t.H),
    set_fee w order (Maps.lift_cd t.H)] with h fc fd near cheap cheap' a b f y l
  exact ⟨fc,w,order,fd,by rwa [fee_neg],⟨_,cheap,lip⟩,⟨_,cheap',cut⟩,a,b,f,y,l⟩

end

variable (t) in
structure Safe (h d : ℝ) (i : ℕ) : Prop extends t.Calib h, (t.c i).Solution t.H t.s where
  baseline : LowBase t.p t.r.f i
  regular : Regular t.s.I (t.p.base i)
  near_input : ∀ x ∈ slab t.s.J, jnorm 21 ((t.c i).z - t.center i) x ≤ fee h (-3)
  par_paid : t.s.Paid h (t.k+1) (t.c i).par d
  w_paid : t.s.Paid h (t.k+1) (t.c i).w d

variable {h d : ℝ} {i : ℕ}

def allowance (t : Trial P) (d : ℝ) : ℝ := max 1 (max (d+1) (cost t.k (d+2)))

lemma allowance_one (t : Trial P) (d) : 1 ≤ t.allowance d := le_max_left ..
lemma allowance_lo (t : Trial P) (d) : d+1 ≤ t.allowance d :=
  le_max_of_le_right (le_max_left ..)

namespace Safe

variable (u : t.Safe h d i)
include u

lemma center_reg : Regular t.s.I (t.center i) :=
  u.regular.prodMk Regular.zero

lemma principal_reg : Regular t.s.I (t.p.a i) :=
  u.center_reg.comp (φ:=Rig.inverse t.H) fun _ hx =>
    Rig.inverse_cd t.H (u.valid.dom _ (u.baseline.compact hx))

variable {x : X}

lemma memory (hx : x ∈ slab t.s.J) :
    (t.c i).z x ∈ expanded t.r t.σ ∧ t.center i x ∈ expanded t.r t.σ := by
  have m : t.center i x ∈ baseK t.r :=
    mem_image_of_mem _ (u.baseline.compact (u.grid.range.slab hx))
  have e : dist ((t.c i).z x) (t.center i x) ≤ t.σ := by
    rw [dist_eq_norm]
    exact (norm_le_jnorm 21 ((t.c i).z - t.center i) x).trans
      ((u.near_input x hx).trans u.near)
  exact ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ m e,
    Metric.mem_cthickening_of_dist_le _ _ _ _ m (by rw [dist_self]; exact u.setup.margin.le)⟩

lemma small_z (hx : x ∈ slab t.s.J) :
    jnorm 21 (t.c i).z x ≤ low t.r ∧ jnorm 21 (t.center i) x ≤ low t.r := by
  have hi := u.grid.range.slab hx
  have c := u.center_reg.cd (m:=21) t.s.open_I hi
  have b : jnorm 21 (t.center i) x ≤ t.r.f.low := by
    change jnorm 21 (fun y => (t.p.base i y,(0:Z))) x ≤ _
    rw [jnorm_prodMk (u.regular.cd t.s.open_I hi) contDiffAt_const, jnorm_const, norm_zero]
    exact max_le ((jnorm_mono (by decide)).trans (u.baseline.low x hi))
      (le_trans zero_le_one u.valid.low)
  have e := (u.near_input x hx).trans (u.tiny.mono (show (-3:ℝ) ≤ 0 by rarith))
  rw [fee_zero] at e
  have a := jnorm_add ((u.reg_z.sub u.center_reg).cd t.s.open_I hi) c
  rw [sub_add_cancel] at a
  unfold low
  exact ⟨by rarith [a,b,e], by rarith [b]⟩

lemma near_a (x) (hx : x ∈ slab t.s.J) :
    jnorm 1 ((t.c i).a t.H - t.p.a i) x ≤ fee h (-2) := by
  obtain ⟨C,nc,v⟩ := u.lip
  have m := u.memory hx
  have z := u.small_z hx
  have le : 1 ≤ 21 := by decide
  have hi := u.grid.range.slab hx
  have e := v _ _ _ m.1 m.2 (u.reg_z.diff t.s.open_I hi) (u.center_reg.diff t.s.open_I hi)
    ((jnorm_mono le).trans z.1) ((jnorm_mono le).trans z.2)
  exact e.trans ((nc.mul (show Bill h _ (-3) from
    ⟨u.tiny,jnorm_nonneg ..,(jnorm_mono le).trans (u.near_input x hx)⟩)).pay (by rarith))

lemma small_input (hx : x ∈ slab t.s.J) :
    (t.c i).input x ∈ bounds t.r t.σ ∧ jnorm 20 (t.c i).input x ≤ low t.r := by
  let g := gradSp (t.c i).par
  let y := grad (t.c i).w
  have cg := u.par.gradSp t.s.open_I
  have cy := u.w.grad t.s.open_I
  have hi := u.grid.range.slab hx
  have z := (u.small_z hx).1
  have split := z
  unfold Segment.z at split
  rw [jnorm_prodMk (u.par.cd t.s.open_I hi) (u.w.cd t.s.open_I hi),max_le_iff] at split
  have bd : jnorm 20 (fun x => (g x,y x)) x ≤ low t.r := by
    rw [jnorm_prodMk (cg.cd t.s.open_I hi) (cy.cd t.s.open_I hi)]
    exact max_le ((jnorm_gradSp (u.par.cd_succ t.s.open_I hi)).trans split.1)
      ((jnorm_grad (u.w.cd_succ t.s.open_I hi)).trans split.2)
  refine ⟨⟨(u.memory hx).1,mem_closedBall_zero_iff.mpr
    ((norm_le_jnorm 20 (fun x => (g x,y x)) x).trans bd)⟩, ?_⟩
  unfold Segment.input
  rw [jnorm_prodMk (u.reg_z.cd t.s.open_I hi) ((cg.prodMk cy).cd t.s.open_I hi)]
  exact max_le ((jnorm_mono (by decide)).trans z) bd

lemma small_coeff (hx : x ∈ slab t.s.J) :
    jnorm 20 ((t.c i).a t.H) x ≤ t.B ∧ jnorm 20 ((t.c i).b t.H) x ≤ t.B :=
  u.setup.transform _ _ (u.small_input hx).1 (u.grid.nice u.reg _ hx) (u.small_input hx).2

lemma paid : t.s.Paid h t.k (t.c i).input (d+2) := by
  have le := Nat.le_succ t.k
  have p := u.par_paid
  have w := u.w_paid
  exact (((p.lower le).pair (w.lower le)).pair
    ((p.spatial le_rfl).pair (w.gradient le_rfl))).up (by rw [max_self,max_self]; rarith)

lemma pay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Input P → E}
    (cd : ∀ {z : Input P}, z.1 ∈ t.H.W.dom → ContDiffAt ℝ ∞ g z) (f : t.Fee h g) :
    t.s.Paid h t.k (g ∘ (t.c i).input) (t.allowance d) :=
  (f _ _ u.paid (fun _ hx => (u.small_input hx).1) (u.smooth cd)).up
    (le_max_of_le_right (le_max_right ..))

lemma slot {l n g} (sc : Rig.Scene t.r t.B t.j t.u l n h 1 t.Q g)
    (hi : i ∈ Icc l n) :
    t.s.Slot t.k (t.allowance d) h g t.chain i := by
  have a := u.pay (Maps.a_cd t.H) u.a_fee
  exact {
    a := a
    b := u.pay (Maps.b_cd t.H) u.b_fee
    u := (u.w_paid.spatial le_rfl).up (by rarith [t.allowance_lo d])
    f := u.pay (Maps.f_cd t.H) u.f_fee
    low_a := fun _ hx => (u.small_coeff hx).1
    low_b := fun _ hx => (u.small_coeff hx).2
    symm := u.symm
    compact := u.maps u.baseline (fun x hx => u.symm x (u.grid.range.slab hx)) u.near_a
    close := u.close sc hi a.reg u.principal_reg u.near_a
    equation := u.equation }

lemma transition (v : t.Safe h d (i+1))
    (wp : t.s.Join (t.c i).w (t.c (i+1)).w)
    (pp : t.s.Join (t.c i).par (t.c (i+1)).par)
    (reset : state (t.c (i+1)).w 0 = t.s.reset (t.c i).w) :
    t.s.Transition t.k (t.allowance d) h t.chain i := by
  have j : t.s.Join (t.c i).input (t.c (i+1)).input :=
    (pp.pair wp).pair (pp.spatial.pair wp.gradient)
  refine ⟨j.map (Maps.a t.H), j.map (Maps.b t.H), wp.spatial, j.map (Maps.f t.H), ?_⟩
  change energy _ (state (gradSp (t.c (i+1)).w) 0) ≤ _
  obtain ⟨C,b,cut⟩ := u.cut
  rw [v.w.state_gradSp t.s.open_I u.grid.zero_mem_I, reset]
  refine (cut _ u.w).trans (add_le_add le_rfl ?_)
  exact (b.mul u.w_paid.cost).pay (by rarith [t.allowance_lo d])

lemma finish {M} (le : t.allowance d ≤ M) (bound : t.s.size t.k t.chain i ≤ fee h M) :
    full t.s.J (t.k+2) (t.c i).w ≤ fee h (2*M+10) := by
  have v : t.s.Paid h (t.k+1) (t.c i).v M :=
    ⟨u.grid,u.tiny,u.w.gradSp t.s.open_I,bound⟩
  have rhs := (u.pay (Maps.rhs_cd t.H) u.rhs_fee).up le
  have lift := (u.pay (Maps.lift_cd t.H) u.lift_fee).up le
  have r := lift.app ((v.gradient le_rfl).pair rhs) u.fund (le_trans (by decide) u.order)
  have dd := (t.allowance_lo d).trans le
  have nn := (t.allowance_one d).trans le
  have ddw : t.s.Paid h t.k (grad (grad (t.c i).w)) (2*M+4) := by
    refine ⟨u.grid,u.tiny,(u.w.grad t.s.open_I).grad t.s.open_I,?_⟩
    refine (full_congr ?_).le.trans (r.cost.pay (by rw [max_self]; rarith))
    intro x hx
    filter_upwards [(isOpen_slab t.s.open_I).mem_nhds (u.grid.range.slab hx)] with y hy
    exact u.recover hy
  have dw := (u.w_paid.gradient (k:=0) (Nat.succ_pos _)).succ ddw
  exact ((u.w_paid.lower (Nat.zero_le _)).succ dw).cost.pay (by fee_arith [dd,nn])

end Safe

/-! ## Input bounds on the actual tail -/

variable (t)

structure Step (i : ℕ) : Prop where
  solves : t.p.Solves i (t.path.lam i) (t.c i).w
  reset : state (t.c (i+1)).w 0 = t.p.reset (t.c i).w
  join : t.p.Join (t.c i).w (t.c (i+1)).w
  update : t.path.lam (i+1) = t.path.lam i * t.p.gain i (t.c i).w
  lam : |t.path.lam i| ≤ t.p.ε i ^ 20
  small : full t.s.J t.j (t.c i).w ≤ t.p.ε i ^ 8

structure Given : Prop extends Setup t.r t.B t.σ, LongRange t.p t.r.f 1 t.Q t.h t.back where
  sound : t.p.Sound
  k_ok : t.j ≤ t.k+1
  scanner : t.s.Scanner V₁ (t.k+1)
  q : 0 < t.Q
  step : ∀ᶠ i in atTop, t.Step i
  lower_poly : t.p.Poly (fun i => full t.s.J (t.k+1) (t.c i).w)

structure Local (d : ℝ) (i : ℕ) : Prop extends (t.c i).Solution t.H t.s where
  baseline : LowBase t.p t.r.f i
  regular : Regular t.s.I (t.p.base i)
  near_input : ∀ x ∈ slab t.s.J, jnorm 21 ((t.c i).z - t.center i) x ≤ fee (t.h i) (-4)
  par_paid : t.s.Paid (t.h i) (t.k+1) (t.c i).par d
  w_paid : t.s.Paid (t.h i) (t.k+1) (t.c i).w d

variable {t}

namespace Given

variable (v : t.Given)
include v

lemma order : 50 ≤ t.j := v.sound.order

lemma level : 50 ≤ t.k+1 := v.order.trans v.k_ok

lemma k_large : 10 ≤ t.k := by have := v.level; omega

lemma late_tiny : ∀ᶠ i in atTop, Tiny (t.h i) := v.scale.eventually tiny

lemma eps_h : ∀ᶠ i in atTop, t.p.ε i ∈ Ioc 0 (t.h i) := by
  obtain ⟨n,pos,e⟩ := v.plant_scale
  filter_upwards [v.late_tiny,e] with i h he
  rw [he]
  exact ⟨pow_pos h.pos n, pow_le_of_le_one h.pos.le h.lt_one.le pos.ne'⟩

lemma low_w : ∀ᶠ i in atTop,
    (∀ x ∈ slab t.s.J, jnorm 21 (t.c i).w x ≤ fee (t.h i) (-7)) ∧
    |t.path.lam i| ≤ fee (t.h i) (-7) := by
  filter_upwards [v.scale.eventually (v.grid.fund t.j),v.step,v.eps_h] with i f s ep
  have bd : t.p.ε i ^ 8 ≤ fee (t.h i) (-8) := by
    rw [fee_neg, Real.rpow_ofNat]
    exact pow_le_pow_left₀ ep.1.le ep.2 8
  have paid : t.s.Paid (t.h i) t.j (t.c i).w (-8) :=
    ⟨v.grid,f.tiny,s.solves.regular,s.small.trans bd⟩
  constructor
  · intro x hx
    exact (paid.sup f (le_trans (by decide) v.order) x hx).trans (f.tiny.mono (by rarith))
  · exact s.lam.trans ((pow_le_pow_of_le_one ep.1.le (ep.2.trans f.tiny.lt_one.le)
      (by decide : 8 ≤ 20)).trans (bd.trans (f.tiny.mono (by rarith))))

lemma small {r} (pos : 0 < r) :
    ∀ᶠ i in atTop, t.p.Small r (t.path.lam i) (t.c i).w := by
  filter_upwards [v.step,v.low_w,v.scale.eventually
    ((decay (show (0:ℝ) < 7 by rarith)).eventually (ge_mem_nhds pos))] with i s low tiny
  have h : fee (t.h i) (-7) ≤ r := by rwa [fee_neg]
  exact ⟨s.solves.regular, fun x hx => ((jnorm_mono (by decide)).trans (low.1 x hx)).trans h,
    low.2.trans h⟩

lemma param_reg : ∀ᶠ i in atTop, Regular t.s.I (t.c i).par := by
  obtain ⟨r,pos,ok⟩ := v.sound.sensor
  filter_upwards [ok.regular,v.small pos] with i reg small
  exact reg.param small

lemma param_join : ∀ᶠ i in atTop, t.s.Join (t.c i).par (t.c (i+1)).par := by
  obtain ⟨r,pos,ok⟩ := v.sound.sensor
  filter_upwards [v.step,ok.seam,v.small pos,
    (tendsto_add_atTop_nat 1).eventually (v.small pos)] with i step seam a b
  rw [step.update] at b
  have e := seam _ _ _ a b
  intro y _
  have hy : tx 0 y ∈ slab (Ioo (-t.p.o) t.p.o) :=
    ⟨neg_lt_zero.mpr v.sound.margin,v.sound.margin⟩
  filter_upwards [(isOpen_slab isOpen_Ioo).mem_nhds hy] with x hx
  change t.p.param (i+1) (t.path.lam (i+1)) (t.c (i+1)).w x = _
  rw [step.update]
  exact (e hx).symm

lemma param_delta (k : ℕ) :
    ∀ᶠ i in atTop, ∀ x ∈ slab t.s.J,
      jnorm k ((t.c i).par - t.p.base i) x ≤ fee (t.h i) (-4) := by
  obtain ⟨r,pos,ok⟩ := v.sound.sensor
  obtain ⟨C,nc,est⟩ := ok.estimates k
  have z : t.p.Small r 0 0 :=
    ⟨Regular.zero, fun _ _ => by rw [jnorm_zero_fun]; exact pos.le, by rw [abs_zero]; exact pos.le⟩
  filter_upwards [v.scale.eventually (bill nc.le),est,v.low_w,v.small pos] with i cheap e low w
  have a : |t.path.lam i - 0| ≤ fee (t.h i) (-7) := by rw [sub_zero]; exact low.2
  have bound : ∀ x ∈ slab (Ioo 0 t.p.T), jnorm 1 ((t.c i).w - 0) x ≤ fee (t.h i) (-7) := by
    rw [sub_zero]
    intro x hx
    exact (jnorm_mono (by decide)).trans (low.1 x (v.grid.Icc_sub (Ioo_subset_Icc_self hx)))
  have b := (e.delay w z _ (right_mem_Icc.mpr v.grid.T_pos.le) _ a bound).1
  intro x hx
  have lt : x 0 < t.p.T + 3*t.p.o := hx.2.trans_lt (by rarith [v.grid.o])
  exact (b x (v.grid.range.slab hx) lt).trans
    ((cheap.mul (cheap.tiny.rate _)).pay (by rarith))

lemma near_z :
    ∀ᶠ i in atTop, ∀ x ∈ slab t.s.J,
      jnorm 21 ((t.c i).z - t.center i) x ≤ fee (t.h i) (-4) := by
  filter_upwards [v.param_delta 21, v.low_w,v.param_reg,v.sound.baseline.regular,
    v.step,v.late_tiny] with i e w p r s tiny
  intro x hx
  have h := v.grid.range.slab hx
  have eq : (t.c i).z - t.center i =
      fun y => (((t.c i).par - t.p.base i) y, (t.c i).w y) :=
    funext fun _ => Prod.ext rfl (sub_zero _)
  rw [eq, jnorm_prodMk ((p.sub r).cd t.s.open_I h) (s.solves.regular.cd t.p.isOpen_I h)]
  exact max_le (e x hx) ((w.1 x hx).trans (tiny.mono (by rarith)))

lemma poly_floor (m : ℕ) :
    ∃ d ≥ (0:ℝ), ∀ᶠ i in atTop, (t.p.ε i ^ m)⁻¹ ≤ fee (t.h i) d := by
  obtain ⟨n,-,e⟩ := v.plant_scale
  refine ⟨(n*m:ℕ),Nat.cast_nonneg _,?_⟩
  filter_upwards [v.late_tiny,e] with i tiny eq
  rw [eq, tiny.fee_nat,pow_mul]

lemma poly_of {f : ℕ → ℝ} (bd : ∀ᶠ i in atTop, f i ≤ fee (t.h i) d) :
    t.p.Poly f := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  use n
  filter_upwards [bd,v.late_tiny,v.eps_h] with i b tiny ep
  refine (b.trans (tiny.mono hn.le)).trans ?_
  rw [tiny.fee_nat, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos ep.1 _) (pow_le_pow_left₀ ep.1.le ep.2 _)

lemma locals :
    ∃ d ≥ (0:ℝ), ∀ᶠ i in atTop, t.Local d i := by
  obtain ⟨m,w⟩ := v.lower_poly
  obtain ⟨n,b⟩ := v.sound.baseline.high (t.k+1)
  obtain ⟨a,na,wf⟩ := v.poly_floor m
  obtain ⟨q,nq,bf⟩ := v.poly_floor n
  refine ⟨a+q+1, by positivity, ?_⟩
  filter_upwards [v.step,v.late_tiny,v.low,v.sound.baseline.regular,v.param_reg,
    v.near_z,w,b,wf,bf,v.param_delta (t.k+1)] with i s tiny low reg p near w b wf bf e
  have wr : Regular t.s.I (t.c i).w := s.solves.regular
  have par : t.s.Paid (t.h i) (t.k+1) (t.c i).par (a+q+1) := by
    have add := (Grid.Paid.pointwise v.grid tiny (p.sub reg) e).add
      (Grid.Paid.pointwise v.grid tiny reg fun x hx => (b x (v.grid.range.slab hx)).trans bf)
    rw [sub_add_cancel] at add
    exact add.up (by fee_arith [na,nq])
  exact {
    par := p
    w := wr
    dom := s.solves.dom
    eqn := fun x hx => sub_eq_zero.mp (s.solves.equation x hx)
    baseline := low
    regular := reg
    near_input := near
    par_paid := par
    w_paid := ⟨v.grid,tiny,wr,(w.trans wf).trans (tiny.mono (by rarith [nq]))⟩ }

lemma backward {p : ℕ → Prop} (hp : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, ∀ i ∈ Icc (t.back n) n, p i := by
  obtain ⟨l,w⟩ := eventually_atTop.1 hp
  filter_upwards [v.late.eventually (eventually_ge_atTop l)] with n hn i hi
  exact w i (hn.trans hi.1)

variable [FiniteDimensional ℝ P]

lemma safety :
    ∃ d ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ Icc (t.back n) n, t.Safe (t.h n) d i := by
  obtain ⟨d,nd,g⟩ := v.locals
  refine ⟨d,nd,?_⟩
  filter_upwards [v.backward g,v.scale.eventually (calib v.toSetup v.k_large),
    v.slow,v.backward (tail_mono v.mono),
    v.scale.eventually (bill (by positivity : (0:ℝ) ≤ 2^4))] with n ls cal slow mono cheap
  intro i hi
  have l := ls i hi
  have le := fee_anti cal.tiny (mono i hi n hi.2) nd
  have save : fee (t.h i) (-4) ≤ fee (t.h n) (-3) := by
    have lt := l.par_paid.tiny.pos.le
    rw [fee_neg,Real.rpow_ofNat]
    refine (pow_le_pow_left₀ lt (slow i hi) 4).trans ?_
    rw [mul_pow, ← Real.rpow_ofNat (t.h n), ← fee_neg]
    exact (cheap.mul (cal.tiny.rate _)).pay (by rarith)
  exact {
    toCalib := cal
    toSolution := l.toSolution
    baseline := l.baseline
    regular := l.regular
    near_input := fun x hx => (l.near_input x hx).trans save
    par_paid := ⟨v.grid,cal.tiny,l.par,l.par_paid.le.trans le⟩
    w_paid := ⟨v.grid,cal.tiny,l.w,l.w_paid.le.trans le⟩ }

theorem upgrade [Theory] :
    t.p.Poly (fun i => full t.s.J (t.k+2) (t.c i).w) := by
  obtain ⟨d,-,safe⟩ := v.safety
  obtain ⟨M,le,test⟩ := Grid.guard v.grid v.k_large v.scanner (t.allowance_one d) v.q
  have pos : 0 < M := zero_lt_one.trans_le ((t.allowance_one d).trans le)
  have bound : ∀ᶠ n in atTop, t.s.size t.k t.chain n ≤ fee (t.h n) M := by
    refine via_records v.scale v.mono pos ?_
    filter_upwards [safe,v.scale.eventually test,v.geometry,v.reach,
      v.backward v.param_join,v.backward v.step] with n slots guard geo reach j steps
    obtain ⟨g,sc⟩ := v.scene geo
    refine guard (t.back n) n g t.chain reach
      ⟨sc.rays,fun i hi => (slots i hi).slot sc hi,?_⟩
    intro i hi
    have hc := Ico_subset_Icc_self hi
    exact (slots i hc).transition
      (slots _ ⟨Nat.le_succ_of_le hi.1,hi.2⟩) (v.join (steps i hc).join)
      (j i hc) (steps i hc).reset
  refine v.poly_of (d:=2*M+10) ?_
  filter_upwards [safe,bound,v.late_tiny,v.reach] with n slots b tiny reach
  exact (slots _ (right_mem_Icc.mpr (Grid.span_le_back tiny reach).le)).finish le b

end Given
end Trial

theorem effective [FiniteDimensional ℝ P] [Theory] [FinitePropagation] [High.Theory]
    {r : Rig P} (w : r.Ok) :
    ∀ᶠ j in atTop, Effective r.f r.H r.χ j := by
  obtain ⟨B,σ,set⟩ := setup w
  obtain ⟨k₀,scanner⟩ := eventually_atTop.1 (set.grid.scanner V₁)
  filter_upwards [reproduction w,eventually_ge_atTop k₀] with j short hj
  refine ⟨short,1,⟨zero_lt_one,le_rfl⟩,?_⟩
  intro Q q p model sound h back long
  obtain ⟨u,rfl⟩ := r.complete model
  intro m hm path
  have order : 50 ≤ j := sound.order
  change j < m at hm
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  dsimp only
  intro steps lower
  have hk : j ≤ k+1 := by omega
  let t : Trial P := ⟨r,B,σ,u,j,Q,h,back,k,path⟩
  have v : t.Given := {
    toSetup := set
    toLongRange := long
    sound := sound
    k_ok := hk
    scanner := scanner (k+1) (hj.trans hk)
    q := q
    step := steps.mono fun _ ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩
    lower_poly := lower }
  exact v.upgrade

end Tail

public theorem makeAPI [Theory] [FinitePropagation] [High.Theory] : API where
  choose := by
    intro _ _ _ _ H f valid
    obtain ⟨r,rfl,rfl,w⟩ := Rig.build H f valid
    exact ⟨r.χ,w.cutoff,Tail.effective w⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Short.Run.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run
