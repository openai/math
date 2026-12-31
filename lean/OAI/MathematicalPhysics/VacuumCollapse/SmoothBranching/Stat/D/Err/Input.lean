module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Provider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Ledger

/-!
# Input estimates, setting up the statistical algorithm

Install the algorithm (with perturbative solver); obtain exact
polynomiality and echo. Verify that metric corrections meet the
constraints required of inputs to first-chaos synthesis.

Also, pay for the mean and the singleton coupling
between A and H. Both use the mean launch estimate; indeed the latter
charge is the variation of a mean. We use polynomial interpolation,
amplifying the appropriate metric directions.

Finally prove stability of the output under a nudge. This uses a lightweight
pass through the algorithm, separate from the main quantitative estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Freq]
local notation "N" => Freq.N
local notation "K" => NoiseSlot

/-! ## Setting up the algorithm

`Setup x δ e` holds our hypotheses on the record family and estimates
for the pieces provided to algorithm `e`. We will fix a record (`Stage`) and
perform `Visit`s (with single parts inputs) and `Run`s (with batches).

The perturbative solver is only needful for inputs to the equation
away from very low frequencies. In the quantitative proof, there will be
a saving of `δ` per step. Here we just set the depth.
-/

structure Plan where
  G : Hy (Set Core)
  R : Hy ℕ
  ag : ℝ
  divider : Hy Divider
  solve : Hy (Core → Unary)
  steps : ℕ
  degree : ℕ

structure Setup (x : Plan) (δ : ℝ) (e : Family (Engine K)) : Prop where
  reg : Regime x.G x.R
  ag : GoodAg x.ag
  pos : GoodDelta x.ag δ
  launch : Troupe.Good x.G x.R x.ag δ (fun d => e.troupe d)
  angle : Divider.Good x.divider
  solver : Wave.Solves x.G x.solve
  match_pw ⦃d : Hy Core⦄ : Ev (d ∈ x.G) → Matched d δ (e.troupe d) x.divider
  enough : 100 ≤ x.steps * δ
  script : Ev (∀ d ∈ x.G, Troupe.Exact x.R x.degree (e.troupe d))
  divide [UIdx] (d p q i) : e.divide d p q i = x.divider.b d p q (dyFreq i)
  solve [UIdx] (d l) : e.solve d l = repair d (x.solve d) l x.steps

structure Stage (x : Plan) (δ : ℝ) (e : Family (Engine K)) (d : Hy Core) : Prop
    extends Setup x δ e where
  mem : Ev (d ∈ x.G)

structure Visit (x : Plan) (δ : ℝ) (e : Family (Engine K)) (d : Hy Core) (u : Hy Parts) : Prop
    extends Stage x δ e d where
  use : CanUse d δ u

structure Run (x : Plan) (δ : ℝ) (e : Family (Engine K)) (d : Hy Core)
    {P : Hy Type} (U : Family (P → Parts)) : Prop extends Stage x δ e d where
  batch : Batch d δ U

variable {x : Plan} {δ : ℝ} {e : Family (Engine NoiseSlot)} {d : Hy Core} {u : Hy Parts}
  {P : Hy Type} {U : Family (P → Parts)}

theorem Setup.delta (h : Setup x δ e) : Delta δ := Err.delta h.ag h.pos

theorem Stage.bg (h : Stage x δ e d) : Background d := h.reg.background h.mem

theorem Stage.one (h : Stage x δ e d) : Troupe.GoodOne d x.ag δ (e.troupe d) := h.launch.one h.mem

theorem Stage.exact (h : Stage x δ e d) : Ev (Troupe.Exact x.R x.degree (e.troupe d)) :=
  (h.script.and h.mem).mono fun p => p.1 _ p.2

theorem Stage.matched (h : Stage x δ e d) : Matched d δ (e.troupe d) x.divider :=
  h.match_pw h.mem

theorem Run.visit (h : Run x δ e d U) (t : Family P) : Visit x δ e d (U t) :=
  ⟨h.toStage, h.batch t⟩

/-- Reduce the construction to estimates for each setup. -/
theorem of_setup
    {G : Hy (Set Core)} {R : Hy ℕ} {ag : ℝ}
    {cast : Family (Core → Troupe NoiseSlot)} {op : Hy Divider} {S : Hy (Core → Unary)}
    (impl : ∀ {y : Plan} {f : Family (Engine K)}, Setup y δ f →
      Quiet y.G y.R y.ag δ (fun d => (f.troupe d).wave) (f.master N))
    (hr : Regime G R) (ha : GoodAg ag) (hd : GoodDelta ag δ)
    (hc : Troupe.Good G R ag δ cast) (ho : Divider.Good op) (hs : Wave.Solves G S)
    (hm : ∀ ⦃d : Hy Core⦄, Ev (d ∈ G) → Matched d δ (cast d) op) :
    ∃ M : Family (Master K), Quiet G R ag δ (fun d => (cast d).wave) M := by
  obtain ⟨n, he⟩ := hc.exact
  obtain ⟨k, hk⟩ := exists_nat_gt (100 / δ)
  let y : Plan := ⟨G, R, ag, op, S, k, n⟩
  let f : Family (Engine K) := {
    troupe := cast
    divide := fun d p q i => op.b d p q (dyFreq i)
    solve := fun d l => repair d (S d) l k
  }
  have setup : Setup y δ f :=
    ⟨hr, ha, hd, hc, ho, hs, hm, (div_le_iff₀ (delta ha hd).1).mp hk.le, he,
      fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨_, impl setup⟩

/-! ## Exact conclusions -/

namespace Setup

variable (h : Setup x δ e)
include h

theorem law :
    ∃ n : ℕ, Ev (∀ d ∈ x.G, ∀ j : ℤ, (x.R : ℤ) ∣ j → e.Law d n j) := by
  refine ⟨max x.degree (x.steps + 1), ?_⟩
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
  filter_upwards [h.script, hd, h.reg.loops hd, h.angle.exact, h.solver.echo]
    with _ poly mem loop angle solve' j hj
  have loop' : scroll j d = d := by
    obtain ⟨k, rfl⟩ := hj
    rw [mul_comm]
    exact loop.scroll_mul k
  have L' := fun f : Tensor => lhs_scroll d f j
  have Q' := fun f g : Tensor => quadOp_scroll d f g j
  have T' := fun f g v : Tensor => cubicOp_scroll d f g v j
  simp only [loop'] at L' Q' T'
  exact {
    poly_wave s := ((poly d mem).poly_slot .wave s).mono (le_max_left ..)
    poly_mass s := ((poly d mem).poly_slot .mass s).mono (le_max_left ..)
    poly_solve := by
      simp only [h.solve]
      exact (poly_repair ..).mono (le_max_right ..)
    echo_wave s v := (poly d mem).echo .wave j hj v s
    echo_mass s v := (poly d mem).echo .mass j hj v s
    echo_L := L'
    echo_Q := Q'
    echo_T := T'
    echo_divide p q i f g := by
      rw [h.divide]
      simpa only [loop'] using angle.b_scroll d p q _ f g j
    echo_solve l f := by
      rw [h.solve, h.solve]
      exact echo_repair d _ j (by simpa only [loop'] using solve' d j) L' Q' _ l f
  }

theorem polynomial : ∃ n : ℕ,
    Ev (∀ d ∈ x.G, ∀ g, LinePoly n (fun u => (e.master N d u).X N g)) :=
  let ⟨a, ha⟩ := h.law
  ⟨(a + 3) ^ 7, ha.mono fun hl d hd g => ((hl d hd 0 (dvd_zero _)).X N g).poly⟩

theorem echo : Ev (∀ d ∈ x.G, ∀ j : ℤ, (x.R : ℤ) ∣ j →
    ∀ u g, (e.master N d (scroll j u)).X N g = scroll j ((e.master N d u).X N g)) :=
  let ⟨_, ha⟩ := h.law
  ha.mono fun hl d hd j hj u g => ((hl d hd j hj).X N g).echo u

theorem origin [WickTheory] :
    Ev (∀ d ∈ x.G, ∀ u, Origin N (e.troupe d).wave u (e.master N d u)) :=
  h.script.mono fun hp d hd u => e.origin N d u (hp d hd)

end Setup

/-! ## Polynomial cardinalities -/

/-- Index set of polynomial size. -/
class Modest (J : Hy Type) [∀ [UIdx], Fintype J] : Prop where
  card : ↑(Fintype.card J) ≲[poly] 1

instance : Modest Unit :=
  ⟨.const _⟩

theorem card_poly (J : Hy Type) [∀ [UIdx], Fintype J] [Modest J] :
    ↑(Fintype.card J) ≲[poly] 1 := Modest.card

instance : Modest NoiseSlot :=
  ⟨by have h : ↑(Fintype.card NoiseSlot) ≲ 3 * N ^ 12 :=
        Bound.of_le (.of_forall (Nat.cast_nonneg _)) noise_card
      fgrow [h, Freq.tame]⟩

instance {I : Hy Type} [∀ [UIdx], Fintype I] [Modest I]
    {J : Hy Type} [∀ [UIdx], Fintype J] [Modest J] : Modest (I × J) :=
  ⟨by
    simp only [Fintype.card_prod, Nat.cast_mul]
    fgrow [card_poly I, card_poly J]⟩

theorem univ_poly (J : Hy Type) [∀ [UIdx], Fintype J] [Modest J] :
    ↑(Finset.univ : Finset J).card ≲[poly] 1 := by
  simp only [Finset.card_univ]
  exact card_poly _

/-! ## Tuning the metric input

The metric uses the slots up to the knee. The tiny gain of 0.005
derivatives (in sup) will also let us compare it with its low part.
-/

/-- Linearized gradient on arbitrary inputs (via jets). -/
def grad (i : Fin 4) : Unary where
  toFun f z := (jPhys f z).part (.grad i)
  map_add' _ _ := funext fun _ => by rw [jPhys_add]; rfl
  map_smul' _ _ := funext fun _ => by rw [jPhys_smul]; rfl

variable {r : Prop} {a b α β : ℝ} {f g : Hy Tensor}

/-- Price on the metric including a slice price on its derivatives. -/
structure Tuned (α : ℝ) (f : Hy Tensor) (a : ℝ) : Prop where
  crest : Crest False α f a
  slice (i : Fin 4) : Strip False α (grad i f) a

variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI]

-- Internal steps use common package hypotheses.

set_option linter.unusedSectionVars false

theorem Crest.rpd_eq (h : Crest r α f a) (i : Fin 4) : Ev (Cyl.rpd i f = grad i f) :=
  (h.stamp.nice.cd h.stamp.scale.tame.nz 2).mono fun hf => funext fun z =>
    physSlot_eq hf z (.grad i)

theorem Crest.gradient (h : Crest r α f a) (i : Fin 4) : Crest r α (grad i f) (α + a) :=
  (of_stamp (h.stamp.rpd i) (Npow.order _) ((Npow.order _).mul (Npow.order _))).congr (h.rpd_eq i)

theorem Strip.gradient (h : Strip r α f a) (i : Fin 4) : Strip r α (grad i f) (α + a) :=
  (of_slip (h.slip.rpd i) (Npow.order _) ((Npow.order _).mul (Npow.order _))).congr
    (h.crest.rpd_eq i)

namespace Tuned

theorem mono (h : Tuned α f a) (le : a ≤ b) : Tuned α f b :=
  ⟨h.crest.mono le, fun i => (h.slice i).mono le⟩

theorem wide (h : Tuned α f a) (hb : Span β) (le : α ≤ β) : Tuned β f a :=
  ⟨h.crest.wide hb le, fun i => (h.slice i).wide hb le⟩

theorem congr (h : Tuned α f a) (e : Ev (f = g)) : Tuned α g a :=
  ⟨h.crest.congr e, fun i => (h.slice i).congr (e.mono (congrArg _))⟩

theorem add (h : Tuned α f a) (k : Tuned α g a) : Tuned α (f + g) a :=
  ⟨h.crest.add k.crest, fun i => by simp only [map_add]; exact (h.slice i).add (k.slice i)⟩

theorem smul (h : Tuned α f a) (c : ℝ) : Tuned α (c • f) a :=
  ⟨h.crest.smul c, fun i => by simp only [map_smul]; exact (h.slice i).smul c⟩

theorem rsmul (h : Tuned α f a) {z : Hy ℝ} (hz : z ≲ₛ Npow b) : Tuned α (z • f) (b + a) :=
  ⟨h.crest.rsmul hz, fun i => by simp only [map_smul]; exact (h.slice i).rsmul hz⟩

theorem sum {s : Hy (Finset ℕ)} {F : Hy (ℕ → Tensor)}
    (hs : Few s) (ha : Span α)
    (h : ∀ i : Hy ℕ, Ev (i ∈ s) → Tuned α (F i) a) :
    Tuned α (∑ i ∈ s, F i) a where
  crest := .sum hs ha fun i hi => (h i hi).crest
  slice j := by simp only [map_sum]; exact .sum hs ha fun i hi => (h i hi).slice j

theorem strong {v : Hy Seed}
    (h : Tuned (1 - gap) v.1 (-1 - δ))
    (l : LightCost subpow v.2 (radius N δ)) :
    Troupe.Strong δ v where
  launch := l
  metric := h.crest.nice knee_order (radius_order _) le_rfl
  gradient i :=
    ((h.slice i).congr ((h.crest.rpd_eq i).mono Eq.symm)).envelope (radius_order _) le_rfl

/-- Amplifying tangent directions. -/
theorem amplify {v : Hy Seed} (h : Tuned (1 - gap) v.1 (-1 - δ))
    (l : LightCost subpow v.2 (radius N δ))
    (k : Tuned (1 - gap) f (-1 - 2 * δ)) (c : ℝ) :
    Troupe.Strong δ (v + c • (Npow δ • f, (0 : Launch))) := by
  refine strong (h.add (((k.rsmul (Npow.le le_rfl)).mono (by fees)).smul c)) ?_
  simpa only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] using l

end Tuned

theorem knee_span : Span (1 - gap) := by fees

theorem Strip.tune (h : Strip r α f a)
    (le : a + 1.5 * α ≤ b) : Tuned α f b :=
  have k := h.wide h.span le_rfl
  ⟨k.crest.mono le, fun i => (k.gradient i).mono (by fees [le, h.span])⟩

theorem Crest.tune (h : Crest r α f a)
    (le : α + a ≤ b) : Tuned α f b :=
  have k := h.wide h.span le_rfl
  ⟨k.mono (by fees [le, h.span]), fun i => (k.strip.gradient i).mono le⟩

namespace Visit

variable (h : Visit x δ e d u)
include h

theorem tune {q : Hy ℝ} (hq : HasOrder q α) (ha : Span α) :
    Tuned α (Parts.through N q u) (-1 - δ) := by
  simp only [← inside_sum]
  refine .sum (Few.inside _) ha fun _ hi => ?_
  have di := Inside.dyad hi
  exact .wide ((strip_slot h.use di).tune (by fees [di.span])) ha (Inside.le hi hq)

theorem w : Tuned (1 - gap) (Parts.w N u) (-1 - δ) :=
  h.tune knee_order knee_span

theorem strong : Troupe.Strong δ (controls N u) :=
  Tuned.strong h.w h.use.launch

theorem small : Troupe.Small δ (controls N u) :=
  h.strong.toSmall

theorem gradient (j : Fin 4) :
    CNice subpow (knee N) (radius N δ * knee N ^ (0.995 : ℝ)) (Cyl.rpd j (Parts.w N u)) := by
  suffices g : Crest False (1-gap) (grad j (Parts.w N u)) (-1 - δ + (1-gap) * 0.995) by
    exact (g.congr ((h.w.crest.rpd_eq j).mono Eq.symm)).nice
      knee_order ((radius_order _).mul (knee_order.rpow _)) le_rfl

  simp only [Parts.w, ← inside_sum, map_sum]
  refine .sum (Few.inside _) knee_span fun _ hi => ?_
  have le := Inside.le hi knee_order
  exact ((((strip_slot h.use (Inside.dyad hi)).gradient j).crest).wide knee_span le).mono
    (by fees [le])

theorem lo : Tuned x.ag (Parts.lo N x.ag u) (-1 - δ) :=
  h.tune (Npow.order x.ag) (by fees [h.ag])

theorem slim : Tuned (1-gap) (Parts.lo N x.ag u) (-1 - δ) :=
  h.lo.wide knee_span (by fees [h.ag])

theorem slow : Troupe.Slow x.ag δ (Parts.lo N x.ag u, u.2) where
  metric := h.slim.crest.nice knee_order (radius_order _) le_rfl
  launch := h.use.launch
  metric_slow := h.lo.crest.nice (Npow.order _) (radius_order _) le_rfl

theorem tail : Tuned (1-gap) (Parts.w N u - Parts.lo N x.ag u) (-1 - 2 * δ) := by
  refine Tuned.congr ?_ (between_sum (ord_le (Npow.order x.ag) knee_order (by fees [h.ag])) u)
  refine .sum (Few.between ..) knee_span fun _ hi => ?_
  exact .wide ((strip_slot h.use (Between.dyad hi)).tune (by
    fees [Between.ge hi (Npow.order _), h.ag, h.pos])) knee_span (Between.le hi knee_order)

end Visit

theorem Run.zero (h : Run x δ e d U) : Run x δ e d (fun _ : P => 0) :=
  ⟨h.toStage, fun _ => {
    launch := .zero
    slot := fun _ _ => {
      bundle := .zero
      slice := .zero
      eqn := by
        change CSlice subpow (L d 0) _
        simp only [map_zero]
        exact .zero
    }
    stop := .of_forall fun [_] _ _ => rfl
  }⟩

theorem Run.openEst [∀ [UIdx], Nonempty P] (h : Run x δ e d U) :
    Troupe.OpenEst δ (e.troupe d) (fun t => controls N (U t)) := by
  refine h.one.batch ⟨fun t => (h.visit t).small, U, .of_forall (by intros; rfl), ?_⟩
  intro t i hi
  have k := (h.batch t).slot hi
  exact ⟨k.bundle.low, k.slice⟩

/-! ## The mean and the variation charge -/

theorem Stage.low_mean (h : Stage x δ e d) {v : Hy Seed}
    (hv : Troupe.Small δ v) (hc : Crest False 1 v.1 (-1 - δ)) :
    CLow N ((e.troupe d).mean d v.1 v) := by
  refine CBundle.low (tight := False) (CBundle.hsum (univ_poly K) ?_)
  intro s _
  obtain ⟨_, ha⟩ := ((h.one.packet .wave hv s).bundle (α := False)).exists_stamp Freq.scale
  have mix := BandMix.low (a := False) (b := False) Freq.scale (.refl _) (.refl _)
  exact (ha.quadOp ha h.bg mix).bundle.add
    (((hc.out Freq.order).cubicOp ha ha h.bg mix mix).bundle.const_smul (.const 3))

theorem payTop : Ev (N ≤ Npow 1) := .of_forall Npow.one.ge

theorem amplify_eq (δ : ℝ) (f : Hy Tensor) :
    Ev ((f, (0 : Launch)) = (Npow δ)⁻¹ • (Npow δ • f, 0)) := by
  filter_upwards [(Npow.tame δ).nz] with _ h
  exact Prod.ext (inv_smul_smul₀ h _).symm (smul_zero _).symm

theorem Delta.amplify (h : Delta δ) : (Npow δ)⁻¹ * radius N δ ≲ₛ Npow (target δ) :=
  ((Npow.order _).inv.mul (radius_order _)).le (Npow.order _) (by fees [h])

/-- For slow seeds, given the bandwidth qualification on the gas term,
we can pay directly for the mean. -/
theorem Stage.slow_mean (h : Stage x δ e d) {v : Hy Seed}
    (hv : Troupe.Slow x.ag δ v) (hc : Crest False 1 v.1 (-1 - δ)) (hf : CLow N (mist d v.1 v.2)) :
    Paid d 1 ((e.troupe d).mean d v.1 v + mist d v.1 v.2) (target δ) := by
  have g := (h.low_mean hv.toSmall hc).add hf
  have c : Crest False 1 ((e.troupe d).mean d v.1 v + mist d v.1 v.2) (-1.8) :=
    .of_stamp ⟨Freq.scale, Npow.tame _, g.bundle, h.one.smooth hv⟩ Freq.order (Npow.order _)
  exact c.strip.pay le_rfl (by fees [h.delta])

namespace Visit

variable (h : Visit x δ e d u)
include h

theorem mean (g : Family Dice) (hf : CLow N (fog N x.ag d u)) :
    Paid d 1 (fog N x.ag d u + (e.scene N d u g).M) (target δ) := by
  let m : Hy (Seed → Tensor) := fun v => (e.troupe d).mean d v.1 v
  let v : Hy Seed := (Parts.lo N x.ag u, u.2)
  let f : Hy Tensor := Parts.w N u - Parts.lo N x.ag u
  have step : Paid d 1 (m (v + (f, 0)) - m v) (target δ) := by
    intro π
    refine π.trans (π.step (g := m) (f := (e.troupe d).mean d 0 0)
      (h.exact.mono fun k => k.poly_mean_diag d)
      ?_ (amplify_eq δ f) ((Npow.order _).inv.le .one (by fees [h.delta]))) h.delta.amplify
    intro c
    exact h.one.rough (Tuned.amplify (v := v) h.slim h.use.launch h.tail c)
      (.inl (.of_forall rfl)) payTop π
  have slow : Paid d 1 (m v + fog N x.ag d u) (target δ) :=
    h.slow_mean h.slow (h.slim.crest.wide .one (by fees)) hf
  refine (step.add slow).congr (.of_forall ?_)
  intro
  have e' : v + (f, 0) = controls N u :=
    Prod.ext (add_sub_cancel _ _) (add_zero _)
  rw [← add_assoc, sub_add_cancel, e']
  exact add_comm _ _

theorem head (g : Family Dice)
    (hz : ∀ ⦃i : Hy ℕ⦄, Active i →
      Crest True (level i) ((e.scene N d u g).z i) (-1.5 - 0.5 * level i)) :
    Paid d 1 (e.head N d u g (e.H3 N d u)) (target δ) := by
  let f : Hy Tensor := (e.scene N d u g).r N
  have hf : Tuned (1-gap) f (-1 - 2 * δ) := by
    refine .sum Few.lower knee_span fun _ hi => ?_
    have le := Lower.le hi
    exact .wide ((hz (Lower.active hi)).tune (by fees [le, h.delta])) knee_span le
  have variation : Paid d 1
      (linDiff ((e.troupe d).mean d 0) (controls N u) (f, 0)) (target δ) := by
    intro π
    refine π.trans (π.linDiff (f := (e.troupe d).mean d 0 0)
      (h.exact.mono fun k => k.poly_mean d 0) ?_ (amplify_eq δ f)) h.delta.amplify
    intro c
    exact h.one.rough (Tuned.amplify (v := controls N u) h.w h.use.launch hf c)
      (.inr (.of_forall rfl)) payTop π
  refine (variation.smul 2⁻¹).congr ?_
  filter_upwards [h.exact] with _ k
  change (2 : ℝ)⁻¹ • linDiff ((e.troupe d).mean d 0) (controls N u)
    ((e.scene N d u g).r N, 0) = _
  rw [← e.image_head N d u g k]
  exact inv_smul_smul₀ (by fees) _

end Visit

/-! ## Nudging

Here we only need stability modulo tiny errors at a common input. For
this purpose we traverse the algorithm checking rough bandwidth
(simultaneously on the two backgrounds), independently of the more
specific prices.

In particular when using a dyad we are free to take its actual
frequency order, even above 1, for the equation and packet tests; and we
need no cost for a wire. The insertion step uses interpolation to
preserve stability of the directional derivative. -/

theorem Few.poly_card {I : Hy Type} {S : Family (Finset I)} (h : Few S) :
    ↑S.card ≲[poly] 1 := by
  unfold Few at h
  exact h.mono subpow_le_poly

structure Twin (d d' : Hy Core) (r : Prop) (α : ℝ) (F : Hy (Core → Tensor)) : Prop where
  left : CBundle r (Npow α) (F d)
  right : CBundle r (Npow α) (F d')
  near : F d ≋ F d'

structure Pairing (x : Plan) (δ : ℝ) (e : Family (Engine K)) (d d' : Hy Core)
    (u : Hy Parts) : Prop where
  left : Visit x δ e d u
  right : Visit x δ e d' u
  near : Nudge d d'

variable {d' : Hy Core} {F G : Hy (Core → Tensor)}

namespace Twin

theorem fixed (hf : Crest r α f a) : Twin d d' r α (fun _ => f) :=
  ⟨hf.stamp.bundle, hf.stamp.bundle, .refl _⟩

theorem zero : Twin d d' r α (fun _ => 0) :=
  ⟨.zero, .zero, .refl _⟩

theorem low (h : Twin d d' r α F) (le : α ≤ β) : Twin d d' False β F :=
  ⟨h.left.broaden (Npow.le le), h.right.broaden (Npow.le le), h.near⟩

theorem neg (h : Twin d d' r α F) : Twin d d' r α (fun c => -F c) :=
  ⟨h.left.neg, h.right.neg, h.near.neg⟩

theorem add (h : Twin d d' r α F) (k : Twin d d' r α G) :
    Twin d d' r α (fun c => F c + G c) :=
  ⟨h.left.add k.left, h.right.add k.right, h.near.add k.near⟩

theorem sub (h : Twin d d' r α F) (k : Twin d d' r α G) :
    Twin d d' r α (fun c => F c - G c) :=
  ⟨h.left.sub k.left, h.right.sub k.right, h.near.sub k.near⟩

theorem rsmul (h : Twin d d' r α F) {z : Hy ℝ} (hz : z ≲[poly] 1) :
    Twin d d' r α (fun c => z • F c) := by
  refine ⟨h.left.const_smul hz, h.right.const_smul hz, fun t => ?_⟩
  simp only [dist_eq_norm, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  fgrow [h.near.norm_sub t, hz]

theorem smul (h : Twin d d' r α F) (z : ℝ) : Twin d d' r α (fun c => z • F c) :=
  h.rsmul (.const z)

theorem congr (h : Twin d d' r α F) (l : Ev (F d = G d)) (r' : Ev (F d' = G d')) :
    Twin d d' r α G :=
  ⟨h.left.congr l, h.right.congr r', (Fuzz.of_eq l).symm.trans (h.near.trans (.of_eq r'))⟩

theorem stable : Stable poly (Twin d d' r α) where
  zero := zero
  add := add
  smul hz h := h.rsmul hz
  congr h e := h.congr (e.mono (congrFun · d)) (e.mono (congrFun · d'))

variable {I : Hy Type} [Micro.Testable I] {F : Family (Core → I → Tensor)}

theorem hsum {s : Family (Finset I)} (hs : ↑s.card ≲[poly] 1)
    (hf : ∀ i : Family I, Ev (i ∈ s) → Twin d d' r α (fun c => F c i)) :
    Twin d d' r α (fun c => ∑ i ∈ s, F c i) :=
  ⟨.hsum hs (fun i hi => (hf i hi).left), .hsum hs (fun i hi => (hf i hi).right),
    .hsum hs (fun i hi => (hf i hi).near)⟩

theorem sum [∀ [UIdx], Fintype I] [Modest I]
    (hf : ∀ i : Family I, Twin d d' r α (fun c => F c i)) :
    Twin d d' r α (fun c => ∑ i, F c i) :=
  hsum (univ_poly _) fun i _ => hf i

end Twin

theorem Twin.interpolate {g : Hy (Core → Seed → Tensor)} {v w : Hy (Core → Seed)}
    {n : ℕ} {z : Hy ℝ}
    (hl : Ev (LinePoly n (g d))) (hr : Ev (LinePoly n (g d'))) (hz : Tame z)
    (h : ∀ t : ℝ, Twin d d' r α (fun c => g c (v c + t • (z • w c)))) :
    Twin d d' r α (fun c => linDiff (g c) (v c) (w c)) := by
  let u := Curve.grid n
  have rate : Twin d d' r α
      (∑ i, fun c => Curve.weights u 1 i • g c (v c + u i • (z • w c))) :=
    Twin.stable.sum fun i _ => (h (u i)).smul _
  refine (rate.rsmul hz.inv.1).congr ?_ ?_
  · exact (hl.and hz.nz).mono fun ⟨p, q⟩ => by
      rw [Finset.sum_apply, ← p.interp (Curve.grid_injective _), p.diff_smul, inv_smul_smul₀ q]
  · exact (hr.and hz.nz).mono fun ⟨p, q⟩ => by
      rw [Finset.sum_apply, ← p.interp (Curve.grid_injective _), p.diff_smul, inv_smul_smul₀ q]

theorem Twin.shrink (h : Twin d d' r (1-gap) F) (b : ℝ) :
    ∃ z : Hy ℝ, Tame z ∧
      Crest r (1-gap) (z • F d) b ∧ Crest r (1-gap) (z • F d') b := by
  obtain ⟨_, hl⟩ := h.left.exists_stamp knee_span.scale
  obtain ⟨a, ha⟩ := hl.tame.exists_exponent
  have l : Crest r (1-gap) (F d) a := hl.adjust ha
  have r' : Crest r (1-gap) (F d') a := l.stamp.fuzz h.right.low.reg h.near
  have le := Npow.le (le_refl (b-a))
  exact ⟨_, Npow.tame _, (l.rsmul le).mono (by fees), (r'.rsmul le).mono (by fees)⟩

theorem Visit.shift (h : Visit x δ e d u) (hf : Crest False (1-gap) f (-1-δ)) (c : ℝ) :
    Troupe.Small δ (controls N u + (c • f, 0)) where
  metric := (h.w.crest.add (hf.smul c)).nice knee_order (radius_order _) le_rfl
  launch := by simpa only [Prod.snd_add, add_zero] using h.small.launch

theorem Twin.proj (h : Twin d d' r α F) {i : Hy ℕ} (hi : Dyad i) :
    Twin d d' True (rate i) (fun c => lp i (F c)) :=
  ⟨(h.left.low.reg.bundle_cLP hi.scale).freq (widen_in hi.order hi.scale),
   (h.right.low.reg.bundle_cLP hi.scale).freq (widen_in hi.order hi.scale),
   h.near.cLP h.left.low.reg h.right.low.reg hi.scale.pos⟩

theorem two : Span 2 := by fees

namespace Pairing

variable (k : Pairing x δ e d d' u)
include k

theorem lhs (hf : Twin d d' r α F) (ha : Span α) :
    Twin d d' r α (fun c => L c (F c)) :=
  let ⟨_, f₁⟩ := hf.left.exists_stamp ha.scale
  let ⟨_, f₂⟩ := hf.right.exists_stamp ha.scale
  ⟨(f₁.lhs k.left.bg).bundle, (f₂.lhs k.right.bg).bundle,
   k.near.lhs k.left.bg k.right.bg hf.near hf.left.low.reg hf.right.low.reg⟩

theorem quad {s v : Prop} {γ : ℝ} (hf : Twin d d' r α F) (hg : Twin d d' s β G)
    (ha : Span α) (hb : Span β) (mix : Mix r α s β v γ) :
    Twin d d' v γ (fun c => Q c (F c) (G c)) :=
  let ⟨_, f₁⟩ := hf.left.exists_stamp ha.scale
  let ⟨_, f₂⟩ := hf.right.exists_stamp ha.scale
  let ⟨_, g₁⟩ := hg.left.exists_stamp hb.scale
  let ⟨_, g₂⟩ := hg.right.exists_stamp hb.scale
  ⟨(f₁.quadOp g₁ k.left.bg mix).bundle, (f₂.quadOp g₂ k.right.bg mix).bundle,
   k.near.quadOp k.left.bg k.right.bg hf.near hg.near hf.left.low.reg hg.left.low.reg
     hf.right.low.reg hg.right.low.reg⟩

theorem chain {H : Hy (Core → Tensor)}
    (hf : Twin d d' False 2 F) (hg : Twin d d' False 2 G) (hh : Twin d d' False 2 H) :
    Twin d d' False 2 (fun c => T c (F c) (G c) (H c)) :=
  let ⟨_, f₁⟩ := hf.left.exists_stamp two.scale
  let ⟨_, f₂⟩ := hf.right.exists_stamp two.scale
  let ⟨_, g₁⟩ := hg.left.exists_stamp two.scale
  let ⟨_, g₂⟩ := hg.right.exists_stamp two.scale
  let ⟨_, h₁⟩ := hh.left.exists_stamp two.scale
  let ⟨_, h₂⟩ := hh.right.exists_stamp two.scale
  have mix : Mix False 2 False 2 False 2 := two.mix le_rfl le_rfl
  ⟨(f₁.cubicOp g₁ h₁ k.left.bg mix mix).bundle, (f₂.cubicOp g₂ h₂ k.right.bg mix mix).bundle,
   k.near.cubicOp k.left.bg k.right.bg hf.near hg.near hh.near hf.left.low.reg hg.left.low.reg
     hh.left.low.reg hf.right.low.reg hg.right.low.reg hh.right.low.reg⟩

end Pairing

theorem wave_range (ha : 0.1 ≤ α ∧ α ≤ 2) : Wave.Range (Npow α) :=
  let h := strong (Npow.order _) ha
  ⟨h.pos, h.lower, h.upper⟩

theorem Stage.solve_bundle (h : Stage x δ e d) (ha : 0.1 ≤ α ∧ α ≤ 2)
    (hf : CBundle True (Npow α) f) :
    CBundle True (Npow α) (x.solve d f) := by
  let t : Tariff subpow Unit :=
    { Accept := fun _ => True, free := by intros; trivial, congr := by intros; trivial
      map := by intros; trivial, convex := by intros; trivial }
  have cheap : t.RBill True (Npow α) (fun _ => f) 1 :=
    ⟨(show Span α by fees [ha]).scale, .one, fun _ => hf,
      fun _ _ => ⟨.of_forall one_ne_zero, trivial⟩⟩
  exact (h.solver.cost h.mem (wave_range ha) (by intro X g _; trivial) cheap).1.bundle ()

namespace Pairing

variable (k : Pairing x δ e d d' u)
include k

theorem step (ha : 0.1 ≤ α ∧ α ≤ 2) (hf : Twin d d' True α F) :
    Twin d d' True α (fun c => x.solve c (F c)) :=
  have hi := (show Loud α by fees [ha]).high
  ⟨k.left.solve_bundle ha hf.left, k.right.solve_bundle ha hf.right,
    k.left.solver.nudge k.left.mem k.right.mem k.near (wave_range ha)
      (hf.left.packet trivial hi) (hf.right.packet trivial hi) hf.near⟩

theorem moveTwin (hg : Twin d d' False β G) (hf : Twin d d' True α F)
    (ha : Span α) (hb : Span β) (lt : β < α) :
    Twin d d' True α (fun c => move c (G c) (F c)) :=
  (k.lhs hf ha).add ((k.quad hg hf hb ha (ha.right lt)).smul 2)

theorem solve (hg : Twin d d' False β G) (hf : Twin d d' True α F)
    (ha : 0.1 ≤ α ∧ α ≤ 2) (hb : Span β) (lt : β < α) :
    Twin d d' True α (fun c => -e.solve c (G c) (F c)) := by
  suffices ∀ n, Twin d d' True α (fun c => repair c (x.solve c) (G c) n (F c)) by
    exact ((this x.steps).congr (G := fun c => e.solve c (G c) (F c))
      (.of_forall (by intro; rw [k.left.solve])) (.of_forall (by intro; rw [k.left.solve]))).neg
  intro n
  induction n generalizing F with
  | zero => simp only [repair_zero]; exact .zero
  | succ n ih =>
    have s := k.step ha hf
    simp only [repair_succ, miss_apply]
    exact s.add (ih (hf.sub (k.moveTwin hg s (by fees [ha]) hb lt)))

variable {i : Hy ℕ}

theorem coolTwin : Twin d d' False 0.39 (fun _ => cool N u) :=
  .fixed (crest_o k.left.use)

theorem wTwin : Twin d d' False (1-gap) (fun _ => Parts.w N u) :=
  .fixed k.left.w.crest

theorem dyadSolve (hi : Active i) (hf : Twin d d' True (rate i) F) :
    Twin d d' True (rate i) (fun c => -e.solve c (cool N u) (F c)) :=
  k.solve k.coolTwin hf (by fees [hi.bounds]) (by fees) (by fees [hi.bounds])

theorem hardSolve (hf : Twin d d' True 1 F) :
    Twin d d' True 1 (fun c => -e.solve c (Parts.w N u) (F c)) :=
  k.solve k.wTwin hf (by fees) knee_span (by fees)

theorem launch (v : Hy (Core → Seed))
    (l : Troupe.Small δ (v d)) (r : Troupe.Small δ (v d'))
    (m : (v d).1 ≋ (v d').1) (c : Ev ((v d).2 = (v d').2))
    (a : PartRole) (s : Family K) :
    Twin d d' True 1 (fun c => (e.troupe c).field a (v c) s) :=
  ⟨(k.left.one.packet a l s).bundle.freq (widen_in Freq.order Freq.scale),
   (k.right.one.packet a r s).bundle.freq (widen_in Freq.order Freq.scale),
   k.left.launch.near k.left.mem k.right.mem k.near l r m c a s⟩

theorem A (s : Family K) : Twin d d' True 1 (fun c => e.A N c u s) :=
  k.launch (fun _ => controls N u) k.left.small k.right.small (.refl _) (.of_forall rfl) .wave s

theorem zShort (hi : Active i) (s : Family (K × K)) :
    Twin d d' True (rate i) (fun c => e.zShort N c u i s) := by
  have a := k.A s.1
  have b := k.A s.2
  have wo := widen_out Freq.order (r := True) .one
  have wi := widen_in hi.dyad.order (r := True) hi.dyad.scale
  have sn := strong Freq.order (by fees)
  have di := hi.loud_dyad.at hi.dyad.order
  have t : Twin d d' True (rate i) (fun c =>
      x.divider.b c N N (dyFreq i) (e.A N c u s.1) (e.A N c u s.2)) :=
    ⟨(k.left.angle.bundle k.left.bg sn sn di (a.left.freq wo) (b.left.freq wo)).freq wi,
     (k.right.angle.bundle k.right.bg sn sn di (a.right.freq wo) (b.right.freq wo)).freq wi,
     k.left.angle.fuzz k.left.bg k.right.bg k.near sn sn di
       (a.left.freq wo) (b.left.freq wo) (a.right.freq wo) (b.right.freq wo) a.near b.near⟩
  refine t.neg.congr (.of_forall ?_) (.of_forall ?_) <;>
    intro <;> rw [Engine.zShort, k.left.divide]

theorem looseA (s : Family K) : Twin d d' False 2 (fun c => e.A N c u s) :=
  (k.A s).low (by fees)

theorem raw (hf : Twin d d' False 2 F) (hg : Twin d d' False 2 G) :
    Twin d d' False 2 (fun c => Q c (F c) (G c)) :=
  k.quad hf hg two two (two.mix le_rfl le_rfl)

theorem pair (s : Family (K × K)) : Twin d d' False 2 (fun c => e.pairLoad N c u s) :=
  let a := k.looseA s.1
  let b := k.looseA s.2
  (k.raw a b).add ((k.chain (k.wTwin.low (by fees)) a b).smul 3)

theorem Z (hi : Active i) (s : Family (K × K)) :
    Twin d d' True (rate i) (fun c => e.Z N c u i s) :=
  have l := k.zShort hi s
  l.add (k.dyadSolve hi (((k.pair s).proj hi.dyad).add
    (k.moveTwin k.coolTwin l hi.dyad.span (by fees) (by fees [hi.bounds]))))

theorem lowerZ (s : Family (K × K)) :
    Twin d d' False (1-gap) (fun c => e.r N c u s) :=
  .hsum Few.lower.poly_card fun i (hi : Lower i) =>
    (k.Z hi.active s).low
      (hi.active.dyad.order.of_le knee_order (Ev.mono hi fun h => (mem_lower.mp h).2))

theorem zHigh (s : Family (K × K)) :
    Twin d d' False 2 (fun c => e.zHigh N c u s) :=
  .hsum Few.upper.poly_card fun _ (hi : Upper _) =>
    (k.zShort hi.active s).low (by fees [hi.active.bounds])

-- Keep this projection opaque so Nanoda need not unfold the tensor perturbations.
omit k in
private theorem sameLaunch (v : Seed) (a b : Tensor) :
    (v + (a, 0)).2 = (v + (b, 0)).2 := rfl

theorem pulse (s : Family K) (p : Family (K × K)) :
    Twin d d' True 1 (fun c => e.insert N c u s p) := by
  have low := k.lowerZ p
  obtain ⟨z, hz, l, r⟩ := low.shrink (-1-δ)
  refine Twin.interpolate (g := fun c v => (e.troupe c).wave v s)
    (k.left.exact.mono fun h => h.poly_slot .wave s)
    (k.right.exact.mono fun h => h.poly_slot .wave s) hz ?_
  intro t
  simp only [Prod.smul_mk, smul_zero]
  refine k.launch _ (k.left.shift l t) (k.right.shift r t) ?_ ?_ .wave s
  · exact k.wTwin.near.add ((low.rsmul hz.1).smul t).near
  · apply Ev.of_forall
    intro
    exact sameLaunch _ _ _

theorem H3 (s : Family (K × K × K)) : Twin d d' True 1 (fun c => e.H3 N c u s) :=
  k.pulse s.1 s.2

theorem H1 (s : Family K) : Twin d d' True 1 (fun c => e.H1 N c u s) :=
  .add (.sum fun _ => k.pulse _ _) (.sum fun _ => k.pulse _ _)

theorem triple (s t v : Family K) : Twin d d' False 2 (fun c => e.triple N c u s t v) :=
  k.chain (k.looseA s) (k.looseA t) (k.looseA v)

theorem kick (s : Family K) (p : Family (K × K)) :
    Twin d d' False 2 (fun c => e.kick N c u s p) :=
  k.raw (k.looseA s) (k.zHigh p)

theorem p3 (s : Family (K × K × K)) : Twin d d' False 2 (fun c => e.p3 N c u s) :=
  (k.triple s.1 s.2.1 s.2.2).add ((k.kick s.1 s.2).smul 2)

theorem p1 (s : Family K) : Twin d d' False 2 (fun c => e.p1 N c u s) := by
  refine Twin.sub ?_ ((k.launch (fun _ => controls N u) k.left.small k.right.small
    (.refl _) (.of_forall rfl) .mass s).low (by fees))
  refine Twin.add ?_ ?_
  · apply Twin.smul
    exact .sum fun _ => k.triple _ _ _
  · apply Twin.smul
    exact .add (.sum fun _ => k.kick _ _) (.sum fun _ => k.kick _ _)

theorem V3 (hi : Active i) (s : Family (K × K × K)) :
    Twin d d' True (rate i) (fun c => e.V3 N c u i s) :=
  k.dyadSolve hi ((k.p3 s).proj hi.dyad)

theorem V1 (hi : Active i) (s : Family K) :
    Twin d d' True (rate i) (fun c => e.V1 N c u i s) :=
  k.dyadSolve hi ((k.p1 s).proj hi.dyad)

theorem return3 (a : Family (K × K)) (b : Family (K × K × K)) :
    Twin d d' True 1 (fun c => e.return3 N c u a b) :=
  k.quad (k.lowerZ a) (k.H3 b) knee_span .one (Span.one.right (by fees))

theorem return1 (a : Family K) (b : Family (K × K)) :
    Twin d d' True 1 (fun c => e.return1 N c u a b) :=
  k.quad (k.H1 a) (k.lowerZ b) .one knee_span (Span.one.left (by fees))

theorem W5 (s : Family (K × K × K × K × K)) :
    Twin d d' True 1 (fun c => e.W5 N c u s) :=
  k.hardSolve ((k.return3 (s.1, s.2.1) s.2.2).smul 2)

theorem W3 (s : Family (K × K × K)) :
    Twin d d' True 1 (fun c => e.W3 N c u s) := by
  apply k.hardSolve
  apply Twin.smul
  refine Twin.add (k.return1 s.1 s.2) ?_
  iterate 5 apply Twin.add
  all_goals exact .sum fun _ => k.return3 _ _

theorem W1 (s : Family K) : Twin d d' True 1 (fun c => e.W1 N c u s) := by
  apply k.hardSolve
  apply Twin.smul
  apply Twin.add
  · exact .add (.sum fun _ => k.return1 _ _) (.sum fun _ => k.return1 _ _)
  · iterate 5 apply Twin.add
    all_goals exact .sum fun _ => k.return3 _ _

end Pairing

variable [WickTheory] {g₀ : Family Dice}

theorem Twin.read (hg : ∀ s : Family K, g₀ s ≲[poly] 1)
    {I : Hy Type} [∀ [UIdx], Fintype I] [Micro.Testable I] [Modest I]
    {j : ℕ} (φ : Family (I ≃ (Fin j → K))) (F : Family (Core → I → Tensor))
    (hf : ∀ i : Family I, Twin d d' r α (fun c => F c i)) :
    wickEval φ g₀ (F d) ≋ wickEval φ g₀ (F d') := by
  simp only [wickEval_apply]
  exact .hsum (univ_poly _) fun i _ =>
    ((hf i).rsmul (wickWeight_bound hg (φ i))).near

theorem Pairing.total (k : Pairing x δ e d d' u)
    (hg : ∀ s : Family K, g₀ s ≲[poly] 1) :
    (e.master N d u).X N g₀ ≋ (e.master N d' u).X N g₀ := by
  apply Fuzz.add
  · exact (Twin.read hg slots1 (fun c => e.A N c u) k.A).add
      (((Twin.read hg slots1 (fun c => e.H1 N c u) k.H1).add
        (Twin.read hg slots3 (fun c => e.H3 N c u) k.H3)).add
        (((Twin.read hg slots1 (fun c => e.W1 N c u) k.W1).add
          (Twin.read hg slots3 (fun c => e.W3 N c u) k.W3)).add
          (Twin.read hg slots5 (fun c => e.W5 N c u) k.W5)))
  · exact .hsum Few.active.poly_card fun i hi =>
      (Twin.read hg slots2 (fun c => e.Z N c u i) (k.Z hi)).add
        ((Twin.read hg slots1 (fun c => e.V1 N c u i) (k.V1 hi)).add
          (Twin.read hg slots3 (fun c => e.V3 N c u i) (k.V3 hi)))

theorem Setup.nudge (h : Setup x δ e) {d d' : Hy Core} {u : Hy Parts}
    (l : Ev (d ∈ x.G)) (r : Ev (d' ∈ x.G)) (n : Nudge d d')
    (vl : CanUse d δ u) (vr : CanUse d' δ u)
    (hg : ∀ s : Family NoiseSlot, g₀ s ≲[poly] 1) :
    (e.master N d u).X N g₀ ≋ (e.master N d' u).X N g₀ :=
  have k : Pairing x δ e d d' u := ⟨⟨⟨h, l⟩, vl⟩, ⟨⟨h, r⟩, vr⟩, n⟩
  k.total hg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
