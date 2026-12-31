module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze

/-!
# Completing the response, given the metric step

First solve for the optics. Then together with collar (Focus)
and metric (Engine), put the three steps together, tracking also
the compatibilities and symmetries featured in the specification.

# Optical part of the response

With metric given, solve the high projections of the Hamilton–Jacobi
operator on the reel. Also uniqueness and the kernel assertion. The
linear solver used is for optical transport at the reference seed and
metric. The nonlinear dependence on the metric, generator gradient
and loft parameters is treated by the optical tunnel bound and the
amplified probes of Focus.

Homogeneity is propagated using uniqueness, rescaling within the reel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Profile Bell
open scoped FastAdd

-- Standing instances of this argument kept on its sublemmas

set_option linter.unusedSectionVars false

namespace Optics
open scoped RealArith

open Focus

variable [Zoom] [Profile.Theory] [GenericTheory] [IntegrationTheory]
    [ArcTheory] [ElemTheory] [Bell.Theory] [PorchTheory] [ResolveTheory]

variable {d : Day} {c : Concert} {l : Label K}
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}

abbrev Metric := Ang → KV 4 → Sq 4 K
abbrev Rim := Ang → TS K → K
abbrev Loft := TS K → K

/-! ## The operator and solver -/

def velocity (d : Day) (v : TS K → K) (x : TS K) :=
  difZ v x (d.soloV x)

abbrev inc := Algebra.linearMap K KC

theorem conjugation :
    Retracts (reelM d c) (velocity d) (Mono.Opt d.soloV)
      (fun _ => inc) (fun _ => KC.reₗ) (fun _ => inc) (fun _ => KC.reₗ) 0 := by
  have i : Transfer (reelM d c) (-0) (fun _ => inc) :=
    fun _ h => (Fringe.const (show Price 0 (KC.ofK _) from h.ofK)).mono neg_zero.le
  have j : Transfer (reelM d c) (-0) (fun _ => KC.reₗ) :=
    fun _ h => (Fringe.const h.1).mono neg_zero.le
  refine ⟨i,j,i,j,fun _ _ _ => KC.ofK_re _, fun _ _ _ => KC.ofK_re _, ?_, ?_⟩
  · intro f x _ h
    rw [Mono.opt_eq (h.linear inc)]
    exact h.difZ_linear _ _
  · intro f x _ h
    rw [Mono.opt_eq h]
    exact h.difZ_linear _ _

theorem bank (D : Batch d c P L) :
    Bank P (reelM d c) (fun i => d.optPrism c (L i)) ∅ (fun _ => velocity d) probeFee where
  sound := D.reel
  nonneg := by rarith
  key s hs :=
    ⟨conjugation.key D.reel (D.fest.opt D.ret hs) (by rarith),
     fun h _ hx => difZ_congr (Filter.mem_of_superset (D.reel_near hx) h) _,
     fun _ _ hx => hx.2.elim⟩

local notation "RS" => Stitch P (reelM d c) (fun i => d.optPrism c (L i))

/-- Gradient field. -/
theorem gradient (D : Batch d c P L) {p} {f} (h : RS p f) :
    RS (p-ΛG) (fun i θ => gradTS (f i θ)) := by
  have basis (i : Fin 3) : Price 0 (Pi.single i 1 : KV 3) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact .pair (h.diff D.reel ⟨.one,.zero,.zero⟩)
    (.pair (.pi fun i => h.diff D.reel ⟨.zero,basis i,.zero⟩)
      (.pi fun i => h.diff D.reel ⟨.zero,.zero,basis i⟩))

/-- The nonlinear residual in increments. -/
def op (d : Day) (m : Metric) (q : Loft) (u : Rim) (θ : Ang) : Loft :=
  d.booth.kl (d.g + m θ) (d.seed.a + u θ) (clean (d.seed.loft + q))

/-- Joint costs on increment families. -/
structure Swell (d : Day) (c : Concert) (P : Pad I) (L : I → Label K) (p : ℝ)
    (m : I → Metric) (q : I → Loft) (u : I → Rim) : Prop where
  metric : Stitch P (iceM d c) (fun i => d.stagePrism c (L i)) p m
  loft : Fringe (P.prod (loftM c).pad) p (Function.uncurry q)
  rim : Stitch P (reelM d c) (fun i => d.optPrism c (L i)) p u

section Regularity

variable {p : ℝ} {m : I → Metric} {q : I → Loft} {u : I → Rim}

theorem rlo (D : Pass d c) : σG/100 ≤ c.rate :=
  D.ok.rate.1.trans' (by rarith)

theorem seat (D : Pass d c) : (reelM d c).pad.Map (iceM d c).pad d.booth.seat :=
  D.sound.optics.plain.seat_map_ice D.sound.optics.abs_le D.rate.1

theorem generator (D : Pass d c) : Fringe (reelM d c).pad 0 d.seed.a :=
  D.sound.optics.generator ((rlo D).trans' (by rarith))

theorem Swell.mono (h : Swell d c P L p m q u) {r} (e : r ≤ p) :
    Swell d c P L r m q u :=
  ⟨h.metric.mono e,h.loft.mono e,h.rim.mono e⟩

theorem Swell.regular (h : Swell d c P L p m q u) (D : Batch d c P L) (hp : probeFee ≤ p) :
    RS 0 (fun i => op d (m i) (q i) (u i)) := by
  have rp : c.rate < p-ΛG := by rarith [hp,D.ok.rate.2]
  have pull : RS (p-ΛG) (fun i θ z => m i θ (d.booth.seat z)) :=
    (h.metric.pull (seat D.toPass)).mono (by rarith)
  have test := pull.pair (gradient D h.rim)
  let alg i z (v : Sq 4 K × TS K) :=
    d.booth.klAlg (d.g (d.booth.seat z) + v.1)
      (clean (d.seed.loft + q i)) z (gradTS d.seed.a z + v.2)
  have tun := D.sound.optics.tunnel (rlo D.toPass) (h.loft.mono (by rarith [rp]))
  let Q := (reelM d c).pad
  let R := Pad.whole (disc c.rate (0 : Sq 4 K × TS K))
  have map : ((P.prod Q).prod R).Map (P.prod (Q.prod R))
      (fun t => (t.1.1,t.1.2,t.2)) :=
    .pair (.comp .left .left) (.pair (.comp .right .left) .right)
  have ta := tun.comp map
  refine (test.nonlinear rp alg ta).congr ?_
  intro i hi θ z hz
  rw [op, Booth.kl, gradTS_add (D.sound.optics.holAt_a hz) (h.rim.holAt D.reel hi θ hz)]
  rfl

end Regularity

/-! ## Secant probes -/

structure Loads (d : Day) (c : Concert) (l : Label K) (p : ℝ)
    (m : Metric) (q : Loft) (u : Rim) : Prop where
  metric : Pat (iceM d c) (d.stagePrism c l) p m
  loft : Fringe (loftM c).pad p q
  rim : Pat (reelM d c) (d.optPrism c l) p u

theorem Swell.at_i {p m q u} (h : Swell d c P L p m q u) {i} (hi : i ∈ P.s) :
    Loads d c (L i) p (m i) (q i) (u i) :=
  ⟨h.metric.at_param hi,h.loft.comp (.pair (.const hi) .id),h.rim.at_param hi⟩

def tryout (d : Day) (m : Metric) (q : Loft) (u v : Rim) (z : TS K)
    (θ : Ang) (x y : K) :=
  op d (x • m) (x • q) (x • u + y • v) θ z

local notation "RP" => Pat (reelM d c) (d.optPrism c l)

section

variable {p r : ℝ} {m : Metric} {q : Loft} {u v : Rim} {z : TS K}

theorem Loads.test (h : Loads d c l r m q u) (D : Seat d c l)
    (k : RP p v) (hz : z ∈ reelZone d) :
    Focus.Probe r p (tryout d m q u v z) := by
  have s : Swell d c cell.pad (fun _ => l) probeFee
      (fun t => east r t • m) (fun t => east r t • q)
      (fun t => east r t • u + north p t • v) :=
    ⟨pan h.metric, pan_fringe h.loft, (pan h.rim).add (pan' k)⟩
  exact Panel.assemble hz D.reel ((s.regular D.family le_rfl).mono (by rarith)) (fun _ _ => rfl)

theorem slope_test (θ x) :
    Panel.slope (tryout d m q u v z) θ x 0 =
      difZ (fun a => d.booth.kl (d.g + x • m θ) a (clean (d.seed.loft + x • q)) z)
        (d.seed.a + x • u θ) (v θ) := by
  rw [← difZ_line]
  unfold Panel.slope tryout op
  simp only [Pi.add_apply, Pi.smul_apply, add_assoc]

theorem slope_zero (D : Seat d c l) (k : RP p v) (hz : z ∈ reelZone d) (θ) :
    Panel.slope (tryout d m q u v z) θ 0 0 = velocity d (v θ) z := by
  rw [slope_test,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero]
  exact ((D.sound.optics.edge hz).hasDifZ_pkl (k.holAt D.reel (show 0 ∈ _ from trivial) θ hz)).difZ

theorem Loads.offset (h : Loads d c l r m q u) (D : Seat d c l)
    (hr : probeFee < r) (hz : z ∈ reelZone d) :
    Decay (r-2*probeFee) (fun θ => op d m q u θ z - op d 0 0 0 θ z) := by
  apply (probe_move (h.test D h.rim hz) hr).congr
  intro θ
  simp only [tryout, one_smul, zero_smul, add_zero]

local notation "τ" => d.tickCost

theorem Loads.step (h : Loads d c l (τ/2) m q u) (D : Seat d c l)
    (k : RP p v) (hp : τ/2 ≤ p) (hz : z ∈ reelZone d) :
    Decay (p+τ/4) (fun θ => op d m q (u+v) θ z - op d m q u θ z - velocity d (v θ) z) := by
  apply (probe_secant (h.test D k hz) D.toPass hp).congr
  intro θ
  rw [slope_zero D k hz]
  simp only [tryout, one_smul, zero_smul, add_zero]

theorem Loads.variation (h : Loads d c l (τ/2) m q u) (D : Seat d c l)
    (k : RP p v) (hz : z ∈ reelZone d) :
    Decay (p+τ/4) (fun θ =>
      difZ (fun a => d.booth.kl (d.g + m θ) a (clean (d.seed.loft + q)) z)
        (d.seed.a + u θ) (v θ) - velocity d (v θ) z) := by
  apply (probe_deriv (h.test D k hz) D.toPass).congr
  intro θ
  rw [slope_zero D k hz,slope_test,one_smul,one_smul,one_smul]

end

/-! ## Existence -/

theorem proj {p} {f : Ang → K} {a : K} (h : Decay p (fun θ => a - f θ))
    {s} (hs : s ≠ Signal.low) (θ) : Price p (slice s f θ) := by
  have k : Price p ((slice s ((fun _ => a) - f)) θ) := h.slice s θ
  rw [map_sub,slice_const,ite_eq_right hs,zero_sub] at k
  rw [← neg_neg (slice s f θ)]
  exact k.neg

local notation "τ" => d.tickCost

def system (d : Day) (m : I → Metric) (q : I → Loft) (b : I → Rim)
    (_ : Signal) (v : I → Rim) (i) :=
  op d (m i) (q i) (b i + v i)

section

variable {m : I → Metric} {q : I → Loft} {b : I → Rim}

theorem Swell.add {p : ℝ} (h : Swell d c P L p m q b) {v} (k : RS p v) :
    Swell d c P L p m q (b+v) :=
  ⟨h.metric,h.loft,h.rim.add k⟩

theorem taut (D : Batch d c P L) (h : Swell d c P L (τ/2) m q b) :
    Taut P (reelM d c) (fun i => d.optPrism c (L i)) ∅
      (system d m q b) (fun _ => velocity d) (τ/2) (τ/4) where
  regular _ _ _ k :=
    ⟨_,(h.add k.stitch).regular D (by rarith [D.huge]),fun _ _ _ _ _ e => e.elim⟩
  step _ _ {v w _} hp k j i hi θ _ hz := by
    have s := ((h.add k.stitch).at_i hi).step (D.at_i hi) (j.stitch.at_param hi) hp hz
    rw [show (b+v) i = b i + v i from rfl, add_assoc] at s
    exact s.price θ

theorem start (D : Batch d c P L) (h : Swell d c P L (4*τ/5) m q b)
    (s : Signal) (hs : s ≠ .low) :
    Pays P (reelM d c) (τ/2 + probeFee) (Focus.pi s (system d m q b s 0)) := by
  intro i hi θ z hz
  rw [pi_apply]
  have a := (h.at_i hi).offset (D.at_i hi) (by rarith [D.huge]) hz
  have k : Price _ ((slice s ((fun θ => op d (m i) (q i) (b i) θ z) -
      (fun _ => op d 0 0 0 0 z))) θ) := a.slice s θ
  rw [map_sub,slice_const,ite_eq_right hs,sub_zero] at k
  simp only [system,Pi.zero_apply,add_zero]
  exact k.mono (by rarith [D.huge])

end
/-- Interface with reports, returning to total fields. -/
structure Done (d : Day) (c : Concert) (l : Label K) (W : Cmd K)
    (g : Metric) (a O : Rim) : Prop where
  pat : Pat (reelM d c) (d.optPrism c l) 0 a
  near : ∀ θ, ∀ z ∈ reelZone d, Price (d.tickCost/2) (a θ z - d.seed.a z)
  avg : ∀ z ∈ reelZone d, average a z = d.seed.a z + W.a z
  eqn : ∀ θ, ∀ z ∈ reelZone d, O θ z = d.booth.kl (g θ) (a θ) (clean (d.seed.loft + W.q)) z
  still : ∀ θ, ∀ z ∈ reelZone d, O θ z = average O z

theorem soft_of_high_zero {o : Rim} {z}
    (t : Torus (fun θ => o θ z)) (k : ∀ s : Signal, s ≠ .low → ∀ θ, sectionOf s o θ z = 0)
    (θ) : o θ z = average o z := by
  have h := congrFun (congrFun (sum_sectionOf o) θ) z
  simp only [Finset.sum_apply] at h
  rw [Finset.sum_eq_single_of_mem Signal.low (Finset.mem_univ _) (fun s _ e => k s e θ),
    sectionOf_low t] at h
  exact h.symm

theorem create (D : Batch d c P L) {W} {g : I → Metric}
    (w : Order d c P L τ W)
    (m : Stitch P (iceM d c) (fun i => d.stagePrism c (L i)) (4*τ/5)
      (fun i θ => g i θ - d.g)) :
    ∃ a O, RS 0 a ∧ RS 0 O ∧ ∀ i ∈ P.s, Done d c (L i) (W i) (g i) (a i) (O i) := by
  let b : I → Rim := fun i _ => (W i).a
  have t := w.mono (by rarith [D.huge] : 4*τ/5 ≤ τ)
  have s : Swell d c P L (4*τ/5) _ (fun i => (W i).q) b :=
    ⟨m,t.q,.soft t.a⟩
  have h := s.mono (by rarith [D.huge] : τ/2 ≤ _)
  obtain ⟨v,f,-,mean,high⟩ := (bank D).solve (taut D h)
    (by rarith [D.huge]) (start D s)
  have u := h.add f.stitch
  have r := u.regular D (by rarith [D.huge])
  have a : RS 0 (fun i θ => d.seed.a + (b+v) i θ) :=
    .add (.soft (generator D.toPass).right) (u.rim.mono (by rarith [D.huge]))
  refine ⟨_, _, a, r, fun i hi => ⟨a.at_param hi, ?_, ?_, ?_, ?_⟩⟩
  · intro θ z hz
    rw [Pi.add_apply,add_sub_cancel_left]
    exact u.rim.price i hi θ z hz
  · intro z hz
    change average ((fun _ => d.seed.a) + ((fun _ => (W i).a) + v i)) z = _
    rw [map_add,map_add,average_const,average_const,Pi.add_apply,Pi.add_apply,mean i hi z hz,add_zero]
  · intro θ z hz
    rw [op,add_sub_cancel]
  · intro θ z hz
    exact soft_of_high_zero (r.torus D.reel hi hz) (fun q e ρ => high q e i hi ρ z hz) θ

/-! ## Uniqueness and linear kernel -/

variable {W : Cmd K} {g : Metric} {a O a' O' : Rim}

theorem load (D : Seat d c l) (m : NearMetric d c l (iceZone d) g)
    {q} (r : Fringe (loftM c).pad τ q)
    (p : RP 0 a) (n : ∀ θ, ∀ z ∈ reelZone d, Price (τ/2) (a θ z - d.seed.a z)) :
    Loads d c l (τ/2) (fun θ => g θ - d.g) q (fun θ => a θ - d.seed.a) :=
  ⟨(m.pat.sub (.soft (D.g_fringe _).right)).reprice (fun _ _ => m.near),
    r.mono (by rarith [D.huge]),
    (p.sub (.soft (generator D.toPass).right)).reprice (fun _ _ => n)⟩

theorem vanish (D : Seat d c l) {p} {v : Rim} (k : RP p v)
    (mean : ∀ z ∈ reelZone d, average v z = 0)
    (step : ∀ r, p ≤ r → RP r v → ∀ z ∈ reelZone d,
      ∃ b, Decay (r+τ/4) (fun θ => b - velocity d (v θ) z)) :
    ∀ θ, ∀ z ∈ reelZone d, v θ z = 0 := by
  refine (bank D).erase ⟨k,fun _ _ _ _ _ e => e.elim⟩
    (fun _ _ => mean) (gain := τ/4) (by rarith [D.huge]) ?_ 0 trivial
  intro r hr f s hs i _ θ z hz
  obtain ⟨b,t⟩ := step r hr f.stitch z hz
  exact proj t hs θ

theorem kernel (D : Seat d c l) {q v p} (h : OptKernelData d c l g q a v p) :
    ∀ θ, ∀ z ∈ reelZone d, v θ z = 0 := by
  apply vanish D h.pat_v h.mean
  obtain ⟨f,hf⟩ := h.soft
  intro r _ k z hz
  refine ⟨f z, ((load D h.base h.loft h.pat h.near).variation D k hz).congr ?_⟩
  intro θ
  rw [add_sub_cancel,add_sub_cancel,hf θ z hz]

theorem kl_congr (D : Seat d c l) (q : Loft)
    {g g' : KV 4 → Sq 4 K} {u u'}
    (e : Set.EqOn g g' (iceZone d)) (f : Set.EqOn u u' (reelZone d)) :
    Set.EqOn (d.booth.kl g u q) (d.booth.kl g' u' q) (reelZone d) := by
  intro z hz
  have k := difZ_congr (f := u) (g := u') (Filter.mem_of_superset (D.reel_near hz) f)
  rw [Booth.kl,Booth.kl,e ((seat D.toPass).maps hz)]
  simp only [gradTS,k]

theorem Done.unique (h : Done d c l W g a O) (D : Seat d c l) (w : Ordered d c l W)
    (m : NearMetric d c l (iceZone d) g)
    (k : Done d c l W g a' O') :
    ∀ θ, ∀ z ∈ reelZone d, a θ z = a' θ z ∧ O θ z = O' θ z := by
  suffices e : ∀ θ, Set.EqOn (a θ) (a' θ) (reelZone d) by
    intro θ z hz
    rw [h.eqn θ z hz,k.eqn θ z hz]
    exact ⟨e θ hz,kl_congr D _ (fun _ _ => rfl) (e θ) hz⟩
  suffices e : ∀ θ, ∀ z ∈ reelZone d, (a'-a) θ z = 0 from
    fun θ z hz => (sub_eq_zero.mp (e θ z hz)).symm
  have loft : Fringe (loftM c).pad τ W.q :=
    w.q.comp (.pair (.const (b := 0) trivial) .id)
  have s := load D m loft h.pat h.near
  have s' := load D m loft k.pat k.near
  have pat : RP (τ/2) (a'-a) :=
    (s'.rim.sub s.rim).congr (fun _ _ _ _ _ => sub_sub_sub_cancel_right _ _ _)
  refine vanish D pat ?_ ?_
  · intro z hz
    rw [map_sub,Pi.sub_apply,h.avg z hz,k.avg z hz,sub_self]
  · intro r hr f z hz
    refine ⟨average O' z - average O z, (s.step D f hr hz).congr ?_⟩
    intro θ
    rw [← k.still θ z hz,← h.still θ z hz,k.eqn θ z hz,h.eqn θ z hz,op,op,
      add_sub_cancel,Pi.add_apply,Pi.sub_apply,← add_assoc,add_sub_cancel,add_sub_cancel]

theorem Done.soft (h : Done d c l W g a O) (D : Seat d c l) (w : Ordered d c l W)
    (m : NearMetric d c l (iceZone d) g)
    (e : ∀ θ, Set.EqOn (g θ) (g 0) (iceZone d)) :
    ∀ θ, ∀ z ∈ reelZone d, a θ z = d.seed.a z + W.a z := by
  let u := d.seed.a + W.a
  have k : Done d c l W g (fun _ => u)
      (fun _ => d.booth.kl (g 0) u (clean (d.seed.loft + W.q))) :=
    { pat := .soft ((generator D.toPass).right.add (w.a.mono (by rarith [D.huge])))
      near := by
        intro θ z hz
        rw [show u z = _ from Pi.add_apply ..,add_sub_cancel_left]
        exact (w.a.mono (by rarith [D.huge] : τ/2 ≤ τ)).price (x := (0,z)) ⟨trivial,hz⟩
      avg := by rw [average_const]; exact fun _ _ => rfl
      eqn := fun θ _ hz => (kl_congr D _ (e θ) (fun _ _ => rfl) hz).symm
      still := by rw [average_const]; exact fun _ _ _ => rfl }
  exact fun θ z hz => (h.unique D w m k θ z hz).1

/-! ## Homogeneity and periods -/

def pull (j : TS K → TS K) (s : K) (u : Rim) (θ : Ang) (z) :=
  s • u θ (j z)

theorem average_pull (j s) (u : Rim) (z) :
    average (pull j s u) z = s • average u (j z) := by
  rw [average_apply,average_apply]
  exact map_smul avg s _

/-- Uniqueness under a weighted pullback. -/
theorem Done.symmetry (h : Done d c l W g a O) (D : Seat d c l) (w : Ordered d c l W)
    (m : NearMetric d c l (iceZone d) g)
    {j} {s : K}
    (map : (reelM d c).pad.Map (reelM d c).pad j)
    (pullback : (d.optPrism c l).pull j = d.optPrism c l)
    (p : Price 0 s)
    (seed : ∀ z ∈ reelZone d, s • d.seed.a (j z) = d.seed.a z)
    (cmd : ∀ z ∈ reelZone d, s • W.a (j z) = W.a z)
    (kl : ∀ θ, ∀ z ∈ reelZone d, s •
      d.booth.kl (g θ) (a θ) (clean (d.seed.loft + W.q)) (j z) =
      d.booth.kl (g θ) (pull j s a θ) (clean (d.seed.loft + W.q)) z) :
    ∀ θ, ∀ z ∈ reelZone d, s • a θ (j z) = a θ z ∧ s • O θ (j z) = O θ z := by
  suffices k : Done d c l W g (pull j s a) (pull j s O) from k.unique D w m h
  constructor
  · have t := h.pat.pull map
    rw [pullback] at t
    rw [← zero_add (0:ℝ)]
    exact (Stitch.const p).smul t
  · intro θ z hz
    rw [pull,← seed z hz,← smul_sub]
    exact (p.smul (h.near θ _ (map.maps hz))).mono (zero_add _).ge
  · intro z hz
    rw [average_pull,h.avg _ (map.maps hz),smul_add,seed z hz,cmd z hz]
  · intro θ z hz
    rw [pull,h.eqn θ _ (map.maps hz), kl θ z hz]
  · intro θ z hz
    rw [average_pull,pull,h.still θ _ (map.maps hz)]

open Tor

theorem Done.lofty (h : Done d c l W g a O) (D : Seat d c l) (w : Ordered d c l W)
    (m : NearMetric d c l (iceZone d) g) (r : RP 0 O) (loft : W.Lofty d) (θ) :
    Lofted (reelZone d) (fun z => (a θ z, O θ z)) := by
  have t := D.sound.optics
  refine t.plain.lofted t.abs_le ?_ ?_
  · exact ((h.pat.pair r).physical D.reel).lift.comp
      (.pair (.const 0) (.pair (.const θ) .id)) (fun _ hz => ⟨trivial,trivial,hz⟩)
  intro z hz s e
  have pos : 0 < s := by
    have k := (abs_lt.mp e.abs_lt_mon).1
    rw [mon_zero] at k
    simpa using (lt_sub_iff_add_lt.mp k)
  have n := pos.ne'
  have ex : ExactPrice 0 s := by simpa using ExactPrice.one.add e
  let j (x : TS K) := x.rise s
  have light : Light (reelM d c).pad c.rate j :=
    .pair Light.id.fst (.pair Light.id.snd.fst
      (.pi (fun i => (Light.id.snd.snd.apply i).const_mul ex.1)))
  have map := light.map (fun _ hx => t.plain.rise t.abs_le hx e)
  have p : Price 0 s⁻¹ := ex.inv.1.mono neg_zero.ge
  rw [← inv_smul_eq_iff₀ n]
  suffices k : s⁻¹ • a θ (j z) = a θ z ∧ s⁻¹ • O θ (j z) = O θ z from Prod.ext k.1 k.2
  refine h.symmetry D w m map rfl p ?_ ?_ ?_ θ z hz
  · exact fun x hx => (inv_smul_eq_iff₀ n).mpr (rehom_rise _ x n)
  · exact fun x hx => (inv_smul_eq_iff₀ n).mpr (loft hx pos (map.maps hx))
  · intro α x hx
    apply (inv_smul_eq_iff₀ n).mpr
    exact Booth.kl_rise _ _ _ pos
      (h.pat.holAt D.reel (show 0 ∈ _ from trivial) α (map.maps hx))
      (Filter.Eventually.of_forall fun _ => (smul_inv_smul₀ n _).symm)

theorem shift_mem (D : Pass d c) {v} (s : Deck.Slides d.booth.trueOpt v)
    {z} (hz : z ∈ reelZone d) : z + v ∈ reelZone d :=
  D.sound.optics.plain.drift D.sound.optics.abs_le (Ticks.drift_trueOpt s) hz

theorem Done.tiled (h : Done d c l W g a O) (D : Seat d c l) (w : Ordered d c l W)
    (m : NearMetric d c l (iceZone d) g)
    (t : W.Tiled d) (tiles : ∀ θ, TilesOn d.booth.trueSpace (iceZone d) (g θ)) (θ) :
    TilesOn d.booth.trueOpt (reelZone d) (fun z => (a θ z, O θ z)) := by
  intro v s z hz
  let j := (· + v)
  have id : Light (reelM d c).pad c.rate (fun x => x) := .id
  have light : Light (reelM d c).pad c.rate j :=
    .pair (id.fst.add (.const _))
      (.pair (.pi (fun i => (id.snd.fst.apply i).add (.const _)))
        (.pi (fun i => (id.snd.snd.apply i).add (.const _))))
  have map := light.map (fun _ => shift_mem D.toPass s)
  have r := D.sound.good.ready
  have freq : Tiles d.booth.trueFreq d.booth.freq :=
    fun _ u => r.freq.tile (d.booth.freq_true.trans u)
  have face : Tiles d.booth.trueOpt d.seed.face :=
    fun _ u => r.face.tile (d.booth.opt_true.trans u)
  have loft : Tiles d.booth.trueOpt (d.seed.loft + W.q) :=
    fun _ u x => congrArg₂ (· + ·) (r.loft.tile (d.booth.opt_true.trans u) x) (t.q u x)
  suffices k : (1:K) • a θ (z+v) = a θ z ∧ (1:K) • O θ (z+v) = O θ z by
    rw [one_smul,one_smul] at k
    exact Prod.ext k.1 k.2
  refine h.symmetry D w m map (D.catalog.opt_period c l s) .one ?_ ?_ ?_ θ z hz
  · exact fun x _ => (one_smul K _).trans (face.rehom s x)
  · exact fun _ hx => (one_smul K _).trans (t.a s hx)
  · intro α x hx
    rw [one_smul]
    refine Booth.kl_shift s freq ?_
      (Filter.Eventually.of_forall fun _ => (one_smul K _).symm) (loft.clean s)
    rw [Ticks.seat_shift s]
    exact tiles α (Ticks.space_shift s) ((seat D.toPass).maps hx)

end Optics
/-! ## Combining the steps -/

variable [Zoom] [Profile.Theory] [GenericTheory] [IntegrationTheory]
    [ArcTheory] [ElemTheory] [Bell.Theory] [PorchTheory] [ResolveTheory]
    [SpoolTheory] [SurfTheory] [SurfPool]

variable {d : Day} {c : Concert} {l : Label K} {W V : Cmd K} {R S : Report K}

theorem Optics.Done.congr {g g' : Metrics} {a o a' o'}
    (h : Optics.Done d c l W g a o) (D : Seat d c l)
    (eg : ∀ θ, Set.EqOn (g θ) (g' θ) (iceZone d))
    (ea : ∀ θ, Set.EqOn (a θ) (a' θ) (reelZone d))
    (eo : ∀ θ, Set.EqOn (o θ) (o' θ) (reelZone d)) :
    Optics.Done d c l W g' a' o' where
  pat := h.pat.congr (fun _ _ θ _ k => ea θ k)
  near θ z hz := by rw [← ea θ hz]; exact h.near θ z hz
  avg z hz := (avg_at (fun θ => ea θ hz)).symm.trans (h.avg z hz)
  eqn θ z hz := by
    rw [← eo θ hz,h.eqn θ z hz]
    exact Optics.kl_congr D _ (eg θ) (ea θ) hz
  still θ z hz := (eo θ hz).symm.trans ((h.still θ z hz).trans (avg_at (fun ρ => eo ρ hz)))

namespace Receipt

theorem rim (h : Receipt d c l W R) : Optics.Done d c l W R.g R.a R.O :=
  ⟨h.hem.reel.fst,h.small.a,h.avg_a,h.opt,h.soft⟩

theorem combine (w : Ordered d c l W) (h : Hemmed d c l 0 R)
    (y : Collar d c l W R.y R.m) (g : Pieced d c l (start d R.m W) R.g R.E R.ξ)
    (a : Optics.Done d c l W R.g R.a R.O) :
    Receipt d c l W R where
  collar := y.law
  fabric := y.fabric
  symm := g.base.symm
  ein := g.ein
  avg_g x hx := (mean_iff _ _ _).mp (g.mean x hx)
  gauge := (gauge_iff _ _).mp g.gauge
  sliced := g.sliced
  through := (boot_through quarter (depth w)).mp g.boot
  avg_a := a.avg
  opt := a.eqn
  soft := a.still
  small := ⟨y.close,g.base.near,a.near⟩
  hem := h

theorem change_cmd (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W)
    (s : W.Same d V) :
    Receipt d c l V R :=
  { h with
    collar := (h.side.congr D w (w.congr (fun _ _ => s)) s.μ (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)).law
    avg_g := fun x hx => (h.avg_g x hx).trans (s.β hx)
    avg_a := fun z hz => by rw [h.avg_a z hz,s.a hz]
    opt := fun θ z hz => by rw [h.opt θ z hz,s.q] }

theorem congr (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W) (e : R.Same d S) :
    Receipt d c l W S := by
  have i θ : Set.EqOn (R.m θ) (S.m θ) Yard :=
    fun _ hx => congrArg Prod.snd (e.yard θ hx)
  have j θ : Set.EqOn (R.g θ) (S.g θ) (iceZone d) :=
    fun _ hx => congrArg Prod.fst (e.ice θ hx)
  exact combine w (h.hem.congr (fun _ _ => e))
    (h.side.congr D w w (fun _ _ _ => rfl)
      (fun θ _ hx => congrArg Prod.fst (e.yard θ hx)) i)
    ((h.middle w).congr D (fun θ => start_congr (i θ) (fun _ _ => rfl)) j
      (fun θ _ hx => congrArg (·.2.1) (e.ice θ hx))
      (fun θ _ hx => congrArg (·.2.2) (e.ice θ hx)))
    (h.rim.congr D j
      (fun θ _ hx => congrArg Prod.fst (e.reel θ hx))
      (fun θ _ hx => congrArg Prod.snd (e.reel θ hx)))

theorem yard_eq (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W)
    (k : Receipt d c l V S) (v : Ordered d c l V) (e : ∀ θ, Set.EqOn (W.μ θ) (V.μ θ) Yard)
    (θ) : Set.EqOn (R.1 θ) (S.1 θ) Yard := by
  have t : Collar d c l V R.y R.m :=
    h.side.congr D w v e (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  intro x hx
  have a := t.unique D k.side θ x hx
  exact Prod.ext a.1 a.2

theorem ice_eq (h : Receipt d c l W R) (D : Seat d c l) (eng : Engine)
    (w : Ordered d c l W) (k : Receipt d c l V S) (v : Ordered d c l V)
    (i : ∀ θ, Set.EqOn (R.1 θ) (S.1 θ) Yard)
    (e : Set.EqOn W.β V.β (iceZone d)) (θ) :
    Set.EqOn (R.2.1 θ) (S.2.1 θ) (iceZone d) := by
  have t : Pieced d c l (start d S.m V) R.g R.E R.ξ :=
    (h.middle w).congr D
      (fun ρ => start_congr (fun _ hx => congrArg Prod.snd (i ρ hx)) e)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  intro x hx
  have a := eng.unique D t (k.middle v) θ x hx
  exact Prod.ext a.1 (Prod.ext a.2.1 a.2.2)

theorem same (h : Receipt d c l W R) (D : Seat d c l) (eng : Engine)
    (w : Ordered d c l W) (k : Receipt d c l W S) : R.Same d S := by
  have i := h.yard_eq D w k w (fun _ _ _ => rfl)
  have j := h.ice_eq D eng w k w i (fun _ _ => rfl)
  refine ⟨i,j,fun θ z hz => ?_⟩
  have t : Optics.Done d c l W S.g R.a R.O :=
    h.rim.congr D (fun ρ _ hx => congrArg Prod.fst (j ρ hx))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have a := t.unique D w k.near k.rim θ z hz
  exact Prod.ext a.1 a.2

section

variable {X Y : Type} [Add X] [Deck X] [Zero Y]

theorem extend {f : X → Y} {u p}
    (mem : ∀ v, Deck.Slides p v → ∀ x, x+v ∈ u ↔ x ∈ u)
    (zero : ∀ x, x ∉ u → f x = 0)
    (h : TilesOn p u f) : Tiles p f := by
  intro v s x
  by_cases hx : x ∈ u
  · exact h s hx
  · rw [zero x hx,zero _ (mt (mem v s x).mp hx)]

end

theorem tiled (h : Receipt d c l W R) (D : Seat d c l) (eng : Engine)
    (w : Ordered d c l W) (n : R.Neutral d) (t : W.Tiled d) :
    R.Tiled d := by
  have i θ v (s : Noon d v) := h.side.tiled D w t θ s
  have j {v} := (h.middle w).tiled (v := v) D eng
    (fun θ => start_tiled D.toPass t θ (fun v s x hx => (i θ v s x hx).2))
  refine ⟨fun θ => extend (fun _ s => Noon.yard s) (n.yard θ) ?_,
    fun θ => extend (fun _ s => Noon.ice s) (n.ice θ) ?_,
    fun θ => extend ?_ (n.reel θ)
      (h.rim.tiled D w h.near t (fun _ _ s _ hx => (j s _ _ hx).1) θ)⟩
  · exact fun _ s _ hx => Prod.ext (i θ _ s _ hx).1 (i θ _ s _ hx).2
  · intro v s x hx
    have a := j s θ x hx
    exact Prod.ext a.1 (Prod.ext a.2.1 a.2.2)
  · intro v s z
    refine ⟨fun hz => ?_, Optics.shift_mem D.toPass s⟩
    simpa using Optics.shift_mem D.toPass s.neg hz

theorem lofty (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W)
    (k : W.Lofty d) : R.Lofty d :=
  h.rim.lofty D w h.near h.hem.reel.snd k

theorem selected (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W) :
    Receipt d c l W (d.act c l W) := by
  have ex : ∃ S, Receipt d c l W S ∧ S.Neutral d :=
    ⟨(clip Yard R.1,clip (iceZone d) R.2.1,clip (reelZone d) R.2.2),
      h.congr D w ⟨fun _ _ t => (clip_eq t _ _).symm,
        fun _ _ t => (clip_eq t _ _).symm, fun _ _ t => (clip_eq t _ _).symm⟩,
      fun _ _ t => clip_off t _ _, fun _ _ t => clip_off t _ _, fun _ _ t => clip_off t _ _⟩
  rw [Day.act,dite_eq_left ex]
  exact ex.choose_spec.1

end Receipt

/-- Metric output in the special flat case. -/
def Simple (d : Day) (W : Cmd K) (R : Report K) :=
  ∀ θ, ∀ x ∈ iceZone d, R.g θ x = start d R.m W θ x ∧ R.ξ θ x = 0

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}
variable {a : K}

theorem compose (D : Batch d c P L) (eng : Engine) (r : Width a)
    {U} (w : Order d c P L d.tickCost U) (k : ∀ i ∈ P.s, Deep d a (U i)) :
    ∃ R, Hemline d c P L 0 R ∧
      ∀ i ∈ P.s, Receipt d c (L i) (U i) (R i) ∧
      Boot d a (start d (R i).m (U i)) (R i).g (R i).E (R i).ξ ∧
      ((∀ j ∈ P.s, (U j).Soft) → Simple d (U i) (R i)) := by
  obtain ⟨y,m,ys,ms,h⟩ := collar D w
  obtain ⟨g,E,t,gs,es,ts,close,p⟩ := eng.create D r (lining D r w k ms h)
  obtain ⟨u,o,us,os,q⟩ := Optics.create D w close
  let R (i) : Report K :=
    (fun θ x => (y i θ x,m i θ x),
      fun θ x => (g i θ x,E i θ x,t i θ x),
      fun θ x => (u i θ x,o i θ x))
  have line : Hemline d c P L 0 R :=
    ⟨ys.pair ms,gs.pair (es.pair ts),us.pair os⟩
  refine ⟨R, line, ?_⟩
  intro i hi
  obtain ⟨p₁,p₂,p₃⟩ := p i hi
  refine ⟨.combine (w.at_param hi) (line.at_param hi) (h i hi).1 p₁ (q i hi),
    p₂,fun e => p₃ ?_⟩
  intro j hj θ
  have sm := (h j hj).1.soft (D.at_i hj) (w.at_param hj) (e j hj) θ
  exact start_congr (fun _ hx => (sm _ hx).2) (fun _ _ => rfl)

theorem joint (D : Batch d c P L) (eng : Engine) {U} (w : Order d c P L d.tickCost U) :
    Hemline d c P L 0 (fun i => d.act c (L i) (U i)) := by
  obtain ⟨R,h,k⟩ := compose D eng quarter w (fun _ hi => depth (w.at_param hi))
  apply h.congr
  intro i hi
  have u := (k i hi).1
  exact u.same (D.at_i hi) eng (w.at_param hi) (u.selected (D.at_i hi) (w.at_param hi))

theorem single (D : Seat d c l) (eng : Engine) (w : Ordered d c l W)
    (r : Width a) (k : Deep d a W) :
    Receipt d c l W (d.act c l W) ∧ Through d a (d.act c l W) ∧
    (W.Soft → Simple d W (d.act c l W)) := by
  obtain ⟨f,-,q⟩ := compose D eng r w (fun _ _ => k)
  obtain ⟨h,b,t⟩ := q 0 trivial
  let S := d.act c l W
  have s := h.selected D w
  have e := s.same D eng w h
  have init θ : Set.EqOn (start d S.m W θ) (start d (f 0).m W θ) (iceZone d) :=
    start_congr (fun _ hx => congrArg Prod.snd (e.yard θ hx)) (fun _ _ => rfl)
  refine ⟨s,(boot_through r k).mp ?_,?_⟩
  · intro θ x hx fx
    unfold Report.g Report.E Report.ξ
    rw [e.ice θ hx,init θ hx]
    exact b θ x hx fx
  · intro v θ x hx
    unfold Report.g Report.ξ
    rw [e.ice θ hx,init θ hx]
    exact t (fun _ _ => v) θ x hx

section

theorem full_eq {X Y : Type} [Zero Y] {u} {f g : Ang → X → Y}
    (a : ∀ θ x, x ∉ u → f θ x = 0)
    (b : ∀ θ x, x ∉ u → g θ x = 0)
    (e : ∀ θ, Set.EqOn (f θ) (g θ) u) :
    f = g := by
  funext θ x
  by_cases k : x ∈ u
  · exact e θ k
  · rw [a θ x k,b θ x k]

theorem Receipt.gentle (h : Receipt d c l W R) (D : Seat d c l) (w : Ordered d c l W)
    (n : R.Neutral d) (k : W.Soft) (s : Simple d W R) :
    Gentle d W R := by
  have y := h.side.soft D w k
  have g θ : Set.EqOn (R.g θ) (R.g 0) (iceZone d) := by
    intro x hx
    rw [(s θ x hx).1,(s 0 x hx).1]
    exact start_congr (fun _ z => (y θ _ z).2) (fun _ _ => rfl) hx
  have a := h.rim.soft D w h.near g
  have t θ : R.ξ θ = 0 := by
    funext x
    by_cases hx : x ∈ iceZone d
    · exact (s θ x hx).2
    · exact congrArg (·.2.2) (n.ice θ x hx)
  refine ⟨?_,fun θ _ hx => (s θ _ hx).1,t,a⟩
  intro u
  have m : (R.shift u).Neutral d :=
    ⟨fun _ => n.yard _, fun _ => n.ice _, fun _ => n.reel _⟩
  refine m.eq n ⟨?_,?_,?_⟩
  · intro θ x hx
    have j ρ : R.1 ρ x = R.1 0 x := Prod.ext (y ρ x hx).1 (y ρ x hx).2
    exact (j (θ+u)).trans (j θ).symm
  · intro θ x hx
    have j ρ : R.E ρ x = R.E 0 x := by
      rw [h.ein ρ x hx,h.ein 0 x hx]
      exact B_agree (Filter.mem_of_superset (D.ice_near hx) (g ρ))
    have i ρ : R.2.1 ρ x = R.2.1 0 x :=
      Prod.ext (g ρ hx) (Prod.ext (j ρ) (congrFun ((t ρ).trans (t 0).symm) x))
    exact (i (θ+u)).trans (i θ).symm
  · intro θ z hz
    exact Prod.ext ((a (θ+u) z hz).trans (a θ z hz).symm)
      ((h.soft (θ+u) z hz).trans (h.soft θ z hz).symm)

end

section

variable (D : Seat d c l) (eng : Engine)
include D eng

theorem get (w : Ordered d c l W) : Receipt d c l W (d.act c l W) :=
  (single D eng w quarter (depth w)).1

theorem soft_case (w : Ordered d c l W) (k : W.Soft) :
    Gentle d W (d.act c l W) :=
  (get D eng w).gentle D w (d.act_neutral ..) k (single D eng w quarter (depth w) |>.2.2 k)

theorem nominal : Nominal d (d.act c l 0) := by
  have w : Ordered d c l (0 : Cmd K) := Order.zero
  have k := soft_case D eng w (fun _ _ _ => rfl)
  have y := (get D eng w).side.unique D (Collar.zero D)
  refine ⟨fun θ x hx => (y θ x hx).1,fun θ x hx => (y θ x hx).2,?_,
    fun θ x _ => congrFun (k.ξ θ) x, ?_⟩
  · intro θ x hx
    rw [k.g θ x hx]
    have t : Set.EqOn (start d (d.act c l 0).m 0 θ) (start d (fun _ => d.g) 0 θ) (iceZone d) :=
      start_congr (fun _ i => (y θ _ i).2) (fun _ _ => rfl)
    refine (t hx).trans ?_
    rw [start,Pi.add_apply,stencil,sub_self,smul_zero,add_zero]
    exact add_zero _
  · exact fun θ x hx => (k.a θ x hx).trans (add_zero _)

theorem eq_sel (w : Ordered d c l W) (h : Receipt d c l W R) (n : R.Neutral d) :
    R = d.act c l W :=
  n.eq (d.act_neutral ..) (h.same D eng w (get D eng w))

theorem works : Works d c l where
  reply w :=
    have h := get D eng w
    have k := eng.conservation D (h.middle w)
    ⟨h,k.1,k.2,fun r z => (single D eng w r z).2.1,
      h.tiled D eng w (d.act_neutral ..), h.lofty D w⟩
  unique w h := h.same D eng w (get D eng w)
  zero := nominal D eng
  shift {W _} w k :=
    have n := d.act_neutral c l W
    (eq_sel D eng (Order.shift w D.fest.wall k) ((get D eng w).shift D k)
      ⟨fun _ => n.yard _,fun _ => n.ice _,fun _ => n.reel _⟩).symm
  congr w e :=
    eq_sel D eng (Order.congr w (fun _ _ => e)) ((get D eng w).change_cmd D w e) (d.act_neutral ..)
  auton {W V} w v e :=
    have n := d.act_neutral c l W
    have m := d.act_neutral c l V
    have i := (get D eng w).yard_eq D w (get D eng v) v e
    ⟨full_eq n.yard m.yard i,
     fun b => full_eq n.ice m.ice ((get D eng w).ice_eq D eng w (get D eng v) v i b)⟩
  soft := soft_case D eng
  metric_kernel := eng.kernel D
  opt_kernel := Optics.kernel D
  slice := eng.slice D

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
