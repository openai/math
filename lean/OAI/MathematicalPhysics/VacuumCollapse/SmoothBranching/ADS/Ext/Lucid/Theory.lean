module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Proofs for the optical grammar

Cf. ADS bchirp, optical equation. See `O.Tensor.Core` and `O.Tensor.Scope` for
strategy, definitions and statements. Parts:

1. **Weave.** The core calculus of tensoring, including differentiation,
   cuts of the stack, and transfer of regularity tests. (`makeLucidTheory`)
2. **Microscope.** The crucial primitive estimate from a multiplier criterion.
3. **Paint.** The multiplier calculus on tensorings. This verifies that we
   can work with the scalar conormal rules without losing grammar control of
   the results of optical averaging. (`makeScopeTheory`)

Hull closure arguments occur in 1 and 3. In particular, `Stencil` in Part 3
works quite generally with profiles and Fourier multipliers on them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid

set_option autoImplicit false

noncomputable section

/-!
## Part 1. The optical grammar: weaving

Here we justify the tensoring used to construct an optical grammar (`O.Tensor.Core`).

* Closure under differentiation comes in two steps. Weaves are globally regular,
  so differentiation is a normal operation on them, and then closing an estimate on
  `Ω` is local by arc calculus.
* Analytic tests can still be applied via the hull. They do not need any uniform bound
  on the cost of atoms.
-/

section
open ZoomCalc Filter
open DSL Avg
open OpticK (Phase)
open Hull
open Raw (PriceOn Above)

variable [Zoom]
variable {β α : Type} {ι : α → Type} {ρ : Type}

/-! ### A variant on the analytic arc tester for hulls

We allow arbitrary dephasing and arbitrary paths. -/

section
variable {X R : Type} [Prices X] [Reps X R]

omit [Prices X] [Reps X R] in
theorem arc_of_paths [ArcTheory]
    {u : K → X} {m : K → KC} {f : X → KC} {g : ℕ → X → KC}
    (ha : ∀ n, Arc (fun t => m t * g n (u t)))
    (hp : ∀ t ∈ delta, Convs (fun n => g n (u t)) (f (u t))) :
    Arc (fun t => m t * f (u t)) :=
  arc_of_convs ha fun t ht => ((LimZ.const _).mul (hp t ht).limZ).convs

omit [Reps X R] in
theorem seq_of_limit [PriceFinite X] {I : Type} {l : Filter I} [l.NeBot]
    {g : I → β → X → KC} {f : β → X → KC} (h : LocLimAt l g f) (b : β) :
    ∃ a : ℕ → I, ∀ x, Convs (fun n => g (a n) b x) (f b x) := by
  choose a ha using fun n : ℕ => (h b n (-n)).exists
  refine ⟨a, fun x p => ?_⟩
  obtain ⟨q, hq⟩ := exists_price x
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max p (-q)))]
    with n hn
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  exact (ha n x (hq.mono (neg_le.mp h₂))).mono h₁

theorem mul_integral {I : Type} (μ : MeasureZ I) (f : I → KC) (z : KC) :
    z * integralZ μ f = ∫ᶻ i, z * f i ∂μ :=
  map_integralZ μ f (LinearMap.mulLeft K z)

/-- Arc tester up to an arbitrary factor. -/
theorem stable_arc_mul [ArcTheory] [IntegrationTheory] [PriceFinite X]
    (s : Stable (Good (β := β) (X := X))) (b : β) (u : K → X) (m : K → KC) :
    Stable (fun f => Good f ∧ Arc (fun t => m t * f b (u t))) where
  good h := h.1
  zero := ⟨s.zero, by simp only [Pi.zero_apply, mul_zero]; exact .const _⟩
  add h g := ⟨s.add h.1 g.1, by simp only [Pi.add_apply, mul_add]; exact h.2.add g.2⟩
  smul z h := by
    refine ⟨s.smul z h.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z]
    exact (Arc.const _).mul h.2
  limNet := by
    intro I l _ g f e h
    refine ⟨s.limNet e (fun i => (h i).1), ?_⟩
    obtain ⟨a, ha⟩ := seq_of_limit e b
    exact arc_of_paths (g := fun n => g (a n) b) (fun n => (h (a n)).2) fun _ _ => ha _
  integral := by
    intro I J _ μ _ f joint h
    refine ⟨s.integral joint (fun i hi => (h i hi).1), ?_⟩
    simp only [mul_integral]
    refine arc_integralZ_finite (fun i hi => (h i hi).2) fun t _ => ?_
    exact (LiftsOn.const _).mul ((joint b).comp (.pair .id (.const _)) fun _ hi => ⟨hi, trivial⟩)

end

section
variable [HullTheory] {X R : Type}
  [Prices X] [Reps X R] [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem stable_eq_mul (b : β) (x : X) (b' : β) (x' : X) (ζ : KC) :
    Stable (fun f => Good f ∧ f b x = ζ * f b' x') := by
  have np (p : β) (y : X) : IsNormal (fun f (_ : Unit) (_ : K) => f p y) :=
    normal_pull (fun _ => p) (fun _ => .const y)
  have nm : IsNormal (fun f (_ : Unit) (_ : K) => ζ * f b' x') :=
    (normal_mul (fun _ => .const ζ)).seq (np b' x')
  refine (stable_good.comap_eq (np b x) nm).congr fun _ => and_congr_right (fun _ => ?_)
  exact ⟨fun h => congrFun (congrFun h ()) 0, fun h => funext fun _ => funext fun _ => h⟩

end

/-! ### Tensor tests -/

variable {A : Ether β ρ} {P : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}

theorem good_showOn {c : Backdrop β ρ} (h : Good c) : Good (c.showOn (ι := ι)) :=
  fun b => LiftsOn.id.snd.post (h b)

theorem good_record {g : Sheet β ι ρ} (h : Good g) : Good (record g) := by
  intro b
  let i : Lifts (fun x : Clocks ι × Screen ρ => x) := .id
  exact (i.fst.pair (i.snd.fst.pair i.snd.snd.fst)).post (h b)

theorem weave.of {c : Backdrop β ρ} {g : Sheet β ι ρ}
    (hc : A c) (hg : P g) (gc : Good c) (gg : Good g) :
    weave A P (c.showOn * record g) :=
  weave.of_atom ⟨_, _, hc, hg, rfl⟩ fun b => (good_showOn gc b).mul (good_record gg b)

section
variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory]

theorem weave.good {f : Vista β ι ρ} (hf : weave A P f) : Good f :=
  Hull.good hf

namespace tint

variable {f : Panel β ρ → GO ι}

theorem chamber_lifts (h : tint A P Ω f) (b : β) :
    LiftsOn (Vista.gather f b) (chamber Ω b) :=
  LiftsOn.limit fun p =>
    let ⟨g, hg, e⟩ := Shade.approx h p
    ⟨g b, (hg.good b).restrict _, fun x hx => (e b x hx).sub_symm⟩

theorem slice_lifts (h : tint A P Ω f) (b : Panel β ρ) :
    LiftsOn (f b) (over (Ω b)) := by
  have i : LiftsOn (fun x : Clocks ι × Phase 4 => x) (over (Ω b)) := .id
  exact (h.chamber_lifts b.1).comp (i.fst.pair (.pair (.const b.2) i.snd)) fun _ hx => hx

omit [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory] in
theorem approx_seq (h : tint A P Ω f) :
    ∃ g : ℕ → Vista β ι ρ, (∀ n, weave A P (g n)) ∧
      ∀ b x, x ∈ chamber Ω b → Convs (fun n => g n b x) (Vista.gather f b x) := by
  choose g hg e using fun n : ℕ => Shade.approx h n
  refine ⟨g, hg, fun b x hx p => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with n hn
  exact (e n b x hx).sub_symm.mono hn

/-- Transfer a dephased analytic test through tint. -/
theorem test_arc [ArcTheory] [IntegrationTheory]
    (h : tint A P Ω f) {b : β} {u : K → Clocks ι × Screen ρ} {m : K → KC}
    (hu : Set.MapsTo u delta (chamber Ω b))
    (hc : ∀ c, A c → Arc (fun t => c.showOn b (u t)))
    (hg : ∀ g, P g → Arc (fun t => m t * record g b (u t))) :
    Arc (fun t => m t * Vista.gather f b (u t)) := by
  obtain ⟨g, w, e⟩ := h.approx_seq
  refine arc_of_paths (g := fun n => g n b) (fun n => ?_) fun _ ht => e _ _ (hu ht)
  refine (Hull.elim (w n) (stable_arc_mul stable_good b u m) ?_).2
  rintro _ ⟨c, k, ac, pk, rfl⟩ H
  refine ⟨H, Arc.congr ((hc c ac).mul (hg k pk)) fun _ _ => ?_⟩
  exact mul_left_comm ..

theorem test_arc_one [ArcTheory] [IntegrationTheory]
    (h : tint A P Ω f) {b : β} {u : K → Clocks ι × Screen ρ}
    (hu : Set.MapsTo u delta (chamber Ω b))
    (hc : ∀ c, A c → Arc (fun t => c.showOn b (u t)))
    (hg : ∀ g, P g → Arc (fun t => record g b (u t))) :
    Arc (fun t => Vista.gather f b (u t)) := by
  simpa only [one_mul] using h.test_arc (m := fun _ => 1) hu hc
    (by simpa only [one_mul] using hg)

theorem test_zero (h : tint A P Ω f)
    {b : Panel β ρ} {z : Phase 4} {θ : Clocks ι} (hz : z ∈ Ω b)
    (ha : ∀ g, P g → g.slice b (θ, z.1) = 0) : f b (θ, z) = 0 := by
  refine eq_of_price fun p => ?_
  obtain ⟨g, w, e⟩ := h.approx p
  have van : g.slice b (θ, z) = 0 := by
    refine (Hull.elim w (stable_zeroAt b.1 (θ, b.2, z)) ?_).2
    rintro _ ⟨c, k, _, pk, rfl⟩ H
    exact ⟨H, mul_eq_zero_of_right _ (ha k pk)⟩
  rw [← van]
  exact @e b (θ, z) hz

/-- Transfer of a value constraint, up to constant. -/
public theorem eq_mul (h : tint A P Ω f)
    {b b' : Panel β ρ} {z z' : Phase 4} {θ θ' : Clocks ι} {ζ : KC}
    (hz : z ∈ Ω b) (hz' : z' ∈ Ω b')
    (hc : ∀ c, A c → c.slice b z = c.slice b' z')
    (hg : ∀ g, P g → g.slice b (θ, z.1) = ζ * g.slice b' (θ', z'.1)) :
    f b (θ, z) = ζ * f b' (θ', z') := by
  obtain ⟨g, w, e⟩ := h.approx_seq
  have u := (e b.1 (θ, b.2, z) hz).limZ
  have v := (e b'.1 (θ', b'.2, z') hz').limZ
  refine (u.congr (.of_forall fun n => ?_)).uniq ((LimZ.const ζ).mul v)
  refine (Hull.elim (w n) (stable_eq_mul b.1 (θ, b.2, z) b'.1 (θ', b'.2, z') ζ) ?_).2
  rintro _ ⟨c, k, ac, pk, rfl⟩ H
  exact ⟨H, (congrArg₂ (· * ·) (hc c ac) (hg k pk)).trans (mul_left_comm ..)⟩

end tint

end

/-! ### Algebra and extension -/

namespace tint

variable {P' P'' : Sheet β ι ρ → Prop} {f g : Panel β ρ → GO ι}

theorem zero : tint A P Ω 0 :=
  of_weave (p := 0) Hull.zero (fun _ _ _ => Price.zero)

theorem add (hf : tint A P Ω f) (hg : tint A P Ω g) : tint A P Ω (f + g) :=
  Shade.add hf hg (fun _ _ => Hull.add)

theorem mul [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory]
    (ha : A.Fluid) (hf : tint A P Ω f) (hg : tint A P' Ω g)
    (m : ∀ i j, P i → P' j → P'' (i * j)) :
    tint A P'' Ω (f * g) := by
  refine Shade.mul hf hg fun _ _ w k => Hull.mul w k ?_
  rintro _ _ ⟨c, i, hc, hi, rfl⟩ ⟨d, j, hd, hj, rfl⟩ h₁ h₂
  refine weave.of_atom ⟨_, _, ha.mul hc hd, m _ _ hi hj, ?_⟩ fun b => (h₁ b).mul (h₂ b)
  exact mul_mul_mul_comm ..

theorem one (ha : A.Fluid) (hp : P 1) : tint A P Ω 1 :=
  of_weave (p := 0) (weave.of_atom
    ⟨1, 1, ha.one, hp, (mul_one _).symm⟩ (fun _ => .const _))
    (fun _ _ _ => Price.one)

theorem mk
    (bd : ∃ p, ∀ b, Above (Ω b) p (f b))
    (ap : ∀ p, ∃ g, weave A P (Vista.gather g) ∧ ∀ b, Above (Ω b) p (f b - g b)) :
    tint A P Ω f :=
  ⟨bd.imp fun _ h b x hx => @h (b, x.2.1) (x.1, x.2.2) hx,
   fun p =>
    let ⟨_, w, e⟩ := ap p
    ⟨_, w, fun b x hx => @e (b, x.2.1) (x.1, x.2.2) hx⟩⟩

theorem approx' (hf : tint A P Ω f) (p : ℝ) :
    ∃ g, weave A P (Vista.gather g) ∧ tint A P Ω g ∧ ∀ b, Above (Ω b) p (f b - g b) := by
  obtain ⟨q, hq⟩ := hf.bound
  obtain ⟨g, w, e⟩ := hf.approx p
  refine ⟨g.slice, w, of_weave (p := min q p) w (fun b => ?_), e⟩
  simpa only [sub_sub_cancel] using
    ((hq b).mono (min_le_left q p)).sub ((e b).mono (min_le_right ..))

theorem limit {u : ℕ → Panel β ρ → GO ι} (hu : ∀ k, tint A P Ω (u k))
    (h : ∀ p, ∀ᶠ k in atTop, ∀ b, Above (Ω b) p (u k b - f b)) :
    tint A P Ω f :=
  Shade.closed fun p =>
    let ⟨k, e⟩ := (h p).exists
    ⟨_, hu k, fun b x hx => (@e (b, x.2.1) (x.1, x.2.2) hx).sub_symm⟩

/-- Passing an operation on weaves to tints by continuity. -/
theorem map {T : (Panel β ρ → GO ι) → (Panel β ρ → GO ι)}
    (hf : tint A P Ω f) (q : ℝ) (h0 : T 0 = 0)
    (lip : ∀ g, tint A P Ω g → ∀ p b, Above (Ω b) p (f b - g b) →
      Above (Ω b) (p + q) (T f b - T g b))
    (hw : ∀ g, weave A P (Vista.gather g) → weave A P' (Vista.gather (T g))) :
    tint A P' Ω (T f) := by
  obtain ⟨r, hr⟩ := hf.bound
  refine mk ⟨r + q, fun b => ?_⟩ fun p => ?_
  · simpa only [h0, Pi.zero_apply, sub_zero] using lip 0 zero r b (by simpa using hr b)
  · obtain ⟨g, w, t, e⟩ := hf.approx' (p - q)
    refine ⟨T g, hw _ w, fun b => ?_⟩
    simpa only [sub_add_cancel] using lip g t (p - q) b (e b)

theorem smul (hf : tint A P Ω f) (c : KC) : tint A P Ω (c • f) := by
  obtain ⟨q, hq⟩ := exists_price c
  refine map (T := (c • ·)) hf q (smul_zero _) (fun _ _ p b h x hx => ?_) fun _ => Hull.smul c
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    ← smul_sub, add_comm]
  exact hq.mul (h x hx)

end tint

/-! ### Analytic widths -/

variable {v w : ℝ}

namespace Corner
omit [Zoom]

variable {X Y : Type} [Sub X] [Sub Y] [Prices X] [Prices Y]

theorem pair {x x' : X} {y y' : Y} (h : x ∈ disc w x') (k : y ∈ disc w y') :
    (x, y) ∈ disc w (x', y') := by rw [disc_prod]; exact ⟨h, k⟩

@[elab_without_expected_type]
theorem fst {z z' : X × Y} (h : z ∈ disc w z') : z.1 ∈ disc w z'.1 := by
  rw [disc_prod] at h; exact h.1

@[elab_without_expected_type]
theorem snd {z z' : X × Y} (h : z ∈ disc w z') : z.2 ∈ disc w z'.2 := by
  rw [disc_prod] at h; exact h.2

end Corner
open Corner

variable {σ : Type} {D : Set (MI σ)} {G : Grammar σ β ι ρ}

section

theorem Ether.Covers.of
    (h : ∀ c, A c → ∀ b, UniformZ w (c b)) : A.Covers Ω w :=
  fun c hc b z _ _ a d =>
    (h c hc b.1).hol (b.2, z) (.pair (.const _) a) fun _ ht =>
      pair mem_disc_self (d ht)

theorem Roomy.of
    (h : ∀ n ∈ D, ∀ g, G n g → ∀ b, UniformZ w (g b)) : Roomy D G Ω w :=
  fun n hn g hg b z _ θ _ a d =>
    (h n hn g hg b.1).hol (θ, b.2, z.1) (.pair a.fst (.pair (.const _) a.snd)) fun _ ht =>
      pair (fst (d ht)) (pair mem_disc_self (snd (d ht)))

variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ]

/-- Transfer a local analytic width from the factors. -/
theorem tint.well [ArcTheory] [IntegrationTheory] [HullTheory]
    {f} (hf : tint A P Ω f) (cov : A.Covers Ω w)
    (room : ∀ g, P g → ∀ b, ∀ z ∈ Ω b, ∀ θ, Hol (g.slice b) (disc w (θ, z.1)))
    (wide : ∀ b, Wide w (Ω b)) (b) :
    Well w (over (Ω b)) (f b) where
  lifts := hf.slice_lifts b
  hol := by
    rintro ⟨θ, z⟩ hz u a d
    refine hf.test_arc_one (b := b.1) (u := fun t => ((u t).1, b.2, (u t).2))
      (fun _ ht => wide b z hz (snd (d ht)))
      (fun c hc => cov c hc b z hz a.snd (fun _ ht => snd (d ht))) fun g hg => ?_
    exact room g hg b z hz θ (.pair a.fst a.snd.fst)
      fun _ ht => pair (fst (d ht)) (fst (snd (d ht)))

end

/-- Global widths of the factors. -/
structure Width (A : Ether β ρ) (P : Sheet β ι ρ → Prop) (v : ℝ) : Prop where
  angular : ∀ c, A c → ∀ b, UniformZ v (c b)
  scalar : ∀ g, P g → ∀ b, UniformZ v (g b)

theorem Width.of (ha : A.Fluid) (h : ∃ w, ∀ g, P g → ∀ b, UniformZ w (g b)) :
    ∃ v, Width A P v := by
  obtain ⟨u, hu⟩ := ha.width
  obtain ⟨w, hw⟩ := h
  refine ⟨max u w, ?_, ?_⟩
  · exact fun c hc b =>
      ⟨(hu c hc b).lifts, fun z => ((hu c hc b).hol z).mono (disc_anti (le_max_left ..))⟩
  · exact fun g hg b =>
      ⟨(hw g hg b).lifts, fun z => ((hw g hg b).hol z).mono (disc_anti (le_max_right ..))⟩

namespace Width

theorem good_angular (h : Width A P v) {c} (hc : A c) : Good c :=
  fun b => (h.angular c hc b).lifts

theorem good_scalar (h : Width A P v) {g} (hg : P g) : Good g :=
  fun b => (h.scalar g hg b).lifts

theorem simple (h : Width A P v) {c g} (hc : A c) (hg : P g) :
    weave A P (c.showOn * record g) :=
  weave.of hc hg (h.good_angular hc) (h.good_scalar hg)

theorem show_hol (h : Width A P v) {c} (hc : A c) (b) (z : Clocks ι × Screen ρ) :
    Hol (c.showOn b) (disc v z) :=
  fun _ a d => (h.angular c hc b).hol z.2 a.snd fun _ ht => snd (d ht)

theorem record_hol (h : Width A P v) {g} (hg : P g) (b z) :
    Hol (record g b) (disc v z) :=
  fun _ a d => (h.scalar g hg b).hol (z.1, z.2.1, z.2.2.1)
    (.pair a.fst (.pair a.snd.fst a.snd.snd.fst))
    (fun _ ht => pair (fst (d ht)) (pair (fst (snd (d ht))) (fst (snd (snd (d ht))))))

theorem uniform [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [HullTheory]
    (h : Width A P v) {f} (hf : weave A P f) : ∀ b, UniformZ v (f b) := by
  refine Hull.elim hf (stable_uniform v) ?_
  rintro _ ⟨c, g, hc, hg, rfl⟩ gg b
  exact ⟨gg b, fun z => (h.show_hol hc b z).mul (h.record_hol hg b z)⟩

end Width

/-! ### Differentiation

We differentiate only phase variables. The position derivative acts on both factors,
the momentum derivative only on the angular one.
-/

namespace Differentiation

variable {d : Phase 4}

def angular (d : Phase 4) (c : Backdrop β ρ) : Backdrop β ρ :=
  fun b p => difZ (c.slice (b, p.1)) p.2 d

def scalar (d : Phase 4) (g : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b p => difZ (fun x => g b (p.1, p.2.1, x)) p.2.2 d.1

def vista (d : Phase 4) (g : Vista β ι ρ) : Vista β ι ρ :=
  fun b p => difZ (g b) p (0, 0, d)

def wave (d : Phase 4) (f : GO ι) : GO ι :=
  fun p => difZ (freeze f p.1) p.2 d

theorem scalar_momentum (t : K4) (g : Sheet β ι ρ) : scalar (0, t) g = 0 :=
  funext fun _ => funext fun _ => difZ_dir_zero _ _

theorem vista_show (c : Backdrop β ρ) :
    vista (ι := ι) d c.showOn = (angular d c).showOn := by
  funext b p
  unfold vista Backdrop.showOn angular Backdrop.slice
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  change c b (p.2.1 + t • 0, _) = _
  rw [smul_zero, add_zero]
  rfl

theorem vista_record (g : Sheet β ι ρ) :
    vista d (record g) = record (scalar d g) := by
  funext b p
  unfold vista record scalar
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  change g b (p.1 + t • 0, p.2.1 + t • 0, _) = _
  rw [smul_zero, add_zero, smul_zero, add_zero]
  rfl

theorem wave_full (f : GO ι) (p) :
    wave d f p = difZ f p (0, d) := by
  unfold wave freeze
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  change _ = f (p.1 + t • 0, _)
  rw [smul_zero, add_zero]
  rfl

theorem gather_wave (f : Panel β ρ → GO ι) :
    Vista.gather (fun b => wave d (f b)) = vista d (Vista.gather f) := by
  funext b p
  unfold Vista.gather wave freeze vista
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  change _ = f (b, p.2.1 + t • 0) (p.1 + t • 0, _)
  rw [smul_zero, add_zero, smul_zero, add_zero]
  rfl

section
variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ] [ArcTheory]

theorem vista_product (h : Width A P v) {c g} (hc : A c) (hg : P g) :
    vista d (c.showOn * record g) =
      (angular d c).showOn * record g + c.showOn * record (scalar d g) := by
  rw [← vista_record, ← vista_show]
  funext b z
  exact HolAt.difZ_mul ⟨_, h.show_hol hc b z⟩ ⟨_, h.record_hol hg b z⟩ (0, 0, d)

variable [HullTheory]

theorem vista_weave (h : Width A P v)
    (ac : ∀ c, A c → A (angular d c))
    (ag : ∀ g, P g → P (scalar d g) ∨ scalar d g = 0)
    (f : Vista β ι ρ) (hf : weave A P f) :
    weave A P (vista d f) := by
  have n : NormalOn (weave A P) (vista d) :=
    stable.normalOn_difZ _ fun _ => h.uniform
  refine Hull.mapOn hf n ?_
  rintro _ ⟨c, g, hc, hg, rfl⟩ _
  rw [vista_product h hc hg]
  refine Hull.add (h.simple (ac c hc) hg) ?_
  rcases ag g hg with hd | hd
  · exact h.simple hc hd
  · rw [hd]
    change weave A P (c.showOn * 0)
    rw [mul_zero]
    exact Hull.zero

end

variable [Finite α] [∀ i, Finite (ι i)] [ArcTheory]

theorem wave_lip {p r : ℝ} {U : Port} (hd : Price r d) (wide : Wide w U)
    {f g : GO ι} (hf : Well w (over U) f) (hg : Well w (over U) g)
    (hp : Above U p (f - g)) :
    Above U (p + (r - w)) (wave d f - wave d g) := by
  intro x hx
  have a := hf.hol x hx
  have b := hg.hol x hx
  have az : HolAt f x := ⟨_, a⟩
  have bz : HolAt g x := ⟨_, b⟩
  rw [Pi.sub_apply, wave_full, wave_full, ← az.difZ_sub bz, ← add_sub_assoc]
  exact (a.sub b).price_difZ_disc (fun y hy => hp y (wide x.2 hx (snd hy)))
    mem_disc_self (Price.zero.pair hd)

variable [Finite ρ] [HullTheory]

theorem wave_tint (h : Width A P v)
    (well : ∀ f, tint A P Ω f → ∀ b, Well w (over (Ω b)) (f b))
    (wide : ∀ b, Wide w (Ω b))
    (d : Phase 4)
    (ac : ∀ c, A c → A (angular d c))
    (ag : ∀ g, P g → P (scalar d g) ∨ scalar d g = 0)
    {f} (hf : tint A P Ω f) : tint A P Ω (fun b => wave d (f b)) := by
  obtain ⟨r, hd⟩ := exists_price d
  refine tint.map (T := fun f b => wave d (f b)) hf (r - w)
    (funext fun _ => funext fun _ => difZ_const _ _ _)
    (fun _ hg _ b => wave_lip hd (wide b) (well _ hf b) (well _ hg b)) ?_
  intro g hg
  rw [gather_wave]
  exact vista_weave h ac ag _ hg

end Differentiation

/-! ### Frame master properties -/

section
variable [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
variable [ArcTheory] [HullTheory] [IntegrationTheory]

open Differentiation

/-- The averaged optical grammar satisfies all basic closure and regularity rules. -/
theorem master_of {ε : ℝ}
    (ha : A.Fluid) (broad : Broad D G)
    (cov : A.Covers Ω w) (room : Roomy D G Ω w) (wide : ∀ b, Wide w (Ω b))
    (pos : 0 < ε) (le : ε ≤ w)
    (down : MI.Down D) (one : G 0 1)
    (mul : ∀ n m, n + m ∈ D → ∀ f g, G n f → G m g → G (n + m) (f * g))
    (dx : ∀ n ∈ D, ∀ f, G n f → ∀ j, G n (Sheet.dx j f)) :
    (frame A D G Ω w ε).Master := by
  have well {n} (hn : n ∈ D) (f) (hf : tint A (G n) Ω f) :
      ∀ b, Well w (over (Ω b)) (f b) :=
    hf.well cov (room n hn) wide
  obtain ⟨u, b⟩ := broad
  have width {n} (hn : n ∈ D) : ∃ v, Width A (G n) v :=
    Width.of ha ⟨u, b n hn⟩
  refine {
    ε_pos := pos
    ε_le := le
    down := down
    wide := wide
    zero := fun _ => tint.zero
    one := tint.one ha one
    add := fun _ => tint.add
    smul := fun _ => tint.smul
    mul := fun h hf hg => tint.mul ha hf hg (mul _ _ h)
    deriv_x := fun hn hf j => ?_
    deriv_p := fun hn hf j => ?_
    limit := fun _ => tint.limit
    bound := fun _ => tint.bound
    well := fun hn => well hn _
  }
  · obtain ⟨_, h⟩ := width hn
    exact wave_tint h (well hn) wide (Pi.single j 1, 0)
      (fun _ hc => ha.dx hc j) (fun _ hg => .inl (dx _ hn _ hg j)) hf
  · obtain ⟨_, h⟩ := width hn
    refine wave_tint h (well hn) wide (0, Pi.single j 1)
      (fun _ hc => ha.dp hc j) (fun g _ => ?_) hf
    exact .inr (scalar_momentum _ _)

end

/-! ### Cuts of the clock stack -/

section

variable [LinearOrder α]

theorem liftsOn_update {X R : Type} [Reps X R] {U : Set X} {a : α}
    {g : X → Clocks ι} {t : X → Clock (ι a)} (hg : LiftsOn g U) (ht : LiftsOn t U) :
    LiftsOn (fun x => Function.update (g x) a (t x)) U := by
  refine LiftsOn.pi fun b => ?_
  by_cases h : b = a
  · subst b
    simpa only [Function.update_self] using ht
  · simpa only [Function.update_of_ne h] using hg.apply b

variable [Finite α] [∀ i, Finite (ι i)]
variable {P' : Sheet β ι ρ → Prop} {s : Set α}

theorem before_atom (s : Set α) {f}
    (h : ∀ g, P g → P' (Sheet.before s g)) (a : atom A P f) :
    atom A P' (Vista.before s f) := by
  obtain ⟨c, g, hc, hg, rfl⟩ := a
  refine ⟨_, _, hc, h g hg, ?_⟩
  funext b ⟨θ, z⟩
  exact Clocks.before_map_congr (f := g b) (x := (z.1, z.2.1))
    (LinearMap.mulLeft K (c b z)) (fun _ _ => rfl)

theorem gather_before (s : Set α) (f : Panel β ρ → GO ι) :
    Vista.gather (fun b => Clocks.before s (f b)) =
      Vista.before s (Vista.gather f) := by
  funext b ⟨θ, z⟩
  exact Clocks.before_congr (fun _ _ => rfl)

variable [Finite ρ] [HullTheory] [IntegrationTheory]

-- Same proof as for scalar sheets in K.DSL.Chain, here on vistas.

theorem normal_mean (a : α) :
    IsNormal (fun (f : Vista β ι ρ) b => Clocks.mean a (f b)) := by
  let u : (Clocks ι × Screen ρ) × Clock (ι a) → Clocks ι × Screen ρ :=
    fun p => (Function.update p.1.1 a p.2, p.1.2)
  have i : Lifts (fun p : (Clocks ι × Screen ρ) × Clock (ι a) => p) := .id
  have hu : Lifts u := (liftsOn_update i.fst.fst i.snd).pair i.fst.snd
  exact (normal_integral unitZ).seq (normal_pull id fun _ => hu)

theorem normal_before (s : Set α) :
    IsNormal (Vista.before s : Vista β ι ρ → Vista β ι ρ) := by
  induction s using Clocks.setInduction with
  | empty => exact isNormal_id.congr fun _ _ => funext fun _ => (Clocks.before_empty _).symm
  | insertMax _ _ h ih =>
    exact ((normal_mean _).seq ih).congr fun _ _ =>
      funext fun _ => (Clocks.before_insert _ h).symm

theorem weave.cut {f} (hf : weave A P f)
    (h : ∀ g, P g → P' (Sheet.before s g)) :
    weave A P' (Vista.before s f) :=
  Hull.map hf (normal_before s) fun _ a k =>
    Hull.mem (before_atom s h a) ((normal_before s).good k)

theorem tint.cut [RawTheory] {f} (hf : tint A P Ω f)
    (h : ∀ g, P g → P' (Sheet.before s g)) :
    tint A P' Ω (fun b => Clocks.before s (f b)) := by
  refine hf.map (T := fun f b => Clocks.before s (f b)) 0
    (funext fun _ => Clocks.before_zero s) ?_ ?_
  · intro g hg p b h
    rw [add_zero, ← Clocks.before_sub]
    rintro ⟨θ, z⟩ hz
    have l : LiftsOn (f b - g b) (over (Ω b)) :=
      (hf.slice_lifts b).sub (hg.slice_lifts b)
    exact Raw.before_price_at (x := z)
      (l.comp (.pair .id (.const z)) fun _ _ => hz) (fun θ => @h (θ, z) hz) s θ
  · intro g w
    rw [gather_before]
    exact w.cut h

end

/-! ### Assembly -/

public section

omit [Zoom] in
theorem makeLucidTheory [ArcTheory] [HullTheory] [RawTheory] [IntegrationTheory] :
    LucidTheory where
  master ha s br co ro wi pos le := master_of ha br co ro wi pos le s.down s.one
    (fun _ _ h _ _ => s.mul h) (fun _ h _ => s.dx h)
  before_weave := weave.cut
  before := tint.cut
  covers_of := Ether.Covers.of
  room_of := Roomy.of
  simple := weave.of
  lifts := tint.chamber_lifts
  arc h _ := h.test_arc_one
  zeroAt h := h.test_zero
  eqAt h hz hz' hc hg := by
    refine Eq.trans ?_ (one_mul _)
    exact h.eq_mul hz hz' hc (by simpa only [one_mul] using hg)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Lucid.makeLucidTheory

end

end

/-!
## Part 2. Primitive gain from a microscope

Here we prove the local optical averaging criterion of `O.Tensor.Scope`.
We do the calculus for a single clock and its Fourier decomposition.

In verifying a modewise estimate one cannot assume a global symbol identity:
the alignment is checked at active spots only, and only along certain paths.
The Good and Admit hypotheses are important.
-/

section
namespace Scope
open ZoomCalc Avg Set
open OpticK (Phase)
open Clock (mode)
open Raw (Above)

variable [Zoom] {i : Type} [Finite i]
variable {S : Scope i} {Ω Z : Port} {f g : OP i}
variable {R : Clock i → OH} {p q w : ℝ} {z : Phase 4} {k : Clock i}

/-! ### Fourier calculus on slices -/

/-- Freeze the phase point when using global Fourier results. -/
def here (f : OP i) (z : Phase 4) : Clock i × K → KC := fun t => f (t.1, z)

theorem cost_mode [ClockTheory] (hl : Lifts (fun t => f (t, z)))
    (hp : ∀ t, Price p (f (t, z))) (k : Clock i) :
    Price p (mode f k z) :=
  Clock.price_mode (f := here f z) (LiftsOn.id.fst.post hl) (x := 0) hp k

theorem mode_congr (h : ∀ t, f (t, z) = g (t, z)) (k : Clock i) :
    mode f k z = mode g k z :=
  congrArg (fourierCoeffZ · k) (funext h)

theorem mode_vanish (h : ∀ t, f (t, z) = 0) (k : Clock i) : mode f k z = 0 := by
  rw [mode_congr (g := 0) h, Clock.mode_zero]
  rfl

theorem Good.lifts (h : S.Good Ω f) (hz : z ∈ Ω) : Lifts (fun t => f (t, z)) :=
  let ⟨_, hl, _⟩ := h.regular z hz
  hl.comp (.pair .id (.const _)) fun _ _ => mem_disc_self

def tones (S : Scope i) : Set (Clock i) := S.freq ∪ {0}

/-- Occupying the allowed band at each phase point in the domain. -/
def Occupies (S : Scope i) (Ω : Port) (f : OP i) : Prop :=
  ∀ z ∈ Ω, Clock.Band S.tones (here f z)

/-- A bound on Fourier coefficients. -/
def Levels (Ω : Port) (p : ℝ) (f : OP i) : Prop :=
  ∀ z ∈ Ω, ∀ k, CartInt k → Price p (mode f k z)

theorem Occupies.zero : S.Occupies Ω 0 :=
  fun _ _ => Clock.band_zero

theorem Occupies.sub (h : S.Occupies Ω f) (k : S.Occupies Ω g) : S.Occupies Ω (f - g) :=
  fun z hz => (h z hz).sub (k z hz)

theorem Occupies.lifts (h : S.Occupies Ω f) (hz : z ∈ Ω) : Lifts (fun t => f (t, z)) :=
  (LiftsOn.id.pair (.const 0)).post (h z hz).lifts

theorem Levels.zero : Levels Ω p (0 : OP i) := by
  intro z hz k hk
  rw [Clock.mode_zero]
  exact Price.zero

theorem Levels.sub (h : Levels Ω p f) (j : Levels Ω p g) : Levels Ω p (f - g) := by
  intro z hz k hk
  rw [Clock.mode_sub]
  exact (h z hz k hk).sub (j z hz k hk)

theorem occupies_of
    (hl : ∀ z ∈ Ω, Lifts (fun t => f (t, z)))
    (hp : ∀ z ∈ Ω, PeriodicZ (fun t => f (t, z)))
    (m : ∀ z ∈ Ω, ∀ k, CartInt k → k ≠ 0 → k ∉ S.freq → mode f k z = 0) :
    S.Occupies Ω f := fun z hz => {
  lifts := LiftsOn.id.fst.post (hl z hz)
  periodic := fun _ => hp z hz
  spectrum := fun k hk n => funext fun _ =>
    m z hz k hk (fun h => n (.inr h)) (fun h => n (.inl h))
}

theorem Good.occupies (h : S.Good Ω f) : S.Occupies Ω f :=
  occupies_of (fun _ => h.lifts) h.periodic
    fun _ hz _ hk ne n => h.pass.vanish hz hk ne (.inl n)

theorem wt_iff : S.wt Ω p f ↔
    ∃ g, Above Ω p (f - g) ∧ S.Occupies Ω g ∧ Levels Ω p g := by
  constructor
  · rintro ⟨g, h, a⟩
    exact ⟨g, h, occupies_of (fun z hz => (a z hz).1) (fun z hz => (a z hz).2.1)
      (fun z hz k hk => ((a z hz).2.2 k hk).2), fun z hz k hk => ((a z hz).2.2 k hk).1⟩
  · rintro ⟨g, h, o, l⟩
    refine ⟨g, h, fun z hz => ⟨o.lifts hz, (o z hz).periodic 0,
      fun k hk => ⟨l z hz k hk, fun ne n => ?_⟩⟩⟩
    exact congrFun ((o z hz).spectrum k hk fun h => h.elim n ne) 0

theorem wt_of (h : Above Ω p f) : S.wt Ω p f :=
  wt_iff.mpr ⟨0, by rwa [sub_zero], .zero, .zero⟩

theorem wt_sub (h : S.wt Ω p f) (k : S.wt Ω p g) : S.wt Ω p (f - g) := by
  obtain ⟨_, h₁, o₁, l₁⟩ := wt_iff.mp h
  obtain ⟨_, h₂, o₂, l₂⟩ := wt_iff.mp k
  exact wt_iff.mpr ⟨_, by rw [sub_sub_sub_comm]; exact h₁.sub h₂, o₁.sub o₂, l₁.sub l₂⟩

theorem wt_mono (le : p ≤ q) (h : S.wt Ω q f) : S.wt Ω p f :=
  let ⟨g, h₁, o, l⟩ := wt_iff.mp h
  wt_iff.mpr ⟨g, h₁.mono le, o, fun z hz k hk => (l z hz k hk).mono le⟩

section
variable [ClockTheory]

/-- The weight is exactly a bound on modes, for profiles in the band. -/
theorem Occupies.wt_levels (hf : S.Occupies Ω f) : S.wt Ω p f ↔ Levels Ω p f := by
  refine ⟨fun h => ?_, fun l => wt_iff.mpr ⟨f, by rw [sub_self]; exact .zero, hf, l⟩⟩
  obtain ⟨g, h₁, hg, l⟩ := wt_iff.mp h
  intro z hz k hk
  have d := cost_mode ((hf.sub hg).lifts hz) (fun t => @h₁ (t, z) hz) k
  rw [Clock.mode_sub, Pi.sub_apply, Pi.sub_apply] at d
  simpa only [sub_add_cancel] using d.add (l z hz k hk)

theorem tones_weight (hw : Clock.Weight S.freq w) (hn : 0 ≤ w) :
    Clock.Weight S.tones w :=
  Clock.weight_union hw ((Clock.weight_singleton _).mono hn)

theorem Occupies.above (h : S.Occupies Ω f) (hw : Clock.Weight S.freq w)
    (hn : 0 ≤ w) (l : Levels Ω p f) : Above Ω (p - w) f := by
  rintro ⟨t, z⟩ hz
  exact (h z hz).above (D := univ) (tones_weight hw hn)
    (fun k _ hk _ _ => l z hz k hk) (t, 0) trivial

theorem of_wt (hw : Clock.Weight S.freq w) (hn : 0 ≤ w) (h : S.wt Ω p f) :
    Above Ω (p - w) f := by
  obtain ⟨_, h₁, o, l⟩ := wt_iff.mp h
  simpa only [sub_add_cancel] using (h₁.mono (sub_le_self _ hn)).add (o.above hw hn l)

/-! ### Painting -/

theorem Sees.calcPaint (s : S.Sees Ω R w) (h : S.Occupies Ω f) (hz : z ∈ Ω) :
    Clock.Band S.tones (here (paint R f) z) ∧
      ∀ k, CartInt k → mode (paint R f) k z = R k z * mode f k z := by
  let a k := fun x : K => R k z * mode (here f z) k x
  have b := h z hz
  have lift : Clock.LiftsSeq a :=
    ((s.lifts z hz).comp LiftsOn.id.fst (fun _ hx => hx)).mul
      (Clock.lifts_mode_seq b.lifts)
  have sup : Clock.Supported S.tones a := by
    intro k hk nt
    funext x
    unfold a
    rw [b.spectrum k hk nt, Pi.zero_apply, mul_zero]
  have bound := Clock.weight_bounded
    (tones_weight (s.weight.mono (le_max_left w 0)) (le_max_right ..))
  exact ⟨Clock.band_paint lift bound sup,
    fun _ hk => congrFun (Clock.mode_paint lift bound sup hk) 0⟩

theorem Sees.occupies (s : S.Sees Ω R w) (h : S.Good Ω f) :
    S.Occupies Ω (paint R f) :=
  fun _ hz => (s.calcPaint h.occupies hz).1

theorem Sees.apply (s : S.Sees Ω R w) (h : S.Good Ω f)
    (hz : z ∈ Ω) (hk : CartInt k) :
    mode (paint R f) k z = R k z * mode f k z :=
  (s.calcPaint h.occupies hz).2 k hk

end

theorem hit_or_dark (S : Scope i) (hz : z ∈ Ω) (hk : CartInt k) (hne : k ≠ 0) :
    S.Hit Ω k z ∨ ∀ f, S.Good Ω f → mode f k z = 0 := by
  by_cases h : k ∉ S.freq ∨ z ∈ S.miss k
  · exact .inr fun _ hf => hf.pass.vanish hz hk hne h
  · exact .inl ⟨hz, hk, hne, not_not.mp (fun n => h (.inl n)), fun n => h (.inr n)⟩

theorem Good.zero : S.Good Ω 0 where
  regular _ _ := ⟨0, .const _, fun _ => .const _⟩
  periodic _ _ _ _ _ := rfl
  pass := by
    rw [Clock.mode_zero]
    refine ⟨fun _ _ _ _ => rfl, fun _ _ _ => ?_⟩
    simp only [Pi.zero_apply, mul_zero]
    exact .const _

theorem Good.sub (hf : S.Good Ω f) (hg : S.Good Ω g) : S.Good Ω (f - g) where
  regular z hz := by
    obtain ⟨u, l₁, h₁⟩ := hf.regular z hz
    obtain ⟨v, l₂, h₂⟩ := hg.regular z hz
    have d₁ := disc_anti (x := z) (le_max_left u v)
    have d₂ := disc_anti (x := z) (le_max_right u v)
    refine ⟨max u v, ?_, fun t => ((h₁ t).mono d₁).sub ((h₂ t).mono d₂)⟩
    exact (l₁.mono (fun _ h => d₁ h)).sub (l₂.mono fun _ h => d₂ h)
  periodic z hz t k hk := congrArg₂ (· - ·) (hf.periodic z hz t k hk) (hg.periodic z hz t k hk)
  pass := by
    rw [Clock.mode_sub]
    constructor
    · intro z k hz hk hn h
      rw [Pi.sub_apply, Pi.sub_apply, hf.pass.vanish hz hk hn h, hg.pass.vanish hz hk hn h,
        sub_self]
    · intro z k d hit hm hv
      simp only [Pi.sub_apply, mul_sub]
      exact (hf.pass.arc hit hm hv).sub (hg.pass.arc hit hm hv)

/-- Price bound on painting, for use in extending from weave to tint. -/
theorem Fees.paint_cost [ClockTheory] (s : S.Fees Ω R w) (hf : S.Good Ω f)
    (hp : Above Ω p f) : Above Ω (p + (-w - w)) (paint R f) := by
  rw [← add_sub_assoc]
  refine (s.toSees.occupies hf).above s.weight s.nonneg fun z hz k hk => ?_
  rw [s.toSees.apply hf hz hk]
  by_cases hn : k = 0
  · subst k
    rw [s.dc hz, Pi.zero_apply, zero_mul]
    exact Price.zero
  rcases S.hit_or_dark hz hk hn with hit | dark
  · rw [add_comm]
    exact (s.price hit).mul (cost_mode (hf.lifts hz) (fun t => @hp (t, z) hz) k)
  · rw [dark _ hf, mul_zero]
    exact Price.zero

theorem paint_vanish (R : Clock i → OH) (h : ∀ t, f (t, z) = 0) (t) :
    paint R f (t, z) = 0 := by
  simp only [paint_apply, mode_vanish h, mul_zero, synthZ_zero]

theorem Fees.preserves [ClockTheory] (s : S.Fees Ω R w)
    (hf : (S.guardOn Z Ω).Admit Ω f) :
    (S.guardOn Z Ω).Hard Ω (paint R f) where
  mean z hz := by
    rw [← Clock.mode_DC, s.toSees.apply hf.good hz CartInt.zero, s.dc hz, Pi.zero_apply, zero_mul]
  support x hx := paint_vanish R (z := x.2) (fun t => @hf.hard.support (t, x.2) hx) x.1

variable {χ Q : OH} {M : MatrixField} {ε : ℝ}

theorem Ready.detects [ClockTheory] (s : S.Ready Z Ω R χ M Q w ε)
    (hf : (S.guardOn Z Ω).Admit Ω f) (h : EqOn (paint R f) 0 (over Ω)) :
    EqOn f 0 (over Ω) := by
  have good : S.Good Ω f := hf.good
  have levels (p) : Levels Ω p f := by
    intro z hz k hk
    suffices m : mode f k z = 0 by rw [m]; exact Price.zero
    by_cases hn : k = 0
    · rw [hn, Clock.mode_DC]
      exact hf.hard.mean hz
    by_cases a : z ∈ Z
    · rcases S.hit_or_dark hz hk hn with hit | dark
      · have t := mode_vanish (f := paint R f) (fun t => @h (t, z) hz) k
        rw [s.toSees.apply good hz hk] at t
        exact (mul_eq_zero.mp t).resolve_left (s.aim hit a).ne
      · exact dark _ good
    · exact mode_vanish (fun t => @hf.hard.support (t, z) ⟨hz, a⟩) k
  intro x hx
  refine zero_of_price fun p => ?_
  simpa only [add_sub_cancel_right] using
    good.occupies.above s.weight s.nonneg (levels (p+w)) x hx

/-! ### Mode calculus at a point

We need commutation of the Fourier coefficient with a phase-space
derivative. One can either use integration directly, or extend
to a global liftable profile and appeal to clock calculus. We do
the latter. -/

theorem clip_phase (z : Phase 4) {u v : ℝ} (h : u < v) :
    ∃ c : Phase 4 → Phase 4, Lifts c ∧ (∀ x, c x ∈ disc u z) ∧
      ∀ x ∈ disc v z, c x = x := by
  let b (x : K) := max (-mon v) (min x (mon v))
  have l : Lifts b := (LiftsOn.const _).max (.min .id (.const _))
  have p (x) : Price v (b x) :=
    .of_mon (abs_le.mpr ⟨le_max_left ..,
      max_le (neg_le_self (mon_pos v).le) (min_le_right ..)⟩)
  have e (x) (hx : High v x) : b x = x := by
    obtain ⟨lo, hi⟩ := abs_le.mp hx.abs_lt_mon.le
    unfold b
    rw [min_eq_left hi, max_eq_right lo]
  let k (x : Phase 4) : Phase 4 := (fun j => b (x.1 j), fun j => b (x.2 j))
  have lk : Lifts k := by
    have i : Lifts (fun x : Phase 4 => x) := .id
    exact .pair (.pi fun j => (i.fst.apply j).post l) (.pi fun j => (i.snd.apply j).post l)
  refine ⟨fun x => z + k (x - z),
    .add (.const _) ((LiftsOn.id.sub (.const z)).post lk), fun x => ?_, fun x hx => ?_⟩
  · have hp : Price v (k (x - z)) := ⟨fun _ => p _, fun _ => p _⟩
    exact add_mem_disc (hp.high h)
  · have n := mem_disc.mp hx
    have fix : k (x - z) = x - z :=
      Prod.ext (funext fun j => e _ (n.fst.apply j)) (funext fun j => e _ (n.snd.apply j))
    beta_reduce
    rw [fix, add_sub_cancel]

theorem Good.extend (hf : S.Good Ω f) (hz : z ∈ Ω) :
    ∃ (v : ℝ) (g : OP i), Lifts g ∧ (∀ t, Hol (freeze g t) (disc v z)) ∧
      ∀ t x, x ∈ disc v z → f (t, x) = g (t, x) := by
  obtain ⟨u, l, h⟩ := hf.regular z hz
  obtain ⟨v, hv⟩ := exists_gt u
  obtain ⟨c, k, inD, e⟩ := clip_phase z hv
  let g : OP i := fun x => f (x.1, c x.2)
  have he (t x) (hx : x ∈ disc v z) : f (t, x) = g (t, x) :=
    congrArg (freeze f t) (e x hx).symm
  have a : Lifts (fun y : Clock i × Phase 4 => y) := .id
  exact ⟨v, g, l.comp (a.fst.pair (a.snd.post k)) (fun _ _ => inD _),
    fun t => ((h t).mono (disc_anti hv.le)).congr (fun x => he t x), he⟩

section
variable [ClockTheory]

theorem Good.hol_mode (hf : S.Good Ω f) (hz : z ∈ Ω) (k : Clock i) :
    HolAt (mode f k) z :=
  let ⟨v, _, l, h, e⟩ := hf.extend hz
  ⟨v, (Clock.hol_mode l h k).congr (fun x hx => mode_congr (fun t => (e t x hx).symm) k)⟩

open Filter in
theorem Good.dif_mode (hf : S.Good Ω f) (hz : z ∈ Ω) (k : Clock i) (d : Phase 4) :
    fourierCoeffZ (fun t => difZ (freeze f t) z d) k = difZ (mode f k) z d := by
  obtain ⟨v, g, l, h, e⟩ := hf.extend hz
  have D : ∀ᶠ x in nhdsZ z, x ∈ disc v z := disc_mem_nhdsZ v
  have m : mode f k =ᶠ[nhdsZ z] mode g k :=
    D.mono fun x hx => mode_congr (fun t => e t x hx) k
  rw [difZ_congr m, Clock.difZ_mode l h]
  exact congrArg (fourierCoeffZ · k) (funext fun t =>
    difZ_congr (D.mono fun x hx => e t x hx) d)

theorem Good.mode_br [ArcTheory] (hf : S.Good Ω f) (hz : z ∈ Ω) (k) (Q : OH) :
    mode (br (inert Q) f) k z =
      atX Q z (hf.hol_mode hz k).difZLinear := by
  let C : (Clock i → KC) →ₗ[KC] KC := (LinearMap.proj k).comp fourierCoeffZLinear
  let D (d : Phase 4) (t : Clock i) := difZ (freeze f t) z d
  have e : (fun t => br (inert Q) f (t, z)) =
      ∑ j : Fin 4, (OpticK.dp Q z j • D (Pi.single j 1, 0) -
        OpticK.dx Q z j • D (0, Pi.single j 1)) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  change C (fun t => br (inert Q) f (t, z)) = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub, map_smul, map_smul]
  have hd d : C (D d) = difZ (mode f k) z d := hf.dif_mode hz k d
  rw [hd, hd]
  rfl

end

section
variable [TransferTheory] [FilterTheory]

theorem Good.lifts_dif (hf : S.Good Ω f) (hz : z ∈ Ω) (d : Phase 4) :
    Lifts (fun t => difZ (freeze f t) z d) :=
  let ⟨v, l, h⟩ := hf.regular z hz
  LiftsOn.difZ_family (f := freeze f) (a := fun _ => z) (r := v)
    (l.mono fun _ hx => hx.2) (fun t _ => h t) (.const _) (.const _)

theorem Good.lifts_br (hf : S.Good Ω f) (hz : z ∈ Ω) (Q : OH) :
    Lifts (fun t => br (inert Q) f (t, z)) := by
  unfold br OpticK.brC
  refine LiftsOn.sum fun j _ => ?_
  exact ((LiftsOn.const (OpticK.dp Q z j)).mul (hf.lifts_dif hz _)).sub
    ((LiftsOn.const (OpticK.dx Q z j)).mul (hf.lifts_dif hz _))

end

/-! ### The gain -/

variable [ClockTheory] [ArcTheory]

theorem Good.cost_probe (hf : S.Good Ω f) (l : Levels Ω p f)
    (hit : S.Hit Ω k z) {d : Probe} (ht : d ∈ S.test k z) (hv : d.Valid Ω z) :
    Price p (difZ (mode f k) z d.dir + d.rate * mode f k z) := by
  have a := hf.pass.arc hit ht hv
  have hγ := hv.arc.atZ zero_mem_delta
  have m := hf.hol_mode (hv.stays zero_mem_delta) k
  have hp (t : K) (h : t ∈ delta) : Price p (d.u t * mode f k (d.γ t)) := by
    simpa only [zero_add] using (hv.price t h).mul (l _ (hv.stays h) k hit.int)
  have c := a.price_difZ hp zero_mem_delta (Price.one (A := K))
  rw [hv.hol.difZ_mul (m.comp hγ), m.difZ_comp hγ, hv.start, hv.one, one_mul,
    add_zero, add_comm] at c
  exact c

/-- At an active spot, the multiplier times the differentiated mode
approximates the original mode to higher price. -/
theorem Ready.estimate (s : S.Ready Z Ω R χ M Q w ε)
    (hf : S.Good Ω f) (l : Levels Ω p f)
    (hit : S.Hit Ω k z) (hz : z ∈ Z) :
    Price (p + ε) (mode f k z - R k z * mode (br (inert Q) f) k z) := by
  rw [hf.mode_br hit.here]
  exact (s.aim hit hz).estimate p _ _ (l _ hit.here k hit.int)
    (fun _ => hf.cost_probe l hit)

variable [TransferTheory] [FilterTheory]

theorem Ready.gain (s : S.Ready Z Ω R χ M Q w ε)
    (hf : (S.guardOn Z Ω).Admit Ω f)
    (hg : (S.guardOn Z Ω).Admit Ω g)
    (p0 : S.wt Ω p f)
    (err : Above Ω (p + ε + w) (g - br (inert Q) f)) :
    S.wt Ω (p + ε) (f - paint R g) := by
  have a : S.Good Ω f := hf.good
  have b : S.Good Ω g := hg.good
  refine (a.occupies.sub (s.toSees.occupies b)).wt_levels.mpr ?_
  intro z hz k hk
  rw [Clock.mode_sub, Pi.sub_apply, Pi.sub_apply, s.toSees.apply b hz hk]

  -- The zero corner (DC), the forbidden band, and off zone.
  by_cases hn : k = 0
  · rw [hn, Clock.mode_DC, Clock.mode_DC, hf.hard.mean hz, hg.hard.mean hz, Pi.zero_apply,
      mul_zero, sub_self]
    exact Price.zero
  rcases S.hit_or_dark hz hk hn with hit | dark
  case inr =>
    rw [dark _ a, dark _ b, mul_zero, sub_self]
    exact Price.zero
  by_cases off : z ∉ Z
  · rw [mode_vanish (f := f) (fun t => @hf.hard.support (t, z) ⟨hz, off⟩),
      mode_vanish (f := g) (fun t => @hg.hard.support (t, z) ⟨hz, off⟩), mul_zero, sub_self]
    exact Price.zero

  -- In the active region use the target estimate, adding in the
  -- contribution from the divergence error.
  have target := s.estimate a (a.occupies.wt_levels.mp p0) hit (not_not.mp off)
  have rem := cost_mode (f := g - br (inert Q) f) (z := z)
    ((b.lifts hz).sub (a.lifts_br hz Q)) (fun t => @err (t, z) hz) k
  have rem := (s.price hit).mul rem
  rw [add_comm (-w), add_neg_cancel_right, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply,
    mul_sub] at rem
  exact target.sub_trans rem.sub_symm

/-- Primitive bound from the microscope conditions. -/
theorem Ready.security (s : S.Ready Z Ω R χ M Q w ε) :
    (S.guardOn Z Ω).Secures Ω w ε (device R χ M) Q where
  χ_price := s.χ_price
  m_price := s.M_price
  wide := s.wide
  χ := s.support
  good_zero := Good.zero
  good_sub := Good.sub
  wt_sub := wt_sub
  wt_mono := wt_mono
  wt_of := wt_of
  of_wt := of_wt s.weight s.nonneg
  zero := fun x _ => congrFun (paint_zero _) x
  preserves := s.toFees.preserves
  detects := s.detects
  improve := by
    intro f g h p hf hg hh p0 err
    have sub : (S.guardOn Z Ω).Admit Ω (g - h) :=
      ⟨Good.sub hg.good hh.good, hg.hard.sub hh.hard⟩
    have e := s.gain hf sub p0 err
    rw [paint_sub, sub_sub_eq_add_sub, add_sub_right_comm] at e
    exact e

end Scope
end

/-!
## Part 3. Painting in the optical grammar

We prove transfer rules for processing optical profiles by multiplier
devices. The primitive inherits the grammar restriction. For this we
need to lift a criterion on scalar sheets to one on the weave, including
passing through hulls (closed also for barycentres). A key point is that
forming the Fourier series can be clipped, giving a normal operation.
-/

open ZoomCalc Avg DSL
open OpticK (Phase)
open Raw (Above)

variable [Zoom] {β : Type}

/-! ### Normality of a Fourier multiplier -/

namespace Stencil

section
variable {i : Type} [Finite i]

theorem wave {T W : Type} [Reps T W] {u : Set T} {g h : T → Clock i}
    (a : LiftsOn g u) (b : LiftsOn h u) : LiftsOn (fun t => waveZ (g t) (h t)) u := by
  let := Fintype.ofFinite (Cart.Index (Clock i))
  refine LiftsOn.wave ?_
  simp only [pairZ_eq]
  exact .sum fun j _ => (a.coord.apply j).mul (b.coord.apply j)

/-- Window large enough to include the Fourier band of a periodic profile
of analytic width `v`. -/
def edge (v : ℝ) : Clock i := fun _ => mon (-v - 1)

theorem mem_grid {k : Clock i} {v : ℝ} (hk : CartInt k) (h : Price (-v) k) :
    k ∈ (gridBoxZ (-edge v) (edge v)).set := by
  refine mem_gridBoxZ_set_pi.mpr fun j => mem_gridBoxZ_set_k.mpr ⟨?_, ?_⟩
  · exact (cartInt_pi.mp hk j) ()
  · exact abs_le.mp ((h j).high (sub_lt_self (-v) one_pos)).abs_lt_mon.le

end

open Hull
variable {α : Type} {ι : α → Type} {X : Type}

/-- Dependence on an axis is Fourier transformed; other clocks,
and the argument in `X`, frozen. -/
abbrev Point (ι : α → Type) (X : Type) := Clocks ι × X
abbrev Post (β : Type) (ι : α → Type) (X : Type) := β → Point ι X → KC
abbrev Plane (β : Type) (ι : α → Type) (X : Type) (a : α) :=
  β → (Clock (ι a) × Point ι X) → KC

variable [LinearOrder α] [∀ j, Finite (ι j)] {a : α}

def mode (a : α) (f : Post β ι X) : Plane β ι X a :=
  fun b p => Clock.mode (Clocks.focus a (f b) p.2.1) p.1 p.2.2

def Periodic (a : α) (f : Post β ι X) : Prop :=
  ∀ b θ, Clock.Periodic (Clocks.focus a (f b) θ)

def apply (R : Plane β ι X a) (f : Post β ι X) : Post β ι X :=
  fun b y => synthZ (fun k => R b (k, y) * mode a f b (k, y)) (y.1 a)

def kernel (R : Plane β ι X a) (b : β) (y : Point ι X) (k : Clock (ι a)) : KC :=
  waveZ k (y.1 a) * R b (k, y)

/-- Synthesizing with a frequency cutoff. -/
def clip (v : ℝ) (R : Plane β ι X a) (g : Plane β ι X a) : Post β ι X :=
  fun b y => ∫ᶻ k, kernel R b y k * g b (k, y) ∂gridBoxZ (-edge v) (edge v)

variable {W : Type} [Reps X W] {R : Plane β ι X a}

def Ready (R : Plane β ι X a) : Prop :=
  ∀ b, LiftsOn (R b) (Prod.fst ⁻¹' Clock.lattice _)

omit [LinearOrder α] in
theorem Ready.kernel (h : Ready R) (b) :
    LiftsOn (fun p => Stencil.kernel R b p.1 p.2) (Prod.snd ⁻¹' Clock.lattice _) := by
  have u : LiftsOn (fun p : Point ι X × Clock (ι a) => p) (Prod.snd ⁻¹' Clock.lattice _) := .id
  exact (wave u.snd (u.fst.fst.apply a)).mul ((h b).comp (u.snd.pair u.fst) fun _ hx => hx)

variable [Finite α] [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable [AddCommGroup W] [Module ℝ W] [RepsCart X W]
variable {P P' : Post β ι X → Prop} {f : Post β ι X}

section
variable [HullTheory]

theorem period_hull (hf : Hull P f) (h : ∀ g, P g → Periodic a g) : Periodic a f := by
  intro b θ x t k hk
  let y (s : Clock (ι a)) := (Function.update θ a s, x)
  exact (hf.elim (stable_eqAt b (y (t+k)) b (y t))
    fun g mg gg => ⟨gg, h g mg b θ x t k hk⟩).2

variable [IntegrationTheory]

theorem normal_mode (a : α) :
    IsNormal (mode a : Post β ι X → Plane β ι X a) := by
  let Y := Clock (ι a) × Point ι X
  let k (_ : β) (p : Y) (t : Clock (ι a)) := waveZ (-p.1) t
  let u (_ : β) (p : Y) (t : Clock (ι a)) := (Function.update p.2.1 a t, p.2.2)
  have m : LiftsOn (fun p : Y × Clock (ι a) => p) (Set.univ ×ˢ unitZ.set) := .id
  have n := normal_kernel unitZ id (k := k) (u := u)
    (fun _ => wave m.fst.fst.neg m.snd)
    fun _ => (liftsOn_update m.fst.snd.fst m.snd).pair m.fst.snd.snd
  exact n.congr fun f _ => funext fun _ => funext fun _ => (fourierCoeffZ_apply _ _).symm

omit [LinearOrder α] in
theorem normal_clip (h : Ready R) (v : ℝ) :
    IsNormal (clip v R) :=
  normal_kernel (gridBoxZ (-edge v) (edge v)) id (k := kernel R) (u := fun _ y k => (k, y))
    (fun b => (h.kernel b).mono fun _ hx => (mem_gridBoxZ_set.mp hx.2).1)
    (fun _ => LiftsOn.id.snd.pair LiftsOn.id.fst)

variable [ClockTheory] [RawTheory] {v : ℝ}

theorem apply_clip (h : Ready R)
    (hf : ∀ b, UniformZ v (f b)) (hp : Periodic a f) :
    apply R f = clip v R (mode a f) := by
  have l := (normal_mode a).good (f := f) (fun b => (hf b).lifts)
  funext b y
  let g (k : Clock (ι a)) := kernel R b y k * mode a f b (k, y)
  have e : apply R f b y = integralZ gridZ g := by
    unfold apply
    rw [synthZ_apply]
    exact integralZ_congr (fun _ _ => (mul_assoc ..).symm)
  rw [e]
  refine gridZ_eq_gridBoxZ (f := g) ?_ ?_
  · exact ((h.kernel b).comp (.pair (.const y) .id) (fun _ hk => hk)).mul
      ((LiftsOn.id.pair (.const y)).post (l b))
  · intro k hk ne
    have band := Clock.band_of_uniform ((hf b).focus a y.1) (hp b y.1)
    apply mem_grid hk
    by_contra hn
    have zero : mode a f b (k, y) = 0 :=
      congrFun (band.spectrum k hk hn) y.2
    exact ne (mul_eq_zero_of_right _ zero)

/-- Applying a multiplier amounts to a normal operation when we have
a common spectral cutoff, as from a uniform analytic width. -/
theorem normal_apply (h : Ready R)
    (u : ∀ f, P f → ∀ b, UniformZ v (f b)) (per : ∀ f, P f → Periodic a f) :
    NormalOn (Hull P) (apply R) :=
  (((normal_clip h v).seq (normal_mode a)).on stable).congr fun _ hf =>
    (apply_clip h (hf.elim (stable_uniform v) fun _ p _ => u _ p) (period_hull hf per)).symm

end

end Stencil

namespace Scope

variable {α ρ : Type} {ι : α → Type}

def flatten {X : Type} (a : α)
    (R : Panel β ρ → Clocks ι → Clock (ι a) → X → KC) :
    Stencil.Plane β ι ((ρ → K) × X) a :=
  fun b p => R (b, p.2.2.1) p.2.1 p.1 p.2.2.2

variable [LinearOrder α] [Finite α] [∀ j, Finite (ι j)] [Finite ρ]
variable {a : α} {w v : ℝ}
variable {S : Panel β ρ → Clocks ι → Scope (ι a)}
variable {R : Panel β ρ → Clocks ι → Clock (ι a) → OH}
variable {Ω : Panel β ρ → Port}
variable {A : Ether β ρ}
variable {P P' : Sheet β ι ρ → Prop}

theorem apply_sheet [HullTheory] [RawTheory] [ClockTheory] [IntegrationTheory]
    {U : Panel β ρ → Clocks ι → Clock (ι a) → K4 → KC}
    {f : Sheet β ι ρ}
    (hf : Hull P f)
    (width : ∀ g, P g → ∀ b, UniformZ v (g b))
    (per : ∀ g, P g → ∀ b θ, Clock.Periodic (Clocks.focus a (g.slice b) θ))
    (lifted : ∀ b, Clock.LiftsSeq (fun k (x : Site ι ρ) => U (b, x.2.1) x.1 k x.2.2))
    (m : ∀ g, P g → P' (paintSheet a U g)) :
    Hull P' (paintSheet a U f) := by
  have n : Hull.NormalOn (Hull P) (paintSheet a U) :=
    Stencil.normal_apply (R := flatten a U) lifted width fun g hg b θ x =>
      per g hg (b, x.1) θ x.2
  exact hf.mapOn n fun _ p gg => Hull.mem (m _ p) (n.good (Hull.mem p gg))

/-! ### Passing the global conditions through hulls -/

/-- Vista-level checks. Periodicity and membership in the weave are
global; the probe tests only concern certain paths. -/
structure Validates (A : Ether β ρ) (P : Sheet β ι ρ → Prop)
    (Ω : Panel β ρ → Port) (a : α)
    (S : Panel β ρ → Clocks ι → Scope (ι a))
    (R : Panel β ρ → Clocks ι → Clock (ι a) → OH)
    (f : Vista β ι ρ) : Prop where
  periodic : Stencil.Periodic a f
  pass (b θ) : (S b θ).Pass (Ω b)
    (Clock.mode (Clocks.focus a (f.slice b) θ))
  paint : weave A P (paintVista a R f)

omit [Finite α] [Finite ρ] in
theorem check_iff {g : Sheet β ι ρ} :
    Check A P Ω a S R g ↔ Validates A P Ω a S R (record g) :=
  ⟨fun h => ⟨fun b θ x => h.periodic (b, x.1) θ x.2.1, h.pass, h.paint⟩,
    fun h => ⟨fun b θ x => h.periodic b.1 θ (b.2, x, 0), h.pass, h.paint⟩⟩

section
variable [HullTheory] [RawTheory] [ClockTheory] [IntegrationTheory] [ArcTheory]

theorem validates_hull {T : Vista β ι ρ → Prop} {f}
    (hf : Hull T f)
    (u : ∀ g, T g → ∀ b, UniformZ v (g b))
    (lifted : Lifted a R)
    (checks : ∀ g, T g → Validates A P Ω a S R g) :
    Validates A P Ω a S R f := by
  have per : ∀ g, T g → Stencil.Periodic a g :=
    fun _ mg => (checks _ mg).periodic
  refine ⟨Stencil.period_hull hf per, fun b θ => ?_, ?_⟩
  · have n : Hull.IsNormal (Stencil.mode a : Vista β ι ρ → _) := Stencil.normal_mode a
    constructor
    · intro z k hz hk hn h
      exact (hf.mapElim (Hull.stable_zeroAt b.1 (k, θ, b.2, z)) n
        fun _ mg gg => ⟨n.good gg, ((checks _ mg).pass b θ).vanish hz hk hn h⟩).2
    · intro z k d hit ht hv
      exact (hf.mapElim
        (stable_arc_mul Hull.stable_good b.1 (fun t => (k, θ, b.2, d.γ t)) d.u)
        n (fun _ mg gg => ⟨n.good gg, ((checks _ mg).pass b θ).arc hit ht hv⟩)).2
  · have n : Hull.NormalOn (Hull T) (paintVista a R) :=
      Stencil.normal_apply (R := flatten a R) lifted u per
    exact hf.mapOn n fun _ mg _ => (checks _ mg).paint

theorem checks_hull {f}
    (hf : Hull P f)
    (width : ∀ g, P g → ∀ b, UniformZ v (g b))
    (lifted : Lifted a R)
    (checks : ∀ g, P g → Check A P' Ω a S R g) :
    Check A P' Ω a S R f := by
  have i : Lifts (fun x : Clocks ι × Screen ρ => x) := .id
  have n : Hull.IsNormal (record : Sheet β ι ρ → Vista β ι ρ) :=
    Hull.normal_pull id fun _ => i.fst.pair (i.snd.fst.pair i.snd.snd.fst)
  have r : Hull (fun g => ∃ q, P q ∧ record q = g) (record f) :=
    hf.map n fun _ mg gg => Hull.mem ⟨_, mg, rfl⟩ (n.good gg)
  apply check_iff.mpr
  refine validates_hull (v := v) r ?_ lifted ?_
  · have h : Width (fun _ => False) P v := ⟨fun _ => False.elim, width⟩
    rintro _ ⟨g, mg, rfl⟩ b
    exact ⟨good_record (h.good_scalar mg) b, h.record_hol mg b⟩
  · rintro _ ⟨g, mg, rfl⟩
    exact check_iff.mp (checks g mg)

end

/-! ### Angular factors -/

omit [LinearOrder α] in
theorem weave_angular [HullTheory]
    (fluid : A.Fluid) {c} (hc : A c) {f} (h : weave A P f) :
    weave A P (c.showOn * f) := by
  have n : Hull.IsNormal (fun g : Vista β ι ρ => c.showOn * g) :=
    Hull.normal_mul (good_showOn (fluid.good hc))
  refine Hull.map h n ?_
  rintro _ ⟨d, g, hd, hg, rfl⟩ gg
  exact Hull.mem ⟨_, _, fluid.mul hc hd, hg, (mul_assoc ..).symm⟩ (n.good gg)

omit [Finite α] [Finite ρ] in
theorem mode_angular (c : Backdrop β ρ) (f : Vista β ι ρ)
    (b : Panel β ρ) (θ k z) :
    Clock.mode (Clocks.focus a ((c.showOn * f).slice b) θ) k z =
      c.slice b z * Clock.mode (Clocks.focus a (f.slice b) θ) k z :=
  fourierCoeffZ_smul (c.slice b z) _ _

omit [Finite α] [Finite ρ] in
theorem paint_angular (c : Backdrop β ρ) (f : Vista β ι ρ) :
    paintVista a R (c.showOn * f) = c.showOn * paintVista a R f := by
  funext b ⟨θ, t, z⟩
  let p := (b, t)
  change synthZ (fun k => R p θ k z *
    Clock.mode (Clocks.focus a ((c.showOn * f).slice p) θ) k z) (θ a) = _
  simp only [mode_angular, mul_left_comm _ (c.slice p z)]
  exact synthZ_smul (c.slice p z)
    (fun k => R p θ k z * Clock.mode (Clocks.focus a (f.slice p) θ) k z) _

theorem Validates.angular [HullTheory]
    {f} (h : Validates A P Ω a S R f)
    (fluid : A.Fluid) (clear : Clear A Ω a S) {c} (hc : A c) :
    Validates A P Ω a S R (c.showOn * f) where
  periodic b θ x t k hk := congrArg (c b x * ·) (h.periodic b θ x t k hk)
  pass b θ := by
    constructor
    · intro z k hz hk hn n
      rw [mode_angular, (h.pass b θ).vanish hz hk hn n, mul_zero]
    · intro z k d hit ht hv
      have e := clear b θ k z hit d ht hv c hc
      refine (e.mul ((h.pass b θ).arc hit ht hv)).congr fun t _ => ?_
      rw [mode_angular, mul_left_comm]
  paint := by
    rw [paint_angular]
    exact weave_angular fluid hc h.paint

theorem validates_weave [HullTheory] [ClockTheory] [RawTheory] [IntegrationTheory] [ArcTheory]
    {f} (hf : weave A P f)
    (fluid : A.Fluid) (width : Width A P v)
    (lifted : Lifted a R) (clear : Clear A Ω a S)
    (checks : ∀ g, P g → Check A P' Ω a S R g) :
    Validates A P' Ω a S R f := by
  refine validates_hull (v := v) hf ?_ lifted ?_
  · rintro _ ⟨c, g, hc, hg, rfl⟩
    exact width.uniform (width.simple hc hg)
  · rintro _ ⟨c, g, hc, hg, rfl⟩
    exact (check_iff.mp (checks g hg)).angular fluid clear hc

/-! ### Closing on the domain -/

open Corner

theorem Pass.limit {i : Type} [Finite i] {s : Scope i} {U : Port} {m : Clock i → OH}
    (h : ∀ p, ∃ g, s.Pass U g ∧ ∀ z ∈ U, ∀ k, Price p (m k z - g k z)) :
    s.Pass U m where
  vanish hz hk hn n := eq_of_price fun p => by
    obtain ⟨g, hg, e⟩ := h p
    rw [← hg.vanish hz hk hn n]
    exact e _ hz _
  arc := by
    intro z k d hit ht hv
    refine arc_of_approx fun r hr p => ?_
    obtain ⟨g, hg, e⟩ := h p
    refine ⟨_, hg.arc hit ht hv, fun t htr => ?_⟩
    have hd : t ∈ delta := htr.high hr
    rw [← mul_sub]
    simpa only [zero_add] using (hv.price t hd).mul (e _ (hv.stays hd) k)

variable [HullTheory]
variable {f : Panel β ρ → GO ι}

theorem focus_lifts (hf : tint A P Ω f) (a : α) (b θ) :
    LiftsOn (Clocks.focus a (f b) θ) (over (Ω b)) := by
  have i : LiftsOn (fun x : Clock (ι a) × Phase 4 => x) (over (Ω b)) := .id
  exact (hf.slice_lifts b).comp ((liftsOn_update (.const θ) i.fst).pair i.snd) fun _ hx => hx

variable [ArcTheory] [IntegrationTheory]

omit [LinearOrder α] in
theorem frozen_hol (hf : tint A P Ω f) (width : Width A P v)
    {b : Panel β ρ} {z : Phase 4}
    (vd : disc w z ⊆ Ω b) (le : v ≤ w) (θ : Clocks ι) :
    Hol (freeze (f b) θ) (disc w z) := by
  intro u a d
  have p : Arc (fun t => (θ, b.2, u t)) := .pair (.const _) (.pair (.const _) a)
  have e : Set.MapsTo (fun t => (θ, b.2, u t)) delta (disc v (θ, b.2, z)) :=
    fun _ ht => pair mem_disc_self (pair mem_disc_self (disc_anti le (d ht)))
  exact hf.test_arc_one (b := b.1) (u := fun t => (θ, b.2, u t))
    (fun _ ht => vd (d ht)) (fun _ hc => width.show_hol hc _ _ p e)
    (fun _ hg => width.record_hol hg _ _ p e)

variable [ClockTheory]

omit [ArcTheory] [IntegrationTheory] in
theorem approx_mode (hf : tint A P Ω f) (a : α) (p : ℝ) :
    ∃ g : Vista β ι ρ, weave A P g ∧
      ∀ b θ k z, z ∈ Ω b → Price p (Clock.mode (Clocks.focus a (f b) θ) k z -
        Clock.mode (Clocks.focus a (g.slice b) θ) k z) := by
  obtain ⟨g, w, hg, e⟩ := hf.approx' p
  refine ⟨_, w, fun b θ k z hz => ?_⟩
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← Clock.mode_sub]
  exact cost_mode (((focus_lifts hf a b θ).sub (focus_lifts hg a b θ)).comp
    (.pair .id (.const z)) (fun _ _ => hz))
    (fun t => @e b (Function.update θ a t, z) hz) _

theorem good_tint (hf : tint A P Ω f) (width : Width A P v)
    (wide : ∀ b, Wide w (Ω b))
    (val : ∀ g, weave A P g → Validates A P' Ω a S R g) (b θ) :
    (S b θ).Good (Ω b) (Clocks.focus a (f b) θ) where
  regular z hz := by
    have d := (disc_anti (le_max_left w v)).trans (wide b z hz)
    exact ⟨max w v, (focus_lifts hf a b θ).mono (fun _ h => d h),
      fun t => frozen_hol hf width d (le_max_right ..) (Function.update θ a t)⟩
  periodic z hz t k hk := by
    refine eq_of_price fun p => ?_
    obtain ⟨g, w, e⟩ := hf.approx p
    have c (t) : Price p (Clocks.focus a (f b) θ (t, z) -
        Clocks.focus a (g.slice b) θ (t, z)) :=
      @e b (Function.update θ a t, z) hz
    have eq : Clocks.focus a (g.slice b) θ (t+k, z) = Clocks.focus a (g.slice b) θ (t, z) :=
      (val g w).periodic b.1 θ (b.2, z) t k hk
    exact (c _).sub_trans (by rw [eq]; exact (c t).sub_symm)
  pass := Pass.limit fun p => by
    obtain ⟨g, w, e⟩ := approx_mode hf a p
    exact ⟨_, (val _ w).pass b θ, fun z hz k => e b θ k z hz⟩

variable [RawTheory]

/-- The qualitative conditions and grammar preservation through tint. -/
theorem transfer_of (hf : tint A P Ω f)
    (fluid : A.Fluid) (u : ∀ g, P g → ∀ b, UniformZ v (g b))
    (wide : ∀ b, Wide w (Ω b))
    (fees : ∀ b θ, (S b θ).Fees (Ω b) (R b θ) w)
    (lifted : Lifted a R) (clear : Clear A Ω a S)
    (checks : ∀ g, P g → Check A P' Ω a S R g) :
    (∀ b θ, (S b θ).Good (Ω b) (Clocks.focus a (f b) θ)) ∧
      tint A P' Ω (fun b => Clocks.act a (fun θ => paint (R b θ)) (f b)) := by
  obtain ⟨_, width⟩ := Width.of fluid ⟨v, u⟩
  have val : ∀ g, weave A P g → Validates A P' Ω a S R g :=
    fun _ w => validates_weave w fluid width lifted clear checks
  refine ⟨good_tint hf width wide val, ?_⟩
  refine hf.map (T := fun f b => Clocks.act a (fun θ => paint (R b θ)) (f b)) (-w - w)
    ?_ ?_ (fun _ w => (val _ w).paint)
  · funext b ⟨θ, z⟩
    exact congrFun (paint_zero (R b θ)) (θ a, z)
  · rintro g hg p b hp ⟨θ, z⟩ hz
    have h := (good_tint hf width wide val b θ).sub (good_tint hg width wide val b θ)
    have r := (fees b θ).paint_cost (p := p) h
      (fun y hy => hp (Function.update θ a y.1, y.2) hy)
    rw [paint_sub] at r
    exact r (θ a, z) hz

end Scope

/-! ### A further transmission rule, testing modes along arcs -/

namespace tint

open Hull Filter Set Clock Clocks

variable {α ρ : Type} {ι : α → Type} [LinearOrder α] [Finite α]
  [∀ j, Finite (ι j)] [Finite ρ]
  [HullTheory] [ArcTheory] [IntegrationTheory] [ClockTheory]

/-- Transfer of an analytic test on modes, with dephasing.
As in `arc_mul`, arbitrary paths; spectator can vary. -/
public theorem mode_arc_mul {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
    {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι}
    (hf : tint A P Ω f) {a : α} {b : β}
    {s : K → ρ → K} {θ : K → Clocks ι} {z : K → Phase 4}
    {k : K → Clock (ι a)} {m : K → KC}
    (hz : ∀ t ∈ delta, z t ∈ Ω (b, s t))
    (hc : ∀ c, A c → Arc (fun t => c.slice (b, s t) (z t)))
    (hg : ∀ g, P g → Arc (fun t => m t * mode
      (focus a (g.slice (b, s t)) (θ t)) (k t) (z t).1)) :
    Arc (fun t => m t * mode (focus a (f (b, s t)) (θ t)) (k t) (z t)) := by
  let u (t) := (k t, θ t, s t, z t)
  choose h wh e using fun n : ℕ => Scope.approx_mode hf a n
  refine arc_of_paths (u := u) (f := Stencil.mode a (Vista.gather f) b)
    (g := fun n => Stencil.mode a (h n) b) (fun n => ?_) ?_
  · have test : Stable (fun g => Good g ∧ Arc (fun t => m t * g b (u t))) :=
      stable_arc_mul stable_good b u m
    refine (Hull.mapElim (wh n) test (Stencil.normal_mode a) ?_).2
    rintro _ ⟨c, g, ac, pg, rfl⟩ G
    refine ⟨(Stencil.normal_mode a).good G,
      ((hc c ac).mul (hg g pg)).congr fun t _ => ?_⟩
    refine (mul_left_comm ..).trans ?_
    exact congrArg (m t * ·) (Scope.mode_angular c (record g)
      (a := a) (b, s t) (θ t) (k t) (z t)).symm
  · intro t ht p
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with n hn
    exact (e n _ (θ t) (k t) _ (hz t ht)).sub_symm.mono hn

end tint

public section

omit [Zoom] in
theorem makeScopeTheory [HullTheory] [RawTheory] [ClockTheory]
    [IntegrationTheory] [ArcTheory] [FilterTheory] [TransferTheory] :
    ScopeTheory where
  secures := Scope.Ready.security
  mode_paint s hf _ hz _ hk := s.apply hf hz hk
  transfer := Scope.transfer_of
  check_hull := Scope.checks_hull
  arc_mul h := h.test_arc
  hull_paintSheet := Scope.apply_sheet
  master := master_of

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Lucid.makeScopeTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid
