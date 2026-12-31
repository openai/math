module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanShell

/-!
# Shell synchronization

Two regular fields related on a shell of positive width have matching
germs at every point there. This follows by unique continuation. We
give the version needed for comparing lab fields on different orbits.

* `Synced` bundles agreement on the shell, regularity of both fields,
  and the inequalities `0 ≤ R < r`. `Synced.matchAt` gives matching
  `MatchAt` at each point (and on a uniform neighborhood).
* `Synced.res`, etc.: hence the lab operators also agree on the shell.

Also included are versions for periodicity or deck symmetry. These
require allowing time translations. In particular the symmetries persist
on a uniform thickening, not just at points or as germs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

public section

open Filter ZoomCalc
open scoped Matrix

/-! ## Shell geometry -/

section

variable [Zoom]
variable {p : ℝ} {R r : K} {x y : KV 4}

theorem shell_wall (h : R ≤ 1) (t : K) (v : KS2) :
    ktx t v.val ∈ shell R 1 := by
  change krad (ksp (ktx t v.val)) ∈ Set.Icc R 1
  have hv : krad v.val = 1 := by
    apply (sq_eq_sq₀ (krad_nonneg _) zero_le_one).mp
    rw [krad_sq, v.property, one_pow]
  rw [ksp_ktx, hv]
  exact ⟨h,le_rfl⟩

theorem ksp_add_time (x : KV 4) (d : K) :
    ksp (x + ktx d 0) = ksp x := by
  rw [ksp_add, ksp_ktx, add_zero]

theorem ktx_add_time (t : K) (x : KV 3) (d : K) :
    ktx t x + ktx d 0 = ktx (t + d) x := by
  rw [← ktx_add, add_zero]

theorem shell_move (d : K) (hx : x ∈ shell R r) :
    x + ktx d 0 ∈ shell R r := by
  change krad (ksp (x + ktx d 0)) ∈ Set.Icc R r
  rw [ksp_add_time]
  exact hx

theorem ball_add (d : KV 4) (h : y ∈ kBall p x) :
    y + d ∈ kBall p (x+d) := by
  change High p (y+d-(x+d))
  rw [add_sub_add_right_eq_sub]
  exact h

theorem thick_move (d : K) (hx : x ∈ kThick p (shell R r)) :
    x + ktx d 0 ∈ kThick p (shell R r) :=
  let ⟨_,hy,h⟩ := hx
  ⟨_,shell_move d hy,ball_add _ h⟩

/-- Geometric width hypothesis for through estimates on a shell. -/
structure ShellWidth (p : ℝ) (R r : K) : Prop where
  nonneg : 0 ≤ p
  lower : 0 ≤ R
  le : R ≤ r
  gap : Low p (r-R)
  inner : R = 0 ∨ Low p R

theorem ShellWidth.lt (s : ShellWidth p R r) : R < r :=
  lt_of_le_of_ne s.le (Ne.symm (sub_ne_zero.mp s.gap.ne_zero))

private theorem ev_low {x : K} (h : x ≠ 0) : ∀ᶠ p in atTop, Low p x :=
  let ⟨_,h⟩ := exists_low h
  (eventually_ge_atTop _).mono fun _ => h.mono

theorem eventually_shellWidth (h : 0 ≤ R) (e : R < r) :
    ∀ᶠ p in atTop, ShellWidth p R r := by
  have i : ∀ᶠ p in atTop, R = 0 ∨ Low p R := by
    by_cases z : R = 0
    · exact .of_forall fun _ => .inl z
    · exact (ev_low z).mono fun _ => Or.inr
  filter_upwards [eventually_ge_atTop 0, ev_low (sub_pos.mpr e).ne', i] with p p0 g j
  exact ⟨p0,h,e.le,g,j⟩

variable [KShellTheory]

theorem ShellWidth.through (s : ShellWidth p R r) :
    ∃ u, Seeley.ThroughSet u p (shell R r) :=
  ⟨_, throughSet_shell s.lower s.le s.gap s.inner⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem ShellWidth.eqOn (s : ShellWidth p R r) {f g : KV 4 → A}
    (hf : ∀ x ∈ shell R r, Hol f (kBall p x))
    (hg : ∀ x ∈ shell R r, Hol g (kBall p x))
    (e : Set.EqOn f g (shell R r)) :
    Set.EqOn f g (kThick p (shell R r)) := by
  obtain ⟨u,h⟩ := s.through
  rintro _ ⟨x,hx,y⟩
  exact (h.through x hx).unique (hf x hx) (hg x hx) (fun _ h => e h.2) y

end

variable [Request] [Design] [Block] [Loom]

variable {A : Type} {f g : TField A} {p : ℝ} {R r : K} {U : Set (KV 4)}

/-! ## Agreement -/

variable {b : Phase → Phase → Prop} {θ φ ν : Phase} {σ τ : Speed} {x : KV 4}

section

/-- Matching from thick agreement and an orbit hypothesis. -/
theorem AgreeT.matchAt
    (h : AgreeT b f g (kThick p U))
    (hr : Relation σ τ b) (hb : b θ φ) (hx : x ∈ kThick p U) :
    MatchAt σ.ν θ x τ.ν φ x f g := by
  obtain ⟨y,hy,hx⟩ := hx
  refine MatchAt.iff.mpr ⟨rfl, ?_⟩
  filter_upwards [eventually_high_nhdsZ p] with u hu
  refine h (hr.flow hb _) ⟨_,hy,kBall_trans ?_ hx⟩
  change High p (x+u-x)
  rw [add_sub_cancel_left]
  rwa [sub_zero] at hu

variable {T : Type} [Reps A T] [Arcs A]

theorem holT_right
    (h : RegularZ p (Function.uncurry f) (Set.univ ×ˢ U))
    (θ) (x) (hx : x ∈ U) :
    Hol (f θ) (kBall p x) :=
  fun {y} hy m => h.hol (θ,x) ⟨trivial,hx⟩
    (show Arc (fun t => (θ,y t)) from ⟨.const θ,hy⟩)
    fun _ ht => mem_kBall_prod.mpr ⟨mem_kBall,m ht⟩

theorem SmoothT.eventually_regular (h : SmoothT f U) :
    ∀ᶠ p in atTop, RegularZ p (Function.uncurry f) (Set.univ ×ˢ U) :=
  let ⟨_,hp⟩ := h.smooth
  (eventually_ge_atTop _).mono fun _ => hp.weaken

structure Synced (b : Phase → Phase → Prop) (f g : TField A) (R r : K) : Prop where
  radii : 0 ≤ R ∧ R < r
  left : SmoothT f (shell R r)
  right : SmoothT g (shell R r)
  agree : AgreeT b f g (shell R r)

theorem synced_eq
    (l : 0 ≤ R) (m : R < r) (hf : SmoothT f (shell R r)) (hg : SmoothT g (shell R r))
    (e : ∀ θ, Set.EqOn (f θ) (g θ) (shell R r)) :
    Synced Eq f g R r :=
  ⟨⟨l,m⟩,hf,hg,by rintro θ _ rfl; exact e θ⟩

variable [KShellTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem AgreeT.thick (h : AgreeT b f g (shell R r))
    (s : ShellWidth p R r)
    (hf : RegularZ p (Function.uncurry f) (Set.univ ×ˢ shell R r))
    (hg : RegularZ p (Function.uncurry g) (Set.univ ×ˢ shell R r)) :
    AgreeT b f g (kThick p (shell R r)) :=
  fun _ _ hb => s.eqOn (holT_right hf _) (holT_right hg _) (h hb)

theorem Synced.thick (h : Synced b f g R r) :
    ∀ᶠ p in atTop, AgreeT b f g (kThick p (shell R r)) := by
  filter_upwards [eventually_shellWidth h.radii.1 h.radii.2,
    h.left.eventually_regular, h.right.eventually_regular] with _ s l r
  exact h.agree.thick s l r

theorem Synced.matchAt (h : Synced b f g R r)
    (hr : Relation σ τ b) (hb : b θ φ) (hx : x ∈ shell R r) :
    MatchAt σ.ν θ x τ.ν φ x f g :=
  let ⟨_,h⟩ := h.thick.exists
  h.matchAt hr hb (subset_kThick hx)

theorem Synced.matchAt_zero (h : Synced b f g R r)
    (hb : b θ φ) (hx : x ∈ shell R r) :
    MatchAt 0 θ x 0 φ x f g := by
  obtain ⟨p,h⟩ := h.thick.exists
  refine ⟨rfl,?_⟩
  rw [stamp_zero_phase, stamp_zero_phase, smul_zero, sub_zero, sub_zero, Slide.same]
  exact (eventually_high_nhdsZ p).mono fun _ hy => h hb ⟨_,hx,hy⟩

end

namespace Synced

variable [KShellTheory]

theorem D {T : Type} [Reps A T] [Arcs A] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    (h : Synced b f g R r) (hr : Relation σ τ b) (i : Fin 4) :
    AgreeT b (Lab.D σ.ν i f) (Lab.D τ.ν i g) (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).D i).eq

variable {a a' c c' : LabTen}
variable (h : Synced b a a' R r) (hr : Relation σ τ b) (k : Synced b c c' R r)

omit [KShellTheory] in
theorem phys (h : Synced b a a' R r) :
    AgreeT b (Lab.phys a) (Lab.phys a') (shell R r) :=
  fun _ _ hb _ hx => by rw [Lab.phys, Lab.phys, WAction.phys, WAction.phys, h.agree hb hx]

include h hr

theorem N : AgreeT b (Lab.N σ.ν a) (Lab.N τ.ν a') (shell R r) :=
  fun _ _ hb _ hx => (h.matchAt hr hb hx).N.eq

theorem B : AgreeT b (Lab.B σ.ν a) (Lab.B τ.ν a') (shell R r) :=
  fun _ _ hb _ hx => (h.matchAt hr hb hx).B.eq

theorem S : AgreeT b (Lab.S σ.ν a) (Lab.S τ.ν a') (shell R r) :=
  fun _ _ hb _ hx => (h.matchAt hr hb hx).S.eq

theorem res : AgreeT b (Lab.res σ.ν a) (Lab.res τ.ν a') (shell R r) :=
  fun _ _ hb _ hx => (h.matchAt hr hb hx).res.eq

theorem momIn : AgreeT b (Lab.momIn σ.ν a) (Lab.momIn τ.ν a') (shell R r) :=
  fun _ _ hb _ hx => (h.matchAt hr hb hx).momIn.eq

theorem shift {Y Y' : TField (KV 4)} (k : Synced b Y Y' R r) :
    AgreeT b (Lab.shift σ.ν a Y) (Lab.shift τ.ν a' Y') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).shift (k.matchAt hr hb hx)).eq

include k

theorem dN : AgreeT b (Lab.dN σ.ν a c) (Lab.dN τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).dN (k.matchAt hr hb hx)).eq

theorem dB : AgreeT b (Lab.dB σ.ν a c) (Lab.dB τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).dB (k.matchAt hr hb hx)).eq

theorem dS : AgreeT b (Lab.dS σ.ν a c) (Lab.dS τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).dS (k.matchAt hr hb hx)).eq

theorem linRes : AgreeT b (Lab.linRes σ.ν a c) (Lab.linRes τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).linRes (k.matchAt hr hb hx)).eq

theorem linMomIn : AgreeT b (Lab.linMomIn σ.ν a c) (Lab.linMomIn τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).linMomIn (k.matchAt hr hb hx)).eq

theorem divC : AgreeT b (Lab.divC σ.ν a c) (Lab.divC τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).divC (k.matchAt hr hb hx)).eq

theorem divB : AgreeT b (Lab.divB σ.ν a c) (Lab.divB τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).divB (k.matchAt hr hb hx)).eq

theorem quadS : AgreeT b (Lab.quadS σ.ν a c) (Lab.quadS τ.ν a' c') (shell R r) :=
  fun _ _ hb _ hx => ((h.matchAt hr hb hx).quadS (k.matchAt hr hb hx)).eq

omit h k hr
variable (h1 : Synced b a a' R 1) (hr1 : Relation σ τ b)
include h1

private theorem wall (hb : b θ φ) (t : K) (v : KS2) :
    MatchAt 0 θ (ktx t v.1) 0 φ (ktx t v.1) a a' :=
  h1.matchAt_zero hb (shell_wall h1.radii.2.le t v)

theorem coef (n : ℕ) : AgreeW b (Lab.coef n a) (Lab.coef n a') :=
  fun _ _ hb => funext fun p => (h1.wall hb p.1 p.2).coef n

include hr1

theorem dDrive : AgreeW b (Lab.dDrive σ a) (Lab.dDrive τ a') :=
  fun _ _ hb => funext fun p => (h1.wall hb p.1 p.2).dDrive hr1.d0 hr1.omega

theorem drive : AgreeW b (Lab.drive σ a) (Lab.drive τ a') :=
  fun _ _ hb => funext fun p => (h1.wall hb p.1 p.2).drive hr1.d0 hr1.omega

theorem mom : AgreeW b (Lab.mom σ a) (Lab.mom τ a') :=
  fun _ _ hb => funext fun p =>
    (h1.wall hb p.1 p.2).mom hr1.d0 hr1.omega (h1.wall hb _ _)

theorem dmom (k : Synced b c c' R 1) :
    AgreeW b (Lab.dmom σ a c) (Lab.dmom τ a' c') :=
  fun _ _ hb => funext fun p =>
    (h1.wall hb p.1 p.2).dmom (k.wall hb _ _) hr1.d0 hr1.omega (h1.wall hb _ _) (k.wall hb _ _)

end Synced

theorem res_congr [KShellTheory] (ν : Phase) {a a' : LabTen}
    (l : 0 ≤ R) (m : R < r) (hf : SmoothT a (shell R r)) (hg : SmoothT a' (shell R r))
    (e : ∀ θ, Set.EqOn (a θ) (a' θ) (shell R r)) (θ : Phase) :
    Set.EqOn (res ν a θ) (res ν a' θ) (shell R r) :=
  (synced_eq l m hf hg e).res (Relation.eq ⟨0,0,ν⟩) (θ := θ) rfl

/-! ## Time and phase translations -/

@[expose] def StepT (f : TField A) (U : Set (KV 4)) (d : Phase) (s : K) : Prop :=
  ∀ θ, ∀ x ∈ U, f (θ+d) (x + ktx s 0) = f θ x

variable {d : Phase} {s : K}

theorem stepT_iff :
    StepT f U d s ↔ ∀ θ t x, ktx t x ∈ U →
      f (θ+d) (ktx (t+s) x) = f θ (ktx t x) := by
  constructor
  · intro h θ t x hx
    rw [← ktx_add_time]
    exact h _ _ hx
  · intro h θ x hx
    rw [← ktx_ksp x] at hx ⊢
    rw [ktx_add_time]
    exact h _ _ _ hx

theorem deckT_step : DeckT f U ↔ StepT f U Phase.deck K.pi :=
  stepT_iff.symm

theorem StepT.mono {V : Set (KV 4)} (h : StepT f U d s) (e : V ⊆ U) : StepT f V d s :=
  fun θ x hx => h θ x (e hx)

/-- The two types of period translations. -/
inductive Lap : Phase → K → Prop
  | phase (j : Phase) (hj : Phase.Label j) : Lap ((2*K.pi) • j) 0
  | time (j : K) (hj : IntK j) : Lap 0 (2*K.pi*j)

theorem PerT.step (h : PerT f U) (l : Lap d s) : StepT f U d s := by
  cases l with
  | phase j hj =>
    intro θ x hx
    rw [ktx_zero_zero, add_zero]
    exact h.phase x hx θ j hj
  | time j hj =>
    rw [stepT_iff]
    intro θ t x hx
    rw [add_zero]
    exact h.time θ t x hx j hj

theorem perT_of_step (h : ∀ d s, Lap d s → StepT f U d s) : PerT f U where
  phase x hx θ j hj := by
    have e := h _ _ (.phase j hj) θ x hx
    rwa [ktx_zero_zero, add_zero] at e
  time θ t x hx j hj := by
    have e := stepT_iff.mp (h _ _ (.time j hj)) θ t x hx
    rwa [add_zero] at e

section

variable {T : Type} [Reps A T] [Arcs A] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [KShellTheory]

theorem StepT.thick (h : StepT f (shell R r) d s) (w : ShellWidth p R r)
    (hf : RegularZ p (Function.uncurry f) (Set.univ ×ˢ shell R r)) :
    StepT f (kThick p (shell R r)) d s := by
  intro θ y hy
  refine w.eqOn (f := fun x => f (θ+d) (x+ktx s 0)) ?_ (holT_right hf θ)
    (fun _ hx => h θ _ hx) hy
  intro x hx z hz m
  exact holT_right hf _ _ (shell_move s hx) (hz.add (.const _))
    (fun _ ht => ball_add _ (m ht))

theorem DeckT.thick (h : DeckT f (shell R r)) (w : ShellWidth p R r)
    (hf : RegularZ p (Function.uncurry f) (Set.univ ×ˢ shell R r)) :
    DeckT f (kThick p (shell R r)) :=
  deckT_step.mpr ((deckT_step.mp h).thick w hf)

theorem PerT.thick (h : PerT f (shell R r)) (w : ShellWidth p R r)
    (hf : RegularZ p (Function.uncurry f) (Set.univ ×ˢ shell R r)) :
    PerT f (kThick p (shell R r)) :=
  perT_of_step fun _ _ l => (h.step l).thick w hf

theorem SmoothT.eventually_thick (h : SmoothT f (shell R r)) (l : 0 ≤ R) (m : R < r) :
    ∀ᶠ p in atTop, SmoothT f (kThick p (shell R r)) := by
  filter_upwards [h.eventually_regular, eventually_shellWidth l m] with p hp w
  refine ⟨h.toPerT.thick w hp, ?_⟩
  have g := hp.thick
  rw [kThick_prod,kThick_univ] at g
  exact g.smoothZ

end

theorem StepT.matchAt (h : StepT f (kThick p U) d s) (ν θ : Phase) (hx : x ∈ kThick p U) :
    MatchAt ν (θ+d) (x + ktx s 0) ν θ x f f := by
  refine MatchAt.iff.mpr ⟨ksp_add_time x s,?_⟩
  obtain ⟨y,hy,hx⟩ := hx
  filter_upwards [eventually_high_nhdsZ p] with u hu
  have xu : x + u ∈ kBall p x := by
    change High p (x+u-x)
    rw [add_sub_cancel_left]
    rwa [sub_zero] at hu
  rw [add_right_comm θ, add_right_comm x]
  exact h _ _ ⟨_,hy,kBall_trans xu hx⟩

theorem PerT.matchAt (h : PerT f (kThick p U)) (l : Lap d s)
    (ν θ : Phase) (hx : x ∈ kThick p U) :
    MatchAt ν (θ+d) (x + ktx s 0) ν θ x f f :=
  (h.step l).matchAt ν θ hx

theorem DeckT.matchAt (h : DeckT f (kThick p U))
    (ν θ : Phase) (hx : x ∈ kThick p U) :
    MatchAt ν (θ+Phase.deck) (x + ktx K.pi 0) ν θ x f f :=
  (deckT_step.mp h).matchAt ν θ hx

/-! ## Wall shifts -/

@[expose] def StepW (Λ : WField A) (d : Phase) (s : K) : Prop :=
  ∀ θ t v, Λ (θ+d) (t+s,v) = Λ θ (t,v)

theorem PerW.step {Λ : WField A} (h : PerW Λ) (l : Lap d s) : StepW Λ d s := by
  intro θ t v
  cases l with
  | phase j hj =>
    rw [add_zero]
    exact h.phase (t,v) θ j hj
  | time j hj =>
    rw [add_zero]
    exact h.time θ t v j hj

theorem perW_of_step {Λ : WField A} (h : ∀ d s, Lap d s → StepW Λ d s) : PerW Λ where
  phase x θ j hj := by
    have e := h _ _ (.phase j hj) θ x.1 x.2
    rwa [add_zero] at e
  time θ t x j hj := by
    have e := h _ _ (.time j hj) θ t x
    rwa [add_zero] at e

namespace StepT

variable {a c : LabTen} (h : StepT a (kThick p (shell R 1)) d s)
variable (k : StepT c (kThick p (shell R 1)) d s)
variable (m : R ≤ 1)
include h m

private theorem wall (θ : Phase) (t) (v : KS2) :
    MatchAt 0 (θ+d) (ktx (t+s) v.1) 0 θ (ktx t v.1) a a := by
  rw [← ktx_add_time]
  exact h.matchAt _ _ (subset_kThick (shell_wall m t v))

theorem coef (n : ℕ) : StepW (Lab.coef n a) d s :=
  fun θ t v => (h.wall m θ t v).coef n

variable (σ : Speed)

theorem dDrive : StepW (Lab.dDrive σ a) d s :=
  fun θ t v => (h.wall m θ t v).dDrive rfl rfl

theorem drive : StepW (Lab.drive σ a) d s :=
  fun θ t v => (h.wall m θ t v).drive rfl rfl

private theorem wall_pi (θ : Phase) (t) (v : KS2) :
    MatchAt 0 (θ+d) (ktx (t+s+K.pi) v.1) 0 θ (ktx (t+K.pi) v.1) a a := by
  rw [add_right_comm t]
  exact h.wall m θ _ v

theorem mom : StepW (Lab.mom σ a) d s :=
  fun θ t v => (h.wall m θ t v).mom rfl rfl (h.wall_pi m θ t v)

include k

theorem dmom : StepW (Lab.dmom σ a c) d s :=
  fun θ t v => (h.wall m θ t v).dmom (k.wall m θ t v) rfl rfl
    (h.wall_pi m θ t v) (k.wall_pi m θ t v)

end StepT

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
