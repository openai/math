module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load.Drop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid.MachineMainCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Moving the load

See ADS qpackwall, qecho and the motion argument in the packet station.
Both transfers, sending and extraction, respect analytic motion as marks
and widths vary. We have to pass between two coordinates:

* packet translation: shift exactly with the site's mark;
* echo tick: follow a common change of wall time over all sites.

For tiny motion one can also compare with a *fixed* plan and fixed signal
or packet (`relock`). Thus obtain the full `LoadTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load

set_option autoImplicit false

@[expose] public section

noncomputable section

open Echo Lab Pack ZoomCalc
open scoped ComplexConjugate
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ}

variable {U a : ℝ} {i : Site} {w : Word}

/-! ## Changing time coordinates -/

section
omit [Request] [Design] [Block] [Loom]
variable [Zoom]

def slip (q : K) (x : KCyl) : KCyl := (x.1 + q, x.2)

private theorem join [ArcTheory] {c d : K → K} {W : K → WallFn}
    (reg : ∀ t ∈ delta, RegularZ (U+4) (W t) Set.univ)
    (ar : Arc (fun t => d t - c t))
    (small : ∀ t ∈ delta, Price (U+20) (d t - c t - (d 0 - c 0)))
    (hc : Arc (fun t x => W t (slip (c t) x))) :
    Arc (fun t x => W t (slip (d t) x)) := by
  intro x
  refine (arc_diag (fun t u => W t (slip (c t) (slip (d u - c u) x))) ?_
    (fun _ _ => hc.apply _)).congr fun t _ => ?_
  · intro t ht
    refine (reg t ht).hol (slip (c t) (slip (d 0 - c 0) x)) (Set.mem_univ _)
      ⟨((Arc.const _).add ar).add (.const _), .const _⟩ ?_
    intro u hu
    refine ⟨U+20, by linarith only, ?_, KClose.refl _ _⟩
    change Price _ (x.1 + (d u - c u) + c t - (x.1 + (d 0 - c 0) + c t))
    simpa only [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] using small u hu
  · simp only [slip]
    rw [show x.1 + (d t - c t) + c t = x.1 + d t by abel]

end

namespace Here
variable [FaceWallTheory] {l : WallTen} (h : Here P k i U) (s : P.Signal k a l) (hw : IntWord w)
include h s hw

private theorem regular_pick [WallTheory] : RegularZ (U+4) (pick l i w) Set.univ := by
  by_cases hz : pick l i w = 0
  · rw [hz]; exact RegularZ.const 0
  have g {v} (p : (P.c i).Positive v) : RegularZ (U+4) (pick l i v) Set.univ :=
    ((h.packets p).regular (h.pickMark s p)).weaken
      (by linarith only [(tierSmall h.valid).2])
  rcases h.split (s.single_shot h.valid hw hz).2.1 with p|p
  · exact g p
  rw [pick_rev]
  exact (g p).linear conjPanel

private theorem localized {x} (hn : pick l i w x ≠ 0) :
    |K.sin (x.1 - K.pi / 2 - P.g.q i)| ≤ 4 * Box.cap := by
  have e := (s.support h.valid hw hn).mul h.exact.price
  rw [div_mul_cancel₀ _ h.active] at e
  have p := e.high (show 3*Jj < 0+U by linarith only [jj, h.lower])
  unfold Box.cap
  linarith only [p.abs_lt_mon, abs_nonneg (K.sin (x.1 - K.pi / 2 - P.g.q i))]

/-- On the support, time change is exactly translation;
injectivity prevents bringing in any value from outside. -/
private theorem agree {f : K → K} {q₀ : K} (inj : Function.Injective f)
    (shift : ∀ x, |K.sin (x - q₀)| ≤ 4 * Box.cap → f x = x + (P.g.q i - q₀)) (x : KCyl) :
    pick l i w (Box.turnW f x) = pick l i w (slip (P.g.q i - q₀) x) := by
  let d := P.g.q i - q₀
  have pull (y : KCyl) (hn : pick l i w y ≠ 0) :
      f (y.1 - K.pi / 2 - d) = y.1 - K.pi / 2 := by
    rw [shift, sub_add_cancel]
    rw [show y.1 - K.pi / 2 - d - q₀ = y.1 - K.pi / 2 - P.g.q i by dsimp [d]; abel]
    exact h.localized s hw hn
  by_cases e : f (x.1 - K.pi / 2) = x.1 - K.pi / 2 + d
  · exact congrArg _ (Prod.ext (by simp only [Box.turnW, slip, e, d]; abel) rfl)
  refine Eq.trans (b := 0) (not_ne_iff.mp fun hn => e ?_) (not_ne_iff.mp (fun hn => e ?_)).symm
  · have a := pull _ hn
    simp only [Box.turnW, add_sub_cancel_right] at a
    exact sub_eq_iff_eq_add.mp (inj a)
  · have a := pull (slip d x) hn
    rw [show (slip d x).1 - K.pi / 2 = x.1 - K.pi / 2 + d by simp only [slip]; abel,
      add_sub_cancel_right] at a
    exact a

end Here

variable {b : K → Plan} {f : K → K → K}

set_option genSizeOf false in
set_option genInjectivity false in
/-- A present site carried along an arc. -/
structure Pier (b : K → Plan) (f : K → K → K) (k : ℝ) (i : Site) (U : ℝ) : Prop where
  valid t : t ∈ delta → (b t).Valid k
  start : Here (b 0) k i U
  ride : Grid.Ride (fun t => (b t).g) f

abbrev q (b : K → Plan) (i : Site) (t) := (b t).g.q i
abbrev u (b : K → Plan) (i : Site) (t) := (b t).g.u i

namespace Pier

variable (h : Pier b f k i U)
include h

theorem arc_u : Arc (u b i) := h.ride.gap.arc.2 i
theorem arc_q : Arc (q b i) := h.ride.gap.arc.1 i

theorem drift {t} (ht : t ∈ delta) : High U (u b i t - u b i 0) := by
  have p := (h.ride.gap.rel_u ht i).mul h.start.exact.price
  rw [div_mul_cancel₀ _ h.start.active] at p
  exact p.high (by linarith only)

theorem atPier {t} (ht : t ∈ delta) : Here (b t) k i U :=
  ⟨h.valid t ht, by simpa [u] using h.start.exact.add (h.drift ht)⟩

theorem root [ElemTheory] : Arc (fun t => (u b i t).sqrt) :=
  h.arc_u.sqrt h.start.exact.low fun _ ht => (h.drift ht).price

theorem follows {r t} (hr : r < 20) (ht : t ∈ delta) : High r (u b i t / u b i 0 - 1) := by
  have p := h.ride.gap.rel_u ht i
  rw [sub_div, div_self h.start.active] at p
  exact p.high hr

variable [FaceWallTheory] [Box.StepTheory]
variable {l : K → WallTen} (s : ∀ t ∈ delta, (b t).Signal k a (l t)) (hw : IntWord w)
include s hw

private theorem exists_shift :
    ∃ c, Arc c ∧
      (∀ t ∈ delta, Price (U+20) (q b i t - c t - (q b i 0 - c 0))) ∧
      ∀ t ∈ delta, ∀ x, pick (l t) i w (Box.turnW (f t) x) = pick (l t) i w (slip (c t) x) := by
  rcases h.ride.move with g | ⟨id, tiny⟩
  · refine ⟨fun t => q b i t - q b i 0, h.arc_q.sub (.const _), fun _ _ => ?_, fun t ht =>
      (h.atPier ht).agree (s t ht) hw (g.step.ok ht).bijective.injective
        (g.shift ht h.start.active)⟩
    dsimp
    rw [sub_sub_cancel, sub_self, sub_zero, sub_self]
    exact .zero
  · refine ⟨fun _ => 0, .const _, fun t ht => ?_, fun t ht x => ?_⟩
    · rw [sub_zero, sub_zero, add_comm]
      have p := (tiny t ht i).mul h.start.exact.price
      rwa [div_mul_cancel₀ _ h.start.active] at p
    · rw [id t ht, Box.turnW_id, slip, add_zero]

theorem tick [ArcTheory] [WallTheory] :
    Arc (fun t x => pick (l t) i w (Box.turnW (f t) x)) ↔
    Arc (fun t x => pick (l t) i w (slip (q b i t) x)) := by
  obtain ⟨c, ac, p, eq⟩ := h.exists_shift s hw
  have reg (t) (ht : t ∈ delta) := (h.atPier ht).regular_pick (s t ht) hw
  constructor
  · intro g
    exact join reg (h.arc_q.sub ac) p (g.congr fun t ht => funext (eq t ht))
  · intro g
    refine (join reg (ac.sub h.arc_q) (fun t ht => ?_) g).congr fun t ht => (funext (eq t ht)).symm
    convert (p t ht).neg using 1
    abel

end Pier

/-! ## Both transfers on families -/

variable {T R : Type} [Reps T R] {F : Family T} {x : T → Bank} {l : T → WallTen}

private theorem ports (hf : F.Route) {μ f} (path : F.paths μ f) (i : Site) :
    (∀ t ∈ delta, (F.plan (μ t)).g.u i = 0) ∨
      ∃ U, Pier (fun t => F.plan (μ t)) f F.k i U := by
  have v (t) (ht : t ∈ delta) := hf.plan _ (hf.mapsTo path ht)
  by_cases hz : (F.plan (μ 0)).g.u i = 0
  · exact .inl fun _ ht => ((hf.ride path).gap.zero_iff ht i).mpr hz
  obtain ⟨_, h⟩ := here (v 0 .zero) hz
  exact .inr ⟨_, v, h, hf.ride path⟩

section
variable [FitTheory] [WallTheory] [ElemTheory]

private theorem Pier.arc_pane (h : Pier b f k i U) {X : K → Bank}
    (hx : ∀ t ∈ delta, (b t).Cargo (X t)) (ax : Arc X) (w) :
    Arc (fun t y => pane (b t) (X t) i w (slip (q b i t) y)) := by
  simp only [pane_mark]
  refine arc_mark (show 0 < (2:ℝ) by norm_num)
    (fun _ ht => ⟨(h.atPier ht).pos, h.follows (by norm_num) ht⟩)
    (fun _ ht => (h.atPier ht).rad2 (slug_cargo (h.valid _ ht) (hx _ ht) _) _)
    h.arc_u ?_
  intro z
  exact h.root.smul (((ax.apply i).apply w).apply z)

variable [FaceWallTheory] [ArcTheory] [Box.StepTheory]
variable [TorusTheory] [InstallTheory] [TT.KTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem send_family (hf : F.Route) (hx : F.Sails a x) {r} (hr : r ≤ a - dues F.k) :
    F.Signal r (fun t => (F.plan t).g.send (x t)) := by
  have s (t) (m : t ∈ F.dom) :=
    (send (hf.plan t m) (hx.cargo t m)).withPrice
      ((send_price (hf.plan t m) (hx.cargo t m) (hx.price t m)).mono hr)
  refine Family.Signal.mk_signalCoeff hf.toValid s (send_joint hf hx) ?_
  intro μ f p ν hn y
  have v (t) (ht : t ∈ delta) := hf.plan _ (hf.mapsTo p ht)
  have c (t) (ht : t ∈ delta) := hx.cargo _ (hf.mapsTo p ht)
  have sig (t) (ht : t ∈ delta) := s _ (hf.mapsTo p ht)
  by_cases he : Elsewhere ν
  · exact (Arc.const 0).congr fun t ht => congrFun (send_else (v t ht) (c t ht) hn he).symm _
  obtain ⟨i, w, hw, rfl⟩ := not_not.mp he
  rcases ports hf p i with vac | ⟨_, h⟩
  · exact (Arc.const 0).congr fun t ht =>
      congrFun (pick_empty (v t ht) (sig t ht) (vac t ht) hw).symm _
  · refine ((h.tick sig hw).mpr ?_).apply y
    intro z
    exact (((h.arc_pane c (hx.arc p) w).apply z).add
      (((h.arc_pane c (hx.arc p) (-w)).apply z).linear conjPanel)).congr fun t ht =>
        congrFun (pick_send (v t ht) (c t ht) i hw).symm _

end

section
variable [FaceWallTheory] [WallTheory] [SecNorm] [SolverOps] [SolverTheory]
variable [ElemTheory] [ArcTheory] [Box.StepTheory]

private theorem extract_at_pier (h : Pier b f k i U) {Λ : K → WallTen}
    (s : ∀ t ∈ delta, (b t).Signal k a (Λ t)) (hw : IntWord w)
    (ac : Arc (fun t x =>
      pick (deltaW (b t).s (Λ t)) i w (Box.turnW (f t) x))) :
    Arc (fun t => (b t).g.extract (Λ t) i w) := by
  have d (t) (ht : t ∈ delta) := SolverTheory.plan_deltaW (h.valid t ht) (s t ht)
  have g := arc_markInv (show 0 < (2:ℝ) by norm_num)
    (fun _ ht => (h.atPier ht).narrow2) (fun _ ht => h.follows (by norm_num) ht)
    (fun t ht => (h.atPier ht).either (d t ht) hw) h.arc_u ((h.tick d hw).mp ac)
  intro z
  let scale : Hel →ₗ[K] Hel :=
    { toFun := fun x => weight • x
      map_add' := smul_add _
      map_smul' := fun x => smul_comm _ x }
  exact (h.root.smul ((g.apply z).linear scale)).congr fun t ht =>
    congrFun ((h.atPier ht).pull_back (s t ht) hw).symm z

variable [TorusTheory] [Plan.Face.Foundation]

theorem extract_family (hf : F.Route) (s : F.Signal a l) {r} (hr : r ≤ a - dues F.k) :
    F.Sails r (fun t => (F.plan t).g.extract (l t)) where
  cargo t m := extract (hf.plan t m) (s.eval t m).tender
  price t m := (extract_price (hf.plan t m) (s.eval t m)).mono hr
  joint := extract_joint hf s
  arc path := by
    intro i w
    by_cases hw : IntWord w
    · rcases ports hf path i with vac | ⟨_, h⟩
      · exact (Arc.const 0).congr fun t ht => congrFun (extract_empty (vac t ht)).symm w
      · exact extract_at_pier h (fun _ ht => s.eval _ (hf.mapsTo path ht)) hw
          ((SolverTheory.fam_deltaW hf.toValid s).face.arc_signalCoeff hf.toValid path _)
    · exact (Arc.const 0).congr fun _ _ => (extract_not hw).symm

end

/-! ## Tiny relock of the plan -/

abbrev latch (P : Plan) (g : Grid) := { P with g }

set_option genSizeOf false in
set_option genInjectivity false in
structure Nudge (P : Plan) (k : ℝ) (g : Grid) : Prop where
  valid : P.Valid k
  reg : g.Reg k
  q (i : Site) : Price (40*k) (g.q i - P.g.q i)
  u (i : Site) : Price (40*k) (g.u i - P.g.u i)
  absent (i : Site) : g.u i = 0 ↔ P.g.u i = 0

namespace Nudge

variable {g : Grid} (h : Nudge P k g)
include h

theorem ratio (hi : P.g.u i ≠ 0) : ExactPrice 0 (g.u i / P.g.u i) := by
  zprice [hi, ten h.valid, h.valid.reg.lower i, h.u i]

theorem rel {x : K} (p : Price (40*k) x) (i : Site) : Price 20 (x / P.g.u i) := by
  zprice [p, ten h.valid, h.valid.reg.lower i]

theorem strip (i : Site) : ExactPrice 0 (P.s.L (g.q i) / P.s.L (P.g.q i)) := by
  have lip : Price (40*k) (P.s.L (g.q i) - P.s.L (P.g.q i)) := by
    have m : Price (40*k) (K.sin (g.q i - P.g.q i)) := (h.q i).of_abs_le (by
      simpa using K.abs_sin_sub_sin_le (g.q i - P.g.q i) 0)
    refine Price.of_abs_le (b := 2 * |K.sin (g.q i - P.g.q i)|) (by zprice [m])
      ((h.valid.strip.lip _ _).trans (le_abs_self _))
  zprice [lip, h.valid.strip.pos (P.g.q i), h.valid.strip.floor (P.g.q i), ten h.valid]

variable [Box.MotionTheory]

theorem latched : (latch P g).Valid k where
  lower := h.valid.lower
  tier := h.valid.tier
  heat := h.valid.heat
  strip := h.valid.strip
  reg := h.reg
  grid i hi := h.valid.grid i ((h.absent _).not.mp hi)
  fit := h.valid.fit.of_tiny (by linarith only [h.valid.lower, jj]) h.valid.strip h.valid.reg
    h.reg h.absent (fun i _ => (h.q i).mono (by linarith only [ten h.valid])) (fun _ => h.ratio)
  mode := by
    intro hn j hj
    have hi := (h.absent 0).not.mp hn
    refine (h.valid.mode hi j hj).trans ?_
    change Plan.Switch _ _ _ _ _ ↔ Plan.Switch P.s g P.c P.p j
    unfold Plan.Switch
    zprice [h.ratio hi, h.strip 0]

theorem rev : Nudge (latch P g) k P.g where
  valid := h.latched
  reg := h.valid.reg
  q i := by rw [← neg_sub]; exact (h.q i).neg
  u i := by rw [← neg_sub]; exact (h.u i).neg
  absent i := (h.absent i).symm

theorem cargo {x : Bank} (s : P.Cargo x) : (latch P g).Cargo x :=
  h.latched.cargo s.tight fun i hz => s.absent i ((h.absent i).mp hz)

variable [Rays.Theory]

theorem refinement : (latch P g).Refines P := by
  refine Plan.refines_of_tiny h.valid h.latched rfl (Plan.Refines.refl h.valid).strip
    (.refl _) fun i _ _ => ?_
  have t := (tierSmall h.valid).2.trans (show (2:ℝ) ≤ 20 by norm_num)
  exact ⟨(h.rel (h.u i) i).mono t, (h.rel (h.q i) i).mono t, by
    simp only [sub_self]; exact .zero, rfl, rfl, rfl, rfl⟩

theorem tender [PaletteTheory] {x : WallTen} (s : P.Tender k x) :
    (latch P g).Tender k x :=
  ⟨s.face.refine h.valid h.latched h.refinement, s.signal⟩

end Nudge

private abbrev path (P : Plan) (k : ℝ) (g : K → Grid) :=
  Family.curve k (fun t => latch P (g t)) (fun _ => id)

private theorem route [Box.MotionTheory]
    {g : K → Grid} (n : ∀ t ∈ delta, Nudge P k (g t)) (a : Grid.GapArc g) (z : g 0 = P.g) :
    (path P k g).Route := by
  refine Family.route_curve.mpr ⟨Family.valid_curve.mpr
    ⟨fun t ht => (n t ht).latched, (n 0 .zero).valid.strip.slide⟩,
    a, .inr ⟨fun _ _ => rfl, fun t ht i => ?_⟩⟩
  change Price 20 (((g t).q i - (g 0).q i) / (g 0).u i)
  rw [z]
  exact (n t ht).rel ((n t ht).q i) i

variable {r : ℝ}

private theorem bound [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A]
    (hp : P.Valid k) (hr : 40*k < r) {f : K → A} (ac : Arc f)
    (p : ∀ t ∈ delta, Price (a - dues k) (f t)) :
    Price (r + a - loss k) (f (mon (r - 40*k)) - f 0) :=
  (ac.price_sub p (by zprice [hr]) .zero
    (by rw [sub_zero]; exact Price.mon (r - 40*k))).mono (by zprice [ten hp])

variable [FitTheory] [WallTheory] [ElemTheory]
variable [FaceWallTheory] [ArcTheory] [Box.StepTheory]
variable [TorusTheory] [InstallTheory] [TT.KTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
variable [SecNorm] [SolverOps] [SolverTheory] [PhasePaletteTheory]
variable [Box.MotionTheory] [Rays.Theory] [PaletteTheory]

private theorem relock_path
    (hp : P.Valid k) (hr : 40*k < r) {g : K → Grid}
    (n : ∀ t ∈ delta, Nudge P k (g t)) (ac : Grid.GapArc g) (z : g 0 = P.g) :
    Relock P (latch P (g (mon (r - 40*k)))) k r := by
  have j := n (mon (r - 40*k)) (by zprice [hr])
  have rt := route n ac z
  refine ⟨j.latched, j.refinement, j.rev.refinement, fun _ => ⟨j.rev.cargo, j.cargo⟩,
    fun _ => ⟨j.rev.tender, j.tender⟩, ?_, ?_⟩
  · intro X c s p θ y
    have sail : (path P k g).Sails c (fun _ => X) :=
      Family.sails_curve.mpr ⟨fun t ht => (n t ht).cargo s, fun _ _ => p, .const _⟩
    have fam := Family.signal_curve_tender.mp (send_family rt sail le_rfl)
    have arc : Arc (fun t => (g t).send X θ y) :=
      (fam.2.2 θ y).congr fun _ _ => congrArg _ (Box.turnW_id y)
    have m := bound hp hr (a := c) arc (fun t ht => fam.2.1 t ht θ y)
    rwa [z] at m
  · intro Λ c s p i w y
    have sig : (path P k g).Signal c (fun _ => Λ) :=
      Family.signal_curve_tender.mpr
        ⟨fun t ht => (n t ht).tender s, fun _ _ => p, fun _ _ => .const _⟩
    have fam := Family.sails_curve.mp (extract_family rt sig le_rfl)
    have arc : Arc (fun t => (g t).extract Λ i w y) := fam.2.2 i w y
    have m := bound hp hr (a := c) arc (fun t ht => fam.2.1 t ht i w y)
    rwa [z] at m

theorem relock (hp : P.Valid k) {g : Grid} (reg : g.Reg k) (hr : 100*k ≤ r)
    (cq : Price r (g.q - P.g.q)) (cu : Price r (g.u - P.g.u)) :
    Relock P (latch P g) k r := by
  have lt : 40*k < r := by linarith only [hr, ten hp]
  obtain ⟨G, z, e, ac, s⟩ := hp.reg.exists_gapArc reg hp.lower (by linarith only [ten hp]) lt
    (by rw [← neg_sub]; exact cq.neg) (by rw [← neg_sub]; exact cu.neg)
  rw [← e]
  refine relock_path hp lt (fun t ht => ?_) ac z
  exact ⟨hp, (s t ht).1, (s t ht).2.1, (s t ht).2.2.1, z ▸ ac.zero_iff ht⟩

variable [WallMotionTheory] [KBridgeTheory] [SiteTheory] [TubeTheory]

theorem makeLoadTheory : LoadTheory where
  load hp := ⟨tenderLaws hp, sendLaws hp, extractLaws hp, actionLaws hp, variationLaws hp,
    vacancyLaws hp, relock hp⟩
  send := by
    intros _ _ _ _ hf _ _ hx
    exact send_family hf hx (by zprice [hf.lower])
  extract := by
    intros _ _ _ _ hf _ _ hl
    exact extract_family hf hl (by zprice [hf.lower])
  wave_joint h := wave_joint h
  wave_zero g := map_zero (waveMap g)
  wave_add g := map_add (waveMap g)
  wave_sub g := map_sub (waveMap g)
  wave_neg g := map_neg (waveMap g)
  wave_smul g := map_smul ((waveMap g).restrictScalars K)
  wave_csmul g := map_smul (waveMap g)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Load.makeLoadTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load
