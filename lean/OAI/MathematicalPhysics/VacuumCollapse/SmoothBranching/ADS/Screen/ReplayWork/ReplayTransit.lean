module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PairWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Changing widths

Part of the proof of `ReplayTheory` (ADS qscreen).

We combine two scales of path argument. Between widths (with
potentially large ratio) we use global lifting as needed for a
fundamental theorem of calculus. Locally we have paths giving
analytic arcs, and the palettes can be taken on a common plan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open scoped ZoomCalc.KGrow

variable {k v : ℝ} {P Q : Plan} {H : Plan → Prop}

/-! ## Interpolation of plans -/

private theorem mode_between (h : Across k P Q H)
    {s : Strip} (hs : s.OK k) (hb : s.Between P.s Q.s) :
    ∃ e, (e = P.ext ∨ e = Q.ext) ∧
      ({ P with s := s, ext := e } : Plan).Mode := by
  by_cases he : P.ext = Q.ext
  · refine ⟨P.ext, .inl rfl, ?_⟩
    change P.g.u 0 ≠ 0 → ∀ i, (P.c 0).flag i ≠ 0 →
      (P.ext = true ↔ Plan.Switch s P.g P.c P.p i)
    intro h0 i hi
    have hl := h.left.mode h0 i hi
    have hr := h.right.mode
    unfold Plan.Mode at hr
    rw [h.retune.grid, h.retune.tray, h.retune.tier, ← he] at hr
    specialize hr h0 i hi
    rcases hb (P.g.q 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => (hr.mp e).refine (h.right.strip.pos _).ne' h2,
        fun h => hl.mpr (h.refine (hs.pos _).ne' h1)⟩
    · exact ⟨fun e => (hl.mp e).refine (h.left.strip.pos _).ne' h2,
        fun h => hr.mpr (h.refine (hs.pos _).ne' h1)⟩
  · refine ⟨Plan.switch s P.g P.c P.p, ?_, Plan.mode_switch h.left.grid rfl⟩
    revert he; generalize Plan.switch .. = e
    cases P.ext <;> cases Q.ext <;> cases e <;> decide

def hop (k : ℝ) (t z : K) : K := t + mon (20*k) * z

/-- Interpolate between `P` and `Q`, meeting their strips exactly at
the endpoints. -/
structure Transit (k : ℝ) (P Q : Plan) (H : Plan → Prop) (B : K → Plan) : Prop where
  across : Across k P Q H
  path : Strip.Path (fun t => (B t).s) P.s Q.s k
  valid (t) : (B t).Valid k
  retune (t) : Retune P (B t)
  mode (t) : (B t).ext = P.ext ∨ (B t).ext = Q.ext

theorem transit [Box.MotionTheory] (h : Across k P Q H) :
    ∃ B, Transit k P Q H B := by
  have hk : 3 * Jj ≤ k := by zprice [h.left.lower]
  obtain ⟨s, p⟩ := Strip.exists_path hk h.left.strip h.right.strip
  choose e he hm using fun t => mode_between h (p.ok t) (p.between t)
  refine ⟨fun t => { P with s := s t, ext := e t }, h, p, ?_,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, he⟩
  intro t
  have fitR := h.right.fit
  rw [h.retune.grid] at fitR
  exact { h.left with
    strip := p.ok t
    fit := p.fit h.left.reg h.left.fit fitR t
    mode := hm t }

namespace Transit

variable {B : K → Plan}

theorem ok (c : Transit k P Q H B) (t) : H (B t) :=
  c.across.all _ (c.valid t) (c.retune t) (c.path.between t) (c.mode t)

theorem slide (c : Transit k P Q H B) (t) :
    Strip.Slide (fun z => (B (hop k t z)).s) k (fun _ => id) :=
  c.path.slide t

theorem refined (c : Transit k P Q H B) (hQ : Q.Refines P) (t) :
    Q.Refines (B t) := by
  apply Plan.refines_of_eq (c.valid t) c.across.right
    (c.across.retune.grid.trans (c.retune t).grid.symm)
    (c.across.retune.tray.trans (c.retune t).tray.symm)
    (c.across.retune.tier.trans (c.retune t).tier.symm)
  · intro x
    rcases c.path.between t x with ⟨h, _⟩ | ⟨h, _⟩
    · simpa only [div_mul_div_cancel₀ (c.across.left.strip.pos x).ne', zero_add]
        using (hQ.strip x).mul h
    · exact h
  · rw [(c.retune t).heat]; exact hQ.heat

/-- Locally there is a common plan: the center itself. -/
theorem nearby (c : Transit k P Q H B) (t) {z} (hz : z ∈ delta) :
    (B t).Refines (B (hop k t z)) := by
  apply Plan.refines_of_eq (c.valid _) (c.valid t)
    ((c.retune t).grid.trans (c.retune _).grid.symm)
    ((c.retune t).tray.trans (c.retune _).tray.symm)
    ((c.retune t).tier.trans (c.retune _).tier.symm)
  · intro x
    have he : hop k t 0 = t := by rw [hop, mul_zero, add_zero]
    have h : Price 20 ((B (hop k t z)).s.L x / (B t).s.L x - 1) := by
      simpa only [he, id_eq] using (c.slide t).width x hz
    rw [← inv_div]
    zprice [h]
  · rw [(c.retune t).heat, (c.retune _).heat]; exact .refl _

theorem left (c : Transit k P Q H B) : H P := by
  apply c.across.all P c.across.left ⟨rfl, rfl, rfl, rfl⟩ _ (.inl rfl)
  simpa only [c.path.left] using c.path.between 0

theorem right (c : Transit k P Q H B) : H Q := by
  apply c.across.all Q c.across.right c.across.retune _ (.inr rfl)
  simpa only [c.path.right] using c.path.between 1

end Transit

/-! ## Constancy -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Still (f : K → A) : Prop :=
  Arc f ∧ difZ f 0 1 = 0

omit [Loom] in
theorem stuck [ArcTheory] [IntegrationTheory] {S : Type} [Reps A S]
    [AddCommGroup S] [Module ℝ S] [RepsCart A S] {f : K → A}
    (k : ℝ) (hl : Lifts f) (h : ∀ t, Still (fun z => f (hop k t z))) :
    f 0 = f 1 := by
  apply eq_of_hasDifZ_zero (hl.mono (Set.subset_univ _))
  intro t _
  have he := (h t).1.hasDifZ zero_mem_delta 1
  rw [(h t).2] at he
  have h' : HasDifZ f t (mon (20*k)) 0 :=
    hasDifZ_line_iff.mp (by simpa only [smul_eq_mul, mul_comm _ (mon _), hop] using he)
  simpa only [smul_zero, smul_eq_mul, inv_mul_cancel₀ (mon_pos _).ne'] using
    h'.dir_smul (mon (20*k))⁻¹

end

def Arises (p : K → WallTen) : Prop := ∀ θ x, Arc (fun z => p z θ x)

def Stalled (p : K → WallTen) : Prop := Arises p ∧ dFace p = 0

theorem stalled [ArcTheory] [IntegrationTheory] {p : K → WallTen}
    (k : ℝ) (hl : JointW p Set.univ) (h : ∀ t, Stalled (fun z => p (hop k t z))) :
    p 0 = p 1 := by
  funext θ x
  refine stuck (f := fun t => p t θ x) k ?_ (fun t => ⟨(h t).1 _ _, congrFun (congrFun (h t).2 θ) x⟩)
  exact LiftsOn.comp hl (.pair .id (.const (θ, x))) fun _ _ => ⟨trivial, trivial⟩

/-! ## Families for arcs only or lifts only -/

structure Snap where
  val : K

instance : Reps Snap Snap := .standard _

open Ultra in
omit [Loom] in
theorem snap_lifts {A B R S : Type} [Reps A R] [Reps B S]
    (f : K → A → B) (h : ∀ z ∈ delta, Lifts (f z)) {U : Set (Snap × A)}
    (hu : ∀ x ∈ U, x.1.val ∈ delta) :
    LiftsOn (fun x => f x.1.val x.2) U := by
  have hm : ∀ z, ∃ g : Hy (R → S), z ∈ delta → ModelsOn (f z) g Set.univ := by
    intro z
    by_cases hz : z ∈ delta
    · exact ⟨_, fun _ => (h z hz).choose_spec⟩
    · exact ⟨(h 0 zero_mem_delta).choose, fun hh => (hz hh).elim⟩
  choose g hg using hm
  refine ⟨fun x => g x.1.val x.2, ?_⟩
  intro x hx y hy
  apply (hg _ (hu x hx) (Set.mem_univ _) hy.snd).congr
  have he : Ev (y.1 = x.1) := hy.fst
  exact he.mono fun e => by beta_reduce; rw [e]

def snap (k : ℝ) (B : K → Plan) : Family Snap where
  k := k
  plan z := B z.val
  dom := {z | z.val ∈ delta}
  paths a f := a = Snap.mk ∧ f = (fun _ => id)

def drift (k : ℝ) (B : K → Plan) : Family K where
  k := k
  plan := B
  dom := Set.univ
  paths _ _ := False

variable {B : K → Plan}

def Sliding (k : ℝ) (B : K → Plan) : Prop :=
  Strip.Slide (fun z => (B z).s) k (fun _ => id)

theorem Sliding.const (h : P.Valid k) : Sliding k (fun _ => P) :=
  h.strip.slide

theorem Sliding.valid (hs : Sliding k B) (hv : ∀ z ∈ delta, (B z).Valid k) :
    (snap k B).Valid where
  lower := (hv 0 zero_mem_delta).lower
  plan z := hv z.val
  mapsTo := by rintro _ _ ⟨rfl, rfl⟩; exact fun _ h => h
  slide := by rintro _ _ ⟨rfl, rfl⟩; exact hs
  joint := {
    L := snap_lifts (fun z => (B z).s.L) (fun _ h => (hv _ h).strip.liftL) (fun _ h => h)
    r := snap_lifts (fun z => (B z).s.r) (fun _ h => (hv _ h).strip.step.lifts) (fun _ h => h)
  }

theorem snap_path (k B) : (snap k B).paths Snap.mk (fun _ => id) :=
  ⟨rfl, rfl⟩

theorem Transit.drift (c : Transit k P Q H B) :
    (drift k B).Valid :=
  ⟨c.across.left.lower, fun t _ => c.valid t, c.path.joint, fun h => h.elim, fun h => h.elim⟩

theorem item_speed {X R : Type} [Reps X R] {F : Family X} {σ : Speed}
    (h : Price v σ) : F.Item v (fun _ => σ) :=
  ⟨fun _ _ => h, .const _, fun _ => Arc.const _⟩

theorem snap_face {p : K → WallTen}
    (hp : ∀ z ∈ delta, (B z).Signal k v (p z)) (ha : Arises p) :
    (snap k B).Face v (fun z => p z.val) := by
  apply Family.Face.mk (fun _ h => (hp _ h).face) (fun _ h => (hp _ h).price)
  · exact snap_lifts (fun z => Function.uncurry (p z))
      (fun _ h => (hp _ h).face.regularZ.liftsOn) (fun _ h => h.1)
  · rintro _ _ ⟨rfl, rfl⟩ θ x
    simpa only [Box.turnW_id] using ha θ x

theorem arises_snap {p : K → WallTen} (hp : (snap k B).Face v (fun z => p z.val)) :
    Arises p :=
  fun θ x => by simpa only [Box.turnW_id] using hp.arc (snap_path k B) θ x

theorem drift_face {p : WallTen} (hp : ∀ t, (B t).Signal k v p) :
    (drift k B).Face v (fun _ => p) :=
  Family.Face.mk (fun t _ => (hp t).face) (fun t _ => (hp t).price)
    ((hp 0).face.regularZ.liftsOn.comp LiftsOn.id.snd fun _ h => h.2) (fun h => h.elim)

variable {σ : Speed} {p : WallTen}

theorem input (h : OpenDoor k v P σ p) : P.Signal k v p :=
  ⟨h.signal, h.face, h.cost⟩

theorem open_drift (hv : (drift k B).Valid) (h : ∀ t, OpenDoor k v (B t) σ p) :
    UseOpen (drift k B) v (fun _ => σ) (fun _ => p) :=
  ⟨hv, fun t _ => (h t).cold, (h 0).enough, item_speed (h 0).speed,
    drift_face (fun t => input (h t)), fun t _ => (h t).signal⟩

omit [Loom] in
theorem ev_delta : ∀ᶠ z in nhdsZ 0, z ∈ delta := by
  filter_upwards [disc_mem_nhdsZ 0] with z hz
  rwa [mem_disc, sub_zero] at hz

/-! ## Uniform collar -/

omit [Loom] in
theorem shell_tube {r} : shell r 1 ⊆ kTube := by
  intro x hx
  change space x ⬝ᵥ space x ≤ 1
  rw [← krad_sq]
  simpa only [one_pow] using pow_le_pow_left₀ (krad_nonneg _) hx.2 2

def rim (k : ℝ) : K := 1 - mon (k + 2)

omit [Loom] in
theorem rim_mem (hk : 0 ≤ k) : rim k ∈ Set.Ioo (1/2) 1 := by
  unfold rim
  have h : mon (k+2) < 1/2 := by kgrow [hk]
  exact ⟨by linarith, sub_lt_self _ (mon_pos _)⟩

omit [Loom] in
theorem rim_collar {s : Strip} {x} (hs : s.OK k) (hx : x ∈ shell (rim k) 1) :
    s.Collar x := by
  apply hs.collar_of_high
  rw [kZ, KSph.factor, ← krad_sq]
  set r := krad (space x)
  have he : 2 / (1 + r^2) - 1 = (1-r) * (1+r) * (1 + r^2)⁻¹ := by
    field_simp; ring
  have hr := Price.one.of_le (krad_nonneg _) hx.2
  have hd : Price (k + 2) (1-r) :=
    (Price.mon _).of_le (sub_nonneg.mpr hx.2) (sub_le_comm.mpr hx.1)
  have hi : Price 0 (1 + r^2)⁻¹ :=
    Price.one.of_le (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
  rw [he]
  change Price 0 r at hr
  zprice [hd, hr, hi]

/-! ## Paths of regular fillings -/

structure Stave (k v : ℝ) (B : K → Plan) (σ : Speed) (p : K → WallTen) : Prop where
  ok (z) : z ∈ delta → OpenDoor k v (B z) σ (p z)
  slide : Sliding k B
  arises : Arises p

theorem Stave.use_open {p : K → WallTen} (h : Stave k v B σ p) :
    UseOpen (snap k B) v (fun _ => σ) (fun z => p z.val) :=
  ⟨h.slide.valid (fun _ hz => (h.ok _ hz).valid), fun _ hz => (h.ok _ hz).cold,
    (h.ok 0 zero_mem_delta).enough, item_speed (h.ok 0 zero_mem_delta).speed,
    snap_face (fun _ hz => input (h.ok _ hz)) h.arises, fun _ hz => (h.ok _ hz).signal⟩

section
variable [Tidy] [TidyTheory]

theorem Stave.drive {p : K → WallTen} (h : Stave k v B σ p) :
    Arises (fun z => tidyDrive (B z).s σ (p z)) :=
  arises_snap (TidyTheory.family_drive h.use_open).face

/- We work against the collection of theories for replay. -/

set_option linter.unusedSectionVars false

variable [SecNorm] [SolverOps] [SolverTheory] [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]

theorem fill_bulk {X R : Type} [Reps X R] {F : Family X} {σ : X → Speed} {p : X → WallTen}
    (h : UseOpen F v σ p) :
    F.Bulk 0 (fun a => regular (F.strip a) (σ a) (p a)) := by
  have hr : F.Run σ := ⟨h.valid, h.speed.mono (by zprice [h.enough, h.valid.lower])⟩
  have hb := (TidyTheory.family_metric h).bulk
  have hp : 0 ≤ v - tidyLoss F.k := by zprice [h.enough, h.valid.lower]
  have ha : F.Bulk 0 (((fun a => regular (F.strip a) (σ a) (p a)) - Family.bg σ) + Family.bg σ) :=
    (hb.mono hp).add hr.solver.bg_bulk
  rwa [sub_add_cancel] at ha

theorem Stave.g_arc {p : K → WallTen} (h : Stave k v B σ p)
    (θ x) (hx : x ∈ kTube) :
    Arc (fun z => regular (B z).s σ (p z) θ x) := by
  simpa only [Box.turnT_id] using! (fill_bulk h.use_open).arc (snap_path k B) θ x hx

theorem fill_refine (h : OpenDoor k v P σ p) (hv : Q.Valid k) (hr : Q.Refines P) :
    RegularFill k v Q σ p (regular P.s σ p) := by
  have g := TidyTheory.fill h
  refine { g with
    drive := { g.drive with face := g.drive.face.refine h.valid hv hr }
    metric := ?_ }
  refine { g.metric with bulk := g.metric.bulk.refine h.valid hv hr, ready := ?_ }
  exact { g.metric.ready with
    radialCollar := fun θ x hx hc =>
      g.metric.ready.radialCollar θ x hx (hc.mono hv.strip hr.strip) }

variable [ArcTheory] [IntegrationTheory] [Box.MotionTheory]

theorem tidy_pass
    (h : Across k P Q (fun R => OpenDoor k v R σ p)) (f : LabTen → K)
    (hl : ∀ (B : K → Plan),
      (∀ t, Retune P (B t) ∧ ((B t).ext = P.ext ∨ (B t).ext = Q.ext) ∧
        OpenDoor k v (B t) σ p) →
      JointT (fun t => regular (B t).s σ p) Set.univ kTube →
      Lifts (fun t => f (regular (B t).s σ p)))
    (hd : ∀ (R : Plan) (g : K → LabTen),
      Retune P R → (R.ext = P.ext ∨ R.ext = Q.ext) → OpenDoor k v R σ p →
      (∀ z ∈ delta, RegularFill k v R σ p (g z)) →
      (∀ θ x, x ∈ kTube → Arc (fun z => g z θ x)) →
      Arc (fun z => f (g z)) ∧ difZ (fun z => f (g z)) 0 1 = 0) :
  f (regular P.s σ p) = f (regular Q.s σ p) := by
  obtain ⟨B, c⟩ := transit h
  have hlift := hl B (fun t => ⟨c.retune _, c.mode _, c.ok _⟩)
    (fill_bulk (open_drift c.drift c.ok)).joint
  have he : f (regular (B 0).s σ p) = f (regular (B 1).s σ p) := by
    refine stuck k hlift (fun t => ?_)
    have s : Stave k v (fun z => B (hop k t z)) σ (fun _ => p) :=
      ⟨fun _ _ => c.ok _, c.slide t, fun _ _ => .const _⟩
    exact hd _ _ (c.retune t) (c.mode t) (c.ok t)
      (fun _ hz => fill_refine (c.ok _) (c.valid _) (c.nearby t hz)) s.g_arc
  rwa [c.path.left, c.path.right] at he

theorem Stave.pencil {p : K → WallTen} (h : Stave k v B σ p) :
    Pencil σ 0 (rim k) (fun z => regular (B z).s σ (p z)) where
  collar :=
    have he := rim_mem (k := k) (by zprice [(h.ok 0 zero_mem_delta).valid.lower])
    ⟨lt_trans (by norm_num) he.1, he.2⟩
  fit hz := (TidyTheory.fill (h.ok _ hz)).metric.ready.toFitG
  radial hz θ x hx := (TidyTheory.fill (h.ok _ hz)).metric.ready.radialCollar θ x
    (shell_tube hx) (rim_collar (h.ok _ hz).valid.strip hx)
  clean hz := (TidyTheory.fill (h.ok _ hz)).vac.clean
  width := ⟨2*k, fun z hz => ((fill_bulk h.use_open).bulk ⟨z⟩ hz).regularZ.mono
    (Set.prod_mono (Set.Subset.refl _) shell_tube)⟩
  price := ⟨0, fun z hz θ x hx => (fill_bulk h.use_open).price ⟨z⟩ hz θ x (shell_tube hx)⟩
  arc θ x hx := h.g_arc θ x (shell_tube hx)

variable [DetuneTheory]

/-- A regular Jacobi field realizing the two variations. -/
theorem Stave.tangent {p : K → WallTen} (h : Stave k v B σ p) :
    let g := regular (B 0).s σ (p 0)
    ∃ j, FitH σ 0 j ∧ CleanVar σ.ν g j ∧
      (∀ θ x, x ∈ shell 0 1 → linRes σ.ν g j θ x = 0) ∧
      dmom σ g j = dFace p ∧
      dDrive σ j = dFace (fun z => tidyDrive (B z).s σ (p z)) := by
  have l := DetuneTheory.track h.pencil
  refine ⟨_, l.fit, l.clean, ?_, ?_, funext fun θ => funext fun x => (l.drive θ x).difZ.symm⟩
  · intro θ x hx
    refine ((l.res θ x hx).difZ.symm.trans (difZ_congr ?_ _)).trans (difZ_const 0 _ _)
    exact ev_delta.mono fun _ hz => (TidyTheory.fill (h.ok _ hz)).vac.res _ _ (shell_tube hx)
  · funext θ x
    exact (l.mom θ x).difZ.symm.trans (difZ_congr (ev_delta.mono fun _ hz =>
      congrFun (congrFun (TidyTheory.fill (h.ok _ hz)).mom θ) x) _)

end

open Ext PairWork

lemma bulk_vanish (f : TField K) (hf : ∀ θ x, x ∈ shell 0 1 → f θ x = 0) :
    bulk 0 1 f = 0 := by
  unfold bulk
  refine (integralZ_congr (g := fun _ => 0) ?_).trans (integralZ_zero _)
  intro r hr
  rw [boxZ_set_k] at hr
  have h : r ∈ Set.Icc (0 : K) 1 := (Set.uIcc_of_le (zero_le_one' K)) ▸ hr
  have e : (fun θ (x : KCyl) => f θ (ktx x.1 (r • x.2.val))) = (fun _ _ => 0) := by
    funext θ x
    apply hf
    change krad _ ∈ Set.Icc _ _
    rwa [show space (ktx _ _) = _ from Collar.tail_put _ _, krad_smul, KSph.krad_val, mul_one, abs_of_nonneg h.1]
  change skin r f = 0
  rw [skin, e]; simp only [wholeW, integralZ_zero, mul_zero]

lemma work_vanish {ν : Phase} {g h : LabTen}
    (hl : ∀ θ x, x ∈ shell 0 1 → linRes ν g h θ x = 0) (j) :
    dWork 0 1 ν g h j = 0 := by
  rw [dWork, bulk_vanish]
  · simp [skin]
  · intro θ x hx; rw [hl θ x hx]; simp [EE.pair]

lemma face_diff [PhasePaletteTheory] [ArcTheory] (hv : P.Valid k)
    {p : K → WallTen} (hf : ∀ z ∈ delta, P.Face k (p z)) (ha : Arises p) :
    P.Face k (dFace p) := by
  simpa only [coeffZ_one, dFace] using! Plan.Face.coeffZ hv hf ha 1

lemma dFace_const (p) : dFace (fun _ => p) = 0 :=
  funext fun _ => funext fun _ => difZ_const _ _ _

lemma dFace_ray (p η) : dFace (fun z => p + z • η) = η := by
  funext θ x
  apply HasDifZ.difZ
  exact hasDifZ_line_iff.mpr HasDifZ.id

variable [Tidy] [TidyTheory] [DetuneTheory]

theorem tidy_ward (h : OpenDoor k v P σ p) : Ward σ p (tidyDrive P.s σ p) := by
  let g := regular P.s σ p
  have hg := (TidyTheory.fill h).metric.ready.toFitG
  have hv := (TidyTheory.fill h).vac
  change Ward σ p (drive σ g)
  rw [show p = mom σ g from (TidyTheory.fill h).mom.symm]
  have hw (b) : pairW (dPhase b (mom σ g)) (drive σ g) = 0 := by
    have hp : phasePair 0 g (Lab.res σ.ν g) b = 0 :=
      bulk_vanish _ fun θ x hx => by
        rw [show Lab.res _ g θ x = 0 from hv.res _ _ (shell_tube hx)]
        simp [EE.pair]
    have e := DetuneTheory.ward (b := b) hg hv.clean (fun e => (lt_irrefl _ e).elim)
    rw [hp, neg_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_pos (by norm_num) hg.pos).ne'
  have dry : Dry (Lab.res σ.ν g) := fun _ _ hx => hv.res _ _ (shell_tube hx)
  constructor
  · intro b; rw [pw_comm, hw]
  · rw [pw_comm, ← add_zero (pairW ..), ← hw σ.ν]
    exact (DetuneTheory.wardTime hg hv.clean dry).trans (hw _).symm
  · intro b hb
    rw [pw_comm]
    exact DetuneTheory.wardAxle hg hv.clean dry hb

set_option linter.unusedSectionVars false

variable [SecNorm] [SolverOps] [SolverTheory] [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]
  [ArcTheory] [IntegrationTheory] [Box.MotionTheory]

theorem Stave.green {B' : K → Plan} {f f' : K → WallTen}
    (h : Stave k v B σ f) (h' : Stave k v B' σ f')
    (he : B' 0 = B 0) (hef : f' 0 = f 0) :
    pairW (dFace (fun z => tidyDrive (B z).s σ (f z))) (dFace f') =
      pairW (dFace (fun z => tidyDrive (B' z).s σ (f' z))) (dFace f) := by
  obtain ⟨j, hj, cj, rj, mj, dj⟩ := h.tangent
  obtain ⟨j', hj', cj', rj', mj', dj'⟩ := h'.tangent
  rw [he, hef] at cj' rj' mj'
  have g := TidyTheory.fill (h.ok 0 zero_mem_delta)
  have hg := g.metric.ready.toFitG
  have e := (DetuneTheory.green hg hj hj' g.vac.clean cj cj').symm
  rw [mj, mj', dj, dj', work_vanish rj, work_vanish rj', sub_self] at e
  rw [pw_comm, pw_comm _ (dFace f)]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos (by norm_num) hg.pos).ne')).symm

theorem tidy_green {f f' : K → WallTen}
    (h : ∀ z ∈ delta, OpenDoor k v P σ (f z))
    (h' : ∀ z ∈ delta, OpenDoor k v P σ (f' z))
    (a : Arises f) (a' : Arises f') (e : f 0 = f' 0) :
    pairW (dFace (fun z => tidyDrive P.s σ (f z))) (dFace f') =
      pairW (dFace (fun z => tidyDrive P.s σ (f' z))) (dFace f) := by
  have s := Sliding.const (h 0 zero_mem_delta).valid
  exact Stave.green ⟨h, s, a⟩ ⟨h', s, a'⟩ rfl e.symm

variable [PairDefiniteTheory]

theorem Stave.stationary (h : Stave k v B σ (fun _ => p))
    (hnear : ∀ z ∈ delta, (B 0).Refines (B z)) :
    Stalled (fun z => tidyDrive (B z).s σ p) := by
  refine ⟨h.drive, ?_⟩
  have h0 := h.ok 0 zero_mem_delta
  let D z := tidyDrive (B z).s σ p
  have sig : SignalW (dFace D) := by
    obtain ⟨j, hj, _, _, _, hd⟩ := h.tangent
    exact hd ▸ DetuneTheory.dDrive_signal hj
  have face : (B 0).Face k (dFace D) :=
    face_diff h0.valid
      (fun z hz => (fill_refine (h.ok z hz) h0.valid (hnear z hz)).drive.face) h.drive
  have val (θ x) : Price 0 (dFace D θ x) := by
    rw [← add_zero (0 : ℝ)]
    refine (h.drive θ x).price_difZ (fun z hz => ?_) zero_mem_delta Price.one
    exact ((TidyTheory.fill (h.ok z hz)).drive.price θ x).mono
      (by zprice [h0.enough, h0.valid.lower])
  have test : Stave k v (fun _ => B 0) σ (fun z => p + z • mon v • dFace D) := by
    refine ⟨fun z hz => ?_, .const h0.valid,
      fun _ _ => .add (.const _) (.smul .id (.const _))⟩
    refine { h0 with
      signal := h0.signal.add ((sig.smul _).smul _)
      face := h0.face.add ((face.const_smul _).const_smul _)
      cost := fun θ x => (h0.cost _ _).add ?_ }
    change Price v (z • mon v • dFace D θ x)
    zprice [hz, val θ x]
  have e := h.green test rfl (by simp)
  rw [dFace_ray, pw_smul, dFace_const, pw_zero] at e
  exact PairDefiniteTheory.definite_face face ((smul_eq_zero_iff_right (mon_pos _).ne').mp e)

theorem tidy_across (h : Across k P Q (fun R => OpenDoor k v R σ p)) :
    tidyDrive P.s σ p = tidyDrive Q.s σ p := by
  obtain ⟨B, c⟩ := transit h
  rw [← c.path.left, ← c.path.right]
  refine stalled (p := fun t => tidyDrive (B t).s σ p) k
    (TidyTheory.family_drive (open_drift c.drift c.ok)).face.joint (fun t => ?_)
  have s : Stave k v (fun z => B (hop k t z)) σ (fun _ => p) :=
    ⟨fun _ _ => c.ok _, c.slide t, fun _ _ => .const _⟩
  apply s.stationary
  rw [show hop k t 0 = t by simp [hop]]
  exact fun _ hz => c.nearby t hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ReplayWork
