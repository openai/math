module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Scan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.SpoolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum

/-!
# Dynamic coupling

A14 solver. Some notation.

* State to be evolved is in `Cargo`. Jumps to be supplied to a vacuum solver
  are encoded by a `Change` (potential jump and two diagnostic fields for a
  divergence-form flux jump). Together they give a `Trial`.
* A `Snapshot` is like a trial, but with
  *actual* flux jump in place of its two fields.
* The goal is the drive system, including two equations on the jumps. We
  express it schematically as

      rate (watch y v) = snap (charges a s v)

  where `y` state, `v` vacuum fields, `a` string coefficient and `s` the
  reconstructed story. Here `watch` reads off the snapshot, while `snap`
  unpacks from the trial representation. `rate` differentiates, with
  free transport on layers (and is identity on flux).

* We can feed in a change to the vacuum solver (`Change.shore`). We can feed a
  trial — viewed as a drive RHS — into a retarded integration operator
  (`rise`), which again does nothing on the flux fields.
* We'll use these solvers on *corrections* from seed data. Key property:
  if the RHS (as snapshot) vanishes in the overlap, retarded integration
  solves exactly, at all times. It vanishes there too (still as snapshot).

Finally we prepare the box for iteration.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

section

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

abbrev Trial := Cargo × Change
abbrev Snapshot := Cargo × Edge

namespace Change

def pool (a b : TZ → ℝ) : Set Change :=
  {f | Load.earn f a} ×ˢ {f | Load.earn f b} ×ˢ {f | Load.earn f b}

structure Bid (u : 𝓡 → Change) (a b : TZ → ℝ) : Prop where
  j : Fit (fun z => (u z).j) a
  d₀ : Fit (fun z => (u z).d₀) b
  d₁ : Fit (fun z => (u z).d₁) b

end Change

/-- Potential jump and normal flux jump of the columns, on reference. -/
def leap (v : Weather) : Edge :=
  (column.tr (v .outer).φ - column.tr (v .inner).φ,
   column.N reel.wall (v .outer).v - column.N reel.wall (v .inner).v)

/-- Rate of potential jump; flux jump itself. -/
def edgeRate (e : Edge) : Edge := (page.dt e.1, e.2)

/-- RHS desired in the jump equations. -/
def request (s : Tale) (v : Weather) : Change :=
  (reel.jRate column s v, reel.d0 page column s v, reel.d1 column s v)

def charges (a : Fleet) (s : Tale) (v : Weather) : Trial :=
  (drive a s v, request s v)

def snap (t : Trial) : Snapshot := (t.1, t.2.edge)

def watch (y : Cargo) (v : Weather) : Snapshot := (y, leap v)

def rate (x : Snapshot) : Snapshot := (reel.flow page x.1, edgeRate x.2)

def Edge.Agrees (U : Set TZ) (e f : Edge) : Prop :=
  page.Base U e.1 f.1 ∧ page.Base U e.2 f.2

def Snapshot.Agrees (U : Set TZ) (x y : Snapshot) : Prop :=
  page.SpoolEq U x.1 y.1 ∧ x.2.Agrees U y.2

/-- Snapshot vanishes in the overlap. -/
def Dormant (t : Trial) : Prop := (snap t).Agrees overlapPatch 0

/-- Tariff and rates of potential and flux entries. -/
structure Pitch where
  tariff : Tariff
  pot : TZ → ℝ
  flux : TZ → ℝ

/-- Trial budget. -/
abbrev standard : Pitch :=
  ⟨allowance, decay 1.88, decay 1.88⟩

/-- RHS budget. -/
abbrev feed : Pitch :=
  ⟨source, decay 2.99, decay 1.98⟩

/-- After retarded integration we beat the standard budget. -/
abbrev strict : Pitch :=
  ⟨⟨decay 0.84, decay 1.70, decay 0.64, decay 0.64⟩, decay 1.99, decay 1.98⟩

/-- A disc of trials within the given budget. -/
structure Band (u : 𝓡 → Trial) (p : Pitch) : Prop where
  state : Stowed (fun z => (u z).1) p.tariff
  change : Change.Bid (fun z => (u z).2) p.pot p.flux

def Calm (U : Set TZ) (v : Weather) : Prop :=
  ∀ b, column.Vacuum U reel.wall (v b)

def Weather.Agrees (U : Set TZ) (v w : Weather) : Prop :=
  ∀ b, column.AirEq U (v b) (w b)

/-!
## Exact solution vs. drive

Given vacuum fields and effective reconstruction, exactness is
equivalent to the schematic equation above. This
uses the jump reductions. We also get local uniqueness given drive
variables and vacuum fields.
-/

section

variable [PagesTheory] [Theory]

variable {U : Set TZ} {a : Fleet} {y : Cargo} {v : Weather} {s : Tale}

namespace Exact

variable (h : Exact U a s v)
include h

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
theorem mono {V} (i : V ⊆ U) : Exact V a s v :=
  ⟨h.laws.mono i, h.branch.mono i, h.dry, h.dryThread, h.reach, fun b => (h.vacuum b).mono i,
   fun b => (h.traces b).mono i⟩

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
theorem ready : reel.Ready page a U s :=
  Reel.ready h.laws (.of_eq h.dry) (.of_eq h.dryThread)

variable (u : page.Patch U)
include u

section

omit [Theory]

theorem anchor (b) : reel.Anchor page column U (s.rim b) (v b) :=
  (Reel.anchor_iff level u (h.reach b) (h.vacuum b)).mpr (h.traces b)

theorem jumps :
    (edgeRate (leap v)).Agrees U (request s v).edge :=
  (Reel.outer_iff level u (h.ready.rises u.sub).2 (h.anchor u .inner)).mp
    (h.anchor u .outer)

theorem equations :
    (rate (watch (reel.read page s) v)).Agrees U (snap (charges a s v)) :=
  ⟨(Reel.drive_iff level u h.ready).mpr ⟨h.laws, (h.anchor u .inner).flux⟩, h.jumps u⟩

end

end Exact

namespace Effective

variable (h : Effective a y v s) (u : page.Patch U)
include h u

omit [Theory] in
/-- Correct reconstruction + vacuum solutions + drive ⇒ exact. -/
theorem proper (calm : Calm U v)
    (eqs : (rate (watch y v)).Agrees U (snap (charges a s v))) : Exact U a s v := by
  rw [← h.read] at eqs
  have ready := h.ready.mono u.sub
  obtain ⟨laws, flux⟩ := (Reel.drive_iff level u ready).mp eqs.1
  refine ⟨laws, h.branch.mono u.sub, h.dry, h.dryThread, h.reach, calm, fun b =>
    (Reel.anchor_iff level u (h.reach b) (calm b)).mp ?_⟩
  have inner : reel.Anchor page column U s.inner (v .inner) := ⟨.of_eq h.inner, flux⟩
  cases b
  · exact inner
  · exact (Reel.outer_iff level u (ready.rises u.sub).2 inner).mpr eqs.2

/-- The reconstruction agrees with any local solution with the same
state and vacuum, hence also gives a local solution. -/
theorem agree {s' v'} (e : Exact U a s' v')
    (state : page.SpoolEq U y (reel.read page s')) (wind : v.Agrees U v') :
    page.StoryEq U s s' ∧ Exact U a s v := by
  have br := h.branch.mono u.sub
  have eq : page.StoryEq U s s' := by
    refine Reel.unique shape u (h.ready.mono u.sub) e.ready br e.branch .refl
      ((Page.SpoolEq.of_eq h.read).trans state) (fun ht => ?_)
    rw [h.inner]
    apply Page.Base.trans _ (e.anchor u .inner).pressure.symm
    exact ((wind .inner).b_congr u .refl (h.reach .inner) (e.reach .inner) ht).sub
      (((wind .inner).φ.tr u.sub).dt u)
  exact ⟨eq,
    e.laws.congr u .refl .refl eq.symm, br, h.dry, h.dryThread, h.reach,
    fun b => (e.vacuum b).congr u .refl (wind b).symm,
    fun b => Column.traces_congr u .refl (e.reach b) (h.reach b) (eq.symm.rim b)
      (wind b).symm (e.traces b)⟩

end Effective

end

/-!
## Linearity of snapshots
-/

section

omit [EmissionCurve.Props]

theorem snap_zero : snap 0 = 0 :=
  Prod.ext rfl (Prod.ext rfl (show 0 + page.dx (reel.wall.R * 0) = 0 by
    rw [mul_zero, map_zero, add_zero]))

theorem Change.flux_sub (p q : Change) : (p - q).flux = p.flux - q.flux := by
  change p.d₀ - q.d₀ + page.dx (reel.wall.R * (p.d₁ - q.d₁)) = _
  rw [mul_sub, map_sub, sub_add_sub_comm]
  rfl

theorem snap_sub (t s : Trial) : snap (t - s) = snap t - snap s := by
  simp only [snap, Prod.fst_sub, Prod.snd_sub, Change.edge, Change.flux_sub]
  rfl

end

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem edgeRate_add (x y : Edge) : edgeRate (x + y) = edgeRate x + edgeRate y :=
  Prod.ext (map_add page.dt ..) rfl

section

omit [EmissionCurve.Props]

theorem leap_add (v w : Weather) : leap (v + w) = leap v + leap w := by
  let a (v : Air Sky) := column.tr v.φ
  let b (v : Air Sky) := column.N reel.wall v.v
  have ha (x y) : a (x + y) = a x + a y := map_add column.tr ..
  have hb (x y) : b (x + y) = b x + b y := map_add (column.NMap _) ..
  simp only [leap, show ∀ v, column.tr (Air.φ v) = a v from fun _ => rfl,
    show ∀ v, column.N reel.wall (Air.v v) = b v from fun _ => rfl,
    Pi.add_apply, ha, hb, add_sub_add_comm, Prod.mk_add_mk]

theorem along_add (x y : Fleet) :
    reel.along page (x + y) = reel.along page x + reel.along page y := by
  simp only [Reel.along, map_add, mul_add]
  exact add_add_add_comm ..

theorem rate_add (x y : Snapshot) : rate (x + y) = rate x + rate y :=
  Prod.ext (Spool.ext (map_add page.dt ..) (along_add ..) (along_add ..)
    (along_add ..) (along_add ..) (along_add ..)) (edgeRate_add ..)

theorem rate_zero : rate 0 = 0 := by
  have h := (rate_add 0 0).symm
  rwa [add_zero, add_eq_left] at h

end

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem Weather.Agrees.add {U} {v v' w w' : Weather} (h : v.Agrees U v') (k : w.Agrees U w') :
    (v + w).Agrees U (v' + w') :=
  fun b => (h b).add (k b)

variable {U : Set TZ}

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem spool_add {x y x' y' : Cargo} (h : page.SpoolEq U x x') (k : page.SpoolEq U y y') :
    page.SpoolEq U (x + y) (x' + y') :=
  ⟨h.H.add k.H, h.w.add k.w, h.ell.add k.ell, h.m.add k.m, h.X.add k.X, h.A.add k.A⟩

namespace Snapshot.Agrees

variable {x x' y y' : Snapshot}

section

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem refl : x.Agrees U x := ⟨.refl, .refl, .refl⟩

theorem symm (h : x.Agrees U y) : y.Agrees U x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem trans (h : x.Agrees U x') (k : x'.Agrees U y) : x.Agrees U y :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem add (h : x.Agrees U x') (k : y.Agrees U y') : (x + y).Agrees U (x' + y') :=
  ⟨spool_add h.1 k.1, h.2.1.add k.2.1, h.2.2.add k.2.2⟩

theorem sub (h : x.Agrees U y) : (x - y).Agrees U 0 := by
  rw [sub_eq_add_neg, ← add_neg_cancel y]
  exact h.add .refl

end

omit [EmissionCurve.Props] in
theorem rate [PagesTheory] (h : x.Agrees U y) (u : page.Patch U) : (rate x).Agrees U (rate y) :=
  ⟨h.1.flow u, h.2.1.dt u, h.2.2⟩

end Snapshot.Agrees

namespace Dormant

omit [EmissionCurve.Props] in
theorem zero : Dormant 0 := by
  rw [Dormant, snap_zero]
  exact .refl

variable [PagesTheory]

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem closed_spool (U) : IsClosed {x | page.SpoolEq U x 0} := by
  have h (x y) : page.SpoolEq U x y ↔
      page.Base U x.H y.H ∧ page.Layer U x.w y.w ∧ page.Layer U x.ell y.ell ∧
      page.Layer U x.m y.m ∧ page.Layer U x.X y.X ∧ page.Layer U x.A y.A :=
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  simp only [h, Set.ofPred_and]
  exact (page.isClosed_base U continuous_fst.fst continuous_const).inter
    ((page.isClosed_layer U continuous_fst.snd.fst continuous_const).inter
      ((page.isClosed_layer U continuous_fst.snd.snd continuous_const).inter
       ((page.isClosed_layer U continuous_snd.fst continuous_const).inter
        ((page.isClosed_layer U continuous_snd.snd.fst continuous_const).inter
         (page.isClosed_layer U continuous_snd.snd.snd continuous_const)))))

omit [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem closed : IsClosed {t | Dormant t} := by
  have f : Continuous (fun t : Trial => t.2.flux) :=
    continuous_snd.snd.fst.add (page.dx.continuous.comp (continuous_const.mul continuous_snd.snd.snd))
  exact ((closed_spool overlapPatch).preimage continuous_fst).inter
    ((page.isClosed_base overlapPatch continuous_snd.fst continuous_const).inter
      (page.isClosed_base overlapPatch f continuous_const))

end Dormant

end

/-!
## Box for the iteration

Only the standard pitch enters the box. In particular, matching to an
old solution is *not* a condition for the update to be estimated. We check
it separately on iterates starting at zero.
-/

open scoped Pointwise
variable [Scale]

section

attribute [local instance] Load.ring Load.normOne Load.algebraR Load.algebraC
  Load.tower Load.ultra Load.complete

abbrev tiny : 𝓡 := emissionTimescale⁻¹
lemma norm_tiny : ‖tiny‖ < 1 := by trop []
lemma tiny_ne : tiny ≠ 0 := inv_ne_zero (cpowN_pos _).ne'

namespace Load

variable {E P : Type} [Load E P] {a b : P → ℝ}

def fund (E : Type) {P : Type} [Load E P] (a : P → ℝ) : Set E :=
  {f | earn f a}

lemma box (h : ∀ x, test E x → 0 ≤ a x ∧ a x ≤ 1) : IsBox (fund E a) where
  zero := mono zero (fun x hx => (h x hx).1)
  add _ _ f g := mono (add f g) (fun _ _ => (max_self _).le)
  smul _ _ h₁ f := mono (smul _ f)
    (fun x hx => mul_le_of_le_one_left (h x hx).1 h₁)
  isClosed := closed _
  isBounded := (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
    (fun _ f => mem_closedBall_zero_iff.mpr (norm (mono f (fun x hx => (h x hx).2))))

lemma shrink {f : E} (hf : f ∈ fund E a)
    (h : ∀ x, test E x → ‖tiny⁻¹‖ * a x ≤ b x) : tiny⁻¹ • f ∈ fund E b :=
  mono (smul _ hf) h

end Load

end

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

open Load (fund)

def hBox (u : TZ → ℝ) :=
  fund Base u ∩ page.da ⁻¹' fund Base (angle u)

def Tariff.box (p : Tariff) : Set Cargo :=
  let w := fund Fleet (layers p.speed)
  let m := fund Fleet (concentrated p.mass)
  let a := fund Fleet (layers p.thread)
  (hBox p.rise ×ˢ w ×ˢ w) ×ˢ m ×ˢ a ×ˢ a

def Pitch.box (p : Pitch) : Set Trial :=
  p.tariff.box ×ˢ Change.pool p.pot p.flux

section

omit [Layout] [LayoutBounds] in
private theorem hBox_good : IsBox (hBox allowance.rise) :=
  let ang : IsBox (fund Base (angle allowance.rise)) :=
    Load.box (fun x hx => by constructor <;> trop [limits_ok hx])
  IsBox.inter_closed
    (Load.box (fun x hx => by constructor <;> trop [limits_ok hx]))
    (ang.toIsDisk.preimage (page.da.restrictScalars 𝓡))
    (ang.isClosed.preimage page.da.continuous)

private theorem tariff_box : IsBox allowance.box :=
  let w : IsBox (fund Fleet (layers allowance.speed)) :=
    Load.box (fun p hp => by constructor <;> trop [limits_site hp])
  let a : IsBox (fund Fleet (layers allowance.thread)) :=
    Load.box (fun p hp => by constructor <;> trop [limits_site hp])
  let m : IsBox (fund Fleet (concentrated allowance.mass)) :=
    Load.box (fun p hp => by constructor <;> trop [limits_site hp, ink_le p])
  (hBox_good.prod (w.prod w)).prod (m.prod (a.prod a))

theorem standard_box : IsBox standard.box :=
  let p : IsBox (fund Base standard.pot) :=
    Load.box (fun x hx => by constructor <;> trop [limits_ok hx])
  tariff_box.prod (p.prod (p.prod p))

omit [Layout] [LayoutBounds] in
private theorem shrink_h {f} (hf : f ∈ hBox strict.tariff.rise) :
    tiny⁻¹ • f ∈ hBox allowance.rise := by
  refine ⟨Load.shrink hf.1 (fun x hx => by trop [limits_ok hx]), ?_⟩
  rw [Set.mem_preimage, ContinuousLinearMap.map_smul_of_tower]
  exact Load.shrink hf.2 (fun x hx => by trop [limits_ok hx])

private theorem shrink_state {x} (hx : x ∈ strict.tariff.box) : tiny⁻¹ • x ∈ allowance.box :=
  let w {f} (hf : f ∈ fund Fleet (layers strict.tariff.speed)) :
      tiny⁻¹ • f ∈ fund Fleet (layers allowance.speed) :=
    Load.shrink hf (fun p hp => by trop [limits_site hp])
  let a {f} (hf : f ∈ fund Fleet (layers strict.tariff.thread)) :
      tiny⁻¹ • f ∈ fund Fleet (layers allowance.thread) :=
    Load.shrink hf (fun p hp => by trop [limits_site hp])
  ⟨⟨shrink_h hx.1.1, w hx.1.2.1, w hx.1.2.2⟩,
   Load.shrink hx.2.1 (fun p hp => by trop [limits_site hp]),
   a hx.2.2.1, a hx.2.2.2⟩

theorem strict_subset : strict.box ⊆ tiny • standard.box :=
  let d {f} (hf : f ∈ fund Base strict.flux) : tiny⁻¹ • f ∈ fund Base standard.flux :=
    Load.shrink hf (fun x hx => by trop [limits_ok hx])
  fun x hx =>
    ⟨tiny⁻¹ • x, ⟨shrink_state hx.1, Load.shrink hx.2.1 (fun x hx => by trop [limits_ok hx]),
      d hx.2.2.1, d hx.2.2.2⟩, smul_inv_smul₀ tiny_ne _⟩

end

namespace Stowed

variable {f g : 𝓡 → Cargo} {p : Tariff}

theorem disc (h : Stowed f p) : Disc f :=
  (h.H.disc.prodMk (h.w.disc.prodMk h.ell.disc)).prodMk
    (h.m.disc.prodMk (h.X.disc.prodMk h.A.disc))

theorem mem (h : Stowed f p) (z) (hz : ‖z‖ < 1) : f z ∈ p.box :=
  ⟨⟨⟨h.H.earn z hz, h.angle.earn z hz⟩, h.w.earn z hz, h.ell.earn z hz⟩,
    h.m.earn z hz, h.X.earn z hz, h.A.earn z hz⟩

theorem of_mem (d : Disc f) (h : ∀ z, ‖z‖ < 1 → f z ∈ p.box) : Stowed f p where
  H := ⟨d.fst.fst, fun z hz => (h z hz).1.1.1⟩
  angle := ⟨Disc.map d.fst.fst (page.da.restrictScalars 𝓡), fun z hz => (h z hz).1.1.2⟩
  w := ⟨d.fst.snd.fst, fun z hz => (h z hz).1.2.1⟩
  ell := ⟨d.fst.snd.snd, fun z hz => (h z hz).1.2.2⟩
  m := ⟨d.snd.fst, fun z hz => (h z hz).2.1⟩
  X := ⟨d.snd.snd.fst, fun z hz => (h z hz).2.2.1⟩
  A := ⟨d.snd.snd.snd, fun z hz => (h z hz).2.2.2⟩

theorem add (u : Stowed f p) (v : Stowed g p) : Stowed (fun z => f z + g z) p :=
  ⟨u.H.add' v.H, (u.angle.add' v.angle).via (fun _ => map_add page.da ..),
   u.w.add' v.w, u.ell.add' v.ell, u.m.add' v.m, u.X.add' v.X, u.A.add' v.A⟩

theorem sub (u : Stowed f p) (v : Stowed g p) : Stowed (fun z => f z - g z) p :=
  ⟨u.H.sub' v.H, (u.angle.sub' v.angle).via (fun _ => map_sub page.da ..),
   u.w.sub' v.w, u.ell.sub' v.ell, u.m.sub' v.m, u.X.sub' v.X, u.A.sub' v.A⟩

theorem widen (u : Stowed f allowance) : Stowed f absolute :=
  ⟨u.H, u.angle, u.w, u.ell, u.m.padL (by toll), u.X, u.A⟩

end Stowed

namespace Band

variable {f g : 𝓡 → Trial} {p : Pitch}

theorem disc (h : Band f p) : Disc f :=
  h.state.disc.prodMk (h.change.j.disc.prodMk (h.change.d₀.disc.prodMk h.change.d₁.disc))

theorem mem (h : Band f p) (z) (hz : ‖z‖ < 1) : f z ∈ p.box :=
  ⟨h.state.mem z hz, h.change.j.earn z hz, h.change.d₀.earn z hz, h.change.d₁.earn z hz⟩

theorem of_mem (d : Disc f) (h : ∀ z, ‖z‖ < 1 → f z ∈ p.box) : Band f p where
  state := .of_mem d.fst (fun z hz => (h z hz).1)
  change :=
    ⟨⟨d.snd.fst, fun z hz => (h z hz).2.1⟩,
     ⟨d.snd.snd.fst, fun z hz => (h z hz).2.2.1⟩,
     ⟨d.snd.snd.snd, fun z hz => (h z hz).2.2.2⟩⟩

theorem const {x} (hx : x ∈ p.box) : Band (fun _ => x) p :=
  of_mem (Disc.const x) (fun _ _ => hx)

theorem sub (h : Band f p) (k : Band g p) : Band (fun z => f z - g z) p :=
  ⟨h.state.sub k.state, h.change.j.sub' k.change.j,
   h.change.d₀.sub' k.change.d₀, h.change.d₁.sub' k.change.d₁⟩

end Band

theorem Scan.charged [PagesTheory] [Theory] {a y v s} (h : Scan a y v s) :
    Band (fun z => charges (a z) (s z) (v z)) feed :=
  ⟨h.drive_fit, h.jRate, h.d₀, h.d₁⟩

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
