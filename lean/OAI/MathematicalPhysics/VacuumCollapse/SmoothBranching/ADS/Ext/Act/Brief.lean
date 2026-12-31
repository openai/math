module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Watch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade

/-!
# Accuracy and prices for activation

Cf. ADS breact, roptic: these are the two tasks run in parallel,
bearing a price. The vacuum error and effective graph measure a
WKB solution read at some juncture (with the corrections so far,
and at a cut of the hierarchy of packets). We ask for

* vacuum error small;
* effective graph close to target.

There will be a lot of movement even in one pass: the metric and
these error fields can change many times; even the target can
change twice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Year Plate Filter

variable [Zoom]

/-- Fields we're tracking at one moment. -/
structure Shot where
  bed : K → K4 → KMat 4 4
  prize : K → Prize K KC

namespace Shot

abbrev graph (r : Shot) : Family K := fun v => (r.prize v).graph

/-- Vacuum income and fit income (latter restricted to the
angles `A`). -/
def Earn (r : Shot) (P : Suite K) (A : Pt K → Prop) (e f : ℝ) (v : K) (x : K4) : Prop :=
  Price e ((r.prize v).E x) ∧
    ∀ ξ, ξ ⬝ᵥ ξ = 1 → A (x, ξ) → Price f ((P v).target (x, ξ) - r.graph v (x, ξ))

variable {r s t : Shot} {P : Suite K} {A B : Pt K → Prop} {e f e' f' p q : ℝ} {v : K} {x : K4}

theorem Earn.mono (h : r.Earn P A e f v x)
    (hA : ∀ z, B z → A z) (he : e' ≤ e) (hf : f' ≤ f) :
    r.Earn P B e' f' v x :=
  ⟨h.1.mono he, fun ξ hξ hb => (h.2 ξ hξ (hA _ hb)).mono hf⟩

theorem Earn.weaken (h : r.Earn P A p p v x) (hle : q ≤ p) : r.Earn P A q q v x :=
  h.mono (fun _ => id) hle hle

/-- Price of a change. -/
structure Fee (r s : Shot) (p : ℝ) (v : K) (x : K4) : Prop where
  bed : Price p (r.bed v x - s.bed v x)
  density : Price p ((r.prize v).E x - (s.prize v).E x)
  graph (ξ) : ξ ⬝ᵥ ξ = 1 → Price p (r.graph v (x, ξ) - s.graph v (x, ξ))

theorem Fee.refl : r.Fee r p v x :=
  ⟨by simp, by simp, fun _ _ => by simp⟩

theorem Fee.trans (h : r.Fee s p v x) (g : s.Fee t p v x) :
    r.Fee t p v x :=
  ⟨h.bed.sub_trans g.bed, h.density.sub_trans g.density,
    fun ξ hξ => (h.graph ξ hξ).sub_trans (g.graph ξ hξ)⟩

theorem Fee.mono (h : r.Fee s p v x) (le : q ≤ p) : r.Fee s q v x :=
  ⟨h.bed.mono le, h.density.mono le, fun ξ hξ => (h.graph ξ hξ).mono le⟩

theorem Fee.earn (h : r.Fee s p v x) (hs : s.Earn P A p p v x) :
    r.Earn P A p p v x :=
  ⟨by simpa only [sub_add_cancel] using h.density.add hs.1,
   fun ξ hξ ha => (hs.2 ξ hξ ha).sub_trans (h.graph ξ hξ).sub_symm⟩

end Shot

variable [Request] [Design] [Forecast]

/-- Unmasked accuracy at this trim on the scanner. -/
abbrev Scene.Reaches (a : Scene) (r : Shot) (P : Suite K) (θ p : ℝ) :=
  r.Earn P (a.cone θ) p p

variable {a : Scene} {z : Year} {r s t : Shot} {P Q R : Suite K}
  {p q : ℝ}

theorem reaches_iff {v : K} {x : K4} {θ : ℝ} :
    a.Reaches r P θ p v x ↔
    (r.prize v).Fits a.hall (a.hall.coneWidth a.X (K.real θ)) p (P v) x := Iff.rfl

/-- Price globally and on the quiet reservation. -/
structure Trail (a : Scene) (z : Year) (r s : Shot) (p : ℝ) : Prop where
  fee (v x) : r.Fee s p v x
  quiet {v x} : a.Quiet v x → r.Fee s z.cap v x
  still {v x} : a.Quiet v x → r.bed v x = s.bed v x

theorem Trail.refl : Trail a z r r p := ⟨fun _ _ => .refl, fun _ => .refl, fun _ => rfl⟩

theorem Trail.trans (h : Trail a z r s p) (g : Trail a z s t p) : Trail a z r t p :=
  ⟨fun v x => (h.fee v x).trans (g.fee v x), fun u => (h.quiet u).trans (g.quiet u),
    fun u => (h.still u).trans (g.still u)⟩

theorem Trail.mono (h : Trail a z r s p) (le : q ≤ p) : Trail a z r s q :=
  ⟨fun v x => (h.fee v x).mono le, h.quiet, h.still⟩

/-- Change in plate and preservation of germ silence. -/
structure Turn (a : Scene) (P Q : Suite K) (p : ℝ) : Prop where
  fixed (v) : (P v).H = (Q v).H
  mix (v) : Paid p ((P v).S - (Q v).S)
  target (v) : Paid p ((P v).target - (Q v).target)
  silence {v y} : y ∈ band → a.Quiet v y.1 →
    (∀ᶠ z in nhdsZ y, (Q v).S z = 0) → (∀ᶠ z in nhdsZ y, (P v).S z = 0)

theorem Turn.refl : Turn a P P p :=
  ⟨fun _ => rfl, fun _ => by rw [sub_self]; exact .zero,
   fun _ => by rw [sub_self]; exact .zero, fun _ _ h => h⟩

theorem Turn.trans (h : Turn a P Q p) (g : Turn a Q R p) : Turn a P R p :=
  ⟨fun v => (h.fixed v).trans (g.fixed v), fun v => (h.mix v).sub_trans (g.mix v),
    fun v => (h.target v).sub_trans (g.target v),
    fun hy hq e => h.silence hy hq (g.silence hy hq e)⟩

theorem Turn.mono (h : Turn a P Q p) (le : q ≤ p) : Turn a P Q q :=
  ⟨h.fixed, fun v => (h.mix v).mono le, fun v => (h.target v).mono le, h.silence⟩

/-- A plate on the period group. -/
structure ReadyPlate (a : Scene) (w : ℝ) (P : Suite K) : Prop where
  works : Works w P
  period {v v' t θ} : a.group.Jump v v' t θ → Alike t θ (P v) (P v')

theorem ReadyPlate.mono (h : ReadyPlate a p P) (le : p ≤ q) : ReadyPlate a q P :=
  ⟨h.works.mono le, h.period⟩

/-! ## Overall goals -/

/-- What we start with. -/
structure Deposit (a : Scene) (z : Year) (r : Shot) (P : Suite K) : Prop where
  current (j) {v x} : x ∈ a.test j v → a.Reaches r P 0.03 (54 * a.y.p j) v x
  ahead (k) {v x} : x ∈ a.testAhead k v → x ∉ a.core 31 0.96 v →
    a.Reaches r P 0.03 (z.stop k) v x

/-- After working and peeling off the current year's pens. -/
structure Withdrawal (a : Scene) (z : Year) (r : Shot) (P : Suite K) : Prop where
  ahead (k : Rank) {v x} : x ∈ a.scan 0.95 → x ∉ a.shoal ((k.val : ℤ) - 1) 0.983 v →
    a.Reaches r P 0.95 (z.output k) v x

/-- Before, between or after passes (accuracy account). -/
structure Account (a : Scene) (z : Year) (m : Cut) (r : Shot) (P : Suite K) : Prop where
  current (j : Rank) : j.succ ≤ m → ∀ {v x}, x ∈ a.test j v →
    a.Reaches r P 0.03 (54 * a.y.p j) v x
  ahead (k) {v x} : x ∈ a.zone (edge m) m k v →
    a.Reaches r P (edge m).θ (bank z m k) v x

theorem Deposit.account (h : Deposit a z r P) (ha : a.Sight) : Account a z 32 r P where
  current j _ := h.current j
  ahead k _ _ hx := by
    apply Shot.Earn.mono (h.ahead k (ha.zone_testAhead le_rfl hx) _)
      (fun _ => ha.cone_in (edge _).θ_bounds.1.le) (bank_le ..) (bank_le ..)
    exact fun hc => hx.1.2 (patch_anti _ (station_mem (edge _).h_mem).2 _ hc)

theorem Account.withdraw (h : Account a z 0 r P) (ha : a.Sight) :
    Withdrawal a z r P where
  ahead k _ _ hs hw := Shot.Earn.mono (h.ahead k (ha.exit hs hw))
    (fun _ => ha.cone_in (edge _).θ_bounds.2.le) (output_le_bank ..) (output_le_bank ..)

end

/-!
# Credentials for activation

We collect geometric hypotheses and qualifications of the era,
before any actual passes. Also specify the goals in terms of a
prize rule; in the activation theorem this will be via the
era-solving receipts.
-/

open ZoomCalc Year Plate Credit

variable [Request] [Design] [Forecast] [Zoom]

/-- Jacobian of the tone coordinates. -/
def jac (p : Parcel) (x : K4) : KMat 4 4 :=
  Matrix.of fun i j => difZ p.map x (Pi.single j 1) i

variable [Pen.Press]

def Geography.scene (g : Geography) (p : Parcel) : Scene where
  toGeography := g
  y := p.y
  group := p.group
  nom := p.nom
  active := p.now
  ahead := p.ahead
  now c := ⟨p.gear c, p.stave c, p.mast c, p.glass c, fun v => (p.snap c v).Roll⟩
  next c := ⟨p.gearAhead c, p.staveAhead c, p.mastAhead c, p.glassAhead c,
    fun v => (p.snapAhead c v).Roll⟩

/-- Static assumptions through era eligibility (also need horizontal
solver eligibility for the guest). -/
structure Brief (g : Geography) (p : Parcel) (r : Visitor p) (coat : Stock) : Prop where
  horizon : p.Horizon
  ready : r.Ready
  stocked : p.Stocked coat
  margin : (g.scene p).Margin
  verdict : (g.scene p).Verdict
  coverage : (g.scene p).Open
  safe : SafeGuest g p.move
  cold (v) : g.scan 0.03 ∩ p.area v ⊆ p.cold v
  invertible : ∀ x ∈ g.scan 0.03, (jac p x).det ≠ 0 ∧ Price (-p.y.B0) (jac p x)⁻¹
  bare : (g.scene p).Display
    (fun v => { x | Price p.y.tol (Raw.E p.Λ (p.nom.cx v) x) })
  pale : ∀ c ∈ p.now, ∀ v, ∀ x ∈ g.test c.rank v,
    (p.snap c v).Pale (12 * p.z.P 31) (coat v c) (p.drum c) x

/-- Input earnings against a specific prize. -/
structure Savings (g : Geography) (p : Parcel) (o : Shot) (P : Suite K) : Prop where
  sound : p.Sound p.y.B0 o.bed
  plate : ReadyPlate (g.scene p) p.y.B0 P
  deposit : Deposit (g.scene p) p.z o P

/-- Earnings guaranteed against *any* admitted prize. -/
structure Rich (g : Geography) (p : Parcel) (ok : Shot → Prop)
    (o : Shot) (P : Suite K) (f : Film) (Q : Suite K) : Prop where
  sound : p.Sound (p.y.x * c 160) f
  plate : ReadyPlate (g.scene p) (p.y.x * c 160) Q
  turn : Turn (g.scene p) Q P (p.y.cheap 0 / 2)
  earned (u) : ok ⟨f, u⟩ → Withdrawal (g.scene p) p.z ⟨f, u⟩ Q
  trail (u) : ok ⟨f, u⟩ → Trail (g.scene p) p.z ⟨f, u⟩ o (p.y.cheap 0 / 2)
  holds : ∃ u, ok ⟨f, u⟩

open Filter
variable {g : Geography} {p : Parcel} {ok : Shot → Prop}
  {o : Shot} {P Q : Suite K} {f : Film}

/-- Zero germs over a point. -/
def Silent (q : Plate K) (x : K4) : Prop :=
  ∀ ξ : KV 3, ξ ≠ 0 → ∀ᶠ z in nhdsZ (x, ξ), q.S z = 0

theorem Rich.silent (h : Rich g p ok o P f Q) {v x}
    (hq : (g.scene p).Quiet v x) (hs : Silent (P v) x) : Silent (Q v) x := by
  intro ξ hξ
  obtain ⟨r, hr, hz⟩ := exists_zoom_mem_band (z := (x, ξ)) hξ
  obtain ⟨q, eq⟩ := mem_nhdsZ.mp (h.turn.silence hz hq (hs _ (band_subset_slit hz)))
  obtain ⟨b, hb⟩ := exists_price r
  refine mem_nhdsZ.mpr ⟨max 0 q - min b 0, ?_⟩
  intro z hzn
  have hu : zoom r z ∈ disc (max 0 q) (zoom r (x, ξ)) := by
    let h := mem_disc.mp hzn
    change High _ (z.1 - x, r • z.2 - r • ξ)
    rw [← smul_sub]
    exact (h.fst.mono (by linarith only [min_le_right b 0])).pair
      ((hb.smul_high h.snd).mono (by linarith only [min_le_left b 0]))
  have hu' := band_subset_slit (disc_subset_band hz (le_max_left ..) hu)
  have slit_z : z ∈ slit := by
    intro he
    apply hu'
    simp [zoom, he]
  have hz0 : (Q v).S (zoom r z) = 0 := eq ((mem_disc.mp hu).mono (le_max_right ..))
  rw [h.plate.works.mix.conic v slit_z hr] at hz0
  exact (mul_eq_zero.mp hz0).resolve_left hr.ne'

theorem Rich.reserve [Plate.Theory] (h : Rich g p ok o P f Q)
    (ha : (g.scene p).Sight) (he : Savings g p o P) {v x} {u q}
    (hq : (g.scene p).Quiet v x) (hs : Silent (P v) x)
    (hu : ok ⟨f, u⟩) (hle : q ≤ p.z.cap)
    (hh : (g.scene p).Reaches o P 0.03 q v x) :
    (g.scene p).Reaches ⟨f, u⟩ Q 0.95 q v x := by
  have hh' := (((h.trail u hu).quiet hq).mono hle).earn hh
  refine ⟨hh'.1, fun ξ hξ hc => ?_⟩
  have hz : (x, ξ) ∈ slit := hc.1
  rw [((h.plate.works.valid v).read.still hz (h.silent hq hs ξ hz)).2, h.turn.fixed v,
      ← ((he.plate.works.valid v).read.still hz (hs ξ hz)).2]
  exact hh'.2 ξ hξ (ha.cone_in (by norm_num) hc)

/-! ## Reading the votes on cleanliness -/

variable [Stave.ShadeTheory] {v : K} {e : Bool} {z : K} {a : DSL.Coord K}

omit [Request] [Design] [Forecast] [Pen.Press] in
theorem Actor.lit {w : Actor} {m : K4 → KMat 4 4}
    (h : (w.stave v).Rich w.gear m)
    (hf : (w.stave v).Face e z a) : w.Lit v e z a where
  band := (h.face_port hf).2.2
  shine := (hf.shine.gt ⟨0.1, by norm_num, by rw [map_ofScientific]; norm_num⟩).le
  canvas := (hf.canvas.gt ⟨0.1, by norm_num, by rw [map_ofScientific]; norm_num⟩).le

variable [Stave.Theory]

theorem canvas_now (h : (g.scene p).Verdict) (hp : p.Horizon) {i : Cell}
    (hi : i ∈ p.now) (hf : (p.stave i v).Face e z a)
    (hx : ((p.stave i v).wing e).hit z a ∈ g.test i.rank v) :
    0.9 ≤ ((p.stave i v).wing e).canvas a :=
  (h.plays i hi).clean (Actor.lit ((hp.now_cell hi).quality.rich (fun _ => v)) hf) hx

theorem canvas_ahead (h : (g.scene p).Verdict) (hp : p.Horizon) {i : Cell}
    (hi : i ∈ p.ahead) (hf : (p.staveAhead i v).Face e z a)
    (hx : ((p.staveAhead i v).wing e).hit z a ∈ g.testAhead i.rank v) :
    0.9 ≤ ((p.staveAhead i v).wing e).canvas a :=
  (h.waits i hi).clean (Actor.lit ((hp.ahead_cell hi).quality.rich (fun _ => v)) hf) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
