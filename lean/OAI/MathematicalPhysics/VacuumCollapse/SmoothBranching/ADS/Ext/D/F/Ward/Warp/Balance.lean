module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Freight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Ward identity averaged through the station

We complete the variation argument, obtaining the energy `Flow`, slow
current `J`, and estimates passed to the solver. In particular:

* express the current in terms of an action boundary term up to errors,
* at the inlet express that boundary term using Komar, and
* integrate the Ward identity over the station and angles,
  retaining the contribution of the slow time derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped XPay

open ZoomCalc

open T.Glide Logic
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway} {b : Pict.House}
namespace Ripple

variable {g : Screen → KM}

def rel (f : Gateway) : EE.Rel KC (Screen → KC) where
  r _ _ y := Ripple f y
  mono h _ := h
  add := add
  neg := neg
  mul := mul
  zero := .const _
  one := .const _
  half := .const _

theorem rel_mat (hg : Ripple f g) : (rel f).mat_pi 0 0 g := hg.entry

theorem det (hg : Ripple f g) : Ripple f (fun z => (g z).det) :=
  (rel f).det_pi hg.rel_mat

theorem inv (hg : Ripple f g) (hd : Ripple f (fun z => (g z).det⁻¹)) :
    Ripple f (fun z => (g z)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (matrix ((rel f).adjugate_pi hg.rel_mat)).smul hd

end Ripple

open Wake

structure Stable (f : Gateway) (g : Screen → KM) : Prop extends Ripple f g where
  valid : f.c.Valid
  healthy {z} : z ∈ Stage f → Background (mist f) (g z)
  near {z} : z ∈ Stage f → Price (f.c.f * f.c.m.v 224) (g z - nom f (coords z))

namespace Stable
variable {g : Screen → KM} (h : Stable f g) [ArcTheory]
include h

theorem shift {z y} (hz : z ∈ Stage f) (hy : y ∈ Stage f)
    (q : High (width f) (coords y - coords z)) :
    High (mist f) ((g y).det - (g z).det) := by
  have p : PairPay (8*mist f) (-mist f) (g y) (g z) := by
    refine ⟨(h.healthy hy).price, (h.healthy hz).price,
      ((h.near hy).mono (by xpay f.c.y.pos [])).sub_trans ?_⟩
    exact (((nom_rate h.valid).high_diff hz q (by xpay f.c.y.pos [])).price.mono
      (by xpay f.c.y.pos [])).sub_trans ((h.near hz).sub_symm.mono (by xpay f.c.y.pos []))
  exact (p.det (mist_pos _).le).diff.high (by xpay f.c.y.pos [])

theorem hol_inv {z} (hz : z ∈ Stage f) :
    Hol (fun x : KC => x⁻¹) (disc (mist f) (g z).det) := by
  have lo := (h.healthy hz).low_det
  obtain ⟨q, hq⟩ := exists_exact lo.ne_zero
  refine Hol.id.inv (p := q) fun x hx => ?_
  simpa using hq.add ((mem_disc.mp hx).mono (hq.price.le lo))

theorem shift_path {z} (hz : z ∈ Stage f) (t i) :
    High (mist f) ((g (path z t i)).det - (g z).det) :=
  h.shift hz (path_stage _ hz ..)
    (by simp only [coords, path_map, sub_self]; exact High.zero)

theorem inverse : Ripple f (fun z => (g z)⁻¹) :=
  h.toRipple.inv
    { wide := {
        lifts := h.toRipple.det.wide.lifts.inv fun _ hz => (h.healthy hz).det_ne
        hol := fun _ hz => (h.hol_inv hz).comp (h.toRipple.det.wide.hol _ hz)
          fun _ hy => h.shift hz (stage_disc _ hz hy) (mem_disc.mp hy).snd.snd.snd.snd
      }
      tuned := fun hz i => {
        hol := (h.hol_inv hz).comp (h.toRipple.det.tuned hz i).hol
          fun _ _ => h.shift_path hz _ _
        eq := fun _ ht => congrArg _ ((h.toRipple.det.tuned hz i).eq _ ht)
      } }

theorem vol [ElemTheory] : Ripple f (fun z => (-(g z).det).sqrt) where
  wide := {
    lifts := h.toRipple.det.neg.wide.lifts.csqrt fun _ hz => (h.healthy hz).neg_det
    hol := fun z hz => (hol_csqrt (h.healthy hz).low_det.neg).comp
      (h.toRipple.det.neg.wide.hol _ hz) fun y hy =>
        ⟨by
           rw [mem_disc, ← neg_sub']
           exact (h.shift hz (stage_disc _ hz hy) (mem_disc.mp hy).snd.snd.snd.snd).neg,
         (h.healthy (stage_disc _ hz hy)).neg_det⟩
  }
  tuned hz i := {
    hol := (hol_csqrt (h.healthy hz).low_det.neg).comp
      (h.toRipple.det.neg.tuned hz i).hol fun t _ =>
        ⟨by rw [mem_disc, ← neg_sub']; exact (h.shift_path hz t i).neg,
          (h.healthy (path_stage _ hz t i)).neg_det⟩
    eq := fun _ ht => congrArg _ ((h.toRipple.det.neg.tuned hz i).eq _ ht)
  }

end Stable

abbrev jet (g : Screen → KM) (z : Screen) :=
  EE.Spot.dm (horizon (fun u => g (z.1, z.2.1, u)) z.2.2) (coords z)

abbrev point (i : Fin 4) : Screen := (0, 0, 0, 0, Pi.single i 1)

omit [Request] [Design] [Forecast] in
theorem jet_eq (g : Screen → KM) (z i j k) :
    jet g z i j k = difZ (fun y => g y j k) z (point i) := by
  change difZ _ _ _ = _
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  rcases z with ⟨_, _, _, _, _⟩
  simp [point, coords, horizon]

section
variable [ArcTheory] [TransferTheory] [FilterTheory] {g v : Screen → KM}

theorem Ripple.jet (h : Ripple f g) (i) :
    Ripple f (fun z => jet g z i) := by
  refine matrix fun j k => ?_
  simp only [jet_eq]
  exact (h.entry j k).dif _

variable [ElemTheory]

theorem Stable.boundary (h : Stable f g) (k : Ripple f v) (i) :
    Ripple f (fun z => B (fun u => g (z.1, z.2.1, u)) (fun u => v (z.1, z.2.1, u)) i z.2.2) :=
  (Ripple.rel f).boundary_pi (μ := 0) (μ' := fun z => (-(g z).det).sqrt)
    (dg := 0) (dh := 0) (dg' := jet g) (dh' := jet v)
    h.vol h.inverse.rel_mat (fun j => (h.toRipple.jet j).rel_mat)
    k.rel_mat (fun j => (k.jet j).rel_mat) i

end

/-- Algebraic form of Komar for a constant displacement X. -/
def crest (g : KM) (dg : Fin 4 → KM) (X : Transfer.Vec) : KM :=
  EE.komar (-g.det).sqrt g⁻¹ (EE.nablaVec (EE.christ g⁻¹ dg) X 0)

omit [Request] [Design] [Forecast] in
theorem crest_spot (g : MF) (X : Transfer.Vec) (x) :
    crest (g x) (EE.Spot.dm g x) X = EE.Spot.komar (Raw.vol g) g (fun _ => X) x := by
  have d : EE.Spot.dv (fun _ => X) x = 0 := by
    funext i j; exact difZ_const _ _ _
  rw [EE.Spot.komar, EE.Spot.nablaVec, d]; rfl

omit [Request] [Design] [Forecast] in
theorem crest_diag (g dg X i) : crest g dg X i i = 0 := by
  simp [crest, EE.komar, -Matrix.transpose_mul]

theorem Stable.for_crest [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    {g} (h : Stable f g) {X : Screen → Transfer.Vec}
    (k : ∀ i, Ripple f (fun z => X z i)) (i j) :
    Ripple f (fun z => crest (g z) (jet g z) (X z) i j) := by
  let p := Ripple.rel f
  let Γ z := EE.christ (g z)⁻¹ (jet g z)
  have c (i j k) : Ripple f (fun z => Γ z i j k) :=
    p.christ_pi (dg := 0) (dg' := jet g) h.inverse.rel_mat
      (fun _ => (h.toRipple.jet _).rel_mat) i j k
  let A z := EE.nablaVec (Γ z) (X z) 0
  have a (i j) : Ripple f (fun z => A z i j) :=
    p.nablaVec_pi (p := 0) (Γ := 0) (Γ' := Γ) (v := 0) (v' := X)
      (dv := 0) (dv' := 0) c k (fun _ _ => Ripple.const _) i j
  exact p.komar_pi (μ := 0) (μ' := fun z => (-(g z).det).sqrt)
    (A := 0) (A' := A) h.vol h.inverse.rel_mat a i j

/-! ## Jet estimates -/

theorem jet_price [ArcTheory] {g : Screen → KM} {z : Screen} {p}
    (hg : Hol g (disc (width f) z)) (price : ∀ y ∈ disc (width f) z, Price p (g y))
    (i) : Price (p-width f) (jet g z i) := by
  intro j k
  have q : Price 0 (point i) := by
    refine Price.zero.pair (.pair .zero (.pair .zero (.pair .zero (fun u => ?_))))
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  rw [jet_eq]
  simpa using (hg |>.apply j |>.apply k).price_difZ_disc (fun y hy => price y hy j k) mem_disc_self q

theorem jet_diff_price [ArcTheory] {g g' : Screen → KM} {z : Screen} {p}
    (hg : Hol g (disc (width f) z)) (hg' : Hol g' (disc (width f) z))
    (price : ∀ y ∈ disc (width f) z, Price p (g y - g' y))
    (i) : Price (p-width f) (jet g z i - jet g' z i) := by
  intro j k
  have h := jet_price (hg.sub hg') price i j k
  rw [Matrix.sub_apply, jet_eq, jet_eq]
  rw [jet_eq] at h
  have a : HolAt (fun y => g y j k) z := ⟨_, hg |>.apply j |>.apply k⟩
  rw [← a.difZ_sub ⟨_, hg' |>.apply j |>.apply k⟩]; exact h

theorem tax_nonneg (f : Gateway) : 0 ≤ tax f := by xpay f.c.y.pos []

abbrev gain (f : Gateway) := 0.75 * limitPrice f
def parity (f : Gateway) := PairPay.rel (tax_nonneg f) (gain f)

theorem parity_one {x y} (h : PairPay (gain f) (-tax f) x y) : (parity f).r 1 x y := by
  change PairPay (gain f) (-(↑(1:ℕ)*tax f)) x y; simpa using h

structure Match (f : Gateway) (g g' : Screen → KM) (z : Screen) : Prop where
  stage : z ∈ Stage f
  left : Stable f g
  right : Stable f g'
  close : ∀ y ∈ disc (width f) z, Price (gain f) (g y - g' y)

namespace Match
variable {g g' z}

theorem refl (h : Stable f g) (hz : z ∈ Stage f) : Match f g g z :=
  ⟨hz, h, h, fun _ _ => by rw [sub_self]; exact Price.zero⟩

variable (h : Match f g g' z)
include h

theorem L : Background (tax f) (g z) := (h.left.healthy h.stage).mono (by xpay f.c.y.pos [])
theorem R : Background (tax f) (g' z) := (h.right.healthy h.stage).mono (by xpay f.c.y.pos [])

theorem pair : PairPay (gain f) (-tax f) (g z) (g' z) :=
  ⟨h.L.price, h.R.price, (h.close _ mem_disc_self).mono (by xpay f.c.y.pos [])⟩

theorem vol : (parity f).r 6 (-(g z).det).sqrt (-(g' z).det).sqrt := by
  change PairPay (gain f) (-(↑(6:ℕ)*tax f)) _ _
  rw [Nat.cast_ofNat]
  exact h.pair.root (tax_nonneg f) h.L h.R

theorem inv : (parity f).mat 10 (g z)⁻¹ (g' z)⁻¹ := by
  have d : (parity f).r 6 (g z).det⁻¹ (g' z).det⁻¹ := by
    change PairPay (gain f) (-(↑(6:ℕ)*tax f)) _ _
    rw [Nat.cast_ofNat]
    exact h.pair.det_inv (tax_nonneg f) h.L h.R
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (parity f).smul_mat d ((parity f).adjugate (p := 1)
    (fun i j => parity_one (h.pair.entry i j)))

variable [ArcTheory]

theorem dm (i) : (parity f).mat 1 (jet g z i) (jet g' z i) := by
  have l := h.left.wide.hol _ h.stage
  have r := h.right.wide.hol _ h.stage
  have p : PairPay (gain f) (-tax f) (jet g z i) (jet g' z i) :=
    ⟨(jet_price l (fun _ hy => (h.left.healthy (stage_disc _ h.stage hy)).price) i).mono
        (by xpay f.c.y.pos []),
      (jet_price r (fun _ hy => (h.right.healthy (stage_disc _ h.stage hy)).price) i).mono
        (by xpay f.c.y.pos []),
      (jet_diff_price l r h.close i).mono (by xpay f.c.y.pos [])⟩
  exact fun j k => parity_one (p.entry j k)

theorem crest_pair {X} (p : Price (-tax f) X) (i j) :
    PairPay (gain f) (-(36*tax f))
      (crest (g z) (jet g z) X i j) (crest (g' z) (jet g' z) X i j) := by
  let m := parity f
  have rel : m.mat 36 (crest (g z) (jet g z) X) (crest (g' z) (jet g' z) X) :=
    m.komar (p := 12) (m.mono h.vol (by decide)) (m.mono_mat h.inv (by decide))
      (m.nablaVec (q := 1) (m.christ h.inv h.dm)
        (fun i => parity_one (.refl (p i))) (fun _ _ => parity_one .zero))
  have q := rel i j
  change PairPay (gain f) (-(↑(36:ℕ)*tax f)) _ _ at q
  rwa [Nat.cast_ofNat] at q

end Match

theorem parity_zero {x} (p : Price (gain f) x) : (parity f).mat 10 x (0 : KM) := by
  have q : PairPay (gain f) (-tax f) x 0 :=
    ⟨p.mono (by xpay f.c.y.pos []), .zero,
      by rw [sub_zero]; exact p.mono (by xpay f.c.y.pos [])⟩
  exact fun i j => (parity f).mono (parity_one (q.entry i j)) (by decide)

abbrev light (f : Gateway) := 0.65 * limitPrice f

theorem Stable.cheap [ArcTheory] {g} (h : Stable f g) {v} (k : Ripple f v)
    {z} (hz : z ∈ Stage f)
    (p : ∀ y ∈ disc (width f) z, Price (0.8 * limitPrice f) (v y))
    (i) : Price (light f)
      (B (fun u => g (z.1, z.2.1, u)) (fun u => v (z.1, z.2.1, u)) i z.2.2) := by
  have t := Match.refl h hz
  let m := parity f
  have q := m.boundary (dh' := 0) (m.mono t.vol (by decide)) t.inv
    (fun j => m.mono_mat (t.dm j) (by decide))
    (parity_zero ((p z mem_disc_self).mono (by xpay f.c.y.pos [])))
    (fun j => parity_zero ((jet_price (k.wide.hol _ hz) p j).mono (by xpay f.c.y.pos []))) i
  rw [(EE.boundary_linear ..).zero] at q
  change PairPay (gain f) (-(↑(60:ℕ)*tax f)) _ (0:KC) at q
  have e := q.diff
  rw [sub_zero, Nat.cast_ofNat] at e
  exact e.mono (by xpay f.c.y.pos [])

/-! ## Komar and bare current of the emission -/

namespace Draft
variable (d : Draft b f) (s τ : K)

abbrev img (z : Screen) := d.metric z.2.1 z.2.2
abbrev still (f : Gateway) (b : Pict.House) (z : Screen) := ga f b (coords z)

/-- Komar density, column normal to the inlet. -/
def charge (i : Fin 4) (z : Spot) :=
  crest (d.metric τ z) (EE.Spot.dm (horizon (d.metric τ) z) z.2.2) (d.field s) i 2

def mooring (i : Fin 4) (x) :=
  crest (ga f b x) (EE.Spot.dm (ga f b) x) (d.field s) i 2

def ground (i : Fin 4) (z : Spot) :=
  d.mooring s i z.2.2

end Draft

set_option linter.unusedSectionVars false

namespace Draft.Setup
variable {d : Draft b f} (h : d.Setup) (s τ : K)
include h
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]
variable [Logic.Theory] [J.WardTool] [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger] [Studio.BonusTheory]

theorem stable : Stable f d.img :=
  ⟨h.metric_ripple, h.valid, fun hz => h.base.g_healthy hz _, fun hz => h.base.g_nom hz _⟩

theorem steady : Stable f (still f b) :=
  ⟨ripple_deck h.site.ga_width, h.valid, fun hz => h.site.ga_healthy hz,
    fun hz => h.site.ga_nom hz⟩

theorem bare_ripple (i) : Ripple f (fun z => d.bare z.1 z.2.1 i z.2.2) :=
  h.stable.boundary h.V_ripple i

theorem field_price : Price (-tax f) (d.field s) := by
  intro i
  rw [Draft.field, Pi.single_apply]
  split
  · rw [Draft.rate, div_eq_mul_inv]
    exact (((Price.ofNat 3).mul (h.rate.price_shift s)).mul (Passage.unit f h.valid).inv).ofK.mono
      (by xpay f.c.y.pos [])
  · exact Price.zero

theorem shift_ripple : Ripple f (fun z => (d.r.shift z.1 : KC)) where
  wide := {
    lifts := (h.rate.uniform_shift.lifts.comp LiftsOn.id.fst (fun _ _ => trivial)).ofK
    hol := fun z _ =>
      ((h.rate.uniform_shift.hol z.1).comp Hol.id.fst (fun _ (hy : _ ∈ disc (width f) z) =>
        (mem_disc.mp hy).fst.mono (by xpay f.c.y.pos []))).linear (Algebra.linearMap K KC)
  }
  tuned _ i := by cases i <;> simp only [path] <;> exact OnPitch.const _

theorem field_ripple (i) : Ripple f (fun z => d.field z.1 i) := by
  by_cases e : i = 1
  · simp only [e, Draft.field, Pi.single_eq_same, Draft.rate, div_eq_mul_inv, KC.ofK_mul]
    exact ((Ripple.const _).mul h.shift_ripple).mul (.const _)
  · simp only [Draft.field, Pi.single_eq_of_ne e]; exact Ripple.const _

theorem charge_ripple (i) : Ripple f (fun z => d.charge z.1 z.2.1 i z.2.2) :=
  h.stable.for_crest h.field_ripple i _

theorem ground_ripple (i) : Ripple f (fun z => d.ground z.1 i z.2.2) :=
  h.steady.for_crest h.field_ripple i _

open Ultra

theorem depth_shift {z y : Screen} (hy : y ∈ disc (width f) z) :
    High f.c.ω (depth y.2.2 - depth z.2.2) :=
  ((mem_disc.mp hy).snd.snd.snd.snd.apply 2).mono (by xpay f.c.y.pos [])

theorem bare_aft {z} (hz : z ∈ Belt f)
    (e : depth z ∈ f.fore ∨ d.r.part = none)
    (a : ¬ Fuzzy (depth z) f.c.bedTop) (i) :
    Price (light f) (d.bare s τ i z) := by
  refine h.stable.cheap h.V_ripple (z := (s, τ, z)) hz (fun y hy => ?_) i
  exact h.V_aft _ _ (stage_disc _ hz hy)
    (e.imp_left (fun q => f.fore_perturb q ((h.depth_shift hy).mono (by xpay f.c.y.pos []))))
    (f.aft_perturb a ((h.depth_shift hy).mono (by xpay f.c.y.pos [])))

theorem bare_gate (e : d.r.part = some .gate) {z} (hz : depth z = f.foreshore) (i) :
    Price (light f) (d.bare s τ i z) := by
  have q : z ∈ Belt f := f.fore_anc (hz ▸ f.foreshore_fore)
  refine h.stable.cheap h.V_ripple (z := (s, τ, z)) q (fun y hy => ?_) i
  rw [h.gate_velocity_zero _ _ e (by rw [← hz]; exact h.depth_shift hy)]
  exact Price.zero

theorem charge_price {z} (hz : z ∈ Belt f) (i) :
    Price (-(36*tax f)) (d.charge s τ i z) :=
  ((Match.refl h.stable (z := (s, τ, z)) hz).crest_pair (h.field_price s) i 2).left

theorem charge_ground {z} (hz : z ∈ Belt f)
    (a : ¬ Fuzzy (depth z) f.c.bedTop) (i) :
    Price (light f) (d.charge s τ i z - d.ground s i z) := by
  have m : Match f d.img (still f b) (s, τ, z) :=
    ⟨hz, h.stable, h.steady, fun y hy =>
      (h.base.g_aft (stage_disc _ hz hy)
        (f.aft_perturb a ((h.depth_shift hy).mono (by xpay f.c.y.pos []))) _).mono
        (by xpay f.c.y.pos [])⟩
  exact (m.crest_pair (h.field_price s) i 2).diff.mono (by xpay f.c.y.pos [])

theorem charge_zero : d.charge s τ 2 = 0 := funext fun _ => crest_diag ..

theorem lap_metric {z} (hz : z ∈ Belt f) :
    d.metric τ (z+f.lap • pdir 3) = d.metric τ z := by
  rw [h.lap_step]
  exact Transfer.lap_pull f h.valid hz _

theorem horizon_dm (g : Spot → KM) (z i j k) :
    EE.Spot.dm (horizon g z) z.2.2 i j k =
      Ward.along (pdir i) (fun y => g y j k) z := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  rcases z with ⟨_, _, _⟩
  simp [horizon, pdir]

theorem lap_charge {z} (hz : z ∈ Belt f) (i) :
    d.charge s τ i (z+f.lap • pdir 3) = d.charge s τ i z := by
  have e : EE.Spot.dm (horizon (d.metric τ) (z+f.lap • pdir 3))
      (z+f.lap • pdir 3).2.2 = EE.Spot.dm (horizon (d.metric τ) z) z.2.2 := by
    ext a j k : 2
    rw [h.horizon_dm, h.horizon_dm]
    unfold Ward.along
    apply difZ_congr_line
    filter_upwards [(limZ_line z (pdir a)).tendsto.eventually (disc_mem_nhdsZ (width f))]
      with t ht
    rw [add_right_comm, h.lap_metric _ (h.belt_disc hz ht)]
  rw [Draft.charge, h.lap_metric τ hz, e]; rfl

theorem charge_run (i) : Run f (-(36*tax f)) f.anc (d.charge s τ i) where
  lifts := ((h.charge_ripple i).spot s τ).lifts
  wide := ⟨width f, fun z hz => ⟨h.belt_disc hz, ((h.charge_ripple i).spot s τ).hol z hz⟩⟩
  lap := fun _ hz => h.lap_charge s τ hz i
  bound := fun _ hz => h.charge_price s τ hz i

theorem volume {z} (hz : z ∈ Belt f) :
    EE.Spot.IsVolumeAt (horizon (d.metric τ) z) (Raw.vol (horizon (d.metric τ) z)) z.2.2 := by
  have maps : Set.MapsTo (fun x => (z.1, z.2.1, x)) (disc (width f) z.2.2) (disc (width f) z) := by
    rcases z with ⟨u, v, w⟩
    intro x hx
    rw [mem_disc]
    change High _ (u-u, v-v, x-w)
    rw [sub_self, sub_self]
    exact High.zero.pair (.pair .zero (mem_disc.mp hx))
  refine (h.metric_geom τ hz).isVolumeAt_of_sq_neg
    ⟨width f, ((h.stable.vol.spot 0 τ).hol _ hz).comp
      ((Hol.const _).pair ((Hol.const _).pair Hol.id)) maps⟩ ?_
  filter_upwards [disc_mem_nhdsZ (width f)] with x hx
  exact KC.sq_sqrt (h.base.g_healthy (h.belt_disc hz (maps hx)) τ).neg_det

theorem charge_div (z : Spot) :
    let g := horizon (d.metric τ) z
    divergence (d.charge s τ) z =
      ∑ i, EE.Spot.dm (EE.Spot.komar (Raw.vol g) g (fun _ => d.field s)) z.2.2 i i 2 := by
  intro g
  let k y := crest (d.metric τ y) (EE.Spot.dm (horizon (d.metric τ) y) y.2.2) (d.field s)
  have e : horizon k z = EE.Spot.komar (Raw.vol g) g (fun _ => d.field s) :=
    funext fun x => crest_spot g (d.field s) x
  rw [← e]
  simp only [h.horizon_dm]
  rfl

/-- Off-diagonal boundary: no Lagrangian contribution.
Remaining Euler contribution negligible here on the inlet bay. -/
theorem inlet_div (e : d.r.part = none) {z} (k : Bay f (depth z)) :
    Price (44*b.u) (d.toll s τ 2 z - divergence (d.charge s τ) z) := by
  have hz : z ∈ Belt f := k.anc
  refine ((h.inlet_toll s τ k 2).mono (by linarith only [h.site.unit_pos])).sub_trans ?_
  let Λ := Pouch.cosm f.c.b b.blank.Λ
  let g := horizon (d.metric τ) z
  let X : K4 → Transfer.Vec := fun _ => d.field s
  have c : Cal.niceV X z.2.2 := fun _ => Cal.nice_const _
  have r : d.bare s τ 2 z = EE.Spot.boundary (Raw.vol g) g (EE.Spot.lieCov X g) z.2.2 2 := by
    have l := h.inlet_Lie s τ e k
    change EE.Spot.boundary (Raw.vol g) g (horizon (d.V s τ) z) z.2.2 2 = _
    unfold EE.Spot.boundary
    rw [dm_local l, eq_of_eventuallyEq_nhdsZ l]
  have zero : X z.2.2 2 = 0 := by simp [X, Draft.field]
  rw [r, (h.metric_geom τ hz).boundary_lie Λ (h.volume τ hz) c,
    zero, mul_zero, zero_sub, h.charge_div s τ z, add_sub_cancel_right]
  exact ((Price.ofNat 2).mul ((h.inlet_E τ k).mulVec
    ((h.base.g_healthy hz τ).price.mulVec (h.field_price s)) 2)).neg.mono
      (by linarith only [h.site.unit_pos, show mist f + tax f ≤ b.u by xpay f.c.y.pos [h.unit]])

theorem velocity_goal : Velocity d.r s (d.metric τ) (d.V s τ) where
  symm _ := h.V_symm s τ _
  wide := (h.V_ripple.spot s τ).restrict fun _ hz => f.fore_anc hz
  hums hz := (h.tangent s τ hz).1
  sector hz hℓ := (h.tangent s τ hz).2 _ hℓ
  aft hz a := (h.V_aft s τ (f.fore_anc hz) (.inl hz) a).mono (by xpay f.c.y.pos [])
  boundary i := (((h.bare_ripple i).spot s τ).restrict (fun _ hz => f.fore_anc hz)).lifts

end Draft.Setup

/-! ## Through the station -/

open Set Ultra

def Span (f : Gateway) (x y : K) := uIcc x y ⊆ f.anc

namespace Span

theorem slab (f : Gateway) (i) : Span f (f.shoal i) (f.deep i) := by
  rw [Span, uIcc_of_le (f.parts_order i).2.1]
  exact (f.part_fore i).trans f.fore_anc

theorem full (f : Gateway) : Span f f.foreshore f.offing := by
  rw [Span, uIcc_of_le (f.foreshore_headland.trans f.headland_offing)]
  exact f.in_anc

theorem inlet (f : Gateway) : Span f f.headland f.offing := by
  rw [Span, uIcc_of_le f.headland_offing]
  exact (Icc_subset_Icc_left f.foreshore_headland).trans f.in_anc

variable {x y : K} (s : Span f x y)
include s

theorem length : Price 0 (y-x) :=
  (f.anc_small (s right_mem_uIcc)).sub (f.anc_small (s left_mem_uIcc))

variable [GenericTheory] [IntegrationTheory] {p} {g : Spot → KC} (l : LiftsOn g (Belt f))
include l

theorem area_price_mean (h : ∀ a ∈ uIcc x y, ∀ w, Price p (f.mean g a w)) (w) :
    Price p (f.area x y g w) := by
  rw [← zero_add p]
  apply price_integralZ_finite
  · rw [boxZ_mass_k]
    exact s.length
  · rw [boxZ_set_k]
    exact (f.lift_window l w).mono s
  · rw [boxZ_set_k]
    exact fun _ a => h _ a w

theorem area_price (h : ∀ z, depth z ∈ uIcc x y → Price p (g z)) (w) :
    Price p (f.area x y g w) :=
  f.area_price s.length (l.mono (fun _ hz => s hz)) h w

theorem area_diff {k} (r : LiftsOn k (Belt f))
    (h : ∀ z, depth z ∈ uIcc x y → Price p (g z - k z)) (w) :
    Price p (f.area x y g w - f.area x y k w) := by
  rw [← Gateway.area_sub]
  exact s.area_price (l.sub r) h w

omit s

theorem mean_price (hx : x ∈ f.anc) (h : ∀ z, depth z = x → Price p (g z)) (w) :
    Price p (f.mean g x w) :=
  f.mean_price (l.mono (Gateway.slice_subset hx)) h w

theorem mean_diff {k} (r : LiftsOn k (Belt f)) (hx : x ∈ f.anc)
    (h : ∀ z, depth z = x → Price p (g z - k z)) (w) :
    Price p (f.mean g x w - f.mean k x w) := by
  rw [← Gateway.mean_sub]
  exact mean_price (l.sub r) hx h w

theorem extend (h : ∀ z, depth z ∈ uIcc f.headland f.offing → Price p (g z)) (w) :
    Price p (f.area f.foreshore f.offing g w - f.area f.foreshore f.headland g w) := by
  have e : f.area f.foreshore f.headland g w + f.area f.headland f.offing g w =
      f.area f.foreshore f.offing g w :=
    boxZ_add_k ((f.lift_window l w).mono (union_subset (slab f none) (inlet f)))
  rw [← e, add_sub_cancel_left]
  exact (inlet f).area_price l h w

end Span

theorem mean_fixed (f : Gateway) (q : K4 → KC) (x w) :
    f.mean (fun z => q z.2.2) x w = f.mean (fun z => q z.2.2) x 0 := by
  unfold Gateway.mean
  have e (c : Cube) : (f.scan x w c).2.2 = (f.scan x 0 c).2.2 := rfl
  exact congrArg (integralZ unitZ) (funext fun c => congrArg q (e c))
theorem inlet_aft {x} (hx : x ∈ uIcc f.headland f.offing) :
    ¬ Fuzzy x f.c.bedTop := by
  rw [uIcc_of_le f.headland_offing] at hx
  exact fun e => f.headland_not_bed ((Fuzzy.of_le hx.1).trans e)

namespace Draft
variable (d : Draft b f) (s τ w : K)

def energy := f.area (f.shoal d.r.part) (f.deep d.r.part) (d.labor s τ)
def store := f.area f.foreshore f.offing (d.toll s τ 0)
def reservoir := f.mean (d.charge s τ 0) f.offing
def Flow := (d.energy s τ w).re
def J := (d.store s τ w + d.reservoir s τ w).re

namespace Setup
variable {d} (h : d.Setup)
include h
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]
variable [Logic.Theory] [J.WardTool] [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger] [Studio.BonusTheory]

theorem energy_cooling : Cooling f d.energy :=
  h.labor_ripple.area (Span.slab _ _)

theorem store_cooling : Cooling f d.store :=
  (h.toll_ripple 0).area (Span.full f)

theorem reservoir_cooling : Cooling f d.reservoir :=
  (h.charge_ripple 0).mean f.offing_anc

theorem J_cool : Cool f d.J :=
  (h.store_cooling.add h.reservoir_cooling).re

theorem J_dif :
    difZ (d.J s τ) w 1 =
      (difZ (d.store s τ) w 1 + difZ (d.reservoir s τ) w 1).re := by
  have a : HolAt (d.store s τ) w := ⟨_, h.store_cooling.slow s τ w⟩
  have b : HolAt (d.reservoir s τ) w := ⟨_, h.reservoir_cooling.slow s τ w⟩
  rw [← a.difZ_add b]
  exact (a.add b).difZ_linear KC.reₗ _

theorem toll_lifts (i) : LiftsOn (d.toll s τ i) (Belt f) := (h.toll_run s τ i).lifts

theorem bare_lifts (i) : LiftsOn (d.bare s τ i) (Belt f) :=
  ((h.bare_ripple i).spot s τ).lifts

theorem labor_lifts : LiftsOn (d.labor s τ) (Belt f) := (h.labor_ripple.spot s τ).lifts

theorem formula :
    Price (43.6*b.u) (d.Flow s τ w -
      (f.area (f.shoal d.r.part) (f.deep d.r.part)
        (fun z => EE.pair (d.err τ z) (d.V s τ z)) w).re) := by
  have l : LiftsOn (fun z => EE.pair (d.err τ z) (d.V s τ z)) (Belt f) := by
    have l := (h.base.r_width τ).lifts
    have m := (h.V_ripple.spot s τ).lifts
    exact .sum fun i _ => .sum fun j _ => (l.entry i j).mul (m.entry i j)
  have k := Span.slab f d.r.part
  rw [Flow, ← KC.sub_re]
  exact ((k.area_diff (h.labor_lifts s τ) l
    (fun _ hz => h.labor_err s τ (k hz)) w).mono
      (mul_le_mul_of_nonneg_right (by norm_num) h.site.unit_pos.le)).re

theorem toll_diff {z} (hz : z ∈ Belt f) (i) :
    Price (leadPrice f) (d.toll s τ i z - d.bare s τ i z) :=
  (h.toll_principal s τ hz i).mono (by xpay f.c.y.pos [])

theorem toll_mean {x} (hx : x ∈ f.anc) :
    Price (leadPrice f) (f.mean (d.toll s τ 2) x w - f.mean (d.bare s τ 2) x w) :=
  Span.mean_diff (h.toll_lifts ..) (h.bare_lifts ..) hx
    (fun _ hz => h.toll_diff s τ (Gateway.slice_subset hx hz) 2) w

theorem store_approx (e : d.r.part = none) :
    Price (leadPrice f) (d.store s τ w - f.area f.foreshore f.headland (d.bare s τ 0) w) := by
  refine ((Span.full f).area_diff (h.toll_lifts ..) (h.bare_lifts ..)
    (fun _ hz => h.toll_diff s τ (Span.full f hz) 0) w).sub_trans ?_
  exact Span.extend (h.bare_lifts ..)
    (fun _ hz => (h.bare_aft s τ (Span.inlet f hz) (.inr e) (inlet_aft hz) 0).mono
      (by xpay f.c.y.pos [])) w

theorem reservoir_approx :
    Price (leadPrice f) (d.reservoir s τ w - f.mean (d.ground s 0) f.offing 0) := by
  have eq : f.mean (d.ground s 0) f.offing w = f.mean (d.ground s 0) f.offing 0 :=
    mean_fixed f (d.mooring s 0) _ _
  rw [← eq]
  refine Span.mean_diff (h.charge_run s τ 0).lifts (((h.ground_ripple 0).spot s τ).lifts)
    f.offing_anc (fun z hz => ?_) w
  have k : Bay f (depth z) := hz ▸ bay_offing f
  exact (h.charge_ground s τ k.anc k.aft 0).mono (by xpay f.c.y.pos [])

theorem principal (e : d.r.part = none) :
    ∃ c : K, ∀ w, Price (leadPrice f) (d.J s τ w - c -
      (f.area f.foreshore f.headland (d.bare s τ 0) w).re) := by
  refine ⟨(f.mean (d.ground s 0) f.offing 0).re, fun w => ?_⟩
  rw [J, ← KC.sub_re, ← KC.sub_re, add_sub_assoc, add_sub_right_comm]
  exact ((h.store_approx s τ w e).add (h.reservoir_approx s τ w)).re

theorem margin {p} (hp : p ≤ 42*b.u) : p + bonus f ≤ 44*b.u := by
  linarith only [hp, show bonus f ≤ b.u by xpay f.c.y.pos [h.unit], h.site.unit_pos]

theorem through {p} (earn : d.earn p) (hp : p ≤ 42*b.u)
    (ok : d.r.part = none ∨ p = 0) {x y} (k : uIcc x y ⊆ Sector d.r) :
    Price (p+bonus f)
      (f.area x y (d.labor s τ) w -
        (f.mean (d.toll s τ 2) x w - f.mean (d.toll s τ 2) y w -
          f.tilt • difZ (f.area x y (d.toll s τ 0)) w 1)) := by
  have r : Span f x y := fun _ hz => (k hz).1
  have c := r.area_price_mean (h.cost_lifts s τ)
    (p := p+bonus f) (fun _ hx => h.mean_cost s τ
      (ok.imp_right (by rintro rfl; exact (zero_add _).le)) (k hx)) w
  have a := r.area_diff ((h.cost_lifts s τ).sub (h.labor_lifts s τ))
    (lifts_divergence (h.toll_run s τ))
    (fun _ hz => h.balance s τ earn hp (r hz)) w
  rw [Gateway.area_sub] at a
  have e := (area_divergence (h.toll_run s τ) h.lap_ne r r.length w).mono
    ((h.margin hp).trans (by xpay f.c.y.pos [h.unit]))
  convert (c.sub a).sub e using 1
  abel

theorem inlet_reservoir (e : d.r.part = none) :
    Price (44*b.u) (f.mean (d.toll s τ 2) f.offing w -
      f.tilt • difZ (d.reservoir s τ) w 1) := by
  refine (Span.mean_diff (h.toll_lifts s τ 2) (lifts_divergence (h.charge_run s τ)) f.offing_anc
    (fun _ hz => h.inlet_div s τ e (hz ▸ bay_offing f)) w).sub_trans ?_
  have r := mean_divergence (h.charge_run s τ) h.lap_ne f.offing_anc w
  have eq : Ward.along (pdir 2) (d.charge s τ 2) = fun _ => 0 := by
    rw [h.charge_zero s τ]; exact funext fun _ => difZ_const _ _ _
  rw [eq, Gateway.mean_const, sub_zero] at r
  exact r.mono (by xpay f.c.y.pos [h.unit])

theorem inlet_energy (e : d.r.part = none) :
    Price (44*b.u) (f.area f.foreshore f.offing (d.labor s τ) w - d.energy s τ w) := by
  rw [energy, e]
  exact Span.extend (h.labor_lifts s τ)
    (fun _ hz => (h.labor_aft s τ (Span.inlet f hz) (inlet_aft hz)).mono
      (mul_le_mul_of_nonneg_right (by norm_num) h.site.unit_pos.le)) w

theorem shore_mean (e : d.r.part = none) :
    Price (44*b.u) (f.mean (d.toll s τ 2) f.foreshore w) :=
  Span.mean_price (h.toll_lifts s τ 2) (f.fore_anc f.foreshore_fore)
    (fun _ hz => h.shore_toll s τ e hz 2) w

theorem compatible (e : d.r.part = none) {p} (earn : d.earn p) (hp : p ≤ 42*b.u) :
    Price (p+bonus f) (d.Flow s τ w + f.tilt * difZ (d.J s τ) w 1) := by
  rw [Flow, h.J_dif, ← KC.smul_re, ← KC.add_re, smul_add, store]
  apply Price.re
  have t := h.through s τ w earn hp (.inl e)
    (fun _ hz => Sector.full d.r e (Span.full f hz))
  have i := ((h.shore_mean s τ w e).sub (h.inlet_reservoir s τ w e)).sub (h.inlet_energy s τ w e)
  convert t.add (i.mono (h.margin hp)) using 1
  abel

theorem tilt_drop {x y} (k : Span f x y) :
    Price (leadPrice f) (f.tilt • difZ (f.area x y (d.toll s τ 0)) w 1) := by
  have c := ((h.toll_ripple 0).area k).slow s τ w
  have p (w) := k.area_price (h.toll_lifts s τ 0) (fun _ hz => h.toll_price s τ 0 (k hz)) w
  exact (h.tilt_price.smul (c.price_difZ_disc (fun _ _ => p _) mem_disc_self Price.one)).mono
    (by xpay f.c.y.pos [])

theorem across :
    Price (leadPrice f) (d.energy s τ w -
      (f.mean (d.bare s τ 2) (f.shoal d.r.part) w -
        f.mean (d.bare s τ 2) (f.deep d.r.part) w)) := by
  have k := Span.slab f d.r.part
  have t := h.through s τ w h.base.earn_zero
    (mul_nonneg (by norm_num) h.site.unit_pos.le) (.inr rfl)
    (x := f.shoal d.r.part) (y := f.deep d.r.part)
    (by rw [uIcc_of_le (f.parts_order d.r.part).2.1]; exact Sector.span d.r)
  refine (t.mono (by xpay f.c.y.pos [])).sub_trans ?_
  convert ((h.toll_mean s τ w (k left_mem_uIcc)).sub
    (h.toll_mean s τ w (k right_mem_uIcc))).sub (h.tilt_drop s τ w k) using 1
  abel

theorem wire_far :
    Price (leadPrice f) (f.mean (d.bare s τ 2) f.headland w) := by
  refine Span.mean_price (h.bare_lifts s τ 2) (f.fore_anc f.headland_fore) (fun z hz => ?_) w
  have k : depth z ∈ f.fore := hz ▸ f.headland_fore
  exact (h.bare_aft s τ (f.fore_anc k) (.inl k)
    (hz ▸ f.headland_not_bed) 2).mono (by xpay f.c.y.pos [])

theorem gate_near (e : d.r.part = some .gate) :
    Price (leadPrice f) (f.mean (d.bare s τ 2) f.foreshore w) :=
  Span.mean_price (h.bare_lifts s τ 2) (f.fore_anc f.foreshore_fore)
    (fun _ hz => (h.bare_gate s τ e hz 2).mono (by xpay f.c.y.pos [])) w

theorem jump {a} (e : d.r.part = some a) :
    Price (leadPrice f) (d.Flow s τ w - sign a * (f.mean (d.bare s τ 2) f.center w).re) := by
  rw [Flow, ← KC.smul_re, ← KC.sub_re]
  refine Price.re ((h.across s τ w).sub_trans ?_)
  rw [e]
  cases a
  · rw [sign, one_smul, Gateway.shoal, Gateway.deep, sub_right_comm, sub_self, zero_sub]
    exact (h.wire_far s τ w).neg
    simp
  · rw [sign, neg_smul, one_smul, Gateway.shoal, Gateway.deep, sub_neg_eq_add, sub_add_cancel]
    exact h.gate_near s τ w e
    simp

theorem verdict :
    Verdict d.r b.u (d.metric τ) (d.err τ) (d.V s τ) (d.Flow s τ) (d.J s τ) d.earn where
  formula w := h.formula s τ w
  current := h.principal s τ
  compatible e _ earn hp w := (h.compatible s τ w e earn hp).mono
    ((min_le_right _ _).trans (by gcongr; xpay f.c.y.pos []))
  jump e w := h.jump s τ w e

end Setup
end Draft

/-! ## Instantiation

Although validated through analytic paths, outputs needed by the solver
depend only on the rail value, not on a surrounding path.
-/

namespace Draft
variable (d : Draft b f)

def temp : Temperature f where
  Flow s a := (d.along (fun _ => a)).Flow s 0
  J s a := (d.along (fun _ => a)).J s 0
  V s a := (d.along (fun _ => a)).V s 0

namespace Setup
variable {d} (h : d.Setup) (s τ : K)
include h

theorem temp_V : d.temp.V s (d.a τ) = d.V s τ :=
  (h.V_local (τ := τ) (path := fun _ => d.a τ) (τ' := 0) rfl s).symm

theorem temp_Flow : d.temp.Flow s (d.a τ) = d.Flow s τ := by
  funext w
  rw [Flow, energy, h.labor_local (τ := τ) (path := fun _ => d.a τ) (τ' := 0) rfl]
  rfl

theorem temp_J : d.temp.J s (d.a τ) = d.J s τ := by
  let path : Wave.Rail.Path f := fun _ => d.a τ
  have e : d.a τ = path 0 := rfl
  have c : d.charge s τ = (d.along path).charge s 0 := by
    funext i z
    rw [charge, h.metric_local e]
    rfl
  funext w
  rw [J, store, reservoir, h.toll_local e, c]
  rfl

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]
variable [Logic.Theory] [J.WardTool] [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger] [Studio.BonusTheory]

theorem law : d.temp.Law d.r b.u d.a d.metric d.err d.earn where
  cool_J := by simpa only [h.temp_J] using h.J_cool
  cool_Flow := by simp only [h.temp_Flow]; exact h.energy_cooling.re
  velocity s τ := by rw [h.temp_V]; exact h.velocity_goal s τ
  verdict s τ := by rw [h.temp_V, h.temp_Flow, h.temp_J]; exact h.verdict s τ

end Setup
end Draft

end

section

open ZoomCalc
variable [Request] [Design] [Forecast]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]
variable [Logic.Theory] [J.WardTool] [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger] [Studio.BonusTheory]

theorem provide : Theory where
  existence := by
    intro _ b u f q w r sweep rate
    have v : f.c.Valid := by rw [sweep.compat.chance]; exact sweep.dusk.lawful.chance
    let d : Wave.Rail.Path f → Draft b f := fun a => ⟨u, q, w, r, Window.coat f, a⟩
    let T : Temperature f := {
      Flow := fun s j => (d (fun _ => j)).Flow s 0
      J := fun s j => (d (fun _ => j)).J s 0
      V := fun s j => (d (fun _ => j)).V s 0
    }
    refine ⟨T, ?_⟩
    intro a ha
    have coat : Coat f (Window.coat f) b.c.F75 := by
      rw [← sweep.compat.chance]; exact Window.ready f v
    have h : (d a).Setup := ⟨⟨sweep, rate, coat, ha⟩, Window.plateau f v⟩
    exact h.law

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Ward.Warp.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
