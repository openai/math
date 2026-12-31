module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Pulse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.LayerCharging.Mallet
open Analysis.AsymptoticField Set Filter Skyline ChargingGeometry
open scoped FastPack Topology

-- Successively enlarge the common context (some lemmas use fewer classes).
namespace Reed
variable [Scale]
variable (s : Reed) {x : PlainPt}

/-!
## Safe and late shutters for the ray solver

Turn it on only where it has regular geometry on a suitable interval,
keeping it fully on in the two cases where we'll demand the equation:
day, or late quiet. Verify the glue for near-internal regularity.
-/

def shutter (v : 𝓡) := cstep (2 * v - 1)

theorem dark {v : 𝓡} (h : v < 1 / 2) : shutter v = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr ((lt_div_iff₀' zero_lt_two).mp h).le)

theorem shutter_lit {v : 𝓡} (h : 1 ≤ v) : shutter v = 1 :=
  cstep_one_of_one_le (le_sub_iff_add_le.mpr (by rw [two_mul]; exact add_le_add h h))

theorem smooth : Regular shutter :=
  regular_cstep.after (((RegularOn.const _).mul .id).sub (.const 1))

theorem cheap (v : 𝓡) (h : ‖v‖ ≤ 1) :
    JetBound {z | ‖z‖ ≤ 1} shutter v 1 :=
  (cjet_cstep _).comp_ball ((((JetBound.const 2).mul
    (.id h (fun _ => id))).sub (.const 1)).mono (by trop []))

def hour (x : PlainPt) := 20 * (Frame.t x - calm)
theorem hour_regular : Regular hour :=
  (RegularOn.const _).mul (RegularOn.id.fst.fst.fst.sub (.const _))

variable [Params] [FarApart]

theorem guarded {w : PlainPt → 𝓡} (hw : Regular w) {u : PlainPt → 𝓒}
    (hu : RegularOn u (plain.dom ∩ {x | 0 < w x})) :
    RegularOn (fun x => shutter (w x) • u x) plain.dom := by
  have ni := hw.ni.mono (subset_univ plain.dom)
  refine regularOn_split plain.isOpen.uniqueDiffOn ni ni.continuousOn (half_pos one_pos) ?_ ?_
  · refine (RegularOn.const 0).congr (fun _ h => ?_)
    rw [dark h.2, zero_smul]
  · exact (smooth.after (hw.mono (subset_univ _))).smul hu

variable [Layout] [Selected] [Skyline] [SkylineLaw]

public abbrev wide (q) := wideDay s.b s.i q

omit [FarApart] in
theorem wide_regular : Regular (fun x : PlainPt => s.wide x.2) :=
  (SkylineLaw.wideDay_mask _ _).reg.after RegularOn.id.snd

/-- Guard used to turn on the solver. -/
def mask (x : PlainPt) : 𝓡 :=
  shutter (s.wide x.2) + (1 - shutter (s.wide x.2)) * shutter (hour x)

omit [Params] [FarApart] [Layout] [Selected] [SkylineLaw] in
theorem mask_congr {s' : Reed} {x' : PlainPt}
    (hw : s.wide x.2 = s'.wide x'.2) (ht : Frame.t x = Frame.t x') :
    s.mask x = s'.mask x' := by unfold mask hour; rw [hw, ht]

theorem mask_smul {u : PlainPt → 𝓒}
    (hu : RegularOn u (plain.dom ∩ {x | s.wide x.2 ≠ 0}))
    (ht : RegularOn u (plain.dom ∩ {x | Frame.t x ∈ still})) :
    RegularOn (fun x => s.mask x • u x) plain.dom := by
  unfold mask
  simp only [add_smul, mul_smul]
  refine (guarded (wide_regular s) (hu.mono fun _ h => ⟨h.1, ne_of_gt h.2⟩)).add
    ((((RegularOn.const _).sub (smooth.after s.wide_regular)).mono (subset_univ _)).smul
      (guarded hour_regular (ht.mono (fun x h => ⟨h.1, ?_, (win h.1).2⟩))))
  exact sub_pos.mp (pos_of_mul_pos_right h.2 (by norm_num))

theorem mask_dark (hx : x ∈ plain.dom) (h : ¬ s.OnRay x) :
    ∀ᶠ z in 𝓝 x, s.mask z = 0 := by
  have e : s.wide x.2 = 0 := not_ne_iff.mp fun hz => h (.inl hz)
  have t : Frame.t x ≤ calm := le_of_not_gt fun hz => h (.inr ⟨hz, (win hx).2⟩)
  have ev {f : PlainPt → 𝓡} (hf : Regular f) (hl : f x ≤ 0) :
      ∀ᶠ z in 𝓝 x, f z < 1 / 2 :=
    (hf.continuousOn.continuousAt univ_mem).eventually
      (gt_mem_nhds (hl.trans_lt (half_pos one_pos)))
  filter_upwards [ev s.wide_regular e.le, ev hour_regular
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr t))] with z w t
  rw [mask, dark w, dark t, mul_zero, add_zero]

omit [Params] [FarApart] [Layout] [Selected] [SkylineLaw] in
theorem mask_late {p : SkinPt} (m : Fiber) (ht : 2 / 3 ≤ p.1) :
    ∀ᶠ z in 𝓝 p, s.mask (m.atP z) = 1 := by
  have h : 1 < 20 * (p.1 - calm) := calc
    _ < 20 * (2 / 3 - calm) := by norm_num [calm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (by norm_num)
  filter_upwards [(continuousAt_const.mul (continuousAt_fst.sub continuousAt_const)).eventually
    (lt_mem_nhds h)] with z hz
  have a : 1 < hour (m.atP z) := hz
  rw [mask, shutter_lit a.le, mul_one, add_sub_cancel]

omit [FarApart] in
theorem mask_lit {p : SkinPt} (m : Fiber) (l : s.Live (m.atP p)) :
    ∀ᶠ z in 𝓝 p, s.mask (m.atP z) = 1 := by
  rcases l with d | t
  · refine Eventually.of_forall fun z => ?_
    have w : s.wide (m.atP z).2 = 1 := SkylineLaw.day_wide m.hq d
    rw [mask, shutter_lit w.ge, sub_self, zero_mul, add_zero]
  exact s.mask_late m t

theorem mask_jet [MovingLoop] {slow r} (hx : x ∈ plain.dom) (hr : 1 ≤ r) :
    JetBound (plainCap slow r x) s.mask x 1 := by
  have wide0 := SkylineLaw.wideDay_mask s.b s.i
  have a := ((wide0.cjet x.2).mono (wide0.norm_le _)).comp
    (plainCap_q_map (slow := slow) (x := x) hr)
  have t : JetBound (plainCap slow r x) Frame.t x 1 :=
    ((PositiveOrderJetBound.refl _ (zero_mem_plainCap hr)).fst.fst.fst.mono
      (fun _ h => le_trans h (inv_le_one_of_one_le₀ (tempo_one_le hx.1.1.1)))).cjet
        (hours.norm_le hx.1.1.1)
  have b : JetBound _ hour x 1 :=
    ((JetBound.const 20).mul (t.sub (.const calm))).mono (by unfold calm; trop [])
  have d := (cheap _ a.norm).comp_ball (f := fun y : PlainPt => s.wide y.2) a
  have e := (cheap _ b.norm).comp_ball b
  exact (d.add (((JetBound.const 1).sub d).mul e)).mono (by simp)

/-!
## Ray solver, horizontal view

On the two open patches of activation, view the solver as taking
a restricted horizontal strip as input. Transfer scalar properties
such as linearity, periodicity and reality.
-/

/-- Either all times on a wide speed, or quiet at any speed. -/
inductive Panel
  | full
  | quiet

namespace Panel

def times : Panel → Set 𝓡
  | .full => hours.dom
  | .quiet => hours.dom ∩ still

def admits : Panel → 𝓡 → Prop
  | .full, q => s.wide q ≠ 0
  | .quiet, _ => True

omit [Layout] [Selected] [Skyline] [SkylineLaw] in
theorem band (i) : TimeBand (times i) := by
  cases i
  · exact hours_band
  · exact hours_band.still

omit [Layout] [Selected] [Skyline] [SkylineLaw] in
theorem sub (i) : times i ⊆ hours.dom := by
  cases i
  · exact subset_rfl
  · exact inter_subset_left

theorem safe (i : Panel) {q} (hq : q ∈ qBand.dom) (ha : i.admits s q) :
    SafeOn i.times (s.v q) := by
  cases i
  · exact .inl (SkylineLaw.wideDay_safe hq ha)
  · exact .inr inter_subset_right

omit [Layout] [Selected] [SkylineLaw] in
theorem onRay (i : Panel) (ht : Frame.t x ∈ i.times) (ha : i.admits s x.2) :
    s.OnRay x := by
  cases i
  · exact .inl ha
  · exact .inr ht.2

end Panel

omit [Layout] [Selected] [SkylineLaw] in
theorem cover (hx : x ∈ plain.dom) (h : s.OnRay x) :
    ∃ i : Panel, Frame.t x ∈ i.times ∧ i.admits s x.2 := by
  rcases h with d | t
  · exact ⟨.full, hx.1.1.1, d⟩
  exact ⟨.quiet, ⟨hx.1.1.1, t⟩, trivial⟩

variable [MovingLoop] [Ray]

/-- Fiberwise solve and masked version (unbundled). -/
def raw (f : Plain) (x : PlainPt) : 𝓒 :=
  Ray.solve (s.v x.2) (fun p => f ((p, x.1.2), x.2)) (point x)

def paint (f : Plain) (x : PlainPt) := s.mask x • s.raw f x

section

namespace Panel

variable (i : Panel) {m : Fiber} {p : SkinPt}

omit [MovingLoop] [Ray] [Layout] [Selected] [Skyline] [SkylineLaw] in
theorem sky : strip i.times ⊆ skin.dom :=
  fun _ h => ⟨i.sub h.1, trivial⟩

omit [MovingLoop] [Ray] [Layout] [Selected] [Skyline] [SkylineLaw] in
theorem reg (f : Skin) : RegularOn f (strip i.times) :=
  f.reg.mono i.sky

theorem green (a : i.admits s m.q) :
    Green i.times (Ray.P (s.v m.q)) (Ray.solve (s.v m.q)) :=
  Ray.solver.green i.band (i.safe s m.hq a)

theorem linear (a : i.admits s m.q) (hp : p ∈ strip i.times) :
    ∃ L : Skin →L[𝓒] 𝓒, ∀ f : Skin, Ray.solve (s.v m.q) f p = L f := by
  have g := i.green s a
  let T : Skin →ₗ[𝓒] 𝓒 :=
    { toFun := fun f => Ray.solve (s.v m.q) f p
      map_add' := fun f h => g.add (i.reg f) (i.reg h) hp
      map_smul' := fun c f => g.smul c (i.reg f) hp }
  exact ⟨T.mkContinuous 1 (fun f =>
    (g.bound (i.reg f) (fun _ _ => f.norm_apply_le _) _ hp).trans_eq (one_mul _).symm),
    fun _ => rfl⟩

end Panel

variable {p : SkinPt} (m : Fiber)

omit [MovingLoop] [Ray] in
theorem masked (hp : p ∈ skin.dom) :
    s.mask (m.atP p) = 0 ∨ ∃ i : Panel, p ∈ strip i.times ∧ i.admits s m.q := by
  by_cases h : s.OnRay (m.atP p)
  · obtain ⟨i, t, a⟩ := s.cover (m.mem hp) h
    exact .inr ⟨i, ⟨t, trivial⟩, a⟩
  exact .inl (s.mask_dark (m.mem hp) h).self_of_nhds

theorem formula (hp : p ∈ skin.dom) (f : Plain) :
    s.paint f (m.atP p) = s.mask (m.atP p) • Ray.solve (s.v m.q) (m.crop f) p := by
  unfold paint
  rcases s.masked m hp with z | ⟨i, t, a⟩
  · rw [z, zero_smul, zero_smul]
  exact congrArg (_ • ·) ((i.green s a).congr (i.reg (m.crop f))
    (fun _ h => m.crop_apply f (i.sky h)) t).symm

/-- At each point the masked solver is continuous linear on fields,
even though we only assemble it into a field on better inputs. -/
theorem paint_linear (hp : p ∈ skin.dom) :
    ∃ L : Plain →L[𝓒] 𝓒, ∀ f, s.paint f (m.atP p) = L f := by
  simp only [formula _ _ hp]
  rcases s.masked m hp with z | ⟨i, t, a⟩
  · exact ⟨0, fun _ => by rw [z, zero_smul]; rfl⟩
  obtain ⟨L, hL⟩ := i.linear s a t
  exact ⟨s.mask (m.atP p) • L.comp m.crop, fun f => congrArg (_ • ·) (hL _)⟩

theorem paint_star (hp : p ∈ skin.dom) (f : Plain) :
    s.paint (star f) (m.atP p) = star (s.paint f (m.atP p)) := by
  rw [formula _ _ hp, formula _ _ hp, m.crop_star, star_smul]
  rcases s.masked m hp with z | ⟨i, t, a⟩
  · rw [z, star_zero, zero_smul, zero_smul]
  exact congrArg (_ • ·) ((i.green s a).conj (i.reg (m.crop f)) t)

theorem paint_period (hp : p ∈ skin.dom) {f : Plain} (hf : Function.Periodic f Frame.ez) :
    s.paint f (m.atP p + Frame.ez) = s.paint f (m.atP p) := by
  have e : m.atP p + Frame.ez = m.atP (p + (0, 1)) :=
    Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
  have t : (p + (0, 1)).1 = p.1 := add_zero _
  have p' : p + (0, 1) ∈ skin.dom := ⟨by rw [t]; exact hp.1, trivial⟩
  have k : s.mask (m.atP (p + (0, 1))) = s.mask (m.atP p) := s.mask_congr rfl t
  rw [e, formula _ _ p', formula _ _ hp, k]
  rcases s.masked m hp with z | ⟨i, u, a⟩
  · rw [z, zero_smul, zero_smul]
  exact congrArg (_ • ·) ((i.green s a).period (i.reg _) (fun _ _ => m.period hf _) _ u)

end

/-!
## Ray solver on mixed symbol classes

Apply the solver to the arclength derivative of an input flux.
First lift on the two open patches; then use masks.
A single Ray operator works on either patch or both; these are two
ways to justify the same formula, no partition of unity needed.
Regroup variables so both passive parameters are in the second
slot for Ray.solver (with "braid" and its inverse "comb").
-/

section

abbrev Z := 𝓡 × 𝓡
abbrev Y := SkinPt × Z

def cells (i : Panel) : Set Z :=
  yBand.dom ×ˢ (qBand.dom ∩ {q | i.admits s q})

omit [FarApart] [MovingLoop] [Ray] in
theorem cells_open (i) : IsOpen (s.cells i) := by
  refine yBand.isOpen_dom.prod (qBand.isOpen_dom.inter ?_)
  cases i
  · exact isOpen_ne_fun
      (continuousOn_univ.mp (SkylineLaw.wideDay_mask _ _).reg.continuousOn)
      continuous_const
  exact isOpen_univ

def speed (z : Z) := s.v z.2

omit [MovingLoop] [Ray] in
theorem cells_safe (i : Panel) :
    ∀ z ∈ s.cells i, SafeOn i.times (s.speed z) :=
  fun _ h => i.safe s h.2.1 h.2.2

omit [FarApart] [MovingLoop] [Ray] in
theorem speed_reg (i : Panel) : RegularOn s.speed (s.cells i) :=
  s.vp.reg.comp RegularOn.id.snd fun _ h => h.2.1

def braid (x : PlainPt) : Y := (x.1.1, (x.1.2, x.2))
def comb (y : Y) : PlainPt := ((y.1, y.2.1), y.2.2)

abbrev patch (i : Panel) := strip i.times ×ˢ s.cells i

omit [MovingLoop] [Ray] [Layout] [Selected] [SkylineLaw] in
theorem comb_maps (i) : MapsTo comb (s.patch i) plain.dom :=
  fun _ h => ⟨⟨⟨Panel.sub i h.1.1, trivial⟩, h.2.1⟩, h.2.2.1⟩

omit [MovingLoop] [Ray] [Layout] [Selected] [SkylineLaw] in
theorem comb_reg (i) (f : Plain) : RegularOn (fun y => f (comb y)) (s.patch i) :=
  f.reg.comp ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd) (s.comb_maps i)

theorem raw_reg (f : Plain) (i : Panel) {D} (hm : MapsTo braid D (s.patch i)) :
    RegularOn (s.raw f) D :=
  (Ray.solver.reg i.band (s.cells_open i)
    (s.cells_safe i) (s.speed_reg i) (s.comb_reg i f)).comp
      (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd)) hm

theorem paint_reg (f) : RegularOn (s.paint f) plain.dom :=
  s.mask_smul
    (s.raw_reg f .full (fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩))
    (s.raw_reg f .quiet (fun _ h =>
      ⟨⟨⟨h.1.1.1.1, h.2⟩, trivial⟩, h.1.1.2, h.1.2, trivial⟩))

variable [MovingLoop.Wind] [MovingLoop.Room]

omit [Ray] [Layout] [Selected] [SkylineLaw] in
theorem stride_rule (H : Plain) (i) :
    ∀ y ∈ s.patch i,
      stride H (comb y) =
        0 + (MovingLoop.g y.1)⁻¹ • dirDerivWithin univ ((0, 1), 0) (fun z => H (comb z)) y := by
  intro y hy
  have hx := s.comb_maps i hy
  rw [zero_add, stride_apply, TrigonometricField.mul_apply, invG_apply hx, TrigonometricField.dz,
    TrigonometricField.pd_apply _ _ hx, Algebra.smul_def]
  refine congrArg (_ * ·) ?_
  let L : Y →L[𝓡] PlainPt := (ContinuousLinearEquiv.prodAssoc ..).symm.toContinuousLinearMap
  exact ((H.reg.regAt (plain.isOpen.mem_nhds hx)).cdr.cds_comp_clm
    (x := y) L [((0, 1), 0)]).symm

variable {slow : Bool} {r : ℝ}

abbrev tests (r : ℝ) : Set Z :=
  yBand.tile.cap ×ˢ {q | ‖q‖ ≤ r⁻¹}

omit [Params] [FarApart] [Layout] [Selected] [Skyline] [SkylineLaw]
  [MovingLoop] [Ray] [MovingLoop.Wind] [MovingLoop.Room] in
theorem tests_zero (hr : 1 ≤ r) : (0 : Z) ∈ tests r :=
  ⟨yBand.tile.zero_mem_cap, norm_zero.trans_le (inv_nonneg_of_nonneg (zero_le_one.trans hr))⟩

omit [FarApart] [MovingLoop] [Ray] [MovingLoop.Wind] [MovingLoop.Room] in
theorem speed_jet (hr : 1 ≤ r) (i) {z} (hz : z ∈ s.cells i) :
    JetBound (tests r) s.speed z (max 1 ‖s.speed z‖) :=
  ((SkylineLaw.lab_cjet _ _ hz.2.1).comp
    (positiveOrderJetBound_snd (norm_zero.trans_le zero_le_one)
      (fun _ h => le_trans h.2 (inv_le_one_of_one_le₀ hr)))).mono (le_max_right ..)

omit [Params] [FarApart] [Layout] [Selected] [Skyline]
  [SkylineLaw] [Ray] [MovingLoop.Wind] [MovingLoop.Room] in
theorem braid_j (hr : 1 ≤ r) :
    PositiveOrderJetBound (plainCap slow r x) braid x (test slow (point x) ×ˢ tests r) := by
  rw [test_eq_horizCap]
  have j := PositiveOrderJetBound.refl x (zero_mem_plainCap (slow := slow) (x := x) hr)
  exact j.fst.fst.prod (j.fst.snd.prod j.snd)

omit [Params] [FarApart] [Layout] [Selected] [Skyline]
  [SkylineLaw] [Ray] [MovingLoop.Wind] [MovingLoop.Room] in
theorem comb_j (hr : 1 ≤ r) (y : Y) :
    PositiveOrderJetBound (test slow y.1 ×ˢ tests r) comb y (plainCap slow r (comb y)) := by
  rw [test_eq_horizCap]
  have z : (0 : Y) ∈ horizCap slow y.1 ×ˢ tests r :=
    ⟨(zero_mem_plainCap (x := comb y) (slow := slow) hr).1.1, tests_zero hr⟩
  have j := PositiveOrderJetBound.refl y z
  exact (j.fst.prod j.snd.fst).prod j.snd.snd

variable [ReadySlot]

/-- Weight for solver output at expense `A`. -/
public abbrev fee (x : PlainPt) (A : ℝ) := A * ‖s.G x‖
/-- Speed factor: solver can handle a larger input with this factor. -/
public abbrev boost (x : PlainPt) := max 1 ‖s.P x‖
/-- Weight for solver input flux. -/
public abbrev cost (x : PlainPt) (A : ℝ) := s.fee x A * s.boost x

/-- Pointwise cost estimate; on clear fields upgrades to jets. -/
@[expose] public def Fits (A : ℝ) (H : Plain) : Prop :=
  ∀ x ∈ plain.dom, ‖H x‖ ≤ s.cost x A

variable {A : ℝ} {H : Plain}

theorem to_jet (hr : 1 ≤ r) (hx : x ∈ plain.dom)
    (h : Clear slow r H) (cost : s.Fits A H) :
    JetBound (plainCap slow r x) H x (s.cost x A) :=
  h.jet hr hx fun _ hy n => (cost _ hy).trans_eq (by
    unfold Reed.cost boost fee
    rw [s.G_near hr hx hy n, s.P_near hr hx hy n])

theorem fees (i) {y} (hy : y ∈ s.patch i) :
    s.fee (comb y) A = A * ‖Ray.J (s.speed y.2) y.1‖ ∧
    s.boost (comb y) = max 1 ‖Ray.P (s.speed y.2) y.1‖ := by
  have hx := s.comb_maps i hy
  obtain ⟨e, d⟩ := s.ray hx (Panel.onRay s i hy.1.1 hy.2.2.2)
  unfold fee boost
  rw [← s.J_norm hx, d, e, norm_algebraMap', norm_algebraMap']
  exact ⟨rfl, rfl⟩

theorem fibers_jet (hr : 1 ≤ r) (h : Clear slow r H) (cost : s.Fits A H) (ha : 0 ≤ A)
    (i : Panel) {z} (hz : z ∈ s.cells i) :
    ∀ p ∈ strip i.times,
      JetBound (test slow p ×ˢ tests r)
        (fibers Ray.solve s.speed (fun y => stride H (comb y)))
        (p, z) (A * ‖Ray.J (s.speed z) p‖) := by
  refine Ray.solver.jet i.band (s.cells_open i)
    (s.cells_safe i) (s.speed_reg i) (.const 0) (s.comb_reg i H) (s.stride_rule H i)
    hz (tests_zero hr) (s.speed_jet hr i hz) (.inr rfl)
    (fun _ _ => (JetBound.const 0).mono
      (norm_zero.trans_le (mul_nonneg ha (norm_nonneg _)))) ?_
  intro p hp
  have hy : (p, z) ∈ s.patch i := ⟨hp, hz⟩
  have j := (s.to_jet hr (s.comb_maps i hy) h cost).comp (f := comb) (comb_j hr (p, z))
  obtain ⟨e, d⟩ := s.fees (A := A) i hy
  unfold Reed.cost at j
  rwa [e, d] at j

theorem raw_jet (hr : 1 ≤ r) (h : Clear slow r H) (cost : s.Fits A H) (ha : 0 ≤ A)
    (hx : x ∈ plain.dom) (l : s.OnRay x) :
    JetBound (plainCap slow r x) (s.raw (stride H)) x (s.fee x A) := by
  obtain ⟨i, t, a⟩ := s.cover hx l
  have y : braid x ∈ s.patch i := ⟨⟨t, trivial⟩, hx.1.2, hx.2, a⟩
  change JetBound _ _ _ (s.fee (comb (braid x)) A)
  rw [(s.fees i y).1]
  exact (s.fibers_jet hr h cost ha i y.2 _ y.1).comp (f := braid) (braid_j hr)

theorem paint_jet (hr : 1 ≤ r) (h : Clear slow r H) (cost : s.Fits A H) (ha : 0 ≤ A)
    (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) (s.paint (stride H)) x (s.fee x A) := by
  by_cases l : s.OnRay x
  · exact ((s.mask_jet hx hr).smul (s.raw_jet hr h cost ha hx l)).mono (one_mul _).le
  exact ((JetBound.const 0).mono (norm_zero.trans_le (mul_nonneg ha (norm_nonneg _)))).congr
    ((s.mask_dark hx l).mono fun z hz => by rw [paint, hz, zero_smul])

/-- Coarse bound via the weighted estimate; for field assembly. -/
theorem paint_uniform (hr : 1 ≤ r) (h : Clear slow r H) (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) (s.paint (stride H)) x (‖H‖ * scalePowerNorm 4) := by
  have ha : 0 ≤ ‖H‖ * scalePowerNorm 4 := by trop []
  refine (s.paint_jet hr h ?_ ha hx).mono (mul_le_of_le_one_right ha (s.G_le hx))
  intro y hy
  refine (H.norm_apply_le y).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg ha (norm_nonneg _))
    (le_max_left ..))
  trop [s.G_lower hy]

end

variable [MovingLoop.Wind] [MovingLoop.Room] [ReadySlot]

/-!
## Felt: masked horizontal solver

From a flux on a plain strip, solve for its stride as input
to the geodesic continuity operator. Solve where needed; the masked
extension elsewhere maintains estimates including in passive variables.
-/

/-- The masked flux-to-solution operator. -/
public def felt (H : Plain) : Plain :=
  TrigonometricField.build plain fun x => cre (s.paint (stride H) x)

variable {slow : Bool} {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ ‖Bc‖) {H K : Plain}
include hr hr'

theorem properties (h : Clear slow r H) :
    plain.Fits (fun x => cre (s.paint (stride H) x)) ∧ Clear slow r (s.felt H) :=
  build_plain (s.paint_reg _).cre
    (fun _ hx => congrArg cre (s.paint_period (Fiber.here hx) hx.1.1 (h.stride hr).period))
    (fun _ hx => (s.paint_uniform hr h hx).cre) hr hr'

public theorem felt_clear (h : Clear slow r H) : Clear slow r (s.felt H) :=
  (s.properties hr hr' h).2

theorem felt_apply (h : Clear slow r H) (hx : x ∈ plain.dom) :
    s.felt H x = s.paint (stride H) x :=
  (TrigonometricField.build_apply (s.properties hr hr' h).1 hx).trans (by
    have a := (s.paint_star (Fiber.here hx) hx.1.1 (stride H)).symm
    rw [(h.stride hr).real] at a
    exact cext (cre_ofReal _) ((cim_ofReal _).trans (star_eq_iff.mp a).symm))

public theorem felt_bound (h : Clear slow r H) {A} (cost : s.Fits A H) (ha : 0 ≤ A)
    (hx : x ∈ plain.dom) :
    ‖s.felt H x‖ ≤ s.fee x A := by
  rw [s.felt_apply hr hr' h hx]
  exact (s.paint_jet hr h cost ha hx).norm

public theorem felt_sub (h : Clear slow r H) (k : Clear slow r K) :
    s.felt (H - K) = s.felt H - s.felt K := by
  ext x hx
  obtain ⟨L, hL⟩ := s.paint_linear (Fiber.here hx) hx.1.1
  change ∀ f, s.paint f x = L f at hL
  rw [TrigonometricField.sub_apply, s.felt_apply hr hr' (h.sub k) hx, s.felt_apply hr hr' h hx,
    s.felt_apply hr hr' k hx, hL, hL, hL, map_sub, map_sub]

public theorem felt_disc {H : 𝓡 → Plain} (d : Disc H)
    (h : ∀ z, ‖z‖ < 1 → Clear slow r (H z)) : Disc (fun z => s.felt (H z)) := by
  refine TrigonometricField.disc_iff.mpr fun x hx => ?_
  obtain ⟨L, hL⟩ := s.paint_linear (Fiber.here hx) hx.1.1
  refine (d.map ((L.comp stride).restrictScalars 𝓡)).congr fun z hz => ?_
  exact ((s.felt_apply hr hr' (h z hz) hx).trans (hL _)).symm

public theorem felt_congr {s' : Reed} {slow' r'} {m m' : Fiber}
    (v : s.v m.q = s'.v m'.q) (w : s.wide m.q = s'.wide m'.q)
    (h₁ : 1 ≤ r') (h₂ : r' ≤ ‖Bc‖)
    (h : Clear slow r H) (k : Clear slow' r' K) (e : m.crop H = m'.crop K) :
    m.crop (s.felt H) = m'.crop (s'.felt K) := by
  ext p hp
  rw [m.crop_apply _ hp, m'.crop_apply _ hp, s.felt_apply hr hr' h (m.mem hp),
    s'.felt_apply h₁ h₂ k (m'.mem hp)]
  have mask_eq : s.mask (m.atP p) = s'.mask (m'.atP p) := s.mask_congr w rfl
  rw [formula _ _ hp, formula _ _ hp, mask_eq, v, m.crop_stride, m'.crop_stride, e]

theorem seen (h : Clear slow r H) (m : Fiber) {p} (hp : p ∈ skin.dom)
    (k : s.mask (m.atP p) = 1) :
    m.crop (s.felt H) p = Ray.solve (s.v m.q) (m.crop (stride H)) p := by
  rw [m.crop_apply _ hp, s.felt_apply hr hr' h (m.mem hp), formula _ _ hp, k, one_smul]

public theorem felt_fill (h : Clear slow r H) (m : Fiber) :
    fill (m.crop (s.felt H)) anchor = 0 := by
  have a : Panel.quiet.admits s m.q := trivial
  rw [fill_apply _ anchor_mem]
  let F := m.crop (stride H)
  have per : ChargingGeometry.Period Panel.quiet.times F :=
    fun _ _ => m.period (h.stride hr).period _
  have z t (ht : t ∈ Panel.quiet.times) : ChargingGeometry.mass F t = 0 := by
    refine (fill_apply F ht.1).symm.trans ?_
    rw [show F = stride (m.crop H) from m.crop_stride H, fill_stride (m.period h.period)]
    rfl
  refine Eq.trans ?_ ((Panel.quiet.green s a).mass_zero (Panel.quiet.reg F)
    per z anchor Panel.quiet.band.anchor)
  exact intervalIntegral_congr fun _ _ => congrArg (_ • ·)
    (s.seen hr hr' h m ⟨anchor_mem, trivial⟩
      (s.mask_late m anchor_late).self_of_nhds)

/-- Exact as a solver where live. -/
public theorem felt_eq (h : Clear slow r H) (hx : x ∈ plain.dom) (l : s.Live x) :
    lhs (s.felt H) (s.P * s.felt H) x = stride H x := by
  let m := Fiber.here hx
  have u := s.onRay hx l
  obtain ⟨i, t, a⟩ := s.cover hx u
  have p : x.1.1 ∈ strip i.times := ⟨t, trivial⟩
  have op : IsOpen (strip i.times) := i.band.isOpen.prod isOpen_univ
  let f := Ray.solve (s.v m.q) (m.crop (stride H))
  have e : (m.crop (s.felt H) : Sheet) =ᶠ[𝓝 x.1.1] f := by
    filter_upwards [op.eventually_mem p, s.mask_lit m l] with z hz wz
    exact s.seen hr hr' h m (i.sky hz) wz
  have k : (m.crop (s.P * s.felt H) : Sheet) =ᶠ[𝓝 x.1.1]
      fun z => Ray.P (s.v m.q) z • f z := by
    rw [m.crop_mul]
    filter_upwards [(s.germ m hx.1.1 u).1, e] with z hz wz
    rw [TrigonometricField.mul_apply, hz, wz, Algebra.smul_def]
  exact (fiber_lhs m hx.1.1 e k).trans (((i.green s (m := m) a).eqn (i.reg _) p).trans
    (m.crop_apply _ hx.1.1))

end Reed
end HarmonicTransfer.LayerCharging.Mallet

end

end OAI.MathematicalPhysics.NavierStokes
