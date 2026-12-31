module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer.Token
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ax
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Commissioning the stationary data

Polishing (repair of a nearly-vacuum stationary germ) and codec for GA,
finishing the procedures at year boundaries (see `Trainer.Token`).
ADS D, junction anchor data.

When storing a reusable GA, start from a vacuum germ in the zoom field;
take a continuous representative, project to the exact symmetries,
then filter, using the widths so this still models and is tame. This gives
room for real tests of the value and residual on a level set window; it
suffices to use points in a bounded region of the zero time slice.

Conversely test for fields that come from such a filtering and satisfy
these tests (including a value bound *before* filtering). Re-reading the
filtered field into a zoom, we get regularity first by the filtering,
then read through the curvature. This recovers precisely what we need
to be able to polish and get a vacuum GA.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Ultra T.Glide Filter Set
open Anchor (Rack Close)
open scoped Matrix

/-!
## Polish in Cartesian space

We polish in pilot coordinates. After globalizing the difference to the pilot
we use the polishing conclusion of the reset theorem.
-/

variable [Request] [Design] [Forecast]
namespace Polish
variable [ResetKit] [ResetTheory] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory] [AxK.Theory] [EE.Theory] [D.Geo.Locate]

omit [TransferTheory] [FilterTheory] [AxK.Theory] [EE.Theory] [D.Geo.Locate] in
/-- Local form, allowing narrower widths. -/
private theorem restore [Zoom] {s : Stage} {G : Rest} {h : Metric} {a v δ : ℝ}
    (t : s.Trains G a) (ha : 0 < a) (b : 3 * a ≤ s.fy s.geom) (hv : 3 * a < v) (band : v ≤ s.bandN)
    (ad : Adapted a (sleeve a) h) (r : Rig a h)
    (c : Close (sleeve a) (Reset.tiny s) h G.g)
    (vac : ∀ y ∈ sleeve v, Price δ (residual G.lam h y)) :
    ∃ g, Global v g ∧ (∀ y ∈ sleeve v, residual G.lam g y = 0) ∧
      Close (sleeve v) (δ - Reset.toll s) g h := by
  let f := G.g + (h - G.g) ∘ clip (2 * a)
  have l : a < 2 * a := by linarith
  have w : a ≤ 3 * a := by linarith
  have u := trains_global t
  have af : Global (3 * a) f :=
    (u.mono w).add ((globalize ha.le l (ad.sub (u.adapted.restrict (subset_univ _)))
      (r.sub (u.rig _))).mono (by linarith))
  have e : EqOn f h (sleeve v) := by
    intro y hy
    rw [show f y = G.g y + (h - G.g) (clip _ y) from rfl,
      clip_id (sleeve_sub (by linarith) hy), Pi.sub_apply, add_sub_cancel]
  have cl : Price (Reset.tiny s) (f - G.g) := by
    unfold f
    rw [add_sub_cancel_left]
    exact fun y => c _ (clip_mem l y)
  have rv : ∀ y ∈ sleeve v, Price δ (residual G.lam f y) := by
    intro y hy
    rw [residual_congr (af.adapted.atZ trivial) ((sleeve_eventually hy).mono fun _ hz => e hz)]
    exact vac _ hy
  obtain ⟨g, sg, st, sr, k, j⟩ := ResetTheory.polish (trains_mono t w) (by linarith)
    b hv band af.symm af.still af.rev af.uniform cl rv
  refine ⟨g, ⟨⟨k.lifts, fun y _ => k.hol y⟩, sg, st, sr⟩,
    fun _ hy => sub_eq_zero.mpr (j _ hy).1, ?_⟩
  intro y hy; rw [← e hy]; exact (j _ hy).2

theorem theory : PolishTheory where
  polish {_ b h} hb k := by
    obtain ⟨G, t, lam, e⟩ := Naked.train hb
    have p := b.p.weight_pos
    let w := polishIn b.p
    let a := 6 * w
    let v := 20 * w
    have hi : 3 * b.ε ≤ w := by unfold w; eprice [p, hb.width]
    have hw : 0 < w := by linarith [hb.pos]
    have ha : w ≤ a := by unfold a; linarith
    have hv : 3 * a < v := by unfold a v; linarith
    have av : a ≤ v := by linarith
    have d := (Naked.depot hb).mono (show b.ε ≤ w by linarith)
    let f := b.importMetric Mask.identity h
    have r : Rig a f := (d.into_rig ⟨k.symm, k.toric, k.rev⟩).mono ha
    have ad : Adapted a (sleeve a) f :=
      ((cargo_adapted (show 0 ≤ 2 * w by linarith) (sleeve_wide _) k.rate.toAdapted
        d.via_rate d.via_into).mono (by unfold a; linarith)).restrict (sleeve_sub ha)
    have c : Close (sleeve a) (b.p.fy b.p.cost) f G.g := by
      intro y hy
      have hy' := sleeve_sub ha hy
      rw [← e (sleeve_sub hi hy')]
      exact (d.sub_price_in hy' (k.close _ (d.via_into hy'))).mono (by unfold w; eprice [p])
    have m {y} (hy : y ∈ sleeve v) : Robust (f y) :=
      (trains_robust t y).stable ((c _ (sleeve_sub av hy)).high (by eprice [p]))
    let δ := b.p.fy (b.p.v 234.38)
    have vac : ∀ y ∈ sleeve v, Price δ (residual G.lam f y) := by
      intro y hy
      have hy' := sleeve_sub (ha.trans av) hy
      have hx := d.via_into hy'
      change Price _ (residual _ (cargo _ _ _) _)
      rw [lam, cargo_residual d.len (k.rate.atZ hx) ((d.zone_eventually hx).mono k.symm)
        (d.via_rate.atZ hy') (m hy).det.ne_zero]
      unfold twist residual
      have j := d.via_rate.price_jac hy'
      unfold w at j
      unfold δ
      ezprice [p, j, k.residual _ hx]
    obtain ⟨g, Gg, vg, cg⟩ := restore (trains_mono t (hi.trans ha)) (hw.trans_le ha)
      (show _ ≤ b.p.fy b.p.geom by unfold a w; eprice [p]) hv
      (show _ ≤ b.p.bandN by unfold v w; eprice [p]) ad r c vac
    change Close _ (δ - b.p.fy (b.p.v 40)) _ _ at cg
    have mg {y} (hy : y ∈ sleeve v) : Robust (g y) :=
      (m hy).stable ((cg _ hy).high (by unfold δ; eprice [p]))
    have dv := d.mono (ha.trans av)
    obtain ⟨cart, eq, rate, _⟩ := dv.deliver (Gg.rig _)
      (Gg.adapted.restrict (subset_univ _)) (fun _ hy => (mg hy).price) le_rfl
    rw [lam] at vg
    have bound : 107 * v ≤ polishOut b.p := by
      change 107 * (20 * w) ≤ Anchor.toll * w
      unfold Anchor.toll; linarith
    have l : v ≤ polishOut b.p := by linarith
    have sub : b.Z (polishOut b.p) ⊆ b.Z v := fun _ hx => High.mono hx l
    refine ⟨cart, (dv.mono l).patch ((rate.mono (by linarith)).restrict sub)
      (eq.mono (sleeve_sub l)) (Gg.rig _)
      (fun _ hy => (mg (sleeve_sub l hy)).det.ne_zero) (fun _ hy => vg _ (sleeve_sub l hy)), ?_⟩
    intro x hx
    exact (dv.close_out (fun _ hy => by rw [eq hy]; exact cg _ hy) x (sub hx)).mono
      (by unfold v w δ; eprice [p])

end Polish

end
end

noncomputable section

section
namespace Coding

open ZoomCalc Ultra T.Glide Filter Set
open Anchor (ceiling)
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Real-side raw token -/

structure Invariant (f : Fiber) : Prop where
  symm (x) : (f x).IsSymm
  toric (x) : Ax.ToricAt f x
  rev (x) : Ax.ReversibleAt f x

lemma average_invariant {f : Fiber} (h : Continuous f) :
    Invariant (Ax.stationaryAverage f) :=
  ⟨Ax.sym_stationaryAverage, Ax.toric_stationaryAverage h, Ax.rev_stationaryAverage⟩

lemma period_D {f : V 4 → ℝ} {v} (h : Function.Periodic f v) (i : Fin 4) :
    Function.Periodic (Cal.D i f) v := by
  intro x
  change fderiv ℝ f _ _ = fderiv ℝ f _ _
  rw [← fderiv_comp_add_right, funext h]

lemma ricci_freeze {f : Fiber} (h : Invariant f) (t : ℝ) (x) :
    EE.Spot.ricci f (Ax.shiftT t x) = EE.Spot.ricci f x := by
  have p : Function.Periodic f (t • Ax.dt) := fun y => by
    rw [← Ax.shiftT_eq_add_smul]; exact (h.toric _).time t
  have q i j := p.comp (fun B => B i j)
  rw [Ax.shiftT_eq_add_smul]
  unfold EE.Spot.ricci
  rw [p x]
  refine congrArg₂ _ ?_ ?_
  · ext; exact period_D (q _ _) _ _
  · ext; exact period_D (period_D (q _ _) _) _ _

variable [Request] [Design] [Forecast]

abbrev window (m : Menu) : ℝ := 10 * (m.v 242 : ℝ)⁻¹

abbrev smooth (m : Menu) : ℝ := 10 * (m.v 241.2 : ℝ)⁻¹

abbrev tol (m : Menu) : ℝ := 1.71 * (m.v 230 : ℝ)

abbrev err (m : Menu) : ℝ := m.v 234.4

def size (p : Menu → ℝ) (r : Mirror) := r.f ^ (-p r.m)

def σ (r : Mirror) : V 4 := fun _ => size smooth r

def gloss (r : Mirror) (c : Fiber) : Fiber := filterRaw r.f (σ r) c

def target (r : Mirror) (x : V 4) : Prop :=
  x 0 = 0 ∧ ‖x‖ ≤ r.f ∧ ‖r.ann.level x‖ ≤ size window r

structure Check (r : Mirror) (c f : Fiber) (x : V 4) : Prop where
  primitive : ‖c x‖ ≤ size (-smooth) r
  diff : ‖f x - r.ann.gCart x‖ ≤ size tol r
  ricci : ‖EE.Spot.ricci f x - r.lam • f x‖ ≤ size err r

def Test (r : Mirror) (f : Fiber) : Prop :=
  ∃ c : Fiber, Continuous c ∧ Invariant c ∧ f = gloss r c ∧
    ∀ x, target r x → Check r c f x

lemma gloss_invariant [FilterTheory] {c : Fiber} (hc : Continuous c) (k : Invariant c)
    (r : Mirror) : Invariant (gloss r c) where
  symm := Ax.filterRaw_symm _ _ hc k.symm
  rev := Ax.filterRaw_rev _ _ hc k.rev
  toric x :=
    ⟨fun t => Ax.filterRaw_shiftT _ _ _ hc (fun _ => (k.toric _).time t) x,
     fun z => Ax.filterRaw_rot _ (σ r) rfl _ hc (fun _ => (k.toric _).axial z) x⟩

/-! ## Stationary projection of a representative -/

variable [Zoom] {s : Station} {r : Hy Mirror} {w : ℝ} {g : Metric} {f : Hy Fiber}
variable {x : K4} {X : Hy (V 4)}

section Projection
omit [Request] [Design] [Forecast]
variable [AxK.Theory]

lemma freeze_read (rx : Reads x X) :
    Reads (AxK.shiftT (-(x 0)) x) (Ax.shiftT (-(X 0)) X) :=
  AxK.model_shiftT trivial ((rx.apply 0).neg.pair rx)

lemma freeze {U}
    (ht : ∀ x ∈ U, ∀ t, AxK.shiftT t x ∈ U)
    (k : ∀ x ∈ U, AxK.ToricAt g x)
    (m : ModelsOn g f U) :
    ModelsOn g (Ax.freezeT f) U := by
  intro x hx X rx
  rw [← (k _ hx).time (-(x 0))]
  exact m (ht _ hx _) (freeze_read rx)

omit [AxK.Theory] in
lemma tr {A : KMat 4 4} {B : Hy (Mat 4 4)} (h : Reads A B) :
    Reads Aᵀ Bᵀ :=
  fun i j => h j i

open scoped Real in
lemma rot {U}
    (ht : ∀ x ∈ U, ∀ t, AxK.rot t x ∈ U)
    (k : ∀ x ∈ U, AxK.ToricAt g x)
    (m : ModelsOn g f U) (c : Ev (Continuous f)) :
    ModelsOn g (Ax.averageRot f) U := by
  intro x hx X rx
  have a := c.mono fun h => Ax.averageRot_error h X (f X)
  obtain ⟨Z, hZ⟩ := ev_exists.mp a
  have hz : Moderate Z := (Moderate.const (2 * π)).of_bound
    (.of_le (hZ.mono fun h => h.1.1) (hZ.mono fun h => h.1.2))
  obtain ⟨z, rz⟩ := hz.exists_value
  have mr := AxK.model_rotM trivial rz
  have r := ((tr mr).mul (m (ht _ hx z) (AxK.model_rot trivial (rz.pair rx)))).mul mr
  have e : (AxK.rotM z)ᵀ * AxK.rotM z = 1 := by
    rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]
  rw [(k _ hx).axial, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one] at r
  have u := m hx rx
  exact u.of_flat_norm (((r.flat_norm_sub_iff u).mpr rfl).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (hZ.mono And.right)))

omit [AxK.Theory] in
lemma mean {A : KMat 4 4} {B C : Hy (Mat 4 4)} (h : Reads A B) (k : Reads A C) :
    Reads A ((2 : ℝ)⁻¹ • (B + C)) := by
  have half : Reads (2 : K)⁻¹ (2 : ℝ)⁻¹ := (Reads.ofNat 2).inv (by norm_num)
  have z := half.smul (h.add k)
  rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)] at z
  exact z

lemma rev {U}
    (ht : ∀ x ∈ U, AxK.rev x ∈ U)
    (k : ∀ x ∈ U, AxK.ReversibleAt g x)
    (m : ModelsOn g f U) :
    ModelsOn g (Ax.averageRev f) U := by
  intro x hx X rx
  have r := (AxK.reads_revM.mul (m (ht _ hx) (AxK.model_rev trivial rx))).mul AxK.reads_revM
  rw [k _ hx, ← mul_assoc, ← mul_assoc, AxK.revM_mul_self,
    one_mul, mul_assoc, AxK.revM_mul_self, mul_one] at r
  exact mean (m hx rx) r

omit [AxK.Theory] in
lemma sym {U} (k : ∀ x ∈ U, (g x).IsSymm)
    (m : ModelsOn g f U) : ModelsOn g (Ax.averageSym f) U := by
  intro x hx X rx
  have r := tr (m hx rx)
  rw [k _ hx] at r
  exact mean (m hx rx) r

end Projection

section Region
variable (hs : s.Valid)
include hs

lemma still (hx : x ∈ s.Z w) (t) : AxK.shiftT t x ∈ s.Z w := by
  change High _ (_ - _); rw [hs.reg.pitch_time]; exact hx

lemma axial (hx : x ∈ s.Z w) (t) : AxK.rot t x ∈ s.Z w := by
  change High _ (_ - _); rw [hs.reg.pitch_rot]; exact hx

lemma reversible (hx : x ∈ s.Z w) : AxK.rev x ∈ s.Z w := by
  change High _ (_ - _); rw [hs.reg.pitch_rev]; exact hx

variable [AxK.Theory]

lemma witness [FilterTheory] (hg : s.Grip g) :
    ∃ c : Hy Fiber, ModelsOn g c (s.Z (ceiling s.p)) ∧ Ev (Continuous c) ∧ Ev (Invariant c) := by
  have k := hg.patch
  obtain ⟨c, m, kc⟩ := k.rate.lifts.exists_continuous
  refine ⟨Ax.stationaryAverage c, ?_, kc.mono fun h => Ax.continuous_stationaryAverage h.1,
     kc.mono fun h => average_invariant h.1⟩
  exact sym k.symm (rev (fun _ => reversible hs) k.rev
    (rot (fun _ => axial hs) k.toric (freeze (fun _ => still hs) k.toric m)
      (kc.mono fun h => Ax.continuous_freezeT h.1)))

lemma world (m : ModelsOn g f (s.Z w)) (k : Ev (Invariant f)) :
    World (s.Z w) g where
  symm x hx :=
    have a := m hx (Reads.rep x)
    (tr a).eq a (k.mono fun z => z.symm _)
  rev x hx :=
    have a := Reads.rep x
    (m (reversible hs hx) (AxK.model_rev trivial a)).eq
      ((AxK.reads_revM.mul (m hx a)).mul AxK.reads_revM)
      (k.mono fun z => z.rev _)
  toric x hx := by
    have a := Reads.rep x
    constructor
    · intro t
      exact (m (still hs hx t) (AxK.model_shiftT trivial ((Reads.rep t).pair a))).eq
        (m hx a) (k.mono fun z => (z.toric _).time _)
    · intro t
      have b := Reads.rep t
      have d := AxK.model_rotM trivial b
      exact (m (axial hs hx t) (AxK.model_rot trivial (b.pair a))).eq
        ((d.mul (m hx a)).mul (tr d)) (k.mono fun z => (z.toric _).axial _)

lemma store (k : Anchor.Charged s.p s.a s.lam g) :
    ∃ f : Hy Fiber, ModelsOn g f s.field ∧ Ev (∀ x, Ax.StationaryAt f x) := by
  obtain ⟨f, m⟩ := k.rate.lifts
  exact ⟨_, freeze (fun _ => hs.still) k.toric m, .of_forall Ax.freezeT_still⟩

end Region

/-! ## Comparing the real test region with K -/

structure Chart (s : Station) (r : Hy Mirror) : Prop where
  valid : s.Valid
  link : s.Link r

abbrev wideSet (s : Station) := s.Z (ceiling s.p)

abbrev stripe (s : Station) := s.p.fy (window s.p.m)

abbrev region (s : Station) := s.Z (stripe s)

abbrev scale (s : Station) := s.p.fy (smooth s.p.m)

lemma strip : ceiling s.p ≤ stripe s := by eprice [s.p.weight_pos]

lemma scale_room : 2 * stripe s ≤ scale s := by eprice [s.p.weight_pos]

lemma polish_region : s.Z (polishIn s.p) ⊆ region s :=
  fun _ hx => High.mono hx (by eprice [s.p.weight_pos])

namespace Chart
variable (k : Chart s r)
include k

lemma freqMod : Moderate r.f :=
  (moderate_stepR _).of_bound (.of_ev_eq k.link.freq)

lemma freqHigh (d : ℝ) : Ev (d < r.f) := by
  have h : High (-s.p.weight) (K.real d) := by ezprice [s.p.weight_pos]
  filter_upwards [(Reads.real d).norm_lt_stepR h, k.link.freq] with _ h' e
  rw [e]
  exact (le_abs_self _).trans_lt h'

lemma amount (p : Menu → ℝ) :
    Ev (size p r = stepR (s.p.fy (p s.p.m))) := by
  filter_upwards [k.link.freq, k.link.menu] with _ h g
  have nn : 0 ≤ Zoom.eps := by
    have b := stepR_pos 1
    rw [stepR_eq, Real.rpow_one] at b; exact b.le
  rw [size, h, g, stepR_eq, stepR_eq, ← Real.rpow_mul nn, neg_mul_neg]

lemma amount_inv : Ev (size (-smooth) r = stepR (-scale s)) := by
  rw [show -scale s = s.p.fy ((-smooth) s.p.m) by simp [scale, Params.fy]]
  exact k.amount _

lemma level (rx : Reads x X) : Reads (s.a.level x) (r.ann.level X) :=
  k.link.ann.a.mul ((k.link.ann.pitch trivial rx).sub k.link.ann.pdag)

lemma to_wide (h : Ev (target r X)) : ∃ x ∈ wideSet s, Reads x X := by
  have mod : Moderate ‖X‖ := k.freqMod.of_bound
    (.of_le (.of_forall (norm_nonneg _)) (h.mono fun y => y.2.1))
  obtain ⟨x, rx⟩ := mod.exists_norm_value (A := K4)
  have bw : Ev (‖r.ann.level X‖ ≤ stepR (stripe s)) := by
    filter_upwards [h, k.amount window] with _ a b
    exact a.2.2.trans b.le
  have p : Price (stripe s) (s.a.level x) :=
    (k.level rx).price_norm_iff.mpr (.of_le (.of_forall (norm_nonneg _)) bw)
  refine ⟨x, k.valid.of_level (v := 2 * ceiling s.p) ?_ ?_ (p.high ?_), rx⟩
  all_goals eprice [s.p.weight_pos, k.valid.small]

variable [AxK.Theory]

lemma slice (hx : x ∈ region s) (t : x 0 = 0) : Price 0 x := by
  have ⟨l, j⟩ := k.valid.reg.locus (k.valid.tube strip hx)
  have c := AxK.cylrad_sq x
  have m := AxK.cylrad_nonneg x
  have b : AxK.cylrad x ^ 2 ≤ 4 ^ 2 :=
    pow_le_pow_left₀ m (by linarith [(abs_lt.mp l).2]) _
  rw [c] at b
  have p : Price 0 (4 : K) := by zprice []
  intro i
  apply p.of_abs_le
  rw [abs_of_pos (show (0 : K) < 4 by norm_num)]
  fin_cases i
  · change |x 0| ≤ 4; rw [t]; norm_num
  · change |x 1| ≤ 4; apply abs_le_of_sq_le_sq <;> nlinarith only [b]
  · change |x 2| ≤ 4; apply abs_le_of_sq_le_sq <;> nlinarith only [b]
  · exact j.le.trans (by norm_num)

lemma to_target (hx : x ∈ region s) (rx : Reads x X) :
    Ev (target r (Ax.shiftT (-(X 0)) X)) := by
  have y := still k.valid hx (-(x 0))
  have a := freeze_read rx
  have u := k.slice y (by simp [AxK.shiftT])
  have v := k.valid.to_level (by eprice [s.p.weight_pos]) y
  filter_upwards [a.norm_lt_stepR (u.high (neg_neg_of_pos s.p.weight_pos)),
    (k.level a).norm_lt_stepR v, k.link.freq, k.amount window] with _ b l h e
  exact ⟨by simp [Ax.shiftT], b.le.trans h.ge, l.le.trans e.ge⟩

end Chart

/-! ## Filtering and the vacuum test -/

namespace Chart
variable (k : Chart s r)
include k

lemma positive : Ev (∀ i, 0 < σ r i) := by
  filter_upwards [k.amount smooth] with _ e i
  unfold σ; rw [e]; exact stepR_pos _

lemma sigma (i : Fin 4) : Ev (σ r i = stepR (scale s)) := k.amount smooth

lemma thinWidth (i : Fin 4) :
    σ r i ≺[thin] stepR (2 * ceiling s.p) := by
  intro h
  exact (stepR_thin_strict_iff.mpr (by eprice [s.p.weight_pos]))
    (h.trans (.of_ev_eq (k.sigma i)))

lemma notFlat (i : Fin 4) : ¬Flat (σ r i) :=
  fun h => not_flat_stepR _ (h.of_bound (.of_ev_eq ((k.sigma i).mono Eq.symm)))

lemma encodeDraw [FilterTheory]
    (gr : s.Grip g) {c : Hy Fiber} (m : ModelsOn g c (wideSet s))
    (hc : Ev (Continuous c)) (hx : x ∈ wideSet s) :
    DrawsAt g (gloss r c) x := by
  let d := 2 * ceiling s.p
  have t : ModelsOn g c (box (fun _ => d) x) := by
    rw [box_const]; exact m.mono (fun _ hy => k.valid.thick le_rfl hx hy.price)
  have q : Hol g (box (fun _ => d) x) := by
    rw [box_const]; exact gr.patch.rate.hol _ hx
  have a := t.filtered q hc k.freqHigh k.thinWidth
  have b := t.tame_filtered hc k.freqMod k.thinWidth k.positive k.notFlat
  exact a.drawsAt b (by rw [box_const]; exact ⟨d, subset_rfl⟩)

lemma read_res [TransferTheory] (rx : Reads x X)
    (a : DrawsAt g f x) (d : (g x).det ≠ 0) :
    Reads (residual s.lam g x) (EE.Spot.ricci f X - r.lam • f X) :=
  ((a.spot_ricci d).reads rx).sub (k.link.lam.smul (a.reads rx))

lemma encode [FilterTheory] [AxK.Theory] [TransferTheory] (gr : s.Grip g) :
    ∃ f : Hy Fiber, ModelsOn g f s.field ∧ Ev (∀ x, Ax.StationaryAt f x) ∧ Ev (Test r f) := by
  obtain ⟨c, m, hc, iso⟩ := witness k.valid gr
  refine ⟨gloss r c, fun _ hx _ => (k.encodeDraw gr m hc (Station.field_mint k.valid hx)).reads,
    ?_, ?_⟩
  · filter_upwards [hc, iso] with _ a b x using (gloss_invariant a b r |>.toric x).time
  have h : Ev (∀ x, target r x → Check r c (gloss r c) x) := by
    refine ev_forall.mpr fun X => ev_imp.mpr fun t => ?_
    obtain ⟨x, hx, rx⟩ := k.to_wide t
    have u := k.valid.tube le_rfl hx
    have v := gr.patch.rate.val x hx _ mem_disc_self
    have w := gr.close x hx
    have j := k.encodeDraw gr m hc hx
    have p := s.p.weight_pos
    have a := (m hx rx).norm_lt_stepR (p := -scale s) (v.high (by eprice [p]))
    have d := (j.reads rx).sub (k.link.ann.gCart u rx)
    have b := d.norm_lt_stepR (p := s.p.fy (tol s.p.m)) (w.high (by eprice [p]))
    have det := (k.valid.stable u (w.high (by eprice [p, k.valid.small]))).2
    have z := (k.read_res rx j det).norm_lt_stepR (p := s.p.fy (err s.p.m)) (by
      rw [residual, gr.patch.vac x hx, sub_self]
      exact High.zero)
    filter_upwards [a, b, z, k.amount_inv, k.amount tol, k.amount err] with _ a b z e i j
    exact ⟨a.le.trans e.ge, b.le.trans i.ge, z.le.trans j.ge⟩
  filter_upwards [hc, iso, h] with _ a b z using ⟨_, a, b, rfl, z⟩

lemma thickness (hx : x ∈ region s) :
    disc (scale s) x ⊆ region s :=
  fun _ hy => k.valid.thick strip hx (hy.price.mono scale_room)

lemma offset {v : Hy (V 4)} (hx : x ∈ region s) (rx : Reads x X) (hv : Ev (‖v‖ ≤ 1)) :
    ∃ y ∈ region s, Reads y (X + σ r * v) := by
  have b : ‖v‖ ≲[thin] stepR 0 :=
    .of_le (.of_forall (norm_nonneg _)) (by filter_upwards [hv] with _ h; simpa using h)
  obtain ⟨u, ru⟩ := (Moderate.of_thin b).exists_norm_value (A := K4)
  have p := ru.price_norm_iff.mpr b
  have j : Reads (fun _ : Fin 4 => mon (scale s)) (σ r) :=
    fun i => (Reads.mon _).congr ((k.sigma i).mono Eq.symm)
  refine ⟨_, k.valid.thick strip hx ?_, rx.add (j.mul ru)⟩
  rw [add_sub_cancel_left]
  intro i
  exact ((Price.mon _).mul (p i)).mono (by rw [add_zero]; exact scale_room)

variable [AxK.Theory] [TransferTheory] [FilterTheory]

lemma decode (h : Ev (Test r f)) : ∃ g, Approx s.rack g ∧ ModelsOn g f s.field := by
  unfold Test at h
  obtain ⟨c, h⟩ := ev_exists.mp h
  let b : Hy Fiber := gloss r c
  have hc := h.mono And.left
  have ic := h.mono fun l => l.2.1
  have ib : Ev (Invariant b) := h.mono fun l => gloss_invariant l.1 l.2.1 r
  have eq : Ev (f = b) := h.mono fun l => l.2.2.1
  have check {x : K4} {X : Hy (V 4)} (hx : x ∈ region s) (rx : Reads x X) :
      Ev (Check r c b (Ax.shiftT (-(X 0)) X)) := by
    filter_upwards [h, k.to_target hx rx, eq] with _ l a q
    rw [← q]; exact l.2.2.2 _ a

  -- First pass: primitive bound gives the regularity.
  have rate : RateZ b (region s) (-scale s) (scale s) := by
    rw [← boxRateZ_const_iff]
    refine filterRaw_boxRate k.freqMod k.positive hc (fun i => .of_ev_eq
      ((k.sigma i).mono Eq.symm)) ?_
    intro x hx X rx v hv
    obtain ⟨_, hy, ry⟩ := k.offset hx rx hv
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [check hy ry, ic, k.amount_inv] with _ l i q
    have p := l.primitive
    rw [(i.toric _).time, q] at p
    exact p
  let g : Metric := shadowZ _ _ b
  have m : ModelsOn g b (region s) := rate.tame.models_shadowZ
  have wd := world k.valid m ib
  have regular : Rate (scale s) (region s) g :=
    ⟨⟨⟨_, m⟩, fun _ hx => (rate.mono (k.thickness hx)).hol_shadowZ⟩,
     fun _ hx _ hy => rate.price_shadowZ (k.thickness hx hy)⟩

  -- Second pass: read test back.
  have w := s.p.weight_pos
  have close {x} (hx : x ∈ region s) : Price (s.p.fy (tol s.p.m)) (g x - s.a.gCart x) := by
    have a := Reads.rep x
    have y := still k.valid hx (-(x 0))
    have u := (m y (freeze_read a)).sub
      (k.link.ann.gCart (k.valid.tube strip y) (freeze_read a))
    rw [(wd.toric _ hx).time, (k.valid.reg.toric (k.valid.tube strip hx)).time] at u
    exact u.price_norm_iff.mpr (.of_le (.of_forall (norm_nonneg _)) (by
      filter_upwards [check hx a, k.amount tol] with _ l e using l.diff.trans e.le))
  have res {x} (hx : x ∈ region s) : Price (s.p.fy (err s.p.m)) (residual s.lam g x) := by
    have d := (k.valid.stable (k.valid.tube strip hx)
      ((close hx).high (by eprice [w, k.valid.small]))).2
    have a := Reads.rep x
    have u := k.read_res a (m.drawsAt rate.tame ⟨_, k.thickness hx⟩) d
    refine u.price_norm_iff.mpr (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [check hx a, ib, k.amount err] with _ l i e
    have p := l.ricci
    rw [ricci_freeze i, (i.toric _).time, e] at p
    exact p
  have sub := polish_region (s := s)
  have l : scale s ≤ 2 * polishIn s.p := by eprice [w]
  refine ⟨g, ⟨(regular.mono l).restrict sub,
    fun _ hx => wd.symm _ (sub hx),
    fun _ hx => wd.toric _ (sub hx),
    fun _ hx => wd.rev _ (sub hx),
    fun _ hx => (close (sub hx)).mono
      (show s.p.fy (1.705 * s.p.cost) ≤ _ by eprice [w]),
    fun _ hx => (res (sub hx)).mono
      (show s.p.fy (s.p.v 234.39) ≤ _ by eprice [w])⟩, ?_⟩
  intro x hx X rx
  exact (m (sub (Station.field_polishIn k.valid hx)) rx).congr
    (eq.mono fun e => congrFun e.symm _)

end Chart

@[instance_reducible]
public def codec [AxK.Theory] [TransferTheory] [FilterTheory] : Codec where
  test := Test
  encode a b := Chart.encode ⟨a, b⟩
  decode a b := Chart.decode ⟨a, b⟩
  store a := store a

end Coding
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Trainer.Polish.theory
  SmoothBranching.ADS.Ext.J.Trainer.Coding.codec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer
