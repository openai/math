module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.PrivateCastor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Crossover, comparison Hamiltonian and calibration criteria

First, the Hamiltonian blend for this private calibration.
Then, crossing from an initial calibration through a tapering
portfolio into the annulus. Finally, the calibration with depth
clearance and crossover.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay KArith

/-!
## Crossover of private comparison Hamiltonians

For the first-year comparison on a private disk, a ray solver
handles the resonant patch of the untapered prescription. The
reference Hamiltonian it returns lives on *spatial* momentum. We
have to change this near the lip to reflect the final sleeve,
without losing exact symmetries (e.g. the only-integrable-in-an-
island stamp).

Here is the blending argument, including how we work with restricted
angular widths inherited from the annular calibration.
-/

section
open ZoomCalc Plate

section
variable [Zoom]

/-- The local homogeneity needed for conicity of the shell. -/
def Quadratic (f : FullFn K) : Prop :=
  ∀ u ∈ fullBand, ∀ t : K, High 0 (t - 1) → f (u.1, t • u.2) = t ^ 2 * f u

theorem Quadratic.central {f : FullFn K} (h : Quadratic f) : Central f := by
  intro u hu he
  rw [← difZ_line]
  refine (difZ_congr ?_ 1).trans (difZ_const 0 0 1)
  filter_upwards [disc_mem_nhdsZ 0] with t ht
  have e : u + t • OpticK.euler u = (u.1, (1+t) • u.2) :=
    Prod.ext (by simp [OpticK.euler]) (by simp [OpticK.euler, add_smul])
  rw [e, h _ hu, he, mul_zero]
  simpa using (mem_disc.mp ht)

/-- Geometry of a welding patch. The two cutoffs let us use global
graph-reading tools. We upgrade the width of the sleeve Hamiltonian
in our patch, and may need a second edge for a final interpolation.

* `core`: the untapered Hamiltonian, extended phase.
* `edit`: the revised one.
* `ray`: exact reference graph delivered by the ray solver.
* `coat`: outer mask, one throughout the inner one.
* `mask`: interpolate the *graphs*.
-/
structure Faience where
  venue : Prize.BedFn K
  core : FullFn K
  edit : FullFn K
  ray : Fn K
  coat : K4 → K
  mask : K4 → K
  patch : Set K4

namespace Faience

variable (f : Faience)

def graph : Fn K := Prize.read f.venue f.core
def alloy : FullFn K := fun z =>
  f.core z + f.coat z.1 * (f.edit z - f.core z)
def lining : Fn K := Prize.read f.venue f.alloy
def finish : Fn K := fun z =>
  f.ray z + f.mask z.1 * (f.lining z - f.ray z)

theorem same {z} (h : f.mask z.1 = 0) : f.finish z = f.ray z := by simp [finish, h]

structure Film (w : ℝ) (m : K4 → K) : Prop where
  uniform : UniformZ w m
  paid : Price 0 m

structure Good (w W p : ℝ) : Prop where
  base : Prize.Frame w p f.venue f.core
  quadratic : Quadratic f.core
  coat : Film w f.coat
  mask : Film w f.mask
  holds {x} : f.mask x ≠ 0 → f.coat x = 1
  supports {x} : f.coat x ≠ 0 → x ∈ f.patch
  wide {x} : x ∈ f.patch → disc w x ⊆ f.patch
  edit_hol {u} : u ∈ fullBand → u.1 ∈ f.patch → Hol f.edit (disc w u)
  edit_lifts : LiftsOn f.edit fullBand
  edit_price {u} : u ∈ fullBand → Price p (f.edit u - quadForm (f.venue u.1) u.2)
  edit_quadratic : Quadratic f.edit
  width : 10 * w ≤ W
  ray : Regular W f.ray
  ray_eq {z} : z ∈ band → z.1 ∈ f.patch → f.ray z = f.graph z

namespace Good
variable {f} {w W p : ℝ} (h : f.Good w W p)
include h

theorem alloy_quadratic : Quadratic f.alloy := by
  intro u hu t ht
  rw [alloy, alloy, h.quadratic u hu t ht, h.edit_quadratic u hu t ht]
  dsimp only
  ring

theorem alloy_frame : Prize.Frame w p f.venue f.alloy where
  width_pos := h.base.width_pos
  pay := h.base.pay
  healthy := h.base.healthy
  body := h.base.body
  hol u hu := by
    have hs := h.base.hol u hu
    by_cases e : u.1 ∈ f.patch
    · exact hs.add (((h.coat.uniform.hol u.1).comp Hol.id.fst (fun _ hx => hx.fst)).mul
        ((h.edit_hol hu e).sub hs))
    apply hs.congr
    intro v hv
    have hm : f.coat v.1 = 0 := by
      by_contra hm
      exact e (h.wide (h.supports hm) hv.fst.sub_symm)
    rw [alloy, hm, zero_mul, add_zero]
  lifts := h.base.lifts.add
    ((h.coat.uniform.lifts.comp LiftsOn.id.fst fun _ _ => trivial).mul (h.edit_lifts.sub h.base.lifts))
  price u hu := by
    rw [alloy, add_sub_right_comm]
    have b := h.base.price u hu
    apply b.add
    rw [← zero_add p]
    exact (h.coat.paid u.1).mul ((h.edit_price hu).sub_trans b.sub_symm)

theorem coat_at {x} (hm : f.mask x ≠ 0) : x ∈ f.patch :=
  h.supports <| by rw [h.holds hm]; exact one_ne_zero

theorem alloy_at {u} (hm : f.mask u.1 ≠ 0) : f.alloy u = f.edit u := by
  rw [alloy, h.holds hm, one_mul, add_sub_cancel]

variable [Plate.ShellTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory]

theorem lining : Regular W f.lining :=
  have k := h.alloy_frame.shell.laws
  have pos := mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) h.base.width_pos.le
  Regular.mono {
    nonneg := pos
    conic := k.conic h.alloy_quadratic.central
    hol _ := k.hol
    lifts := k.lifts
    paid := k.paid.mono (neg_nonpos.mpr pos)
  } h.width

theorem regular : Regular W f.finish where
  nonneg := h.ray.nonneg
  conic := by
    intro z hz r hr
    rw [finish, finish, h.ray.conic hz hr, h.lining.conic hz hr]
    change _ + f.mask z.1 * _ = _
    ring
  hol z hz := by
    have a : w ≤ W := by linarith only [h.width, h.base.width_pos]
    have b : Hol f.mask (disc W z.1) := fun _ i j =>
      h.mask.uniform.hol z.1 i (fun _ ht => disc_anti a (j ht))
    exact (h.ray.hol _ hz).add ((b.comp Hol.id.fst fun _ hx => hx.fst).mul
      ((h.lining.hol _ hz).sub (h.ray.hol _ hz)))
  lifts := h.ray.lifts.add ((h.mask.uniform.lifts.comp LiftsOn.id.fst fun _ _ => trivial).mul
    (h.lining.lifts.sub h.ray.lifts))
  paid z hz := by
    apply (h.ray.paid z hz).add
    rw [← zero_add (-W)]
    exact (h.mask.paid z.1).mul ((h.lining.paid z hz).sub (h.ray.paid z hz))

variable {z z' : Pt K}

theorem near_ray (hz : z ∈ band) (he : z.1 ∈ f.patch) :
    High 0 (f.lining z - f.ray z) := by
  rw [h.ray_eq hz he]
  exact (h.alloy_frame.high_read hz).sub_trans (h.base.high_read hz).sub_symm

/-- Preserve rigid identities across the patch. No identity of
the underlying *core* Hamiltonian required. -/
theorem twins (hz : z ∈ band) (hz' : z' ∈ band)
    (pair : f.ray z = f.ray z')
    (mask : f.mask z.1 = f.mask z'.1)
    (id : z.1 ∈ f.patch → ∀ t, Price 0 t → f.edit (hang z t) = f.edit (hang z' t)) :
    f.finish z = f.finish z' := by
  by_cases hm : f.mask z.1 = 0
  · rw [f.same hm, f.same (mask.symm.trans hm), pair]
  have hm' : f.mask z'.1 ≠ 0 := mask ▸ hm
  let t := -f.lining z
  have zero : f.alloy (hang z' t) = 0 := by
    rw [h.alloy_at hm', ← id (h.coat_at hm) t (h.alloy_frame.exact_read hz).price.neg,
      ← h.alloy_at hm]
    exact h.alloy_frame.zero hz
  have v := h.near_ray hz (h.coat_at hm)
  rw [pair, h.ray_eq hz' (h.coat_at hm')] at v
  have ht : High 0 (t + Prize.N f.venue z') := by
    rw [neg_add_eq_sub]
    exact (v.sub_trans (h.base.high_read hz')).sub_symm
  have e : f.lining z' = f.lining z := by
    apply eq_of_price
    intro p
    rw [← neg_add_eq_sub]
    exact (h.alloy_frame.price_iff hz' ht).mpr (zero.symm ▸ Price.zero)
  rw [finish, finish, pair, mask, e]

/-- Compare against a final readout `H` of a metric in the
nominal tube. -/
theorem compare {w' p' : ℝ} {g : Prize.BedFn K} {H : FullFn K}
    (frame : Prize.Frame w' p' g H) (hz : z ∈ band) (hg : High 0 (f.venue z.1 - g z.1)) {q : ℝ}
    (base : f.mask z.1 ≠ 1 →
      f.ray z = f.graph z ∧ Price q (f.core (shell (Prize.read g H) z)))
    (edit : f.mask z.1 ≠ 0 → Price q (f.edit (shell (Prize.read g H) z))) :
    Price q (f.finish z - Prize.read g H z) := by
  have r (hm : f.mask z.1 ≠ 1) : Price q (f.ray z - Prize.read g H z) := by
    rw [(base hm).1]
    exact frame.compare h.base hz hg (base hm).2
  by_cases hm : f.mask z.1 = 0
  · rw [f.same hm]
    exact r (hm.symm ▸ zero_ne_one)
  have e : Price q (f.lining z - Prize.read g H z) := by
    apply frame.compare h.alloy_frame hz hg
    rw [h.alloy_at hm]
    exact edit hm
  rw [finish]
  by_cases m : f.mask z.1 = 1
  · rwa [m, one_mul, add_sub_cancel]
  rw [add_sub_right_comm]
  apply (r m).add
  rw [← zero_add q]
  exact (h.mask.paid z.1).mul (e.sub_trans (r m).sub_symm)

end Good
end Faience

end

/-! ### The economics under era prescriptions -/

open D D.Studio Patch
variable [Request] [Design] [Forecast] [Block]
variable (r : Credit)

def Credit.wall := r.y.x * c 75
def Credit.ball : ℝ := 1000000 * r.wall

structure Garden (V : Prize.BedFn K) : Prop where
  healthy (x) : Healthy (V x)
  body : UniformZ r.wall V

theorem rim_thick {z} (hz : z ∈ fullBand) : z ∈ rim r.y :=
  have e : 0 ≤ r.y.x * c 70 := by xpay r.y.pos []
  have p : ExactPrice 0 z.2 := hz
  ⟨p.price.mono (neg_nonpos.mpr e), p.low.mono e⟩

namespace Sheet.Lit

variable {r} {s : Sheet r} {g : Mass} (h : s.Lit g)
variable [RawTheory]
include h

theorem lifts (a) : LiftsOn (s.H g a) fullBand :=
  ((h.halo.well_H1 (h.fine a)).lifts.mono (fun _ => rim_thick r)).re

theorem quadratic (a) : Quadratic (s.H g a) := by
  intro z hz t ht
  have p : ExactPrice 0 z.2 := hz
  have ep : ExactPrice 0 t := (add_sub_cancel 1 t) ▸ ExactPrice.one.add ht
  have pos : 0 < t := by
    by_contra! w
    have m : |(1 : K)| ≤ |t - 1| := by simp; exact le_trans (by linarith) (neg_le_abs (t-1))
    exact ExactPrice.one.low (ht.of_abs_le m)
  have tp : ExactPrice 0 (t • z.2) := zero_add (0 : ℝ) ▸ ep.smul p
  rw [H, H, h.halo.euler_H1 (h.fine _) pos (rim_thick r hz) (rim_thick r tp), KC.smul_re]

theorem paid (a) {V : Prize.BedFn K}
    (fee : ∀ z ∈ fullBand, Price r.ball
      ((Score.Q (complex g a) z).re - quadForm (V z.1) z.2))
    {z} (hz : z ∈ fullBand) :
    Price r.ball (s.H g a z - quadForm (V z.1) z.2) := by
  have p := (h.halo.H1_price (h.fine a) (h.warm a) (h.tsymm a) z (rim_thick r hz)).re
  rw [Pi.sub_apply, KC.sub_re] at p
  apply (p.mono _).sub_trans (fee z hz)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hot_cheap _ _) (by norm_num : (0 : ℝ) ≤ 0.99))
  unfold Credit.ball Credit.wall
  xpay r.y.pos []

end Sheet.Lit

namespace Sheet

open Disk Silo.Tabs

namespace Marks
variable {r} {s : Sheet r} {g : Mass} {P : Weather (Fin 3)}
variable [RawTheory] [HullTheory] [Lucid.LucidTheory]
variable (h : s.Marks g P)
include h

theorem hol (a) {z} (hz : z ∈ fullBand)
    (tape : ∀ f, Cue P f → Hol (fun x => f (a, x)) (disc r.wall z.1)) :
    Hol (s.H g a) (disc r.wall z) := by
  intro u hu hm
  apply Arc.re
  apply h.color.arc () ((Arc.const a).pair hu)
  · intro t ht
    exact wide_rim _ z (rim_thick r hz) (disc_anti (by unfold Credit.wall; xpay r.y.pos []) (hm ht))
  · intro b hb
    apply (h.halo.backdrop _ hb).hol (a, z) (rim_thick r hz) ((Arc.const a).pair hu)
    intro t ht
    rw [disc_prod]
    exact ⟨mem_disc_self, disc_anti (by unfold Credit.wall; xpay r.y.pos []) (hm ht)⟩
  · intro f hf
    exact tape _ hf hu.fst fun _ ht => (hm ht).fst

end Marks

namespace Marks
open Rotate Rotate.Iso
open scoped Matrix
variable {r} {s : Sheet r} {g : Mass} {P : Weather (Fin 3)}
variable [RawTheory] [HullTheory] [Lucid.ScopeTheory] [AxK.Theory]
variable (h : s.Marks g (r.toSilver.PShore P))
include h

/-- Exact axial symmetry of the sleeve Hamiltonian. The angular
backdrops are tested here only on ribbons. -/
theorem rigid [IntegrationTheory] [FourierTheory]
    (a) (x p : K4) (hx : x ∈ r.pool.zone)
    (rot : ∀ z, ExactPrice 0 (azMat z *ᵥ p))
    (ribbon : ∀ b ∈ s.v.back, ∀ ⦃t z : K → K⦄, Arc t → Arc z →
      (∀ i ∈ delta, High 0 (z i - z 0)) →
      Arc fun i => b a ((az (t i) (z i)).pos x, azMat (z i) *ᵥ p))
    (t z : K) :
    s.H g a ((az t z).pos x, azMat z *ᵥ p) = s.H g a (x, p) := by
  refine r.crowded.rigid _ (h.lifts _) (fun i hi x w hw =>
      (h.period a i hi (z := (x, w)) (rim_thick r hw)).symm)
    x p rot ?_ t z
  intro t z ht hz hz'
  apply Arc.re
  exact h.color.arc_any () (u := fun i => (a, (az (t i) (z i)).pos x, azMat (z i) *ᵥ p))
    (fun _ _ => rim_thick r (rot _)) (fun b hb => ribbon b hb ht hz hz') (fun f hf => by
      simp only [pos_az_eq]
      exact (Silver.cue_PShore.mp hf).2.rotate r.weight (r.shore hx) ht hz hz' (fun _ => a))

end Marks

end Sheet

namespace Credit

open Glide Disk

/-! ### The masks -/

def slope (a : K) (x : K4) : K := (r.ann.level x - a) / r.dial.a

def coat (a b : K) (x : K4) : K :=
  K.smoothTransition (r.slope a x) * K.smoothTransition (-r.slope b x)

def backing : K4 → K := r.coat r.pool.l r.pool.u

def mask : K4 → K := r.coat (r.pool.l + r.dial.a) (r.pool.u - r.dial.a)

variable {a b : K} {x : K4}

theorem coat_support (hx : r.coat a b x ≠ 0) :
    a < r.ann.level x ∧ r.ann.level x < b := by
  constructor <;> by_contra! h <;> apply hx <;> unfold coat
  · exact mul_eq_zero_of_left (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) r.weight.a_pos.le)) _
  · exact mul_eq_zero_of_right _ (K.smoothTransition.zero_of_nonpos
      (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr h) r.weight.a_pos.le)))

theorem coat_one (ha : a + r.dial.a ≤ r.ann.level x) (hb : r.ann.level x ≤ b - r.dial.a) :
    r.coat a b x = 1 := by
  unfold coat
  rw [← mul_one (1 : K)]
  refine congrArg₂ (· * ·) (K.smoothTransition.one_of_one_le ?_) (K.smoothTransition.one_of_one_le ?_)
  · rw [slope, le_div_iff₀ r.weight.a_pos]
    linarith
  · rw [slope, ← neg_div, le_div_iff₀ r.weight.a_pos]
    linarith

theorem holds (hx : r.mask x ≠ 0) : r.backing x = 1 :=
  r.coat_one (r.coat_support hx).1.le (r.coat_support hx).2.le

theorem cross (hx : r.trip.l' ≤ r.ann.level x) (h : r.mask x ≠ 1) : r.trip.t' ≤ r.ann.level x := by
  by_contra! hc
  apply h
  have va := r.weight.a_pos
  have vd : 10 * (2e6 * r.dial.a) < _ := r.ten_l.2
  apply r.coat_one
  · apply le_trans _ hx
    change 2e6 * _ + _ + _ ≤ 3e6 * _
    linarith only [va]
  · apply le_trans hc.le
    change 1.90 * _ ≤ 2 * _ - _ - _
    linarith only [va, vd]

theorem width : r.toSilver.width ≤ r.wall := by
  unfold Silver.width wall
  xpay r.y.pos []

theorem support (ha : r.pool.l ≤ a) (hb : b ≤ r.pool.u)
    (hx : r.coat a b x ≠ 0) : x ∈ r.pool.zone :=
  ⟨.of_le (ha.trans (r.coat_support hx).1.le), .of_le ((r.coat_support hx).2.le.trans hb)⟩

theorem lifts_slope (t) : Lifts (r.slope t) := by
  unfold slope
  simp only [div_eq_mul_inv]
  exact (((LiftsOn.const _).mul (r.weight.regular.pitch_lifts.sub (.const _))).sub
    (.const _)).mul (.const _)

theorem high_slope (t) {y} (hy : y ∈ disc r.wall x) : High 0 (r.slope t y - r.slope t x) := by
  rw [slope, slope, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  have h := r.weight.level_width (disc_anti r.width hy)
  exact (h.mul_price r.weight.a_exact.low.inv).mono (by linarith only [r.y.pos])

variable [Campaign.SmearTheory]

theorem wide (hx : x ∈ r.pool.zone) : disc r.wall x ⊆ r.pool.zone :=
  (disc_anti (r.width_lower.trans r.width)).trans (Campaign.SmearTheory.wide r.good hx)

variable [ElemTheory]

theorem coat_film (ha : r.pool.l ≤ a) (hb : b ≤ r.pool.u) :
    Faience.Film r.wall (r.coat a b) where
  paid x := zero_add (0 : ℝ) ▸ (Price.smoothTransition _).mul (Price.smoothTransition _)
  uniform := by
    refine ⟨(r.lifts_slope _).smoothTransition.mul (r.lifts_slope _).neg.smoothTransition,
      fun x => ?_⟩
    by_cases hx : x ∈ r.pool.zone
    · have h := r.weight.regular.pitch_reg.hol x (r.weight.tube (r.weight.priceZ (r.shore hx)))
      have w : Silver.pewter ≤ r.wall :=
        (r.width_lower.trans r.width).trans' <| by
          change _ ≤ 20 * _
          linarith only [r.fee_x, show Silver.pewter ≤ 1e9 * Silver.brass by price [], r.y.pos]
      have hol (t) : Hol (r.slope t) (disc r.wall x) := by
        have p : Hol r.ann.pitch (disc r.wall x) :=
          fun _ u v => h u (fun _ hi => disc_anti w (v hi))
        unfold slope
        simp only [div_eq_mul_inv]
        exact (((Hol.const _).mul (p.sub (.const _))).sub (.const _)).mul (.const _)
      apply Hol.mul ((hol_smoothTransition (r.slope a x)).comp (hol a) (fun _ => r.high_slope _))
      refine (hol_smoothTransition (-r.slope b x)).comp (hol b).neg ?_
      intro y hy
      rw [mem_disc, neg_sub_neg]
      exact (r.high_slope b hy).sub_symm
    apply (Hol.const 0).congr
    intro y hy
    exact Eq.symm (by_contra fun hn => hx (r.wide (r.support ha hb hn) hy.sub_symm))

end Credit

/-! ### Criterion for a tile -/

structure Glaze (V : Prize.BedFn K) (H : FullFn K) (patch : Set K4) : Prop where
  quadratic : Quadratic H
  lifts : LiftsOn H fullBand
  paid {z} : z ∈ fullBand → Price r.ball (H z - quadForm (V z.1) z.2)
  hol {z} : z ∈ fullBand → z.1 ∈ patch → Hol H (disc r.wall z)

structure Tile (r : Credit) where
  V : Prize.BedFn K
  A : FullFn K
  B : FullFn K
  ray : Fn K

variable {r} {V : Prize.BedFn K}

open Silo.Tabs

theorem Sheet.Marks.glaze [RawTheory] [HullTheory] [Lucid.LucidTheory] {P} {s : Sheet r} {g}
    (h : s.Marks g P)
    (a) {patch}
    (fee : ∀ z ∈ fullBand, Price r.ball
      ((Score.Q (complex g a) z).re - quadForm (V z.1) z.2))
    (tape : ∀ f, Cue P f → ∀ x ∈ patch, Hol (fun y => f (a, y)) (disc r.wall x)) :
    Glaze r V (s.H g a) patch where
  quadratic := h.quadratic a
  lifts := h.lifts a
  paid := h.paid a fee
  hol hz hx := h.hol a hz (fun f hf => tape f hf _ hx)

theorem Garden.frame {H} (g : Garden r V) (h : Glaze r V H Set.univ) :
    Prize.Frame r.wall r.ball V H where
  width_pos := by unfold Credit.wall; xpay r.y.pos []
  pay := by unfold Credit.ball Credit.wall; xpay r.y.pos []
  healthy := g.healthy
  body := g.body
  hol _ hz := h.hol hz trivial
  lifts := h.lifts
  price _ hz := h.paid hz

namespace Tile

variable (t : Tile r)

def graph := Prize.read t.V t.A

def raw : Faience := ⟨t.V, t.A, t.B, t.ray, r.backing, r.mask, r.pool.zone⟩

def finish := t.raw.finish

open Rotate Rotate.Iso
open scoped Matrix

def Turn (r : Credit) (F : FullFn K) : Prop :=
  ∀ x p, x ∈ r.pool.zone → ExactPrice 0 p → ∀ u z,
    F ((az u z).pos x, azMat z *ᵥ p) = F (x, p)

structure Ready (W : ℝ) : Prop where
  core : Glaze r t.V t.A Set.univ
  edit : Glaze r t.V t.B r.pool.zone
  garden : Garden r t.V
  turn : Turn r t.B
  width : 10 * r.wall ≤ W
  regular : Regular W t.ray
  graph {z} : z ∈ band → z.1 ∈ r.pool.zone → t.ray z = t.graph z

namespace Ready

variable {t} {W : ℝ} (h : t.Ready W)
include h

variable [ElemTheory] [Campaign.SmearTheory]

theorem good : t.raw.Good r.wall W r.ball where
  base := h.garden.frame h.core
  quadratic := h.core.quadratic
  coat := r.coat_film le_rfl le_rfl
  mask := r.coat_film (le_add_of_nonneg_right r.weight.a_pos.le) (sub_le_self _ r.weight.a_pos.le)
  holds := r.holds
  supports := r.support le_rfl le_rfl
  wide := r.wide
  edit_hol := h.edit.hol
  edit_lifts := h.edit.lifts
  edit_price := h.edit.paid
  edit_quadratic := h.edit.quadratic
  width := h.width
  ray := h.regular
  ray_eq := h.graph

variable [Plate.ShellTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory]

theorem result : Regular W t.finish := h.good.regular

variable {z : Pt K}

/-- Compare effective Hamiltonians on the band to get the
comparison Hamiltonian fit on the band. Crossover needed
only on and above the top end of the channel taper. -/
theorem fit (hz : z ∈ band) (hx : r.trip.l' ≤ r.ann.level z.1)
    {w p : ℝ} {g : Prize.BedFn K} {H : FullFn K}
    (frame : Prize.Frame w p g H) {q : ℝ}
    (hg : High 0 (t.V z.1 - g z.1))
    (new : ∀ y, ExactPrice 0 y → Price q (t.B (z.1, y) - H (z.1, y)))
    (old : r.trip.t' ≤ r.ann.level z.1 →
      t.ray z = t.graph z ∧ ∀ y, ExactPrice 0 y → Price q (t.A (z.1, y) - t.B (z.1, y))) :
    Price q (t.finish z - Prize.read g H z) := by
  let u := shell (Prize.read g H) z
  have hu : ExactPrice 0 u.2 := frame.band_read hz
  have e : Price q (t.B u) := by
    rw [← sub_zero (t.B u), ← frame.zero hz]
    exact new _ hu
  refine h.good.compare frame hz hg ?_ (fun _ => e)
  intro hm
  obtain ⟨ray, gap⟩ := old (r.cross hx hm)
  change Price q (t.B (z.1, u.2)) at e
  have b := (gap _ hu).add e
  rw [sub_add_cancel] at b
  exact ⟨ray, b⟩

/-- Extend a rigid identity, even when triggered by a
non-homogeneous condition originally. -/
theorem rigid (hz : z.2 ≠ 0) (m : Pt K → Pt K) (u v : K)
    (maps : Set.MapsTo m band band)
    (conic : ∀ z a, m (zoom a z) = zoom a (m z))
    (base : ∀ z, (m z).1 = (az u v).pos z.1)
    (hangs : ∀ z τ, (hang (m z) τ).2 = azMat v *ᵥ (hang z τ).2)
    (ray : t.ray (m z) = t.ray z) :
    t.finish (m z) = t.finish z := by
  exact cone_induction
    (p := fun z => t.ray (m z) = t.ray z → t.finish (m z) = t.finish z)
    (fun z hz ray => by
      symm
      refine h.good.twins hz (maps hz) ray.symm ?_ ?_
      · change r.mask _ = r.mask _
        rw [base, pos_az_eq]
        simp only [Credit.mask, Credit.coat, Credit.slope, Glide.Ann.level,
          r.weight.regular.pitch_time, r.weight.regular.pitch_rot]
      · intro hx τ ht
        have e : hang (m z) τ = ((az u v).pos z.1, azMat v *ᵥ (hang z τ).2) :=
          Prod.ext (base z) (hangs z τ)
        rw [e]
        exact (h.turn _ _ hx (Prize.hang_band hz ht) u v).symm)
    (fun z hz a ha ih => by
      have nz := ne_zero_of_mem_band hz
      have nm := ne_zero_of_mem_band (maps hz)
      rw [conic, h.regular.conic nz ha, h.regular.conic nm ha,
        h.result.conic nz ha, h.result.conic nm ha]
      intro ray
      rw [ih (mul_left_cancel₀ ha.ne' ray)]) hz ray

end Ready

theorem outside (z : Pt K) (hx : z.1 ∉ r.pool.zone) : t.finish z = t.ray z := by
  apply t.raw.same
  by_contra hm
  have b : r.backing z.1 ≠ 0 := by rw [r.holds hm]; exact one_ne_zero
  exact hx (r.support le_rfl le_rfl b)

end Tile
end

/-!
## Crossover through the pen taper

Calibration solved at depth is not to be disturbed by the annular
installation of tapers, shallower packets and metric corrections.
The packet *seeds* themselves can be disturbed: they can depend on
remote samples (ADS `tprivate` transmission). We only need to compare
effective answers.

Here is the comparison at birth on a private disk. First we give a
crossing lemma for two shelves with identical common packets
(including programs and glasses), one possibly employing more
packets. We then give a through-taper criterion; this passes through
a surrogate comparison in the tapering portfolio. The sharp
weather test there pins the effect of tapering on surrogates exactly.
-/

section
open ZoomCalc D D.Studio Patch Invoice
open D.Campaign.Smear (Bed)

variable [Request] [Design] [Forecast] [Block]

/-! ### Packet books -/

structure Book where
  stage : Crown.Stage K
  cells : Finset Year.Cell
  ink : Year.Cell → Pen.Ink K KC

namespace Book

variable (i : Book) (r : Credit)

abbrev panel (c : Year.Cell) : Panel := ⟨r.y, c, i.stage, i.ink c⟩
abbrev ledger := Ledger.year r.y i.stage i.cells i.ink
abbrev stave := i.stage.lobby.stave

theorem mem {c} (hc : c ∈ i.cells) : Entry.pen (i.panel r c) ∈ i.ledger r :=
  (Ledger.mem_year ..).mpr ⟨c, hc, rfl⟩

def Dark (s : Stave K) (U : Set K4) : Prop :=
  ∀ e z a, s.Face e z a → (s.wing e).hit z a ∉ U

/-- Tuple remembered on common cells when identifying packet
installations. -/
structure Casts (j : Book) : Prop where
  cells : i.cells ⊆ j.cells
  ink : i.ink = j.ink
  leaflet : i.stage.leaflet = j.stage.leaflet
  base : i.stage.lobby.base = j.stage.lobby.base
  stave {c} : c ∈ i.cells → i.stave c = j.stave c
  glass {c} : c ∈ i.cells → i.stage.lobby.glass c = j.stage.lobby.glass c

/-- Extend the list of packets by packets dark here. The
set must be closed under moves for the *retained* packets. -/
structure Opens [Pen.Press] (j : Book) (U : Set K4) : Prop extends Casts i j where
  stable {c} : c ∈ i.cells → (j.panel r c).snap.Stable U
  dark {c} : c ∈ j.cells → c ∉ i.cells → Dark (j.stave c) U

theorem lower (c) : r.toSilver.width ≤ (i.panel r c).w 0 :=
  le_trans (by unfold Disk.Silver.width; xpay r.y.pos [])
    (r.y.width_bounds _ _).1

end Book

variable {r : Credit}

structure Tariff (r : Credit) (W : Score.World) : Prop where
  budget : r.trip.q ≤ W.e
  width : r.toSilver.width ≤ W.w
  view : W.Ω = rim r.y

variable [Pen.Press] [Pen.Chief]

namespace Book

variable [Invoice.Guarantee]

private theorem Dark.skip {p : Panel} {U W}
    (h : Dark p.snap.stave U) (g : p.Good) (wide : Avg.Wide (p.w 0) U) :
    Entry.Skip W U (.pen p) := by
  refine .gated (e := .pen p) ⟨wide, ?_⟩ ?_
  · rintro _ _ hx ⟨_, e, z, a, _, rfl, _, face, _⟩
    exact (h e z a face.1 hx).elim
  · exact Panel.Hushed.expensiveOn (fun _ _ _ hx hf => (h _ _ _ hf hx).elim) g

theorem Opens.align {i j : Book} {U W} (h : i.Opens r j U)
    (t : Tariff r W) (wide : Avg.Wide r.toSilver.width U)
    (v : (j.ledger r).Valid W) :
    Align (W.loc U r.trip.q) U (i.ledger r) (j.ledger r) := by
  have page (c) : Avg.Wide ((j.panel r c).w 0) U :=
    fun x hx => (disc_anti (j.lower r c)).trans (wide x hx)
  refine Align.cells (fun c hi hj => (hj (h.cells hi)).elim)
    (fun c hj hi => Dark.skip (h.dark hj hi) (v _ (j.mem r hj)).toGood (page c)) ?_
  intro c hi hj
  have s : (i.panel r c).Same (j.panel r c) :=
    ⟨rfl, rfl, h.leaflet, h.base, h.stave hi, h.glass hi⟩
  refine Align.symm (Align.pair (.pen (s.symm.pair (congrFun h.ink.symm _) ⟨page c, h.stable hi⟩ ?_)))
  apply Panel.Visible.loc _ (page c)
  unfold Panel.Visible
  rw [t.view]
  exact fun x hx => (disc_anti (j.lower r c)).trans (wide_rim _ x hx)

end Book

/-! ### Crossing surrogates -/

namespace Sheet

/-- Each qualifying play is made with this book. -/
def Recorded (s : Sheet r) (W : Score.World) (a : Sky) (i : Book) : Prop :=
  ∀ ⦃g⦄, s.Lit g →
  Answer (i.ledger r) W (complex g a) (s.take g a).F (s.v.H (s.take g a))

/-- The desired through-charge for consecutive plays. It is read at
the **same spacetime point**, across programs and skies. -/
structure Close (s : Sheet r) (g : Mass) (a : Sky) (s' : Sheet r) (g' : Mass) (a' : Sky)
    (x : K4) : Prop where
  vac : Price r.trip.q (s.R g a x - s'.R g' a' x)
  ham (p : K4) : ExactPrice 0 p → Price r.trip.q (s.H g a (x, p) - s'.H g' a' (x, p))

variable {s s' s'' : Sheet r} {g g' g'' : Mass} {a a' a'' : Sky} {x : K4}

section
omit [Pen.Press] [Pen.Chief]

theorem Close.trans (h : s.Close g a s' g' a' x) (k : s'.Close g' a' s'' g'' a'' x) :
    s.Close g a s'' g'' a'' x :=
  ⟨h.vac.sub_trans k.vac, fun p hp => (h.ham p hp).sub_trans (k.ham p hp)⟩

theorem coupon (r : Credit) : r.trip.q ≤ 60 * r.y.p 3 :=
  mul_le_mul_of_nonneg_right (by norm_num) ((le_trans (by xpay r.y.pos [])
    (hot_cheap r.y 3)).trans (cheap_p _ _))

variable [RawTheory] [Logic.Theory]
theorem Lit.reduce (h : s.Lit g) (full : Price r.trip.q ((s.take g a).F x)) :
    Price r.trip.q (s.R g a x) := by
  apply price_complex_at.mp
  simpa only [Pi.sub_apply, sub_sub_cancel] using full.sub ((h.clip a x).mono (coupon _))

end

variable [RawTheory] [Logic.Theory]

theorem Recorded.compare [Invoice.Guarantee] {W : Score.World} (t : Tariff r W) {i j : Book}
    (h : s.Recorded W a i) (k : s'.Recorded W a' j)
    (lit : s.Lit g) (lit' : s'.Lit g') {U : Set K4}
    (opens : i.Opens r j U) (wide : Avg.Wide r.toSilver.width U)
    (bed : Set.EqOn (g a) (g' a') U) (hx : x ∈ U) :
    s.Close g a s' g' a' x := by
  have u : W.Wide U := fun x hx => (disc_anti t.width).trans (wide x hx)
  have result := Answer.agree ((h lit).loc u t.budget) ((k lit').loc u t.budget)
    u (W.loc_views ..) (opens.align t wide (k lit').valid) <| by
      intro x hx
      rw [Pi.sub_apply, complex, complex, bed hx, sub_self]
      exact Price.zero
  constructor
  · have e := ((lit.clip a x).mono (coupon _)).sub_symm.sub_trans
      ((result.1 x hx).sub_trans ((lit'.clip a' x).mono (coupon _)))
    exact fun i j => price_ofK_iff.mp (by rw [Matrix.sub_apply, KC.ofK_sub]; exact e i j)
  · intro p hp
    have hm : (x, p) ∈ rim r.y := rim_thick _ hp
    refine ((lit.cut a hm).mono (coupon _)).sub_symm.sub_trans
      (Price.sub_trans ?_ ((lit'.cut a' hm).mono (coupon _)))
    rw [← KC.sub_re]
    exact (result.2 (x, p) ⟨t.view ▸ hm, hx⟩).re

open Silo.Tabs

def Tied (s : Sheet r) (P : Weather (Fin 3)) (a a' : Sky) (x : K4) : Prop :=
  (∀ f, Cue P f → f (a, x) = f (a', x)) ∧
  (∀ b ∈ s.v.back, ∀ p, ExactPrice 0 p → b a (x, p) = b a' (x, p))

omit [Pen.Press] [Pen.Chief] in
theorem Marks.tied [HullTheory] [Lucid.LucidTheory] {P} (h : s.Marks g P)
    (tie : s.Tied P a a' x) : g a x = g a' x ∧ s.Close g a s g a' x := by
  have pin (f : Mass) (hf : ∀ i j, Cue P (fun y => complex f y.1 y.2 i j)) :
      f a x = f a' x :=
    Matrix.ext fun i j => KC.ofK_injective (tie.1 _ (hf i j))
  refine ⟨pin g h.body, ⟨?_, ?_⟩⟩
  · rw [pin (s.R g) h.cue_response, sub_self]
    exact Price.zero
  · intro p hp
    have e := h.color.eqAt (i := ((), a)) (j := ((), a')) (z := (x, p)) (z' := (x, p))
      (rim_thick _ hp) (rim_thick _ hp)
      (fun b hb => tie.2 b hb _ hp) (fun _ hf => tie.1 _ hf)
    have d := congrArg KC.re e
    change s.H g _ _ = s.H g _ _ at d
    rw [d, sub_self]
    exact Price.zero

end Sheet

/-! ### Public crossings at the top of the channel -/

section
omit [Pen.Press] [Pen.Chief]

namespace Credit
variable (r)

def upper (a : K) : Set K4 := {x | Fuzzy a (r.ann.level x)}

/-- Levels near the buffer are the ones at which we need to be able to
compare upward; we do not need comparison around either end itself. -/
def Buffer (a : K) : Prop :=
  1.85 * r.dial.Hdiam ≤ a ∧ a ≤ 1.95 * r.dial.Hdiam

theorem buffer {a f} (h : r.Clear f a) : r.Buffer a := by
  have t : Fuzzy a (1.90 * r.dial.Hdiam) := h.2.1
  have d := r.weight.fee_pos
  exact ⟨le_of_not_ge (h.1 ∘ Fuzzy.of_le),
    by karith [d, Channel.enlarge t (by positivity)]⟩

namespace Buffer

variable {r} {a} (h : r.Buffer a) {x : K4}
include h

theorem l : r.pool.l ≤ a :=
  h.1.trans' (by karith [r.ten_l.1, r.ten_l.2])

theorem wide : Avg.Wide r.toSilver.width (r.upper a) :=
  fun _ hx _ hy => r.lower_wide h.l hx (disc_anti r.width_lower hy)

theorem pos (hx : x ∈ r.upper a) : 0 < r.ann.level x :=
  Fuzzy.pos hx (r.ten_l.1.trans_le h.l)

/-- Thus it suffices to exclude all extra faces at a level such as 1.8 DH. -/
theorem floor (hx : x ∈ r.upper a) : 1.8 * r.dial.Hdiam < r.ann.level x := by
  karith [h.1, Channel.enlarge hx (h.pos hx).le, r.weight.fee_pos]

theorem tieZone (hx : x ∈ r.upper a) : r.toSilver.tieZone x := by
  intro t ht
  refine le_trans ?_ (h.floor hx).le
  refine mul_le_mul_of_nonneg_right ?_ r.weight.fee_pos.le
  rw [← show K.real 1.8 = 1.8 by norm_num [map_ofNat]]
  exact K.real_strictMono.monotone (ht.le.trans (by norm_num))

end Buffer
end Credit

open Sheet

structure Crossed (A B : Sheet r) (g : Mass) : Prop where
  first : A.Lit g
  paid {x} : 0 ≤ r.ann.level x → Price r.trip.q (A.R g 0 x)
  near {f a} : r.trip.Fix f → r.Clear f a →
    ∀ x ∈ r.upper a, A.Close g 0 B (amend g f) 0 x

namespace Crossed

variable {A B : Sheet r} {g : Mass} (h : Crossed A B g)
include h

theorem start (x) (hx : x ∈ r.pool.zone) : Price r.trip.q (A.R g 0 x) :=
  h.paid (hx.1.nonneg r.ten_l.1.le)

theorem fresh : B.Fresh g := by
  intro f a hf ha x hx
  have e := (h.near hf ha x hx).vac
  simpa only [sub_sub_cancel] using (h.paid ((r.buffer ha).pos hx).le).sub e

theorem ham {f} (hf : r.trip.Fix f) {x : K4} (hx : r.trip.t' ≤ r.ann.level x)
    {p} (hp : ExactPrice 0 p) :
    Price r.trip.q (A.H g 0 (x, p) - B.H (amend g f) 0 (x, p)) :=
  (h.near hf (r.clear hf) x (Fuzzy.of_le hx)).ham p hp

end Crossed

end

/-- Crossing criterion via a taper interpolator with a pinned sky
change in depth. -/
theorem crossover [Invoice.Guarantee] [RawTheory] [Logic.Theory] [HullTheory] [Lucid.LucidTheory]
    {A X B : Sheet r} {g : Mass} {W : Score.World} (t : Tariff r W)
    (ha : A.Lit g) (paid : ∀ x, 0 ≤ r.ann.level x → Price r.trip.q ((A.take g 0).F x))
    (hx : X.Marks g r.toSilver.PAx) (hb : B.Lit g)
    {i j k l : Book} {a : Sky}
    (hi : A.Recorded W 0 i) (hj : X.Recorded W 0 j) (hk : X.Recorded W a k) (hl : B.Recorded W 0 l)
    (first : i.Opens r j Set.univ)
    (pin : ∀ x, r.toSilver.tieZone x → X.Tied r.toSilver.PAx 0 a x)
    (last : ∀ b, r.Buffer b → k.Opens r l (r.upper b)) :
    Crossed A B g where
  first := ha
  paid := fun hy => ha.reduce (paid _ hy)
  near := by
    intro f b hf h y hy
    have e := r.buffer h
    have knot {x} (hz : x ∈ r.upper b) := hx.tied (pin x (e.tieZone hz))
    refine (hi.compare t hj ha hx.toLit first (fun _ _ => Set.subset_univ _)
      (fun _ _ => rfl) (Set.mem_univ y)).trans ?_
    refine (knot hy).2.trans (hk.compare t hl hx.toLit (hb.amended hf) (last _ e) e.wide ?_ hy)
    intro x hz
    change _ = g 0 x + f 0 x
    rw [h.2.2 _ hz, add_zero, (knot hz).1]

/-! ### Calibration and payment

Now return through the crossing, with the sleeve edit supplied by
annular calibration. This fixes a tile except for its ray solution.

For consumption by the all-time solver, we also price a
`Prize.issue`. The point is we needn't maintain here the exact
bookkeeping of the solver invocation used by the consumer. They
only need to match our packet ledger (and read with a suitable
tariff); we compare their answer, then read from the resulting
Hamiltonian by tile comparison.
-/

open Sheet Channel

structure Calibrated (A B : Sheet r) (g : Mass) (f : Bed) : Prop extends Crossed A B g where
  second : B.Lit g
  arrived : r.Arrived (g 0) (B.receiver g) f

section
omit [Pen.Press] [Pen.Chief]

theorem Crossed.calibrate [BonusTheory] [RawTheory] [Logic.Theory]
    [ArcTheory] [Cal.ZoomTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
    [Campaign.SmearTheory]
    {A B : Sheet r} {g : Mass} (h : Crossed A B g)
    {P} (k : B.Marks g (r.toSilver.PShore P)) (v : P.Valid)
    (close : ∀ x ∈ r.pool.zone, Price (4 * r.pool.width) (g 0 x - r.ann.gCart x)) :
    ∃ f, Calibrated A B g f :=
  let ⟨f, u⟩ := (k.launch v close h.first h.start h.fresh).arrive
  ⟨f, h, k.toLit, u⟩

open Plate

def ceramic (A B : Sheet r) (g : Mass) (f : Bed) (V : Fabric) (ray : Fn K) : Tile r :=
  ⟨V, A.H g 0, B.H (amend g f) 0, ray⟩

end

/-- A readout presented by a consumer. -/
structure Readout where
  field : MF -- effective density
  optical : OH
  world : Score.World
  ledger : Invoice.Ledger

namespace Readout

open Plate

variable (m : Readout) (G : Fabric)

abbrev opticalR : FullFn K := fun z => (m.optical z).re

def issue : Prize K KC := Prize.issue G m.field m.optical

/-- The audit doesn't mention any solver; it puts this readout
in the purview of ledger comparison and shell transversality. -/
structure Audit (i : Book) (r : Credit) (W : Score.World) : Prop where
  rate : W.Refines m.world
  budget : r.trip.q ≤ m.world.e
  domain : fullBand ⊆ m.world.Ω
  answer : Answer m.ledger m.world (fun x => (G x).map KC.ofK) m.field m.optical
  align : Align m.world Set.univ m.ledger (i.ledger r)
  frame : ∃ w p, Prize.Frame w p G m.opticalR

end Readout

variable [Invoice.Guarantee] [RawTheory]
open Plate

theorem Readout.Audit.match_play {B : Sheet r} {g} {m : Readout} {i W}
    (h : m.Audit (g 0) i r W)
    (book : B.Recorded W 0 i) (b : B.Lit g) :
    Price r.trip.q (m.field - (B.take g 0).F) ∧
    ∀ z ∈ fullBand, Price r.trip.q (B.H g 0 z - m.opticalR z) := by
  have c := Answer.agree h.answer ((book b).weaken h.answer.ok h.rate)
    m.world.wide_univ m.world.views_univ h.align <| by
      rw [show (fun x => (g 0 x).map KC.ofK) = complex g 0 from rfl, sub_self]
      exact .zero
  refine ⟨fun x => (c.1 x trivial).mono h.budget, fun z hz => ?_⟩
  refine ((b.cut 0 (rim_thick _ hz)).mono (coupon _)).sub_symm.sub_trans ?_
  have e := (c.2 z (h.domain hz)).re
  rw [Pi.sub_apply, KC.sub_re] at e
  exact (e.mono h.budget).sub_symm

namespace Calibrated

variable {A B : Sheet r} {g} {f} (h : Calibrated A B g f)
include h

omit [Invoice.Guarantee] [Pen.Press] [Pen.Chief] in
theorem edited : B.Lit (amend g f) := h.second.amended h.arrived.1

/-- The inlet wages. Arithmetic and clean aperture are separated:
we assume a window for our slice only if below the top. We price
the optical readout on any direction of unit cost for which the
core-graph identity for the ray solution is known at the upper end
(and beyond). -/
theorem payout [ArcTheory] [Cal.ZoomTheory] [Logic.Theory]
    [ElemTheory] [Campaign.SmearTheory] [ShellTheory] [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory]
    {m : Readout} {i W} (book : B.Recorded W 0 i)
    (check : m.Audit (amend g f 0) i r W)
    {V ray w} (tile : (ceramic A B g f V ray).Ready w)
    {x : K4} (close : High 0 (V x - amend g f 0 x))
    (hx : r.trip.l' ≤ r.ann.level x) (j : Year.Rank) (hj : j ≤ 3)
    (request : r.ann.level x ≤ r.pool.u →
      B.b.Window r.y B.j 0 (B.f 0) (r.slice (r.ann.level x)) (56 * r.y.p j)) :
    Price (55.8 * r.y.p j) ((m.issue (amend g f 0)).E x) ∧
    ∀ p : KV 3, ExactPrice 0 p →
      (r.trip.t' ≤ r.ann.level x → ray (x, p) = Prize.read V (A.H g 0) (x, p)) →
      Price (55.8 * r.y.p j) ((ceramic A B g f V ray).finish (x, p) -
        (m.issue (amend g f 0)).graph (x, p)) := by
  obtain ⟨fee, price⟩ := h.second.earn h.fresh h.arrived hx j hj request
  obtain ⟨cost, comparison⟩ := check.match_play book h.edited
  constructor
  · change Price _ (m.field x)
    simpa only [Pi.sub_apply, sub_add_cancel] using ((cost x).mono fee).add price
  · intro p hp rayEq
    obtain ⟨_, _, frame⟩ := check.frame
    exact (tile.fit (z := (x, p)) hp hx frame close (fun y => comparison (x, y))
      (fun high => ⟨rayEq high, fun _ => h.ham h.arrived.1 high⟩)).mono fee

end Calibrated
end

/-!
## Closing private calibration

Combine width, pricing, crossover and clearance. This gives a criterion
on two eras (before taper and after annular installation). Later we
show it holds at any private birth. The criterion and payout are kept
separate from preparing the actual readout (using that year's full ledger).
-/

/-!
### Clearance checks for the private Smear step

There are two different uses of depth:

* high up in and above the channel, crossover depends on trapping
  a zone (incl. motion with costs in Tile pitches);
* within it, we may need a different flux accuracy at each depth.
  This is dictated by the scalloped through scores from the annulus;
  we will get the accuracy at any depth where it could possibly be
  required. This second check only requires clearance of the wall
  taper, not trapping.

Both use actual tiled Wave clearance. Since faces read at offsets,
we first give the central geometry in terms of lit points. The zones
will separately pay for the drift with their widths.
-/

section
namespace Channel

open ZoomCalc D D.Geo D.Campaign
open Glide

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable (r : Channel)

/-- Buyer wants upper-zone estimates starting here. -/
abbrev bar : K := 1e7 * r.dial.a

/-- Spacing characteristic of the private birth annulus. -/
structure Birth : Prop where
  lip : 1e4 * r.bar ≤ r.dial.Ldiam
  out : r.dial.Odiam ≤ r.dial.Hdiam

/-- Requests by depth (even if the actual through-footprint at
this depth gets a less exacting target). -/
structure Ask (j : Year.Rank) (x : K) : Prop where
  depth : r.bar ≤ x
  rank : j.val ≤ 3
  low : 0 < j.val → 0.9 * r.dial.Ldiam ≤ x
  high : 3 ≤ j.val → 0.9 * r.dial.Hdiam ≤ x

theorem bar_start : r.pool.l ≤ r.bar := by
  change 2e6 * _ ≤ 1e7 * _
  karith [r.weight.a_pos]

theorem bar_pos : 0 < r.bar := r.ten_l.1.trans_le r.bar_start

theorem ask_zero {x} (hx : r.bar ≤ x) : r.Ask 0 x :=
  ⟨hx, by decide, fun h => (lt_irrefl _ h).elim, fun h => (by decide : ¬3 ≤ (0 : ℕ)).elim h⟩

variable {r} {k : Row} {j : Year.Rank} {x : K} {X : K4}

theorem Ask.pos (h : r.Ask j x) : 0 < x := r.bar_pos.trans_le h.depth
theorem Ask.arg (h : r.Ask j x) : r.pool.l ≤ x := r.bar_start.trans h.depth

theorem full_admit (lo : r.bar ≤ r.ann.level X) (hi : r.ann.level X ≤ r.pool.u) (t : K) :
    r.dial.Admit r.ann t X := by
  have hx := r.shore ⟨.of_le (r.bar_start.trans lo), .of_le hi⟩
  obtain ⟨q, hq, rfl⟩ := r.weight.regular.onto (r.weight.tube (r.weight.priceZ hx))
  exact ⟨q, hq, rfl, .inl r.weight.orient⟩

namespace Birth

variable (h : r.Birth)
include h

theorem low : 0 < r.dial.Ldiam := by karith [r.bar_pos, h.lip]

theorem spacing : 100 * r.dial.Ldiam ≤ r.dial.Hdiam := by
  have d : r.dial.Ldiam = 1e-14 * r.dial.Odiam := rfl
  karith [d, h.out, h.low]

theorem low_span : 3 * r.dial.Ldiam ≤ r.pool.u := by
  change _ ≤ 2 * r.dial.Hdiam
  karith [h.low, h.spacing]

theorem bar_span : 3 * r.bar ≤ r.pool.u := by karith [h.lip, h.low, h.low_span]

theorem diam (k : Row) : 0 < k.diam r.dial ∧ k.diam r.dial ≤ r.dial.Hdiam := by
  cases k
  · change 0 < 20 * _ ∧ 20 * r.dial.a ≤ _
    exact ⟨by karith [r.weight.a_pos],
      by karith [h.spacing, h.lip, h.low, show r.bar = 1e7 * r.dial.a from rfl]⟩
  · exact ⟨h.low, show r.dial.Ldiam ≤ _ by karith [h.low, h.spacing]⟩
  · exact ⟨show 0 < r.dial.Odiam by karith [show 0 < 1e-14 * r.dial.Odiam from h.low], h.out⟩
  · exact ⟨r.weight.fee_pos, le_rfl⟩

variable {f : Sounding} (foam : Foam r.ann r.dial f)
include foam

/-- Proximity to the annulus rules out requests for too high a tier. -/
theorem ask (hj : j.val ≤ 3) (hx : r.bar ≤ r.ann.level X)
    (poor : f false ((j.val : ℤ) - 1) X ≤ 0.977) :
    r.Ask j (r.ann.level X) := by
  have m (k : Row) (nk : k ≠ .lip) (ck : k.tier < j.val) :
      0.9 * k.diam r.dial ≤ r.ann.level X := by
    by_contra! short
    have d := h.diam k
    have top : r.ann.level X ≤ r.pool.u := by
      change _ ≤ 2 * r.dial.Hdiam
      karith [d.1, d.2, short]
    have reached := foam.acquire (k := k) (j := (j.val : ℤ) - 1) (t := 10)
      (fun g => (nk g).elim) (by omega) ⟨by norm_num, le_rfl⟩
      (X := X) (by karith [h.low, hx, r.bar_pos]) (by karith [d.1, short])
      (full_admit hx top _) false
    exact AtLeast.not_of_lt (t := 1) (by rw [map_one]; karith [poor]) (by norm_num) reached
  exact ⟨hx, hj, fun jl => m .low (by decide) (by change 0 < _; omega),
    fun jl => m .high (by decide) (by change 2 < _; omega)⟩

end Birth

/-! ### Zone checks -/

variable {f : Sounding} {w : Wing K}

theorem Ask.depth_low (h : r.Birth) (hx : r.Ask j x)
    (he : Fuzzy x (r.ann.level X)) (hj : 0 < j.val) :
    0.8 * r.dial.Ldiam < r.ann.level X := by
  karith [hx.low hj, enlarge he (he.nonneg hx.pos.le), h.low]

theorem Ask.depth_high (hx : r.Ask j x)
    (he : Fuzzy x (r.ann.level X)) (hj : 3 ≤ j.val) :
    0.8 * r.dial.Hdiam < r.ann.level X := by
  karith [hx.high hj, enlarge he (he.nonneg hx.pos.le), r.weight.fee_pos]

theorem Ask.whole (h : r.Birth) (hx : r.Ask j x)
    (t : Tide r.ann r.dial f k false w) (hk : k.tier ≤ j.val)
    {a} (he : w.chart.pos a ∈ r.slice x) (hl : 0 < w.chart.light a)
    (hs : 0 < w.shine a.1) : w.canvas a = 1 := by
  by_contra! dry
  rcases k.tier_range.1.eq_or_lt with eq | pos
  · karith [(t.taper hl hs dry).1 eq.symm, (h.diam k).1, he.1.pos hx.pos]
  · have up := (t.taper hl hs dry).2 pos
    simp only [shoal, Bool.false_eq_true, and_false, ↓reduceIte] at up
    karith [up, hx.depth_low h he.1 (by omega), h.low]

theorem dark (h : r.Birth) (t : Tide r.ann r.dial f k false w)
    (hx : 1.8 * r.dial.Hdiam < r.ann.level X) : ¬ D.Geo.Lamp w X := by
  intro l
  karith [(t.lamp l).upper, h.diam k, hx]

/-! ### Anisotropic accuracy of the inlet datum -/

open scoped Matrix

variable {g : Fabric}

theorem shoreline (h : r.Birth) (lo : r.bar ≤ r.ann.level X)
    (hi : r.ann.level X ≤ 3 * r.dial.Ldiam) : X ∈ r.pool.zone :=
  ⟨.of_le (r.bar_start.trans lo), .of_le (hi.trans h.low_span)⟩

theorem Dressed.axial (h : r.Birth) (hg : r.Dressed g) (lo : r.bar ≤ r.ann.level X)
    (hi : r.ann.level X ≤ 3 * r.dial.Ldiam) (t : K) :
    g (AxK.rot t X) = AxK.rotM t * g X * (AxK.rotM t)ᵀ :=
  hg.deck.axial 0 _ (shoreline h lo hi) t

abbrev lengths (y : Year) (d : ℝ) : Fin 4 → ℝ :=
  ![0.5*d + 0.73*y.x, 0.5*d + 0.73*y.x, d + 0.74*y.x, 0.5*d + 0.78*y.x]

theorem dash {d} (hd : d ∈ r.pool.range) (i : Fin 4) :
    r.pool.widths d i ≤ lengths r.y d i := by
  have top := (r.range_spacing hd).2
  fin_cases i <;> dsimp [Smear.Window.widths, pool, lengths] <;> karith [r.y.pos, top]

theorem Dressed.inlet (h : r.Birth) (hg : r.Dressed g) (v : K)
    {p : K4} (hp : p ∈ r.ann.pocketBand) (lo : r.bar ≤ p 2)
    (hi : p 2 ≤ 3 * r.dial.Ldiam) {d : ℝ} (hd : ExactPrice d (p 2)) :
    Hol (fun q : K × K4 => g (r.ann.pocketChart q.2))
      (disc (r.y.x * c 80) v ×ˢ box (lengths r.y d) p) := by
  have l := Door.level_chart r.weight.regular hp
  have z := shoreline h (l.symm ▸ lo) (l.symm ▸ hi)
  have dash := dash (r.range z (l.symm ▸ hd))
  intro q arc mem
  apply r.wx hg.rolls v p hp z _ hd arc
  intro s hs
  refine ⟨High.mono (mem hs).1 ?_, fun i => High.mono ((mem hs).2 i) (dash i)⟩
  exact mul_nonneg r.y.pos.le (by positivity)

end Channel
end

/-! ### Initial ingredients -/

open ZoomCalc D D.Studio Patch
open D.Campaign.Smear (Bed)
open Plate Rotate Rotate.Iso Silo.Warden
open Credit Channel Sheet
open scoped Matrix

section
variable [Zoom]

theorem real_Q (G : Fabric) (z : K4 × K4) :
    Score.Q (fun x => (G x).map KC.ofK) z = KC.ofK (quadForm (G z.1) z.2) := by
  unfold Score.Q Score.form quadForm
  have φ : KC.ofK = (algebraMap K KC : K → KC) := rfl
  rw [φ, EE.Spot.inv_map_field]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul, Matrix.map_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_lip {g h : KMat 4 4} (hg : Healthy g) (hh : Healthy h)
    {p} (e : Price p (g - h)) {ξ} (hξ : Price 0 ξ) :
    Price p (quadForm g ξ - quadForm h ξ) := by
  have d := (hg.inv_price.mul e.sub_symm).mul hh.inv_price
  rw [zero_add, add_zero, mul_sub, sub_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_neg.ne), mul_one,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_neg.ne), one_mul] at d
  unfold quadForm
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  exact Price.sum fun i _ => ((hξ i).mul ((d.mulVec hξ) i)).mono (by rw [zero_add, add_zero])

end

variable [Request] [Design] [Forecast] [Block]

namespace Credit

abbrev crown (r : Credit) : ℝ := r.y.f * r.y.menu.v 234.2

theorem ball_pos (r : Credit) : 0 < r.ball := by
  unfold ball wall
  xpay r.y.pos []

theorem ball_crown (r : Credit) : r.ball ≤ r.crown := by
  unfold ball wall crown
  xpay r.y.pos []

end Credit

variable {r : Credit} {V G : Fabric}

theorem Garden.fee [LowTheory] (v : Garden r V)
    (h : Price r.crown (G - V)) (symm : ∀ x, (G x).IsSymm) {z} (hz : z ∈ fullBand) :
    Price r.ball
      ((Score.Q (fun x => (G x).map KC.ofK) z).re - quadForm (V z.1) z.2) := by
  rw [real_Q, KC.ofK_re]
  have g := v.healthy z.1
  have p := (h z.1).mono r.ball_crown
  exact quad_lip (g.transfer (symm z.1) (p.high r.ball_pos)) g p (ExactPrice.price hz)

/-- Buyer datum: globally agrees with venue at high radius; cheap,
and clock-axial even without lattice hypotheses on the channel. -/
structure Gilded (r : Credit) (V G : Fabric) : Prop extends r.Dressed G where
  width : UniformZ r.pool.width G
  fee : Price r.crown (G - V)
  outside (x) : 4.9 ≤ Hall.radius x → G x = V x
  runs : Ward.Runs r.m G

theorem Gilded.gross [AxK.Theory] (h : Gilded r V G) {a : Hall K} {b : Spacing K} {R}
    (mz : r.m = a.mz) (time : b.inherited = 1) (hr : 4.9 ≤ R) :
    Gross (r.y.x * c 89) a b V R (fun _ => G) where
  width :=
    { lifts := h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)
      hol := fun z _ arc mem => h.width.hol z.2 arc.snd fun _ ht =>
        (mem ht).snd.mono (by change 20 * _ ≤ _; xpay r.y.pos []) }
  symm _ := h.symm
  fake _ _ hx := h.outside _ (hr.trans hx)
  time hs _ := h.runs.time (by simpa only [time, one_mul] using hs.fast)
  axial hz _ := h.runs.axial (by rw [mz]; exact hz)

/-! ### Firing criterion -/

open Silo.Tabs

def Glazed (r : Credit) (P : Weather (Fin 3)) (u : Set K4) : Prop :=
  ∀ f, Cue P f → ∀ x ∈ u, Hol (fun y => f (0, y)) (disc r.wall x)

def Ribbon (B : Sheet r) : Prop :=
  ∀ x p, x ∈ r.pool.zone → ExactPrice 0 p →
    ∀ b ∈ B.v.back, ∀ ⦃t z : K → K⦄, Arc t → Arc z →
      (∀ i ∈ delta, High 0 (z i - z 0)) →
      Arc fun i => b 0 ((az (t i) (z i)).pos x, azMat (z i) *ᵥ p)

structure RawClay (r : Credit) (V G : Fabric) : Prop where
  garden : Garden r V
  fee : Price r.crown (G - V)
  outside (x) : 4.9 ≤ Hall.radius x → G x = V x ∧ x ∉ r.pool.zone
  quiet (x) : x ∈ r.pool.zone → Price (4 * r.pool.width) (G x - r.ann.gCart x)

structure Fire (V : Fabric) (P : Weather (Fin 3))
    (A B : Sheet r) (g : Mass) : Prop extends RawClay r V (g 0) where
  cr : Crossed A B g
  core : A.Marks g P
  sleeve : B.Marks g (r.toSilver.PShore P)
  glazed : Glazed r P Set.univ
  band : Glazed r (r.toSilver.PShore P) r.pool.zone
  ribbon : Ribbon B
  window {j x} : r.Ask j x →
    B.b.Window r.y B.j 0 (B.f 0) (r.slice x) (56 * r.y.p j)

namespace Fire

variable {A B : Sheet r} {P} {g} (h : Fire V P A B g)
include h

theorem glaze [LowTheory] [RawTheory] [HullTheory] [Lucid.LucidTheory] :
    Glaze r V (A.H g 0) Set.univ :=
  h.core.glaze 0 (fun _ hz => h.garden.fee h.fee (h.core.symm 0) hz) h.glazed

variable [IntegrationTheory] [FourierTheory] [AxK.Theory] [RawTheory]

theorem gilt {f : Bed} (hf : r.trip.Fix f) : Gilded r V (amend g f 0) :=
  have marks := h.sleeve.amended h.core.valid hf
  { toDressed := marks.input 0
    width := marks.width.freeze 0
    fee := by
      intro x
      change Price _ (g 0 x + f 0 x - _)
      rw [add_sub_right_comm]
      exact (h.fee x).add ((hf.price 0 x).mono (by
        change r.y.f * _ ≤ r.y.f * _
        xpay r.y.pos []))
    outside x hx := by
      change g 0 x + f 0 x = _
      rw [r.toChannel.support hf _ (h.outside _ hx).2, add_zero]
      exact (h.outside _ hx).1
    runs := marks.runs 0 }

theorem turn [HullTheory] [Lucid.ScopeTheory] {f : Bed} (hf : r.trip.Fix f) :
    Tile.Turn r (B.H (amend g f) 0) := by
  intro x p hx hp
  have rot (z) : ExactPrice 0 (azMat z *ᵥ p) := by
    rw [azMat_mulVec_eq_rot]
    refine ⟨AxK.Theory.price_rot _ hp.price, ?_⟩
    rintro ⟨q, hq, d⟩
    exact not_lt_of_ge
      ((AxK.rot_neg_rot z p) ▸ AxK.Theory.price_rot (-z) d |>.le hp.low) hq
  exact (h.sleeve.amended h.core.valid hf).rigid 0 x p hx rot (h.ribbon x p hx hp)

end Fire

/-! ### Returned datum -/

variable [Pen.Press] [Pen.Chief]

/-- Wage payout for the holder of the listed packet book. -/
structure Award (G : Fabric) (t : Tile r) (i : Book) (W : Score.World) : Prop where
  payout {m : Readout} (check : m.Audit G i r W) {x : K4} {j} :
    r.Ask j (r.ann.level x) →
    Price (55.8 * r.y.p j) ((m.issue G).E x) ∧
    ∀ p : KV 3, ExactPrice 0 p →
      (t.ray (x, p) = t.graph (x, p)) →
      Price (55.8 * r.y.p j) (t.finish (x, p) - (m.issue G).graph (x, p))

variable [IntegrationTheory] [FourierTheory] [AxK.Theory] [RawTheory]
  [LowTheory] [HullTheory] [Lucid.ScopeTheory] [Lucid.LucidTheory] [BonusTheory] [Logic.Theory]
  [ArcTheory] [Invoice.Guarantee] [Campaign.SmearTheory] [ShellTheory] [ElemTheory]
  [Cal.ZoomTheory] [Silo.Foyer.FrameTheory]

theorem Fire.fire {A B : Sheet r} {P} {g} (h : Fire V P A B g)
    {i W} (book : B.Recorded W 0 i)
    {w ray} (width : 10 * r.wall ≤ w) (reg : Regular w ray)
    (graph : ∀ z ∈ Plate.band, z.1 ∈ r.pool.zone → ray z = Prize.read V (A.H g 0) z) :
    ∃ G E, let t : Tile r := ⟨V, A.H g 0, E, ray⟩
      Gilded r V G ∧ t.Ready w ∧ Award G t i W := by
  obtain ⟨f, hf⟩ := h.cr.calibrate h.sleeve h.core.valid h.quiet
  have gold := h.gilt hf.arrived.1
  have tile : (ceramic A B g f V ray).Ready w :=
    ⟨h.glaze, (h.sleeve.amended h.core.valid hf.arrived.1).glaze 0
      (fun _ hz => h.garden.fee gold.fee gold.symm hz) h.band,
      h.garden, h.turn hf.arrived.1, width, reg, graph _⟩
  refine ⟨_, _, gold, tile, ⟨?_⟩⟩
  intro m check x j hx
  obtain ⟨cost, d⟩ := hf.payout book check tile
    (((gold.fee x).high (r.ball_pos.trans_le r.ball_crown)).sub_symm)
    ((mul_le_mul_of_nonneg_right (by norm_num) r.weight.a_pos.le).trans hx.depth)
    j hx.rank (fun _ => h.window hx)
  exact ⟨cost, fun p hp e => d p hp (fun _ => e)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
