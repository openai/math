module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Loading
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.CastleProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.Analysis.AsymptoticField.Piola


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Excursion Deep Set
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

namespace Thread

variable [Scale] [Hall]

/-- Final folding map on the root cylinder. -/
abbrev F := Hall.root.final
abbrev domain := Root.cylinder (3 * Hall.R)
abbrev h (x : AsymptoticVector3) := F.h (x 2)
abbrev J (x : AsymptoticVector3) := jacobianWithin Set.univ F x

/-- Stored entries: material impulse, string tags, normalized force
tags (guard stored as a deviation from 1). Stress multiplier not included. -/
abbrev Payload := AsymptoticVector3 × (AsymptoticVector3 × 𝓡) × AsymptoticVector3 × 𝓡 × 𝓡

def payload (w : Wire) (x : AsymptoticVector3) : Payload :=
  ((J x)⁻¹ᵀ *ᵥ w.momentum x,
   (J x *ᵥ w.raw.W x, w.raw.a x),
   (h x)⁻¹ • (J x *ᵥ w.tangent x),
   h x * w.weight x,
   w.guard x - 1)

/-- Store on the first hub component (`false`), zero on the second. -/
def packed (w : Wire) : Bool → AsymptoticVector3 → Payload
  | false => Fold.load F domain (payload w)
  | true => 0

def cassette (f : Bool → AsymptoticVector3 → Payload) (σ : 𝓡) : LaunchDepth.Cassette where
  w b x := (0, (f b x).1)
  badge := {
    W := fun b x => (f b x).2.1.1
    a := fun b x => (f b x).2.1.2 }
  F := {
    W := fun b x => (f b x).2.2.1
    a := fun b x => σ * (f b x).2.2.2.1
    d := fun b x => (f b x).2.2.2.2 + 1 }

end Thread

/-- Load a packet; the argument after `w` is the stress. -/
def Wire.thread [Scale] [Hall] (w : Wire) : 𝓡 → LaunchDepth.Cassette :=
  Thread.cassette (Thread.packed w)

namespace Thread

open Wire Metric Filter

variable [Scale] [Hall] [Params]

abbrev cylinder (b : Base) := b.tube F

abbrev Fits := Occupied Hall.root Hall.R

/-! ## Differential of threading -/

abbrev core (b : Base) := (cylinder b).space

lemma Fits.core_prop {b : Base} (hb : Fits b) : Root.Core (3 * Hall.R) (core b) where
  sub := fun _ => hb.cylinder_mem
  mem := Tube.space_near

lemma Fits.nhd {b} {x} (hb : Fits b) (hx : x ∈ core b) : domain ∈ 𝓝 x :=
  mem_of_superset ((cylinder b).isOpen_space.mem_nhds hx) hb.core_prop.sub

/-- The vertical stretch. -/
abbrev speed (x : AsymptoticVector3) := F.g (x 2)

/-- Spatially local assumptions in the core. -/
structure Spot (x : AsymptoticVector3) : Prop where
  axial : x 2 ∈ BufferedCylinder.axial
  narrow : ‖hor x‖ ≤ 1

lemma spot_core {b : Base} {x} (hx : x ∈ core b) : Spot x :=
  ⟨hx.1, Tube.hor_le_one hx⟩

section
variable [HallOK]

lemma good : F.Good Root.Z :=
  HallOK.castle.law.good HallOK.castle.last

lemma j_vert (x v : AsymptoticVector3) : (J x *ᵥ v) 2 = speed x * v 2 := by
  rw [J, jacobianWithin_mulVec, good.dirDerivWithin_apply]
  rfl

lemma det_norm {x : AsymptoticVector3} (hx : x 2 ∈ Fold.box Root.Z) : ‖(J x).det‖ = 1 := by
  rw [J, good.det, norm_mul, norm_pow]
  exact good.match_norm _ hx

namespace Spot

variable {x : AsymptoticVector3} (s : Spot x)

include s

omit [Hall] [Params] [HallOK] in
lemma box : x 2 ∈ Fold.box Root.Z :=
  Fold.subset_box _ (axial_subset s.axial)

lemma geometry : Asymptotic.Wind.Box F x ‖h x‖ ‖speed x‖ :=
  (good.axBox s.box s.narrow).toBox

lemma sharp (v : AsymptoticVector3) :
    ‖J x *ᵥ v‖ = max (‖h x‖ * ‖v‖) (‖speed x‖ * ‖v 2‖) := by
  rw [J, jacobianWithin_mulVec]
  exact s.geometry.norm_dirDerivWithin (good.reg.regAt univ_mem).diff v

lemma h_pos : 0 < h x := good.h_pos _ s.box

lemma vertical : 0 < speed x := good.g_pos _ s.box

lemma det_norm : ‖(J x).det‖ = 1 := Thread.det_norm s.box

lemma unit : IsUnit (J x).det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp
  (s.det_norm.symm ▸ zero_lt_one))

lemma balance : ‖h x‖ ^ 2 * ‖speed x‖ = 1 := good.match_norm _ s.box

variable [FarApart]

lemma speed_lo : dn 1e-20 ≤ ‖speed x‖ :=
  HallOK.castle.finalFold.high s.axial

lemma speed_hi : ‖speed x‖ ≤ dn 2 :=
  (HallOK.castle.finalFold.top s.axial).trans (by tfast)

lemma h_lo : dn (-1) ≤ ‖h x‖ := by trop [s.balance, s.speed_hi]

lemma h_hi : ‖h x‖ ≤ dn (-5e-21) := by trop [s.balance, s.speed_lo]

lemma jac_le : ‖J x‖ ≤ dn 2 := by
  rw [norm_matrix_le_iff_asymptoticUnitVec]
  intro j
  rw [s.sharp, norm_asymptoticUnitVec, mul_one]
  trop [s.h_hi, s.speed_hi, norm_le_pi_norm (asymptoticUnitVec j) 2, norm_asymptoticUnitVec (i := j)]

lemma jac_inv_le : ‖(J x)⁻¹‖ ≤ dn 4 :=
  (norm_inv_matrix_unit s.det_norm.ge s.jac_le).trans (by tfast)

end Spot

end

/-! ## Analyticity and support of the payload -/

section
variable {b : Base} {w : Wire}

lemma pay_support (gw : w.Good (cylinder b)) :
    Function.support (payload w) ⊆ core b := by
  intro x hx
  apply box_space _ (gw.support ?_)
  intro e
  apply hx
  simp only [pack, Prod.mk_eq_zero] at e
  obtain ⟨a, m, v, t, d⟩ := e
  simp [payload, m, v, t, d, Raw.a, Raw.W, a]

omit [Params] in
private lemma payload_disc_aux {w : 𝓡 → Wire} {u : 𝓡 → AsymptoticVector3}
    (p : Disc (fun z => (w z).pack (u z)))
    (e : Disc (fun z => h (u z))) (inv : Disc (fun z => (h (u z))⁻¹))
    (j : Disc (fun z => J (u z))) (ji : Disc (fun z => (J (u z))⁻¹)) :
    Disc (fun z => payload (w z) (u z)) :=
  (ji.transpose.mulVec p.snd.fst).prodMk
    (((j.mulVec p.fst.snd.fst).prodMk p.fst.snd.snd).prodMk
    ((inv.smul (j.mulVec p.snd.snd.snd.fst)).prodMk
    ((e.mul p.snd.snd.fst).prodMk p.snd.snd.snd.snd)))

variable [HallOK]

private lemma pack_reg (gw : w.Good (cylinder b)) : RegularOn (payload w) domain := by
  have p := gw.reg.mono (subset_univ domain)
  have e : RegularOn h domain :=
    (good.regular_h.after (RegularOn.id.apply 2)).mono (subset_univ domain)
  have inv := e.inv fun _ hx => (good.h_pos _ (Fold.subset_box _ hx.2)).ne'
  have j : RegularOn J domain := (good.reg.jacobianWithin_univ isOpen_univ).mono (subset_univ domain)
  have ji := j.matInv fun _ hx => norm_pos_iff.mp
    (zero_lt_one.trans_eq (det_norm (Fold.subset_box _ hx.2)).symm)
  exact (ji.transpose.mulVec p.snd.fst).prod
    (((j.mulVec p.fst.snd.fst).prod p.fst.snd.snd).prod
    ((inv.smul (j.mulVec p.snd.snd.snd.fst)).prod
    ((e.mul p.snd.snd.fst).prod p.snd.snd.snd.snd)))

/-- Follow a packet component analytically. Output discs may traverse
a long piece of input; use the anisotropic analytic box for this lift.
For the Jacobian as well: one may shift the probing disc slightly and
differentiate in that shift. -/
private lemma along {u : 𝓡 → AsymptoticVector3} (s : Spot (u 0)) (du : Disc u)
    (in_box : ∀ {z}, ‖z‖ < 1 → Close (u 0) (u z) ‖speed (u 0)‖)
    (p : Disc (fun z => w.pack (u z))) :
    Disc (fun z => payload w (u z)) := by
  have dj : Disc (fun z => J (u z)) := by
    let f := fun z y => F (u z + y)
    have r z : Regular (f z) := good.reg.after ((RegularOn.const _).add RegularOn.id)
    have d : ∀ᶠ y in 𝓝 0, Disc (fun z => f z y) := by
      filter_upwards [patch_nhds (g := ‖speed (u 0)‖)] with y hy
      refine s.geometry.disc (du.add (Disc.const y)) (fun z hz => (in_box hz).trans ?_)
      simpa [patch, Close] using hy
    simpa only [f, jacobianWithin_comp_add_left, add_zero] using Disc.cjac d
      (fun z _ => (r z).regAt univ_mem)
  have dz z (hz : ‖z‖ < 1) : ‖u z 2 - u 0 2‖ < 1 :=
    (norm_le_pi_norm ((u z) - (u 0)) 2).trans_lt (in_box hz).1
  have dh : Disc (fun z => h (u z)) := by
    refine (dj.entry 0 0).congr fun z _ => ?_
    rw [J, jacobianWithin_apply, good.dirDerivWithin_apply]
    simp [asymptoticUnitVec, h, dirDerivWithin_zero_dir]
  refine payload_disc_aux (w := fun _ => w) p dh ?_ dj ?_
  · exact dh.inv_of_norm_le (fun z hz => (good.h_eq s.box (dz z hz)).le)
  · exact dj.matInv_of_norm_le fun z hz =>
      (det_norm ⟨_, axial_subset s.axial, dz z hz⟩).trans_le s.det_norm.ge

variable [FarApart]

private lemma along_line (gw : w.Good (cylinder b)) {x} (hx : x ∈ core b)
    (v : AsymptoticVector3) (hv : ‖v‖ ≤ dn (-1000)) :
    Disc (fun z : 𝓡 => payload w (x + z • v)) := by
  have s := spot_core hx
  refine along (by simpa using s) ((Disc.const _).add (.smul .id (.const _))) ?_ ?_
  · intro z hz
    rw [zero_smul, add_zero, Close,
      add_sub_cancel_left, Pi.add_apply, add_sub_cancel_left,
      Pi.smul_apply, norm_smul, norm_smul]
    constructor <;> trop [s.speed_hi, norm_le_pi_norm v 2, hv, hz]
  exact (BDisc.of_cjet_line isOpen_univ gw.reg (fun x _ => gw.jet x)
    (mem_closedBall_zero_iff.mpr hv) (fun _ _ => trivial)).disc

lemma along_probe (hb : Fits b) (pl : w.Planar (cylinder b)) {x} (hx : x ∈ core b) :
    Disc (fun z => payload w ((cylinder b).around z x)) := by
  refine along ?_ (hb.ready.around_disc hx) ?_ (pl.along hx)
  · rw [hb.ready.around_zero hx]
    exact spot_core hx
  · rw [hb.ready.around_zero hx]
    exact fun hz => hb.around_close hb.last hx hz

private lemma pay_bound (gw : w.Good (cylinder b)) {x} (hx : x ∈ core b) :
    ‖payload w x‖ ≤ dn 20 := by
  have s := spot_core hx
  have p := (gw.jet x).norm
  simp only [pack, norm_prod_le_iff] at p
  rcases p with ⟨⟨_, bw, ba⟩, bm, bv, bt, bd⟩
  have mv (u : AsymptoticVector3) (bu : ‖u‖ ≤ dn 5) : ‖J x *ᵥ u‖ ≤ dn 7 :=
    (norm_mulVec_le ..).trans (by trop [s.jac_le, bu])
  have e : dn 5 ≤ dn 20 := by tfast
  simp only [payload, norm_prod_le_iff]
  refine ⟨(norm_mulVec_le ..).trans ?_, ⟨(mv _ bw).trans (by tfast), ba.trans e⟩, ?_, ?_, bd.trans e⟩
  · rw [Matrix.norm_transpose]
    trop [s.jac_inv_le, bm]
  · rw [norm_smul, norm_inv]
    trop [s.h_lo, mv _ bt]
  · rw [norm_mul]
    trop [s.h_hi, bv]

lemma packed_band (hb : Fits b) (gw : w.Good (cylinder b)) (k) :
    LaunchDepth.Band rootEval.R⁻¹ (packed w k) (dn 20) := by
  rw [rootEval_R]
  cases k with
  | true => exact LaunchDepth.Band.zero (by tfast) (by tfast)
  | false =>
      exact HallOK.castle.law.band_load (r := dn (-1000)) hb.core_prop (pack_reg gw).ni
        (inter_subset_left.trans (pay_support gw)) (by tfast) (fun _ => pay_bound gw)
        (by tfast) (by tfast) (by tfast) (by tfast) (fun _ => along_line gw)

end

/-! ## Loading the root -/

section
variable [HallOK]
variable {b : Base} {w : Wire}

lemma packed_same {x q} (hx : x ∈ domain) (e : Same (F x) q) :
    packed w false q = payload w x := (HallOK.castle.law.fits_load _).load_same hx e

lemma packed_tube (w : Wire) (k) : LaunchDepth.InTube (packed w k) (1/2) := by
  cases k with
  | true => exact .of_zero (fun _ _ => rfl)
  | false => exact HallOK.castle.law.load_inTube _

section
omit [HallOK] [Params]

lemma packed_disc {w : 𝓡 → Wire} (hw : Plot w) (k q) :
    Disc (fun z => packed (w z) k q) := by
  cases k with
  | true => exact Disc.const 0
  | false =>
      exact Fold.load_disc (f := fun z => payload (w z))
        (fun x => payload_disc_aux (u := fun _ => x) (hw x)
          (.const _) (.const _) (.const _) (.const _)) q

/-- Disc dependence on packet data. -/
lemma thread_plot {w : 𝓡 → Wire} (hw : Plot w) {σ : 𝓡 → 𝓡} (d : Disc σ) :
    LaunchDepth.Cassette.Plot (fun z => (w z).thread (σ z)) := by
  let p := packed_disc hw
  exact ⟨⟨fun b q => (Disc.const 0).prodMk (p b q).fst,
    fun b q => d.mul (p b q).snd.snd.snd.fst,
    fun b q => (p b q).snd.snd.fst,
    fun b q => (p b q).snd.snd.snd.snd.add (.const _)⟩,
    fun b q => (p b q).snd.fst.fst,
    fun b q => (p b q).snd.fst.snd⟩

end

lemma packed_cases (hb : Fits b) (gw : w.Good (cylinder b)) (k q) :
    (k = false ∧ ∃ x ∈ core b, Same (F x) q) ∨
    packed w k =ᶠ[𝓝 q] fun _ => 0 := by
  cases k with
  | true => exact Or.inr (Eventually.of_forall (fun _ => rfl))
  | false =>
      by_cases h : q ∈ Fold.Sat F (core b)
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (HallOK.castle.law.off_load hb.core_prop
          (inter_subset_left.trans (pay_support gw)) h)

variable [FarApart]

/-- Leaf tests push for the planar data. -/
lemma thread_leafy (hb : Fits b) :
    ∃ U : Leaf, U.Periodic ∧ ∀ {w : Wire},
      w.Good (cylinder b) → w.Planar (cylinder b) →
      ∀ σ, (w.thread σ).toSpool.Leafy (fun _ => U) := by
  have bs : ‖boost‖ ≤ dn 2e-20 := by tfast
  obtain ⟨U, hp, e⟩ := HallOK.castle.law.push b.pilot boost bs
  refine ⟨U, hp, ?_⟩
  intro w gw pl σ
  have d (k) : U.On (packed w k) := by
    cases k with
    | true => exact fun _ => Disc.const 0
    | false =>
      exact HallOK.castle.law.leaf_load hb.core_prop bs hp e
        (inter_subset_left.trans (pay_support gw)) (fun _ => along_probe hb pl)
  exact ⟨fun k x => (Disc.const 0).prodMk (d k x).fst,
    fun k x => (Disc.const σ).mul (d k x).snd.snd.snd.fst,
    fun k x => (d k x).snd.snd.fst,
    fun k x => (d k x).snd.snd.snd.snd.add (.const _)⟩

end

/-!
## Badge of a threaded cassette

The raw tags match an alternative force representation: a unit
direction (with guard in the inactive region), horizontal in the
planar case. This representation is valid at the seam thanks to
the shallow slope of the weighted tangent.
-/

local macro "cost" : tactic => `(tactic|
  ((try rw [rootEval_L]); (try rw [rootEval_R]); tfast))

variable {b : Base} {w : Wire} {x q : AsymptoticVector3}

/-- Snapshot payload values agreeing with cylindrical data. -/
structure At (w : Wire) (x : AsymptoticVector3) (σ : 𝓡)
    (c : LaunchDepth.Cassette) (k : Bool) (q : AsymptoticVector3) : Prop where
  N : c.w.N k q = (J x)⁻¹ᵀ *ᵥ w.momentum x
  W : c.badge.W k q = J x *ᵥ w.raw.W x
  a : c.badge.a k q = w.raw.a x
  tangent : c.F.W k q = (h x)⁻¹ • (J x *ᵥ w.tangent x)
  weight : c.F.a k q = σ * (h x * w.weight x)
  guard : c.F.d k q = w.guard x

structure Blank (c : LaunchDepth.Cassette) (k : Bool) (q : AsymptoticVector3) : Prop where
  N : c.w.N k q = 0
  W : c.badge.W k q = 0
  a : c.badge.a k q = 0
  tangent : c.F.W k q = 0
  weight : c.F.a k q = 0
  guard : c.F.d k q = 1

variable {σ : 𝓡} {c : LaunchDepth.Cassette} {k : Bool}

section
omit [Params]

lemma thread_x : (w.thread σ).w.x = 0 := rfl

lemma thread_dx : jacobianWithin univ ((w.thread σ).w.x k) q = 0 := by
  exact jacobianWithin_const_univ _

lemma thread_motion : (w.thread σ).motion hub = hub := by
  funext k q
  rw [LaunchDepth.Cassette.motion, LaunchDepth.Chart.motion, LaunchDepth.State.X, thread_x]
  simp

lemma blank_of (e : packed w k q = 0) : Blank (w.thread σ) k q := by
  constructor <;> simp [LaunchDepth.State.N, thread, cassette, e]

lemma thread_no_curl (e : packed w k =ᶠ[𝓝 q] fun _ => 0) :
    ccurl univ ((w.thread σ).w.N k) q = 0 :=
  (ccurl_congr (g := fun _ => 0) (e.mono fun _ h => (blank_of h).N)).trans (ccurl_const ..)

end

section
variable [HallOK]

lemma at_same (hb : Fits b) (hx : x ∈ core b) (e : Same (F x) q) :
    At w x σ (w.thread σ) false q := by
  have a := packed_same (w := w) (hb.core_prop.sub hx) e
  constructor <;> simp [LaunchDepth.State.N, thread, cassette, a, payload]

lemma blank_out (e : q ∉ LaunchDepth.tube (1/2)) : Blank (w.thread σ) k q :=
  blank_of ((packed_tube w k).eq_zero e)

lemma thread_force_support : LaunchDepth.InTube ((w.thread σ).F.a k) (1/2) :=
  LaunchDepth.InTube.of_zero fun _ e => (blank_out e).weight

private lemma Spot.inv_asymptoticUnitVec (s : Spot x) :
    (J x)⁻¹ᵀ *ᵥ asymptoticUnitVec 2 = (speed x)⁻¹ • asymptoticUnitVec 2 := by
  have e : (J x)ᵀ *ᵥ asymptoticUnitVec 2 = speed x • asymptoticUnitVec 2 := by
    refine dotProduct_eq_iff.mp fun _ => ?_
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, smul_dotProduct,
      asymptoticUnitVec_dotProduct, asymptoticUnitVec_dotProduct, j_vert, smul_eq_mul]
  rw [← inv_smul_smul₀ s.vertical.ne' (asymptoticUnitVec 2), ← e,
    Matrix.mulVec_smul, invT_mulVec _ s.unit]
  rw [e, inv_smul_smul₀ s.vertical.ne']

private lemma either (hb : Fits b) (gw : w.Good (cylinder b)) (σ k q) :
    (∃ x ∈ core b, At w x σ (w.thread σ) k q) ∨ Blank (w.thread σ) k q := by
  rcases packed_cases hb gw k q with ⟨rfl, x, hx, e⟩ | h
  · exact Or.inl ⟨x, hx, at_same hb hx e⟩
  · exact Or.inr (blank_of h.self_of_nhds)

variable [FarApart]

lemma tiny_drift (hx : x ∈ core b) {v : AsymptoticVector3} (hv : ‖v 2‖ ≤ slope (cylinder b) x) :
    ‖speed x‖ * ‖v 2‖ / ‖h x‖ ≤ dn (-0.002) := by
  rw [Wire.slope, Tube.depthCost, show (cylinder b).depth x = ‖speed x‖ * dn 1e-10 from rfl] at hv
  trop [hv, (spot_core hx).balance]

private structure Sound (σ : 𝓡) (c : LaunchDepth.Cassette)
    (k : Bool) (q : AsymptoticVector3) : Prop where
  guard : max ‖c.F.W k q‖ ‖c.F.d k q‖ = 1
  thin : ‖c.F.W k q 2‖ ≤ rootEval.L⁻¹ ^ 6
  safe : c.badge.a k q ≠ 0 → rootEval.R⁻¹ ≤ ‖c.badge.W k q‖
  off : c.badge.a k q = 0 → c.F.a k q = 0
  agree : c.badge.a k q ≠ 0 → c.F.d k q = 0 ∧
    ∃ l : 𝓡, 0 < l ∧ c.badge.W k q = l • c.F.W k q ∧
      c.F.a k q = σ * c.badge.a k q ^ 2 * l

omit [HallOK] in
private lemma weight_pos (gw : w.Good (cylinder b)) (ha : w.raw.a x ≠ 0) :
    0 < w.weight x := by
  refine lt_of_le_of_ne (gw.nonneg x) ?_
  intro e
  have h := (gw.compatible x).symm
  rw [← e, zero_smul] at h
  exact (norm_pos_iff.mp ((show 0 < dn (-250) by cost).trans_le (gw.safe x ha).1))
    ((smul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha))

private lemma At.sound (o : At w x σ c k q) (gw : w.Good (cylinder b))
    (hx : x ∈ core b) : Sound σ c k q := by
  have s := spot_core hx
  have t := tiny_drift hx (gw.shallow_tangent hx)
  have hpos := s.h_pos
  have hp := norm_pos_iff.mpr hpos.ne'
  constructor
  · rw [o.guard, o.tangent, norm_smul, norm_inv, s.sharp]
    trop [hp, t, gw.norm x]
  · rw [o.tangent, Pi.smul_apply, norm_smul, j_vert, norm_mul, norm_inv,
      mul_comm, ← div_eq_mul_inv]
    exact t.trans (by cost)
  · rw [o.a, o.W, s.sharp]
    intro ha
    refine le_max_of_le_left ?_
    rw [rootEval_R]
    trop [s.h_lo, (gw.safe x ha).1]
  · rw [o.a, o.weight]
    intro ha
    rw [gw.inactive x ha, mul_zero, mul_zero]
  · rw [o.a, o.guard, o.W, o.weight, o.tangent]
    intro ha
    have hw := weight_pos gw ha
    refine ⟨(gw.safe x ha).2, h x * w.weight x / w.raw.a x ^ 2, ?_, ?_, ?_⟩
    · exact div_pos (mul_pos hpos hw) (sq_pos_of_ne_zero ha)
    · have e : h x * w.weight x / w.raw.a x ^ 2 * (h x)⁻¹ =
          (w.raw.a x ^ 2)⁻¹ * w.weight x := by field_simp
      rw [smul_smul, e, ← Matrix.mulVec_smul, mul_smul,
        gw.compatible, inv_smul_smul₀ (pow_ne_zero _ ha)]
    · field_simp

private lemma sound (hb : Fits b) (gw : w.Good (cylinder b)) (σ k q) :
    Sound σ (w.thread σ) k q := by
  rcases either hb gw σ k q with ⟨x, hx, o⟩ | d
  · exact o.sound gw hx
  · constructor
    · rw [d.tangent, d.guard]; simp
    · rw [d.tangent, Pi.zero_apply, norm_zero]; cost
    · exact fun ha => absurd d.a ha
    · exact fun _ => d.weight
    · exact fun ha => absurd d.a ha

lemma thread_a_band (hb : Fits b) (gw : w.Good (cylinder b))
    (hs : ‖σ‖ ≤ ‖stressRadius‖) (k) :
    LaunchDepth.Band rootEval.R⁻¹ ((w.thread σ).F.a k) (rootEval.L⁻¹ ^ 64 * rootEval.R⁻¹ ^ 3) :=
  ((LaunchDepth.Band.const (by cost) hs).mul (packed_band hb gw k).snd.snd.snd.fst).weaken (by cost)

/-- Certificate for any single packet, including at alias comparisons. -/
lemma thread_ok (hb : Fits b) (gw : w.Good (cylinder b)) (hs : ‖σ‖ ≤ ‖stressRadius‖) :
    (w.thread σ).OK rootEval σ := by
  have d := sound hb gw σ
  have f := packed_band hb gw
  have m : dn 20 ≤ rootEval.R := by cost
  exact {
    state := {
      bx := fun _ => LaunchDepth.Band.zero (by cost) (by cost)
      bN := fun k => (f k).fst.weaken m
      dx := fun _ _ => by rw [thread_dx, norm_zero]; cost
      supp := fun _ => LaunchDepth.InTube.mono (s := 1/2)
        (LaunchDepth.InTube.of_zero (fun _ e => Prod.ext rfl (blank_out e).N)) (by norm_num) }
    force := {
      ba := fun k => (thread_a_band hb gw hs k).weaken (by cost)
      bW := fun k => (f k).snd.snd.fst.rebind fun q =>
        (le_max_left ..).trans (d k q).guard.le
      bd := fun k => ((f k).snd.snd.snd.snd.add
        (.const (x := 1) (by cost) (by rw [norm_one]; cost))).rebind fun q =>
        (le_max_right ..).trans (d k q).guard.le
      thin := fun k q => (d k q).thin
      guard := fun k q => (d k q).guard
      supp := fun _ => thread_force_support.mono (by norm_num) }
    badge := {
      bW := fun k => (f k).snd.fst.fst.weaken m
      ba := fun k => (f k).snd.fst.snd.weaken m
      supp_W := fun _ => LaunchDepth.InTube.of_zero fun _ e => (blank_out e).W
      supp_a := fun _ => LaunchDepth.InTube.of_zero fun _ e => (blank_out e).a
      safe := fun k q => (d k q).safe
      off := fun k q => (d k q).off
      agrees := fun k q => (d k q).agree }
    supp_N := fun _ => LaunchDepth.InTube.of_zero fun _ e => (blank_out e).N }

lemma thread_guard (hb : Fits b) (gw : w.Good (cylinder b))
    (ha : (w.thread σ).F.a k q ≠ 0) : (w.thread σ).F.d k q = 0 :=
  let o := sound hb gw σ k q
  (o.agree (mt o.off ha)).1

/-! ## Extra vertical and horizontal conclusions in the planar case -/

structure Flat (c : LaunchDepth.Cassette) (k : Bool) (q : AsymptoticVector3) : Prop where
  N (i : Fin 3) : i ≠ 2 → c.w.N k q i = 0
  small : ‖c.w.N k q‖ ≤ dn (-8e-21)
  badge : c.badge.W k q 2 = 0
  horizontal : c.F.W k q 2 = 0

lemma thread_flat (hb : Fits b) (gw : w.Good (cylinder b))
    (pl : w.Planar (cylinder b)) (σ k q) : Flat (w.thread σ) k q := by
  rcases either hb gw σ k q with ⟨x, hx, o⟩ | d
  · have s := spot_core hx
    let a := w.momentum x 2
    have v : w.momentum x = a • asymptoticUnitVec 2 := by
      apply ext_hor
      · rw [pl.vertical, map_smul, hor_asymptoticUnitVec_two, smul_zero]
      · simp [asymptoticUnitVec, a]
    have ma : ‖a‖ ≤ dn 2e-22 := (norm_le_pi_norm _ _).trans (gw.mom x)
    have e := o.N
    rw [v, Matrix.mulVec_smul, s.inv_asymptoticUnitVec] at e
    constructor
    · intro i hi; rw [e]; simp [asymptoticUnitVec, hi]
    · rw [e, norm_smul, norm_smul, norm_inv, norm_asymptoticUnitVec]
      trop [ma, s.speed_lo]
    · rw [o.W, j_vert, pl.raw_horizontal, mul_zero]
    · rw [o.tangent, Pi.smul_apply, j_vert, pl.tangent_horizontal, mul_zero, smul_zero]
  · constructor
    · intro i _; rw [d.N]; rfl
    · rw [d.N, norm_zero]; cost
    · rw [d.W]; rfl
    · rw [d.tangent]; rfl

end

/-! ## Geometry of the thread root -/

private def place (n : 𝓡) (x : AsymptoticVector3) := shift n (F x)

omit [Params] in
private lemma place_jac (n) : jacobianWithin univ (place n) x = J x := by
  exact jacobianWithin_add_const F _

variable [HallOK]

abbrev ambient := castleMap Hall.root
abbrev R := jacobianWithin univ (hub false)

lemma ambient_det (x) : (jacobianWithin univ ambient x).det = 1 :=
  (HallOK.castle.law.warp (i := Hall.root.n) le_rfl).det x

lemma placed (hx : x ∈ domain) : ambient x = hub false (F x) :=
  HallOK.castle.law.placed HallOK.castle.last _ hx

lemma placed_same (hx : x ∈ domain) (e : Same (F x) q) : ambient x = hub false q :=
  (placed hx).trans (congrArg (Hall.r • ·) (ring_repeats.on_same e))

lemma placed_jac (hx : domain ∈ 𝓝 x) : jacobianWithin univ ambient x = R (F x) * J x := by
  refine (jacobianWithin_congr (g := hub false ∘ F) (eventually_of_mem hx fun _ => placed)).trans ?_
  have r : Regular (hub false) := (RegularOn.const _).smul ring_regular
  exact jacobianWithin_comp (r.regAt univ_mem).diff (good.reg.regAt univ_mem).diff

lemma hub_det (hx : x ∈ domain) : (R (F x)).det = Hall.r ^ 3 := by
  change (jacobianWithin univ (fun p => _ • ring p) _).det = _
  rw [det_jacobianWithin_smul_left, ring_det (p := F x)
    (HallOK.castle.law.rim HallOK.castle.last hx), mul_one]

lemma det_jac (hx : domain ∈ 𝓝 x) : (J x).det = (Hall.r ^ 3)⁻¹ := by
  have e := ambient_det x
  rw [placed_jac hx, Matrix.det_mul, hub_det (mem_of_mem_nhds hx)] at e
  exact eq_inv_of_mul_eq_one_right e

/-! ## Curl and divergence

Use pullback identities for $d$: the material one-form is threaded as
a one-form; the horizontal source flux as a two-form up to
constant determinant and tension multiplier. -/

private lemma place_regular (n) : Regular (place n) := good.reg.add (.const _)

variable [FarApart]

variable (hb : Fits b) (gw : w.Good (cylinder b)) (hs : ‖σ‖ ≤ ‖stressRadius‖)

include hb gw hs

lemma thread_curl (hx : x ∈ core b) (e : Same (F x) q) :
    ccurl univ ((w.thread σ).w.N false) q =
      (J x).det⁻¹ • (J x *ᵥ w.raw.ω x) := by
  obtain ⟨n, hn, rfl⟩ := e
  let c := w.thread σ
  let N := c.w.N false
  have ev : (fun y => (jacobianWithin univ (place n) y)ᵀ *ᵥ N (place n y)) =ᶠ[𝓝 x] w.momentum := by
    filter_upwards [(cylinder b).isOpen_space.mem_nhds hx] with y hy
    have o : At w y σ c false (place n y) := at_same hb hy ⟨n, hn, rfl⟩
    rw [place_jac]
    unfold N
    rw [o.N, mulVec_invT _ (spot_core hy).unit]
  have m := ccurl_congr ev
  have hr : Regular N := ((thread_ok hb gw hs).state.bN false).reg
  rw [ccurl_pull ((place_regular n).regAt univ_mem) (hr.regAt univ_mem),
    place_jac, gw.curl] at m
  rw [← m, mulVec_adj, inv_smul_smul₀ (spot_core hx).unit.ne_zero]
  rfl

lemma thread_small_curl (k q) :
    ‖ccurl univ ((w.thread σ).w.N k) q‖ ≤ rootEval.L⁻¹ ^ 48 * Deep.delta := by
  rcases packed_cases hb gw k q with ⟨rfl, x, hx, e⟩ | e
  · have s := spot_core hx
    rw [thread_curl hb gw hs hx e, norm_smul, norm_inv, s.det_norm, s.sharp,
      rootEval_L]
    trop [s.h_lo, s.h_hi, gw.omega x, tiny_drift hx (gw.shallow_omega hx)]
  · rw [thread_no_curl e, norm_zero]; cost

lemma thread_div (pl : w.Planar (cylinder b)) (k : Bool) :
    cdiv univ (fun q => (w.thread σ).F.a k q • (w.thread σ).F.W k q) = 0 := by
  funext q
  let c := w.thread σ
  let T := fun q => c.F.a k q • c.F.W k q
  rcases packed_cases hb gw k q with ⟨rfl, x, hx, ⟨n, hn, rfl⟩⟩ | e
  · let f := fun x => w.weight x • w.tangent x
    have ev : (fun y => (jacobianWithin univ (place n) y).adjugate *ᵥ T (place n y)) =ᶠ[𝓝 x]
        fun y => (σ * (Hall.r ^ 3)⁻¹) • f y := by
      filter_upwards [(cylinder b).isOpen_space.mem_nhds hx] with y hy
      have o : At w y σ c false (place n y) := at_same hb hy ⟨n, hn, rfl⟩
      dsimp only [T, f]
      rw [place_jac, o.weight, o.tangent, smul_smul, Matrix.mulVec_smul, adj_mulVec,
        det_jac (hb.nhd hy), smul_smul, smul_smul]
      congr 1
      have h := (spot_core hy).h_pos
      field_simp
    have d := (thread_ok hb gw hs).force
    have r : Regular T := (d.ba _).reg.smul (d.bW _).reg
    have p := cdiv_congr ev
    rw [cdiv_pull ((place_regular n).regAt univ_mem) (r.regAt univ_mem),
      place_jac, cdiv_smul_post,
      show cdiv univ f x = 0 from pl.div x, smul_zero] at p
    exact (mul_eq_zero.mp p).resolve_left (spot_core hx).unit.ne_zero
  · exact (cdiv_congr (f := T) (g := fun _ => 0) (e.mono fun _ h => by
        dsimp only [T, c]
        rw [(blank_of h).weight, zero_smul])).trans (cdiv_const ..)

/-! ## Physical reading -/

/-- Physical readout, including outside the core. -/
lemma thread_reads [Day] [Deep.API] : kit.Boundary w ((w.thread σ).read hub) := by
  have p := root_photo (thread_ok hb gw hs)
  intro x
  change (w.thread σ).read hub (ambient x) =
    (jacobianWithin univ ambient x *ᵥ _, jacobianWithin univ ambient x *ᵥ _, _)
  by_cases hx : x ∈ core b
  · have d := hb.core_prop.sub hx
    have t : F x ∈ LaunchDepth.tube (4/5) :=
      LaunchDepth.tube_mono (by norm_num) (HallOK.castle.law.image d)
    have o := at_same (w := w) (σ := σ) hb hx (Same.refl _)
    have eq := p.value false t
    rw [thread_motion, thread_curl hb gw hs hx (Same.refl _), o.W, o.a] at eq
    rw [placed d, eq, placed_jac (hb.nhd hx)]
    rw [Matrix.mulVec_smul, smul_smul, ← mul_inv, ← Matrix.det_mul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← placed_jac (hb.nhd hx), ambient_det, inv_one, one_smul]
  · have off : w.pack x = 0 := by
      by_contra h
      exact hx (box_space _ (gw.support h))
    have o : w.raw x = 0 := congrArg Prod.fst off
    simp only [Raw.ω, Raw.W, Raw.a, o, Prod.fst_zero, Prod.snd_zero, Matrix.mulVec_zero]
    change _ = 0
    by_contra h
    have m := p.supp h
    rw [thread_motion] at m
    obtain ⟨k, q, hq, eq⟩ := LaunchDepth.Chart.mem_image_iff.mp m
    rcases packed_cases hb gw k q with ⟨rfl, y, hy, e⟩ | blank
    · exact hx ((ambient.injective ((placed_same (hb.core_prop.sub hy) e).trans eq)) ▸ hy)
    · have z : q ∈ LaunchDepth.tube (4/5) := LaunchDepth.tube_mono (by norm_num) hq
      have v := p.value k z
      have d := blank_of (σ := σ) blank.self_of_nhds
      rw [thread_motion, eq] at v
      dsimp only at v
      rw [thread_no_curl blank, d.W, d.a, Matrix.mulVec_zero, smul_zero] at v
      exact h v

/-! ## Suitability for deep launch -/

lemma thread_fit (pl : w.Planar (cylinder b)) :
    (w.thread σ).toSpool.Fit rootEval Deep.delta := by
  have o := thread_ok hb gw hs
  exact {
    pos := by cost
    small := by cost
    floor := by cost
    state := o.state
    force := o.force
    x := fun k q => by rw [thread_x, Pi.zero_apply, Pi.zero_apply, norm_zero]; cost
    dx := fun _ _ => by rw [thread_dx, norm_zero]; cost
    N := fun k q => (thread_flat hb gw pl σ k q).small.trans (by cost)
    curl := thread_small_curl hb gw hs
    tiny := fun k => (thread_a_band hb gw hs k).bound
    supp_N := o.supp_N
    supp_a := fun _ => thread_force_support
    supp_W := fun _ => LaunchDepth.InTube.of_zero fun _ e => (blank_out e).tangent
    supp_d := fun _ => LaunchDepth.InTube.of_zero fun _ e => sub_eq_zero.mpr (blank_out e).guard
    safe := fun _ _ => thread_guard hb gw
    transverse := fun k q => (thread_flat hb gw pl σ k q).horizontal }

omit gw hs

/-- Launch certificate for the full leaf-tested family. -/
lemma launch {w : 𝓡 → Wire} (plot : Plot w)
    (hw : ∀ z, ‖z‖ < 1 → (w z).Good (cylinder b))
    (pl : ∀ z, ‖z‖ < 1 → (w z).Planar (cylinder b)) :
    LaunchDepth.Cassette.Launch rootEval Deep.delta reserve (fun z => stressRadius * z)
      (fun z => (w z).thread (stressRadius * z)) := by
  have p := thread_plot plot ((Disc.const stressRadius).mul Disc.id)
  have hs {z : 𝓡} (h : ‖z‖ < 1) : ‖stressRadius * z‖ ≤ ‖stressRadius‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h.le
  have fit {z} (h : ‖z‖ < 1) := thread_fit hb (hw z h) (hs h) (pl z h)
  have flat {z} (h : ‖z‖ < 1) := thread_flat hb (hw z h) (pl z h) (stressRadius * z)
  obtain ⟨t, periodic, leaf⟩ := thread_leafy hb
  refine {
    spool := {
      plot := p.spool
      fit := fun h => fit h
      stress := ?_
      planar := {
        x := thread_x
        zero := ⟨fun _ _ => rfl, fun k q => (flat (by simp) k q).N⟩
        tangent := ?_ }
      leaf := ⟨fun _ => t, fun _ => periodic, fun z h => leaf (hw z h) (pl z h) _⟩ }
    weak := {
      ample := by cost
      div := fun h => thread_div hb (hw _ h) (hs h) (pl _ h)
      neg := p.spool.negative (fun _ h => fit h) (by cost) }
    badges := p.badge
    badge := fun h => (thread_ok hb (hw _ h) (hs h)).badge
    horizontal := fun h k q => (flat h k q).badge }
  · funext k q
    change stressRadius * 0 * _ = 0
    rw [mul_zero, zero_mul]
  · intro j hj
    refine (EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const _ _)
    filter_upwards [Metric.ball_mem_nhds (0 : 𝓡) zero_lt_one] with z hz
    rcases j with ⟨k, q, _|_, i⟩
    · rfl
    · exact (flat (mem_ball_zero_iff.mp hz) k q).N i hj

end Thread
end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
