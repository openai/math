module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Stitch.Landing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Crossing construction for both types of step

Launch the solver with the frame at home given by the knot heights.
Upon arrival the seam handles the change of frames. It remains to
check we realize a landing, and do so accurately; that depends on the
type of step.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function


namespace Stitch

variable [Scale]

/-- Backward coordinate change. Both frames start in the same
shape, so nominally this is the identity map. -/
def changeover (F J : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 := invFun F ∘ J

variable [Params]

/-- Compatibility of frames. On marks with small gap, the feet on the
guides change over into the guides. -/
structure Seam (s : Shape) (F J : AsymptoticVector3 → AsymptoticVector3) : Prop where
  old : Sway s maxRate F
  new : Sway s maxRate J
  keeps : ∀ x, s.mark x → ‖K x‖ < 1 → ∀ b,
    changeover F J (mk3 (hor x) (guideZ b)) 2 = guideZ b

variable {s : Shape}

/-- The adjustment of heights makes exactly this condition true. -/
theorem Landing.seam [FarApart] {R F lead} (h : Landing s R F lead) :
    Seam s F (home s (ashore s F lead)) := by
  refine ⟨h.sway, (sway_home h.sway.good h.pace h.fits).max, ?_⟩
  intro x hx hk b
  have hs := h.sway.good
  let u := s.span⁻¹ • hor x
  have hu : u ⬝ᵥ u ≤ 1 / 2 := by
    have hb : L x ≤ s.span / 100 := hs.near_disk hx hk
    have hb' := div_le_div_of_nonneg_right hb hs.span_pos.le
    rw [div_right_comm s.span, div_self hs.span_pos.ne'] at hb'
    unfold u
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← L_sq_dot,
      ← mul_assoc, ← pow_two, ← mul_pow, inv_mul_eq_div]
    exact (pow_le_pow_left₀ (div_nonneg (L_nonneg x) hs.span_pos.le) hb' 2).trans (by norm_num)
  let y := s.span • u
  have e : mk3 (hor x) (guideZ b) = atGuide s.span b u := by
    rw [atGuide, smul_inv_smul₀ hs.span_pos.ne']
  have k : home s (ashore s F lead) (atGuide s.span b u) =
      F (foot F (guideZ b) y) := by
    rw [home_guide hs, ashore_eq hu, extract, add_sub_cancel]
    exact ext_hor (by rw [hor_mk3, hor_foot h.sway.near]) rfl
  rw [e, changeover, comp_apply, k, h.sway.near.left, foot_two]

namespace Seam

variable {F J : AsymptoticVector3 → AsymptoticVector3}

theorem reg (h : Seam s F J) : Regular (changeover F J) :=
  h.old.regular_inv.comp h.new.reg (fun _ _ => trivial)

private theorem good (h : Seam s F J) : s.Good := h.old.good

private theorem near (h : Seam s F J) : Near size (changeover F J) :=
  h.old.near.inv.comp h.new.near

private theorem equiv (h : Seam s F J) : Equivariant (changeover F J) :=
  (h.old.equiv.backward h.old.near.left h.old.near.right).comp h.new.equiv

/-- Vertical slip proportional to gap by guide preservation. -/
private theorem vertical (h : Seam s F J) {x} (hx : s.mark x) :
    ‖changeover F J x 2 - x 2‖ ≤ size * ‖K x‖ := by
  let d := (changeover F J - id : AsymptoticVector3 → AsymptoticVector3)
  change ‖d x 2‖ ≤ _
  rcases (h.good.box hx).vert_le.eq_or_lt with hk | hk
  · rw [hk, mul_one]
    exact (norm_le_pi_norm _ _).trans (h.near.disp.bound x)
  obtain ⟨b, hb⟩ := exists_norm_K_gap hk.le
  let y := mk3 (hor x) (guideZ b)
  have hy : d y 2 = 0 := by simp [d, y, h.keeps _ hx hk]
  have hd : ‖x - y‖ = ‖K x‖ := by simp [norm_asymptoticVector3 (x - y), y, hb]
  simpa [hy, hd] using
    (norm_le_pi_norm (d x - d y) 2).trans (h.near.disp.lip x y)

private theorem offset (h : Seam s F J) {x} (hx : s.mark x) :
    ‖coord x (changeover F J x)‖ ≤ size := by
  rw [norm_coord]
  trop [norm_L x, h.equiv.transverse h.near x, h.vertical hx]

private theorem offset_cell (h : Seam s F J) {x y} (hx : s.mark x) (hy : y ∈ cell x) :
    ‖Sinv x (changeover F J y - y)‖ ≤ size := by
  have hs := h.good
  have h0 := h.offset (hs.mark_cell hx hy)
  rw [coord, norm_Sinv] at h0
  rw [norm_Sinv, ← (hs.box hx).norm_L_eq hy, ← (hs.box hx).norm_K_eq hy]
  exact h0

private theorem offset_dist (h : Seam s F J) {x} (hx : s.mark x) :
    dist (changeover F J x) x ≤ longLen x * size := by
  have k := (h.good.box hx).S_Sinv (changeover F J x - x)
  rw [dist_eq_norm, ← k]
  exact ((S x).le_opNorm _).trans (mul_le_mul (norm_S_le x) (h.offset hx)
    (norm_nonneg _) (longLen_nonneg x))

/-- If the image is marked then the preimage is too. Iterate the
inverse-map contraction, staying in the image's cell. -/
private theorem mark (h : Seam s F J) (x) (hx : s.mark (changeover F J x)) :
    s.mark x := by
  let y := changeover F J x
  have k : x ∈ closure (cell y) := by
    rw [← h.near.left x]
    refine h.near.inv_mem_closure (mem_cell_self y) (fun z hz => ?_)
    change ‖coord y _‖ < 1
    rw [coord, sub_sub_cancel_left, map_neg, norm_neg]
    exact (h.offset_cell hx hz).trans_lt size_lt
  obtain ⟨z, hz, he⟩ := Metric.mem_closure_iff.mp k (de (-120)) (Real.exp_pos _)
  rw [dist_eq_norm] at he
  exact h.good.mark_of_dist_lt (h.good.mark_cell hx hz) he

private theorem length (hs : s.Good) {x} (hx : s.mark x) : longLen x = s.clip x :=
  (hs.reach hx).trans (min_eq_left (hs.height_le (hs.norm_le hx))).symm

private theorem rig_change (h : Seam s F J) {x r} (hr : 0 < r)
    (f : RigOn F (ball (changeover F J x) r)) (j : RigOn J (ball x r)) :
    RigOn (changeover F J) (ball x r) :=
  (h.old.near.rig_inv hr f).comp j
    (fun _ hy => (h.new.near.isometry.dist_eq ..).trans_lt hy)

variable [FarApart]

private theorem inside (h : Seam s F J) {x} (hx : s.mark x) :
    changeover F J x ∈ ball x (s.clip x / maxRate) := by
  rw [← length h.good hx]
  exact (h.offset_dist hx).trans_lt
    (by trop [(h.good.box hx).long_pos, d_big, rate_big])

private theorem rig (h : Seam s F J) {x} (hx : s.mark x) :
    RigOn (changeover F J) (ball x (s.clip x / maxRate)) := by
  have hp := div_pos (Shape.clip_pos h.good x) h.old.pace.pos
  refine h.rig_change hp ((h.old.rig x).mono ?_) (h.new.rig x)
  exact fun _ hy => (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt hy (h.inside hx))

/-- Jet in label units: use cell offset bound and analyticity at the long scale. -/
private theorem jet (h : Seam s F J) {x} (hx : s.mark x) {v} (hv : ‖v‖ < 1) :
    JetBound {w | ‖w‖ ≤ te (-0.5)} (fun w => coord x (changeover F J (pos x w)) - w)
      v (de (-1.6)) := by
  have hs := h.good
  have hb := hs.box hx
  let d := (changeover F J - id : AsymptoticVector3 → AsymptoticVector3)
  have e : (fun w => coord x (changeover F J (pos x w)) - w) =
      fun w => Sinv x (d (pos x w)) := by
    funext w
    rw [coord, ← sub_add_sub_cancel _ (pos x w) x, map_add, pos_sub_self, hb.Sinv_S,
      add_sub_cancel_right]
    rfl
  rw [e]
  set y := pos x v
  have hy : y ∈ cell x := hb.pos_mem_cell.mpr hv
  have hm := hs.mark_cell hx hy
  have halign : s.clip y = longLen x := by
    rw [← length hs hm]
    simp [longLen, hb.norm_L_eq hy, hb.norm_K_eq hy]
  let U := ball v (te (-0.5))
  have reach : MapsTo (pos x) U (ball y (s.clip y / maxRate)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm, halign]
    unfold y
    rw [pos, pos, add_sub_add_left_eq_sub, ← map_sub]
    unfold U at hw
    rw [mem_ball, dist_eq_norm] at hw
    trop [(S x).le_opNorm (w - v), hw, hb.long_pos, norm_S_le x, rate_big]
  have p : RigOn (pos x) U :=
    (RigOn.const x).add ((RigOn.id (s := U)).map (S x))
  have k : RigOn d (ball y (s.clip y / maxRate)) := (h.rig hm).sub RigOn.id
  refine cjet_of_rigOn_ball (Real.exp_pos _) ((k.comp p reach).map (Sinv x)) ?_ ?_
  · have ni : NearlyInternal d := h.reg.ni.sub NearlyInternalOn.id
    exact (ni.comp ((regular_pos x).ni.mono (subset_univ _)) (fun _ _ => trivial)).clm _
  · intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hw' : ‖w‖ < 1 := by trop [hw, hv, rate_big]
    exact (h.offset_cell hx (hb.pos_mem_cell.mpr hw')).trans (by trop [d_big])

theorem close (h : Seam s F J) : Data.Close s (changeover F J) :=
  ⟨h.reg, h.mark, h.equiv, fun _ hx _ hv => h.jet hx hv⟩

/-- Uniform jet off the marks too; for near-internality of Jacobians. -/
private theorem coarse (h : Seam s F J) (x) :
    CJetOffset {v | ‖v‖ ≤ de (-61)} (changeover F J) x (de (-61)) := by
  have k := h.rig_change h.old.fine_pos (h.old.fine _) (h.new.fine x)
  have le : de (-61) ≤ ‖s.m‖ / maxRate := by trop [h.good.m_ge, d_big, rate_big]
  have b := h.near.lip.offset zero_le_one h.reg.ni (Real.exp_pos _)
    (k.mono (ball_subset_ball le))
  rwa [one_mul] at b

theorem disc {F J : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : ∀ z, ‖z‖ < 1 → Seam s (F z) (J z))
    (f : ∀ x, Disc fun z => F z x) (j : ∀ x, Disc fun z => J z x)
    (x) (hx : s.mark x) :
    Disc (fun z => changeover (F z) (J z) x) :=
  Near.disc_inv (div_pos (Shape.clip_pos (h 0 (by simp)).good x) Pace.max.pos)
    (fun z hz => (h z hz).old.near) (fun z hz => (h z hz).old.rig x)
    (fun y _ => f y) (j x) (fun z hz => (h z hz).inside hx)

end Seam

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I}

theorem many_reset [FarApart] {s : I → Shape}
    {F J : I → AsymptoticVector3 → AsymptoticVector3} {d : I → Data}
    (h : ∀ i ∈ U, Seam (s i) (F i) (J i))
    (nf : Many U F) (nj : Many U J) (nd : Many U d) :
    Many U (fun i => (d i).reset (changeover (F i) (J i))) := by
  let g i := changeover (F i) (J i)
  have ni : Many U (fun i => invFun (F i)) := Near.ni_inv (fun i hi => (h i hi).old.near) nf
  have ng : Many U g := ni.chain nj
  have jac : Many U (fun i => jacobianWithin univ (g i)) := by
    have n := NearlyInternalOn.dirDerivWithin_of_map_ball (F := g) ng (fun i hi => (h i hi).reg)
      (fun i hi x => ((h i hi).coarse x).toMap) (Real.exp_pos _)
    exact NearlyInternalOn.of_entry (fun i j => (n (asymptoticUnitVec j)).apply i)
  have val := nd.chain ng
  exact (jac.det.mul val.fst).prod val.snd

end Stitch

/-! ## Crossings -/

namespace Stitch
open Step

variable [Scale]

/-- Physical data in this multiple-step description. -/
def physical (s : Shape) (x : Knot) : Data :=
  x.1.reset (invFun (home s x.2))

/-- Revert to knot description (after nominal transfers have been handled). -/
def board (s : Shape) (d : Data) (F : AsymptoticVector3 → AsymptoticVector3) (lead : Height) : Knot :=
  let h := ashore s F lead
  (d.reset (changeover F (home s h)), h)

/-- Step solver query. -/
def launch (s : Shape) (f : PrescribedStep) (δ σ : 𝓡) (x : Knot) : Route :=
  ⟨s, f, δ, σ, x.1, extension s x.2⟩

abbrev regular (c : Course) (i : Hyper ℕ) := launch (c.s i) (c.f i) c.dur
abbrev trimming (t : Slot) (p : Pulse) := launch t.s (t.trek p) t.dur

/-- Frame after the nominal coordinate change with actual final displacement Y. -/
def surge (c : Course) (i : Hyper ℕ) (Y : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  c.g.f i (i + 1) ∘ (id + Y) ∘ c.g.back i (i + 1)

/-- No nominal change; pose handles intended motion of guides. -/
def drift (t : Slot) (p : Pulse) (Y : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  chart ((t.trek p).p 1) Y

/-- Implementation of crossing operators in terms of step solver. -/
@[implicit_reducible] def assembly [Solver] : KnotCrossingOperators where
  world := physical
  stride c i σ x :=
    let a := regular c i σ x
    let y := board (c.s (i + 1)) (c.pass i (i + 1) (endData a))
      (surge c i (endY a)) (c.lift i (i + 1) x.2)
    ⟨a, y⟩
  stroke t p σ x :=
    let a := trimming t p σ x
    let y := board t.s (endData a) (drift t p (endY a)) (x.2 + p.effect)
    ⟨a, y⟩

theorem vacant (s d) : physical s (d, 0) = d := by
  have e : invFun id = (id : AsymptoticVector3 → AsymptoticVector3) :=
    funext (fun x => leftInverse_invFun injective_id x)
  simp [physical, home_zero, e]

variable [Params]
variable {s : Shape} {r R : ℝ}

/-- Valid context for launching one step. `r`: pose rate; `R`: height rate. -/
structure Departure (r R : ℝ) (s : Shape) (f : PrescribedStep) (δ σ : 𝓡) (x : Knot) : Prop where
  good : s.Good
  rate : HRate R
  pose : 1 ≤ r
  ceiling : r ≤ poseMax
  trek : PrescribedStep.Suits r f
  dur : ‖δ‖ = 1
  stress : InRange σ
  fits : Knot.Broad s R x

/-- Suitable for boarding (choosing a new knot) after a step. -/
structure Arrival (s : Shape) (R : ℝ) (d : Data)
    (F : AsymptoticVector3 → AsymptoticVector3) (lead : Height) : Prop where
  secure : Data.Secure s d
  land : Landing s R F lead

namespace Sway

variable {u : AsymptoticVector3 → AsymptoticVector3}

theorem soft (h : Sway s R (id + u)) : Soft size u := by
  simpa using h.near.disp

private theorem tame (h : Sway s R (id + u)) : s.Tame R size u := by
  refine Shape.Tame.of_rig h.good h.pace.pos ?_ h.soft ?_
  · have e := h.ni.sub NearlyInternalOn.id
    simpa using e
  · intro x
    simpa using (h.rig x).sub RigOn.id

private theorem of_tame (hs : s.Good) (hr : Pace R)
    (h : s.Tame R size u) (he : Equivariant u) : Sway s R (id + u) where
  good := hs
  pace := hr
  near := h.soft.near size_lt
  equiv := he.identity_plus
  ni := NearlyInternalOn.id.add h.reg.ni
  rig x := RigOn.id.add (h.rig hs hr.lo x)

end Sway

namespace Departure

variable {f : PrescribedStep} {δ σ : 𝓡} {x : Knot} [FarApart]

theorem home_sway (h : Departure r R s f δ σ x) :
    Sway s R (id + extension s x.2) :=
  sway_home h.good h.rate.pace h.fits.height

variable [Ample]

omit [FarApart] in
private theorem mk_valid (h : Departure r R s f δ σ x) {R'}
    (hr : HRate R') (he : Sway s R' (id + extension s x.2)) (hl : r^2 ≤ R') :
    Route.Valid r R' (launch s f δ σ x) where
  good := h.good
  rates := ⟨h.pose, h.ceiling, hr.2, hl, Ample.budget.trans hr.1⟩
  suits := h.trek
  d := h.dur
  stress := h.stress
  splits := h.fits.secure.splits
  tame := he.tame
  equiv := equiv_extension (fun b => (h.fits.height b).radial)

theorem valid (h : Departure r R s f δ σ x) :
    Route.Valid r maxRate (launch s f δ σ x) :=
  h.mk_valid ⟨h.rate.1.trans h.rate.2, le_rfl⟩ h.home_sway.max
    (by trop [h.pose, h.ceiling, rate_big])

variable [Solver]

/-- To match endpoints, only need check the final one. -/
theorem hop (h : Departure r R s f δ σ x) {d}
    (he : (launch s f δ σ x).physicalEnd = d) :
    Voyage.Hop r f δ σ (physical s x) d (launch s f δ σ x) := by
  refine ⟨h.valid, rfl, rfl, rfl, ?_, he⟩
  have hf := h.trek.start (t := 0) le_rfl
  simp [Route.physicalStart, launch, hf, chart, physical, home]

variable [SolverOK]

theorem floats (h : Departure r R s f δ σ x) :
    Sway s maxRate (id + endY (launch s f δ σ x)) :=
  .of_tame h.good .max (SolverOK.tame h.valid) (SolverOK.equiv h.valid)

theorem floats_fine (h : Departure r R s f δ σ x) (hl : r^2 ≤ R) :
    Sway s R (id + endY (launch s f δ σ x)) :=
  .of_tame h.good h.rate.pace
    (SolverOK.tame (h.mk_valid h.rate h.home_sway hl)) (SolverOK.equiv h.valid)

theorem advance (h : Departure r R s f δ σ x) :
    Soft graphGain (endY (launch s f δ σ x) - extension s x.2) :=
  (SolverOK.incY h.valid).soft

theorem inc (h : Departure r R s f δ σ x) :
    Data.Err s (bonus⁻¹ • (endData (launch s f δ σ x) - x.1)) :=
  SolverOK.inc h.valid

theorem secure (h : Departure r R s f δ σ x) :
    Data.Secure s (endData (launch s f δ σ x)) :=
  h.fits.secure.of_bonus h.inc

end Departure

omit [Params] in
theorem plot_launch {f : 𝓡 → PrescribedStep} {σ : 𝓡 → 𝓡} {x : 𝓡 → Knot} {δ : 𝓡}
    (hf : PrescribedStep.Variation f) (hσ : Disc σ) (hx : Knot.Plot x) :
    Route.Plot (fun z => launch s (f z) δ (σ z) (x z)) where
  shape _ _ := rfl
  trek := hf
  d := Disc.const δ
  stress := hσ
  data := hx.data
  y := disc_extension hx.height s

variable [FarApart]

private theorem Seam.reset_bonus {F J d} (h : Seam s F J) (hd : Data.Secure s d) :
    Data.Err s (bonus⁻¹ • (d.reset (changeover F J) - d)) := by
  have k := Data.diff h.old.good hd.splits.total h.close
  have e : ds (-0.02) ≠ 0 := norm_pos_iff.mp (by trop)
  have m := k.smul_of_le_one (c := bonus⁻¹ * ds (-0.02)) (by trop [d_big])
  rwa [mul_smul, smul_inv_smul₀ e] at m

private theorem Seam.plot_reset {F J : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {d : 𝓡 → Data}
    (h : ∀ z, ‖z‖ < 1 → Seam s (F z) (J z))
    (hd : ∀ z, ‖z‖ < 1 → Data.Secure s (d z))
    (dp : Data.Plot d) (df : ∀ x, Disc fun z => F z x) (dj : ∀ x, Disc fun z => J z x) :
    Data.Plot (fun z => (d z).reset (changeover (F z) (J z))) :=
  Data.disc (h 0 (by simp)).old.good (fun z hz => (hd z hz).splits.total)
    (fun z hz => (h z hz).close) dp (Seam.disc h df dj)

namespace Arrival
variable {F : AsymptoticVector3 → AsymptoticVector3} {lead : Height} {d : Data}

theorem match_data (h : Arrival s R d F lead) :
    physical s (board s d F lead) = d.reset (invFun F) := by
  have k := h.land.seam
  let J := home s (ashore s F lead)
  have he : changeover F J ∘ invFun J = invFun F := by
    funext y
    exact congrArg (invFun F) (k.new.near.right y)
  exact (d.reset_comp k.reg k.new.regular_inv).symm.trans (congrArg d.reset he)

theorem broad (h : Arrival s R d F lead) : Knot.Broad s R (board s d F lead) :=
  ⟨h.secure.of_bonus (h.land.seam.reset_bonus h.secure), h.land.fits⟩

theorem error (h : Arrival s R d F lead)
    {d₀} (hd : Data.Err s (bonus⁻¹ • (d - d₀))) :
    Knot.Disk s R (bonus⁻¹ • (board s d F lead - (d₀, lead))) := by
  constructor
  · change Data.Err s (bonus⁻¹ • ((board s d F lead).1 - d₀))
    rw [← sub_add_sub_cancel _ d d₀, smul_add]
    exact (h.land.seam.reset_bonus h.secure).add hd
  · exact (h.land.error.smul bonus⁻¹).mono (norm_nonneg _) (by trop)

end Arrival

theorem plot_board {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {d : 𝓡 → Data} {lead : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Arrival s R (d z) (F z) (lead z))
    (hd : Data.Plot d) (hf : ∀ x, Disc fun z => F z x) (hl : Height.Plot lead) :
    Knot.Plot (fun z => board s (d z) (F z) (lead z)) := by
  have k := plot_ashore (fun z hz => (h z hz).land) hf hl
  exact ⟨Seam.plot_reset (fun z hz => (h z hz).land.seam)
    (fun z hz => (h z hz).secure) hd hf (disc_home k s), k⟩

theorem bulk_board {I : Type} {I₀ : ℕ → Type} [Model I I₀] {U : Set I}
    {s : I → Shape} {F : I → AsymptoticVector3 → AsymptoticVector3} {d : I → Data} {lead : I → Height}
    (h : ∀ i ∈ U, Arrival (s i) R (d i) (F i) (lead i)) (hs : Batch U s)
    (hd : Many U d) (hf : Many U F) (hl : Height.Bulk U lead) :
    Knot.Bulk U (fun i => board (s i) (d i) (F i) (lead i)) := by
  have k := many_ashore (fun i hi => (h i hi).land) hs hf hl
  have d' := many_reset (fun i hi => (h i hi).land.seam) hf (many_home hs k) hd
  exact ⟨d', k⟩

/-! ## Terminal node -/

private theorem terminal_seam {x} (hs : s.Good) (hg : OpenGap s) (hr : HRate R)
    (hx : Knot.Fine s R x) : Seam s (home s x.2) id where
  old := (sway_home hs hr.pace hx.broad.height).max
  new := .identity hs .max
  keeps x hx hk := (hk.ne (hg x hx)).elim

theorem terminal {x} (hs : s.Good) (hg : OpenGap s) (hr : HRate R)
    (hx : Knot.Fine s R x) : Data.Secure s (physical s x) :=
  hx.secure.of_bonus ((terminal_seam hs hg hr hx).reset_bonus hx.secure)

theorem plot_terminal {x : 𝓡 → Knot} (hs : s.Good) (hg : OpenGap s) (hr : HRate R)
    (hx : ∀ z, ‖z‖ < 1 → Knot.Fine s R (x z)) (dx : Knot.Plot x) :
    Data.Plot (physical s ∘ x) :=
  Seam.plot_reset (fun z hz => terminal_seam hs hg hr (hx z hz))
    (fun z hz => (hx z hz).secure) dx.data (disc_home dx.height s) (fun _ => .const _)

end Stitch

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
