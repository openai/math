module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Ride
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Edition
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.Vacuum
public import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# Reading a strain through the horizontal columns

This is linear algebra and calculus used not just for comparison
between motions, but within a motion — to price the quiet-lane
frames as time evolves and with label shifts and phase turns. For comparison
between motions in the **loud** region, the same algebra applied to
the *quiet part* leaves an explicit rank-one term (last section).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Analysis.AsymptoticField MovingDomain PressureFeedback Set
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false
variable [Scale]

open Geo

/-!
## A truss for reading a quiet strain

`PressureFeedback.Geo.strain`: full velocity gradient. We'll read the vacuum
part; on quiet lanes that's the entire strain.
-/

section

attribute [scoped trop_rule] norm_crossProduct_le norm_dotProduct_self

open Matrix

lemma level_projection {v : AsymptoticVector3} (z : v 2 = 0) : H *ᵥ v = v := by
  simpa only [V_v, z, zero_smul, add_zero] using vec_split v

/-- Horizontal inputs suffice to recover every vacuum strain.
Packaged as a bounded linear reader for use through arc prices. -/
lemma quiet_reader {d c : ℝ} {F : AsymptoticMatrix3} (det : F.det = 1)
    (h : Tang F d c) (hc : 0 < c) :
    ∃ L : AsymptoticMatrix3 →L[𝓡] AsymptoticMatrix3, (∀ B, ‖L B‖ ≤ c ^ 2 * d * ‖B‖) ∧
      ∀ A, VacuumStrain A → L (A * F * H) = A := by
  obtain ⟨t, n, ct, cn, rows⟩ := tangent_choice F⁻¹
  let Q := 1 - vecMulVec t n
  let G := F⁻¹ * Q
  have flat i : (G *ᵥ asymptoticUnitVec i) 2 = 0 := by rw [← mulVec_mulVec]; exact rows i
  have hor : H * G = G := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    exact level_projection (flat i)
  have lab : F * G = Q := by
    rw [← Matrix.mul_assoc, mul_inv_of_det_one det, Matrix.one_mul]
  have cheap : ‖G‖ ≤ c ^ 2 * d := by
    refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => (h.lower hc (flat i)).trans ?_
    rw [mulVec_mulVec, lab]
    refine mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) h.pos.le) ?_
    simpa only [one_mulVec, norm_one] using tangent_le 1 ct cn.le i

  -- (AFH)G agrees with A up to a normal column.
  refine ⟨((VacuumStrain.reader n).comp (LinearMap.mulRight 𝓡 G)).toContinuousLinearMap,
    fun B => ?_, fun A hA => ?_⟩
  · refine (VacuumStrain.norm_recover (B * G) n).trans ((norm_matMul_le ..).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right cheap (norm_nonneg _)
  · change VacuumStrain.recover (A * F * H * G) n = A
    rw [Matrix.mul_assoc, hor, Matrix.mul_assoc, lab, Matrix.mul_sub, Matrix.mul_one,
      mul_vecMulVec]
    exact VacuumStrain.recovered hA.symm hA.trace ..

lemma estimate {d c : ℝ} {A F : AsymptoticMatrix3} (det : F.det = 1) (h : Tang F d c) (hc : 0 < c)
    (hA : VacuumStrain A) :
    ‖A‖ ≤ c ^ 2 * d * ‖A * F * H‖ := by
  obtain ⟨L, l, u⟩ := quiet_reader det h hc
  have t := l (A * F * H)
  rw [u A hA] at t
  exact t

end

section

/-!
## Wedges and loom prices
-/

lemma cross_H (F : AsymptoticMatrix3) : Geo.wedge (F * H) = Geo.wedge F := by
  simp only [Geo.wedge, ← Matrix.mulVec_mulVec,
    diag_h _ _ (show (0 : Fin 3) ≠ 2 by decide),
    diag_h _ _ (show (1 : Fin 3) ≠ 2 by decide), one_smul]

lemma cross_change (F G : AsymptoticMatrix3) :
    ‖Geo.wedge G - Geo.wedge F‖ ≤ ‖(G - F) * H‖ * max ‖G * H‖ ‖F * H‖ := by
  rw [← cross_H G, ← cross_H F, sub_mul]
  exact Fees.wedge_sub ..

@[scoped trop_rule]
lemma norm_cross (F : AsymptoticMatrix3) : ‖Geo.wedge F‖ ≤ ‖F * H‖ ^ 2 := by
  rw [← cross_H F, Geo.wedge]; trop []

abbrev edge (F : AsymptoticMatrix3) := F *ᵥ asymptoticUnitVec 2

lemma normal_pair {Y : Pose} {q : Point} (h : IsUnit (MovingDomain.frame Y q).det) (v) :
    normal Y q ⬝ᵥ (MovingDomain.frame Y q *ᵥ v) = v 2 := by
  rw [normal, dotProduct_comm, Matrix.dotProduct_transpose_mulVec, inv_mulVec _ h]
  simp [asymptoticUnitVec]

attribute [scoped trop_rule] norm_dotProduct_le

end

section

variable {d a b c ε : ℝ}
variable {f g : LeadingFrame.Pose}

private lemma proj_sub {X Y R : AsymptoticMatrix3} (x : ‖X * R‖ ≤ a) (y : ‖Y * R‖ ≤ a) :
    ‖(X - Y) * R‖ ≤ a := by
  rw [sub_mul]
  exact um_sub x y

lemma Heads.sub (h : Heads d c f) (j : Heads d c g) : Heads d c (f - g) :=
  ⟨proj_sub h.size j.size, proj_sub h.rate j.rate⟩

lemma Blade.sub [Params] (h : Blade d c f) (j : Blade d c g) : Blade d c (f - g) :=
  ⟨h.toHeads.sub j.toHeads, proj_sub h.vert j.vert⟩

lemma Heads.add (h : Heads d c f) (j : Heads d c g) : Heads d c (f + g) := by
  simpa using h.sub ((j.sub j).sub j)

lemma Blade.add [Params] (h : Blade d c f) (j : Blade d c g) : Blade d c (f + g) := by
  simpa using h.sub ((j.sub j).sub j)

lemma Heads.weaken (h : Heads d b f) (hd : 0 < d) (le : b ≤ c) : Heads d c f :=
  have m := div_le_div_of_nonneg_right le hd.le
  ⟨h.size.trans m, h.rate.trans m⟩

lemma Loom.weaken (h : Loom d b f) (hd : 0 < d) (le : b ≤ c) : Loom d c f :=
  ⟨h.toHeads.weaken hd le, h.wedge.trans (by gcongr)⟩

lemma Blade.weaken [Params] (h : Blade d b f) (hd : 0 < d) (le : b ≤ c) : Blade d c f :=
  have z : 0 ≤ tall d := (pow_nonneg hd.le _).trans (le_max_left ..)
  ⟨h.toHeads.weaken hd le, h.vert.trans (by gcongr)⟩

lemma Face.weaken [Params] (h : Face d b f) (hd : 0 < d) (le : b ≤ c) : Face d c f :=
  ⟨h.toBlade.weaken hd le, (h.toLoom.weaken hd le).wedge⟩

/-- Horizontal agreement through speed. -/
abbrev Hem (d c : ℝ) (f g : LeadingFrame.Pose) := Heads d c (g - f)

lemma Hem.attach {k}
    (h : Hem d a f g) (j : Hem d b g k) (p : 0 < d) (ac : a ≤ c) (bc : b ≤ c) :
    Hem d c f k := by
  unfold Hem
  rw [← sub_add_sub_cancel k g f]
  exact (j.weaken p bc).add (h.weaken p ac)

lemma Loom.sew (h : Loom d c f) (hd : 0 < d) (hc : 1 ≤ c)
    (b : Hem d ε f g) (lt : ε * c ^ 2 < 1) : Loom d c g := by
  have new : Heads d c g := sub_add_cancel g f ▸ (b.weaken hd (by trop [hc, lt])).add h.toHeads
  refine ⟨new, ?_⟩
  have s : ‖(g.1 - f.1) * H‖ ≤ _ := b.size
  trop [hd, hc, h.wedge, h.size, new.size, lt, s, cross_change f.1 g.1]

lemma heads_of_bar (hd : 0 < d)
    (h : ‖bar d f.1‖ ≤ c) (k : ‖bar d f.2‖ ≤ c) : Heads d c f :=
  ⟨by trop [hd, h, norm_bar hd f.1], by trop [hd, k, norm_bar hd f.2]⟩

variable [Params]

lemma Loom.face (h : Loom d c f) (vert : ‖f.1 * V‖ ≤ c * tall d / d) : Face d c f :=
  ⟨⟨h.toHeads, vert⟩, h.wedge⟩

lemma blade_of_bar (hd : 0 < d)
    (h : ‖bar d f.1‖ ≤ c) (k : ‖bar d f.2‖ ≤ c) : Blade d c f :=
  ⟨heads_of_bar hd h k, by trop [hd, h, norm_bar hd f.1]⟩

lemma face_of_bar (hd : 0 < d) (det : f.1.det = 1)
    (h : ‖bar d f.1‖ ≤ c) (k : ‖bar d f.2‖ ≤ c) : Face d c f := by
  have w := Fees.wedge_low ((det_bar d f.1).trans det)
  rw [Fees.wedge_bar hd] at w
  exact ⟨blade_of_bar hd h k, by trop [w, h]⟩

lemma Face.sew (h : Face d c f) (hd : 0 < d) (hc : 1 ≤ c)
    (s : Blade d b (g - f)) (lt : b * c ^ 2 < 1) : Face d c g := by
  have new : Blade d c g := sub_add_cancel g f ▸ (s.weaken hd (by trop [hc, lt])).add h.toBlade
  exact (h.toLoom.sew hd hc s.toHeads lt).face new.vert

end

section

/-!
## Quiet readings for Faces
-/

lemma Loom.tangent {d c : ℝ} {f} (h : Loom d c f) (hd : 0 < d) (hc : 0 < c) : Tang f.1 d c :=
  ⟨hd, norm_columns_H.mp h.size, by change _ ≤ ‖Geo.wedge f.1‖; trop [hd, hc, h.wedge]⟩

/-- A vacuum strain that acts correctly on horizontal columns. -/
structure Reads (A : AsymptoticMatrix3) (p : LeadingFrame.Pose) : Prop where
  det : p.1.det = 1
  quiet : VacuumStrain A
  match_h : A * p.1 * H = p.2 * H

/-- Here the full gradient itself is vacuum. -/
abbrev Poise (p : LeadingFrame.Pose) := Reads (LeadingFrame.A p) p

section

variable {p q : LeadingFrame.Pose} {A B : AsymptoticMatrix3} {d c e : ℝ}

lemma Loom.strain (h : Loom d c p) (hp : Reads A p) (hd : 0 < d) (hc : 1 ≤ c) :
    ‖A‖ ≤ c ^ 3 := by
  have cp := one_pos.trans_le hc
  apply (estimate hp.det (h.tangent hd cp) cp hp.quiet).trans
  rw [hp.match_h]
  trop [hc, hd, h.rate]

/-- Thus if the horizontal columns are well conditioned and
close (also dotted), so are the strains. -/
lemma Loom.diff (h : Loom d c p) (hp : Reads A p)
    (k : Loom d c q) (hq : Reads B q)
    (hd : 0 < d) (hc : 1 ≤ c) (he : 0 ≤ e)
    (j : Hem d e p q) :
    ‖B - A‖ ≤ c ^ 5 * e := by
  have cp := one_pos.trans_le hc
  apply (estimate hp.det (h.tangent hd cp) cp (hq.quiet.sub hp.quiet)).trans
  have off : (B - A) * p.1 * H =
      (q.2 - p.2) * H - B * ((q.1 - p.1) * H) := by
    rw [← mul_assoc B, mul_sub, sub_mul, sub_mul, sub_mul, sub_mul, hp.match_h, hq.match_h]
    abel
  have s : ‖(q.1 - p.1) * H‖ ≤ e / d := j.size
  have r : ‖(q.2 - p.2) * H‖ ≤ e / d := j.rate
  rw [off]
  trop [hd, hc, he, s, r, k.strain hq hd hc]

end

variable [p : Params]
variable {d c a : ℝ} {p₀ : LeadingFrame.Pose}

/-- Price in the Helm denominations, including the vertical rate. -/
structure Notice (d c : ℝ) (p₀ : LeadingFrame.Pose) :
    Prop extends LeadingFrame.Point d (tall d) c p₀ where
  rate : LeadingFrame.Bill d (tall d) c c p₀.2

lemma Blade.bill (s : Blade d c p₀) : LeadingFrame.Bill d (tall d) c c p₀.1 :=
  ⟨norm_columns_H.mp s.size, (norm_column_V _).symm.trans_le s.vert⟩

lemma Face.notice (f : Face d c p₀) (h : Poise p₀)
    (hd : 0 < d) (hc : 1 ≤ c) (ha : c ^ 4 ≤ a) :
    Notice d a p₀ := by
  have strain := f.toLoom.strain h hd hc
  have g := f.weaken hd (show _ ≤ a by trop [hc, ha])
  refine ⟨⟨⟨g.toBlade.bill, ?_⟩, by trop [hc, ha, strain]⟩, norm_columns_H.mp g.rate, ?_⟩
  · change _ ≤ ‖Geo.wedge p₀.1‖
    trop [hd, hc, ha, f.wedge]
  · rw [← norm_column_V, ← LeadingFrame.A_frame h.det, mul_assoc]
    trop [hd, hc, ha, strain, f.vert]

end

section

/-!
## Air through quiet arcs
-/

variable {p : LeadingFrame.Path} {w : 𝓡} {d c : ℝ}

/-- Read the gradient on a sharp time arc in A at price c³.
The motion already has sharp arc estimates with cheap dotted horizontal
columns. We only use conditioning at the arc center. -/
lemma Cover.air (h : Cover d c p)
    (hd : 0 < d) (hc : 1 ≤ c)
    (loom : Loom d c (p 0))
    (pu : ∀ z ∈ MovingDomain.slit, Poise (p z))
    (der : ∀ z ∈ MovingDomain.slit, HasDerivAt (fun s => (p s).1) (w • (p z).2) z)
    (small : ‖w‖ * c ^ 3 < 1) :
    LeadingFrame.Air p (c ^ 3) := by
  -- movement during the arc
  let diff z := (p 0).1 * H - (p z).1 * H
  have l : Fare diff (‖w‖ * (c / d)) := by
    have g z (hz : z ∈ MovingDomain.slit) :
        HasDerivAt diff (-(w • ((p z).2 * H))) z := by
      let L := LinearMap.mulRight 𝓡 H
      rw [← smul_mul_assoc]
      exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (der z hz)).const_sub _
    have ni : NearlyInternalOn diff MovingDomain.slit :=
      (.const _ : NearlyInternalOn (fun _ => (p 0).1 * H) _).sub
      (h.frame.ni.matMul (.const _))
    apply (((LineExtensionBound.const _ w).smul h.rate).neg.fare_of_deriv ni g).mono
    rw [show diff 0 = 0 from sub_self _, norm_zero]
    exact max_le (by positivity) le_rfl

  -- existence of a price
  have filed : MovingDomain.HasLineExtensionBound MovingDomain.solo
    (fun z => LeadingFrame.A (p z)) := by
    refine (h.speed.loan.matMul h.frame.loan.adjugate).filed.congr (fun z hz => ?_)
    rw [LeadingFrame.A, Matrix.inv_def, (pu z hz).det]
    simp

  -- read the strain with the truss based at z = 0
  have cp := one_pos.trans_le hc
  obtain ⟨L, size, readL⟩ := quiet_reader
    (pu 0 MovingDomain.zero_mem_slit).det (loom.tangent hd cp) cp
  have read (z) (hz : z ∈ MovingDomain.slit) :
      LeadingFrame.A (p z) = L ((p z).2 * H + LeadingFrame.A (p z) * diff z) := by
    dsimp only [diff]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, LeadingFrame.A_frame (pu z hz).det,
      add_sub_cancel, readL _ (pu z hz).quiet]

  -- absorb the movement, through the arc
  refine ⟨h.frame, LineExtensionBound.priceTest.absorb filed (fun m hm f => ?_)⟩
  refine ⟨(c ^ 2 * d) * max (c / d) (m * (‖w‖ * (c / d))), by trop [hd, hc, hm, small], ?_⟩
  refine ((h.rate.add (f.matMul l)).clm_of L ?_).congr (fun z hz => read z hz)
  exact fun y hy => (size y).trans (mul_le_mul_of_nonneg_left hy (by positivity))

end

/-!
## Recovering a strain from tangential data

This will apply to both old and cleared motions on the rear. Formulas
also used in comparisons for pressure (Guide etc.).
-/

open Cadence VorticityClearance

namespace Leaf
variable {Y : Pose} {q : Point}

lemma swing_eq : swing Y q = (normal Y q ⬝ᵥ normal Y q)⁻¹ • (vortex Y q ⨯₃ normal Y q) := by
  rw [swing, skew, neg_sub, ← cross_axial]; rfl

lemma ortho : swing Y q ⬝ᵥ normal Y q = 0 := by
  rw [swing_eq, dotProduct_comm, dotProduct_smul, triple_product_permutation, cross_self,
    dotProduct_zero, smul_zero]

end Leaf

variable [p : Params]

section
wvariable Depth₁

lemma depthProfile_floor (t) : 1 ≤ depthProfile t := Depth₁.line.one_le (Nat.zero_le _) t
lemma depthProfile_pos (t) : 0 < depthProfile t := zero_lt_one.trans_le (depthProfile_floor t)

end

attribute [scoped trop_rule] norm_vecMulVec_le

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

/-- Data to be used on both the incumbent and the new cleared motion.
Only horizontal columns priced here. -/
structure Leaf (Y : Pose) (b : AsymptoticVector3) (q : Point) : Prop where
  reg : RegularAt Y q
  vol : (MovingDomain.frame Y q).det = 1
  trace : (Geo.strain Y q).trace = 0
  curl : vortex Y q = MovingDomain.frame Y q *ᵥ b
  level : b 2 = 0
  size : ‖b‖ ≤ big 354.9
  loom : Loom (depthProfile q.1) (big 350) (Geo.reel Y q)

namespace Leaf

open Matrix

variable {Y : Pose} {b : AsymptoticVector3} {q : Point}
variable (h : Leaf Y b q)
include h

lemma head : ‖MovingDomain.frame Y q * H‖ ≤ big 350 / depthProfile q.1 := h.loom.size

lemma curl_h : vortex Y q = (MovingDomain.frame Y q * H) *ᵥ b := by
  rw [h.curl, ← Matrix.mulVec_mulVec, level_projection h.level]

lemma unit : IsUnit (MovingDomain.frame Y q).det := h.vol.symm ▸ isUnit_one

lemma mate : strain Y q * MovingDomain.frame Y q = MovingDomain.frame (MovingDomain.dot Y) q :=
  LeadingFrame.A_frame (p := Geo.reel Y q) h.vol

lemma normal_eq : normal Y q = Geo.wedge (MovingDomain.frame Y q) := upright_col h.vol

lemma rate (v : AsymptoticVector3) (hv : v 2 = 0) :
    MovingDomain.dot (MovingDomain.frame Y) q *ᵥ v = vacuum Y q *ᵥ (MovingDomain.frame Y q *ᵥ v) := by
  rw [vacuum, wave, sub_mulVec, GramTriple.outer_mulVec, normal_pair h.unit, hv, zero_smul, sub_zero,
    MovingDomain.dot, MovingDomain.dirDerivWithin_frame h.reg, mulVec_mulVec, h.mate]

lemma dot_inv :
    HasRegularDerivAlongAt q (1, 0) (fun p => (MovingDomain.frame Y p)⁻¹)
      (-((MovingDomain.frame Y q)⁻¹ * strain Y q)) :=
  ((h.reg.frame.cdat _).matInv h.unit.ne_zero).of_eq
    (by rw [Matrix.mul_assoc, MovingDomain.dirDerivWithin_frame h.reg])

lemma dot_normal :
    MovingDomain.dot (normal Y) q = -((strain Y q)ᵀ *ᵥ normal Y q) := by
  have e := (h.dot_inv.transpose.mulVec (.const (asymptoticUnitVec 2))).eqn
  rw [transpose_neg, transpose_mul, mulVec_zero, add_zero, neg_mulVec, ← mulVec_mulVec] at e
  exact e

wvariable Depth₁

lemma normal_size :
    ‖normal Y q‖ ≤ big 350 ^ 2 / depthProfile q.1 ^ 2 ∧ 1 ≤
      ‖normal Y q‖ * depthProfile q.1 ^ 2 * big 350 := by
  rw [h.normal_eq]
  exact ⟨by trop [h.head, depthProfile_pos q.1], h.loom.wedge⟩

lemma weight_pos : 0 < ‖normal Y q ⬝ᵥ normal Y q‖ := by trop [h.normal_size, depthProfile_pos q.1]

lemma swing_cross : normal Y q ⨯₃ swing Y q = vortex Y q := by
  have z : vortex Y q ⬝ᵥ normal Y q = 0 := by
    rw [h.curl, dotProduct_comm, normal_pair h.unit, h.level]
  rw [swing_eq, map_smul, ← cross_anticomm, cross_cross_eq_smul_sub_smul, z, zero_smul,
    zero_sub, neg_neg, inv_smul_smul₀ (norm_pos_iff.mp h.weight_pos)]

/-- The vacuum strain can be read on horizontal columns. -/
lemma read : Reads (vacuum Y q) (Geo.reel Y q) where
  det := h.vol
  quiet := {
    trace := by rw [vacuum, trace_sub, h.trace, wave, trace_vecMulVec, ortho, sub_zero]
    symm := (axial_eq_zero _).mp (by
      rw [vacuum, axial_sub, wave, axial_vecMulVec, h.swing_cross]
      exact sub_self _) }
  match_h := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have e := h.rate _ (H_ver v)
    rw [MovingDomain.dot, MovingDomain.dirDerivWithin_frame h.reg,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at e
    exact e.symm

lemma transport :
    MovingDomain.dot (normal Y) q = -(vacuum Y q *ᵥ normal Y q) := by
  rw [h.dot_normal, ← h.read.quiet.symm, vacuum, transpose_sub, sub_mulVec, wave,
    transpose_vecMulVec, GramTriple.outer_mulVec, ortho, zero_smul, sub_zero]

wvariable HarmonicTransfer.FarApart

lemma curl_price : ‖vortex Y q‖ ≤ big 355 / depthProfile q.1 := by
  rw [h.curl_h]
  trop [depthProfile_pos q.1, h.head, h.size]

lemma vacuum_size : ‖vacuum Y q‖ ≤ big 350 ^ 3 :=
  h.loom.strain h.read (depthProfile_pos q.1) (by trop [])

lemma swing_size : ‖swing Y q‖ ≤ big 355.1 * depthProfile q.1 := by
  rw [swing_eq]
  trop [h.normal_size, depthProfile_pos q.1, h.curl_price, h.weight_pos]

lemma strain_size : ‖strain Y q‖ ≤ big 355.2 := by
  rw [show strain Y q = vacuum Y q + wave Y q from (sub_add_cancel ..).symm, wave]
  trop [h.normal_size, depthProfile_floor q.1, h.vacuum_size, h.swing_size]

end Leaf

variable {t : 𝓡} {x : AsymptoticVector3}

/-!
## The strain template
The old E-P strain is not uniformly close to the new. We keep
its quiet part and replace just the oscillation. This is the
template (eq:RX6). Price pointwise in Col, using only horizontal
columns (and their rates), trace-free strain and Cauchy transport.
-/

variable {y b c : AsymptoticVector3} {X Y : Pose} {k : 𝓡}

abbrev joinFee := boost (-0.0083)

/-- A clearance comparison between two leaves at possibly
different labels. The Cauchy datum changes by the clearing
rhythm k, with a small error. -/
structure Overlay (X Y : Pose) (t : 𝓡) (x y b c : AsymptoticVector3) (k : 𝓡) : Prop where
  old : Leaf X b (t, x)
  new : Leaf Y c (t, y)
  hem : Hem (depthProfile t) joinFee (Geo.reel X (t, x)) (Geo.reel Y (t, y))
  fee : ‖c - k • b‖ ≤ joinFee
  unit : ‖k‖ ≤ 1

namespace Overlay

variable (h : Overlay X Y t x y b c k)

include h

lemma heads : ‖(MovingDomain.frame Y (t, y) - MovingDomain.frame X (t, x)) *
    H‖ ≤ joinFee / depthProfile t := h.hem.size

wvariable Depth₁ HarmonicTransfer.FarApart

lemma normals : ‖normal Y (t, y) - normal X (t, x)‖ ≤ boost (-0.0082) / depthProfile t ^ 2 := by
  rw [h.new.normal_eq, h.old.normal_eq]
  apply (cross_change ..).trans
  trop [depthProfile_pos t, h.heads, h.new.head, h.old.head]

open scoped DiffRules MatRules

lemma vortex_diff :
    ‖vortex Y (t, y) - k • vortex X (t, x)‖ ≤ boost (-0.0082) / depthProfile t := by
  have e := h.heads
  rw [sub_mul] at e
  rw [h.new.curl_h, h.old.curl_h, ← Matrix.mulVec_smul]
  trop [depthProfile_pos t, h.fee, h.unit, h.new.head, e, h.old.size]

lemma oscillation :
    ‖swing Y (t, y) - k • swing X (t, x)‖ ≤ boost (-0.0081) * depthProfile t := by
  have e : k • (vortex X (t, x) ⨯₃ normal X (t, x)) = (k • vortex X (t, x)) ⨯₃ normal X (t, x) := by
    rw [map_smul, LinearMap.smul_apply]
  rw [Leaf.swing_eq, Leaf.swing_eq, smul_comm k, e]
  trop [depthProfile_pos t, h.normals, h.vortex_diff, h.new.curl_price, h.old.curl_price,
    h.old.normal_size, h.new.normal_size, h.unit, h.old.weight_pos, h.new.weight_pos]

lemma waves : ‖wave Y (t, y) - k • wave X (t, x)‖ ≤ boost (-0.008) / depthProfile t := by
  unfold wave
  rw [← Matrix.smul_vecMulVec,
    ← sub_add_sub_cancel _ (Matrix.vecMulVec (swing Y (t, y)) (normal X (t, x))),
    ← Matrix.vecMulVec_sub, ← Matrix.sub_vecMulVec]
  trop [depthProfile_pos t, h.new.swing_size, h.normals, h.oscillation, h.old.normal_size]

lemma skews : ‖skew Y (t, y) - k • skew X (t, x)‖ ≤ boost (-0.008) / depthProfile t := by
  have e : ‖axial (strain Y (t, y)) - k • axial (strain X (t, x))‖ ≤ _ := h.vortex_diff
  rw [← axial_smul, ← axial_sub, norm_axial_eq, Matrix.transpose_sub, sub_sub_sub_comm,
    Matrix.transpose_smul, ← smul_sub] at e
  exact e.trans (by trop [depthProfile_pos t])

lemma vacuums : ‖vacuum Y (t, y) - vacuum X (t, x)‖ ≤ boost (-0.008) := by
  apply (h.old.loom.diff h.old.read h.new.loom h.new.read (depthProfile_pos t)
    (by trop []) (by trop []) h.hem).trans
  trop []

/-- The template: the old quiet part and a new oscillation. -/
lemma strains : ‖strain Y (t, y) - (vacuum X (t, x) + k • wave X (t, x))‖ ≤ boost (-0.008) := by
  rw [show strain Y (t, y) = vacuum Y (t, y) + wave Y (t, y) from (sub_add_cancel ..).symm]
  trop [h.waves, h.vacuums, depthProfile_floor t]

open Matrix

/-- Charge against a wave with the *new* normal: useful
in comparing position pairs. -/
lemma beat :
    ‖strain Y (t, y) - strain X (t, x)
      - (k - 1) • vecMulVec (swing X (t, x)) (normal Y (t, y))‖ ≤ card := by
  let M := vacuum X (t, x) + k • wave X (t, x)
  have e : strain Y (t, y) - strain X (t, x) =
      strain Y (t, y) - M + (k - 1) • wave X (t, x) := by
    rw [sub_smul, one_smul]; unfold M vacuum; abel
  rw [e, add_sub_assoc, ← smul_sub, wave, ← vecMulVec_sub, ← neg_sub (normal Y _)]
  have f : ‖strain Y (t, y) - M‖ ≤ _ := h.strains
  trop [f, h.old.swing_size, h.normals, h.unit, depthProfile_floor t]

end Overlay

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
