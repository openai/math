module

public import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.StationaryPhase

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace OscillatoryIntegral.RayFold
open scoped Fast

variable [Scale]

/-- Price with fourth power of delta (4/3 frequency gain). -/
abbrev fee (P : ℝ) (L : 𝓡) (A : ℝ) (n : ℕ) := P ^ n * A * delta L ^ 4

abbrev Duo := Triple × Triple

namespace Wing
variable {P : ℝ} (W : Wing P)

/-- Parameterize by row-triple x and column-triple z. -/
def pt (q x z) := q + W.a x + W.b z

theorem pt_rev (q x z) : W.rev.pt q z x = W.pt q x z :=
  add_right_comm _ _ _

theorem move (q x y z) : W.pt q y z + W.a (x - y) = W.pt q x z := by
  unfold pt
  rw [add_right_comm, add_assoc q (W.a y) (W.a _), ← map_add, add_sub_cancel]

theorem pt_crop {q} (k : ‖q‖ ≤ crop P)
    {x z} (hx : ‖x‖ ≤ crop P) (hz : ‖z‖ ≤ crop P) :
    ‖W.pt q x z‖ ≤ crop P := by
  unfold pt; trop [k, hx, hz, W.na x, W.nb z]

theorem pull {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (q) {f : Point → X} {r A} (h : CSymbol r f A) :
    CSymbol r (fun p : Duo => f (W.pt q p.1 p.2)) A := by
  let m : Duo →L[𝓡] Point := W.a.comp (.fst ..) + W.b.comp (.snd ..)
  have b (p) : ‖m p‖ ≤ ‖p‖ := by
    change ‖W.a p.1 + W.b p.2‖ ≤ ‖p‖
    trop [W.na p.1, W.nb p.2]
  exact (h.affine q m b).cong (fun p => congrArg f (add_assoc q (W.a p.1) (W.b p.2)).symm)

def ker (L : 𝓡) (q : Point) (a : Duo → 𝓒) (p : Duo) :=
  a p * wave (L * W.φ (W.pt q p.1 p.2))

def diff (q x y z) := W.φ (W.pt q x z) - W.φ (W.pt q y z)

private theorem slot (q x) :
    CSymbol (radius P) (fun z => W.φ (W.pt q x z)) P :=
  W.sym.affine _ _ W.nb

/-- In TT*, gain row separation in symbol estimates for phase difference. -/
theorem sym_diff (q x y) :
    CSymbol (radius P) (W.diff q x y) (P ^ 3 * ‖x - y‖) := by
  apply ((W.slot q x).sub (W.slot q y)).improve
  intro z
  have t := W.sym.lip W.pos (W.pt q x z) (W.pt q y z)
  rw [show W.pt q x z - W.pt q y z = W.a (x - y)
    by rw [← W.move q x y z, add_sub_cancel_left]] at t
  trop [t, W.cond, W.na (x - y)]

theorem dirDerivWithin_diff (q x y z v) :
    dirDerivWithin univ v (W.diff q x y) z = W.G v (W.pt q x z) - W.G v (W.pt q y z) := by
  unfold diff
  rw [(W.slot q x).reg.gcdr.dirDerivWithin_sub (W.slot q y).reg.gcdr]
  simp only [pt, ← cds_singleton, W.sym.reg.gcdr.cds_comp_affine]
  rfl

/-- Data for single-side correlations. -/
structure Test (L : 𝓡) (q : Point) (a : Duo → 𝓒) (A : ℝ) : Prop where
  valid : W.Valid
  high : High P L
  center : ‖q‖ ≤ crop P
  sym : CSymbol (fine P L) a A
  supp x z : a (x, z) ≠ 0 → ‖x‖ ≤ crop P ∧ ‖z‖ ≤ crop P
  side : ∃ plus, ∀ x z, a (x, z) ≠ 0 → Side plus (delta L) (W.det (W.pt q x z))

namespace Test
variable {W} {L : 𝓡} {q : Point} {a : Duo → 𝓒} {A : ℝ} (h : W.Test L q a A)
include h

theorem ni : NearlyInternal (W.ker L q a) :=
  (h.sym.reg.mul ((RegularOn.const L).mul (W.pull q W.sym).reg).wave).ni

theorem norm (p) : ‖W.ker L q a p‖ ≤ A := by
  rw [ker, norm_mul, norm_wave, mul_one]
  exact h.sym.norm p

private theorem slice (x) : CSymbol (fine P L) (fun z => a (x, z)) A := by
  simpa using h.sym.affine (x, 0) (ContinuousLinearMap.inr 𝓡 Triple Triple)
    (fun z => show ‖((0 : Triple), z)‖ ≤ _ by trop [])

theorem pt {x z} (e : a (x, z) ≠ 0) : ‖W.pt q x z‖ ≤ crop P :=
  W.pt_crop h.center (h.supp _ _ e).1 (h.supp _ _ e).2

variable {H : Cube P}

/-- If the correlation isn't zero, find a witness to small gradient gap. -/
theorem witness {x y} (ne : H.vol.corr (W.ker L q a) (x, y) ≠ 0) :
    ∃ z, a (x, z) ≠ 0 ∧ a (y, z) ≠ 0 ∧
      ∀ v, ‖W.G v (W.pt q y z) - W.G v (W.pt q x z)‖ ≤
        residual P (delta L) ‖y - x‖ * ‖v‖ := by
  have n : H.vol.intC (fun z =>
      star (a (x, z)) * a (y, z) * wave (L * W.diff q y x z)) ≠ 0 := by
    exact ne_of_eq_of_ne (H.vol.intC_congr fun z _ => by
      simp only [ker, star_mul, star_wave, diff, mul_add, mul_neg, sub_eq_add_neg, wave_add]
      ac_rfl) ne
  obtain ⟨z, e, d⟩ := H.critical h.high (W.sym_diff q y x)
    ((h.slice x).star'.mul (h.slice y))
    (fun z e => (h.supp _ _ (right_ne_zero_of_mul e)).2) n
  rw [mul_ne_zero_iff, star_ne_zero] at e
  simp only [W.dirDerivWithin_diff] at d
  exact ⟨z, e.1, e.2, d⟩

/-- TT* is supported near diagonal. -/
theorem close {x y} (ne : H.vol.corr (W.ker L q a) (x, y) ≠ 0) :
    ‖y - x‖ < loc P (delta L) := by
  obtain ⟨z, s, t, d⟩ := h.witness ne
  obtain ⟨_, b⟩ := h.side
  exact h.valid.separate h.high.dpos (h.pt s) (h.pt t) (b _ _ s) (b _ _ t)
    (W.move q y x z) (by trop [h.supp _ _ s, h.supp _ _ t]) d

variable {z₀ : Triple} (cut : ∀ x z, a (x, z) ≠ 0 → ‖z - z₀‖ ≤ loc P (delta L))
include cut

/-- Row displacement nearly null for the mixed matrix. -/
private theorem narrow {x y} (ne : H.vol.corr (W.ker L q a) (x, y) ≠ 0) :
    ‖W.pt q x z₀‖ ≤ crop P ∧
    ∀ v, ‖W.M (y - x) v (W.pt q x z₀)‖ ≤
      P ^ 10 * (loc P (delta L)) ^ 2 * ‖v‖ := by
  obtain ⟨z, s, _, d⟩ := h.witness ne
  have width : ‖W.pt q x z - W.pt q x z₀‖ ≤ loc P (delta L) := by
    unfold Wing.pt
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (W.nb _).trans (cut _ _ s)
  have close := h.close ne
  have facts := h.high.facts
  refine ⟨by trop [facts, width, h.pt s], fun v => ?_⟩
  have t := (W.symG v).taylor_one W.pos (W.pt q x z) (W.a (y - x))
  rw [W.move, ← sub_sub] at t
  have b : ‖W.M (y - x) v (W.pt q x z)‖ ≤ P ^ 10 * (loc P (delta L)) ^ 2 * ‖v‖ := by
    unfold M
    trop [t, d v, facts, close, W.na (y - x)]
  have lip := (W.symM (y - x) v).lip W.pos (W.pt q x z) (W.pt q x z₀)
  trop [lip, width, close, b, facts]

/-- With column localization, each row of the correlation has thin fibers. -/
theorem fiber (straight : W.h = 0) {x y y'}
    (ne : H.vol.corr (W.ker L q a) (x, y) ≠ 0)
    (ne' : H.vol.corr (W.ker L q a) (x, y') ≠ 0)
    (eq : y.1 = y'.1) :
    ‖y - y'‖ ≤ P ^ 80 * (loc P (delta L)) ^ 2 := by
  obtain ⟨p, b⟩ := h.narrow cut ne
  obtain ⟨_, c⟩ := h.narrow cut ne'
  have low v :
      ‖W.M (y - y') v (W.pt q x z₀)‖ ≤ P ^ 10 * (loc P (delta L)) ^ 2 * ‖v‖ := by
    rw [← sub_sub_sub_cancel_right y y' x, W.Msub]
    trop [b v, c v]
  have zero : pivot W.h (y - y') = 0 := by simp [pivot, straight, eq]
  have w := h.valid.pivot p (y - y')
  rw [zero] at w
  trop [w, low (Y W.k), low F, W.basis, h.high.facts]

end Test
end Wing

/-!
## Triple folding estimate

First we prove the patch operator bound with amplitude on one side.
Localize in columns using the exact orthogonality from the transpose
argument. Then take row correlation and exploit the extra two-dimensional
thin-fiber gain.

Then split the amplitude using the mixed determinant, with controls
at the fine symbol width. This yields an estimate in a simple form:
the amplitude has patch scale, and our only hypotheses on the phase
are local at the origin and symbol bounds.
-/

section
variable {P A : ℝ} {L : 𝓡}

open CMeasure

private theorem thin_volume (H : Cube P) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {R : Set Triple} {c : Triple} (ball : ∀ z ∈ R, ‖z - c‖ ≤ r)
    (thin : ∀ y ∈ R, ∀ z ∈ R, y.1 = z.1 → ‖y - z‖ ≤ s) :
    H.vol.Volume R (r * s ^ 2) := by
  apply Volume.fiber (sq_nonneg _)
  · apply Volume.interval _ hr
    rintro x ⟨y, h⟩ x' ⟨y', h'⟩
    exact le_trans (norm_fst_le ((x, y) - (x', y'))) (um_trans' (ball _ h) (ball _ h'))
  · intro x
    exact Volume.pair hs (fun y h z k =>
      le_trans (norm_snd_le ((x, y) - (x, z))) (thin _ h _ k rfl))

namespace Wing
namespace Test
variable {W : Wing P} {q : Point} {a : Duo → 𝓒}
  (h : W.Test L q a A)
include h

/-- Localized TT* bound. -/
private theorem local_op (straight : W.h = 0) {z₀ : Triple}
    (cut : ∀ x z, a (x, z) ≠ 0 → ‖z - z₀‖ ≤ loc P (delta L))
    (H : Cube P) :
    OpBound H.vol H.vol (W.ker L q a) (fee P L A 1000) := by
  have nk : NearlyInternalOn (W.ker L q a) (H.vol.base ×ˢ H.vol.base) :=
    h.ni.mono (subset_univ _)
  have nn := h.sym.nn
  have facts := h.high.facts
  let r := loc P (delta L)
  have rp : 0 ≤ r := h.high.lpos.le
  have v : H.vol.Volume {z | ‖z - z₀‖ ≤ r} (r * r ^ 2) :=
    thin_volume H rp rp (fun _ hz => hz)
      (fun _ hy _ hz _ => um_trans' hy hz)

  refine OpBound.of_corr_row nk (by trop [nn, facts]) (fun x hx => ?_)
  have bound y (hy : y ∈ H.vol.base) :
      ‖H.vol.corr (W.ker L q a) (x, y)‖ ≤ (r * r ^ 2) * A ^ 2 := by
    exact v.complex ((nk.holdLeft hx).star.mul (nk.holdLeft hy)) (sq_nonneg _)
      (fun z _ => by trop [h.norm (x, z), h.norm (y, z)])
      (fun z _ n => cut y z (left_ne_zero_of_mul (right_ne_zero_of_mul n)))
  have fiber : H.vol.Volume {y | H.vol.corr (W.ker L q a) (x, y) ≠ 0}
      (r * (P ^ 80 * r ^ 2) ^ 2) :=
    thin_volume H rp (by trop [facts])
      (fun y n => (h.close n).le)
      (fun y n z m => h.fiber cut straight n m)
  exact le_trans (fiber.cabs' ((NearlyInternalOn.corr nk).holdLeft hx) (by trop [nn, rp]) bound
    (fun _ _ n => n)) (by trop [nn, facts])

theorem multiply {b} (s : CSymbol (fine P L) b 1) :
    W.Test L q (fun p => a p * b p) A := by
  obtain ⟨plus, side⟩ := h.side
  exact ⟨h.valid, h.high, h.center, h.sym.times s,
    fun x z n => h.supp x z (left_ne_zero_of_mul n),
    plus, fun x z n => side x z (left_ne_zero_of_mul n)⟩

theorem transpose (rev : W.rev.Valid) :
    W.rev.Test L q (fun p => a (p.2, p.1)) A := by
  obtain ⟨plus, side⟩ := h.side
  refine ⟨rev, h.high, h.center, ?_, fun z x n => (h.supp x z n).symm,
    plus, fun z x n => ?_⟩
  · exact h.sym.linear (ContinuousLinearEquiv.prodComm 𝓡 Triple Triple).toContinuousLinearMap
      (fun p => show ‖(p.2, p.1)‖ ≤ _ by trop [])
  · rw [W.det_rev, W.pt_rev]
    exact side x z n

private theorem column_crop (straight : W.h = 0) (H : Cube P) (z) :
    OpBound H.vol H.vol
      (fun p => spotC (loc P (delta L)) z p.1 * W.ker L q a (p.2, p.1))
      (fee P L A 1000) := by
  have s : CSymbol (fine P L) (fun p : Duo => spotC (loc P (delta L)) z p.2) 1 :=
    ((cutoff h.high.lpos z).linear (ContinuousLinearMap.snd 𝓡 Triple Triple)
      norm_snd_le).shrink
      (by trop [h.high.facts])
  have b := (h.multiply s).local_op straight
    (fun _ _ n => Spot.locC h.high.lpos (right_ne_zero_of_mul n)) H
  refine b.flip.congr (fun p _ => ?_)
  simp only [ker]
  rw [mul_assoc, mul_left_comm]

/-- One-side operator bound via exact orthogonality and the localized estimate. -/
theorem bound (straight : W.h = 0) (rev : W.rev.Valid) (H : Cube P) :
    OpBound H.vol H.vol (W.ker L q a) (fee P L A 1000) := by
  let K := W.ker L q a
  suffices t : OpBound H.vol H.vol (fun p => K (p.2, p.1)) (fee P L A 1000) from
    t.flip
  have box : KSet H.vol.base := kSet_Icc.prod (kSet_Icc.prod kSet_Icc)
  have nk : NearlyInternalOn K (H.vol.base ×ˢ H.vol.base) := h.ni.mono (subset_univ _)
  apply OpBound.localize_corr box NearlyInternalOn.id h.high.lpos nk.swapPair
  · intro z _ z' _ n
    have e : (fun p : Duo => K (p.2, p.1)) = W.rev.ker L q (fun p => a (p.2, p.1)) := by
      funext p; simp only [K, ker, W.pt_rev]
    rw [e] at n
    rw [norm_sub_rev]
    exact (h.transpose rev).close n
  exact h.column_crop straight H

end Test

def selector (δ : ℝ) (x : 𝓡) : 𝓒 := cstep (x * (Spot.radius δ)⁻¹)

/-- Two-part partition of unity on the determinant. -/
def tag (δ : ℝ) (x : 𝓡) : Bool → 𝓒
  | true => selector δ x
  | false => 1 - selector δ x

private theorem choose {δ x plus} (pos : 0 < δ) (n : tag δ x plus ≠ 0) :
    Side plus δ x := by
  have p := Spot.radius_pos δ
  intro big
  cases plus
  · change x ≤ 0
    by_contra! h
    have r : 1 ≤ x * (Spot.radius δ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div p]
      by_contra! hx
      exact big.not_ge ((norm_mono h.le hx.le).trans (Spot.norm_radius pos).le)
    exact n (by simp [tag, selector, cstep_one_of_one_le r])
  · change 0 ≤ x
    by_contra! h
    have r := mul_nonpos_of_nonpos_of_nonneg h.le (inv_nonneg.mpr p.le)
    exact n (by simp [tag, selector, cstep_zero_of_nonpos r])

variable {W : Wing P}

private theorem sym_tag (W : Wing P) (high : High P L) (plus) :
    CSymbol (fine P L) (fun p => tag (delta L) (W.det p) plus) 1 := by
  let r := Spot.radius (delta L)
  have n : ‖r‖ = delta L := Spot.norm_radius high.dpos
  have k := W.det_sym.mul (.const r⁻¹)
  have s : CSymbol (fine P L) (fun p => selector (delta L) (W.det p)) 1 := by
    refine CSymbol.ofReal ⟨k.reg.cstep, fun p => (cjet_cstep _).comp
      ((k.jetNorm p).map.narrow high.fpos (by trop [high.facts]) (by trop [n, high.facts]))⟩
  cases plus
  · exact (CSymbol.one.sub s).mono (max_le le_rfl le_rfl)
  · exact s

/-- The patch estimate between triples for a two-sided folding phase. -/
theorem bound (g : W.Valid) (rev : W.rev.Valid)
    (straight : W.h = 0) (high : High P L)
    {q} (center : ‖q‖ ≤ crop P)
    {a : Duo → 𝓒} (sym : CSymbol (crop P) a A)
    (supp : ∀ x z, a (x, z) ≠ 0 → ‖x‖ ≤ crop P ∧ ‖z‖ ≤ crop P)
    (H : Cube P) :
    OpBound H.vol H.vol (W.ker L q a) (fee P L A 1000) := by
  let part plus (p : Duo) := a p * tag (delta L) (W.det (W.pt q p.1 p.2)) plus
  have test plus : W.Test L q (part plus) A := by
    exact ⟨g, high, center,
      (sym.shrink (by trop [high.facts])).times (W.pull q (W.sym_tag high plus)),
      fun x z n => supp x z (left_ne_zero_of_mul n),
      plus, fun _ _ n => choose high.dpos (right_ne_zero_of_mul n)⟩
  have b plus := (test plus).bound straight rev H
  refine ((b false).add (b true)).congr (fun p _ => ?_)
  simp only [ker, part, tag, ← add_mul, ← mul_add, sub_add_cancel, mul_one]

end Wing

end

/-!
## A normalized block

We study a block with phase after normalizing the frame and
amplitude localized at the crop scale. We get two properties:

* L² estimate with the radial variable on output (unprimed) side.
  Freeze unprimed z. The auxiliary angular integration is turned
  into an extra angular variable on *each* side by writing φ=α+β.
  Thus we can use the estimate between triples.
* At high frequencies, exact cancellation against radial symbols at the beat scale,
  thanks to a radial derivative lower bound.

At high frequencies both are trivial if the angular derivative test fails.
-/

abbrev Row := Plane × 𝓡
abbrev Pair := Row × Plane

def atAngle (p : Pair) (φ : 𝓡) : Point := (p.1.1, p.2, p.1.2, φ)

/-- Integrate angle away. -/
def core (J : CIvl) (K : Point → 𝓒) (p : Pair) : 𝓒 :=
  J.vol.intC fun φ => K (atAngle p φ)

open CMeasure

theorem shift {I J : CIvl} {r c} (h : I.Pads c r) (k : J.Pads 0 r)
    {f : 𝓡 → 𝓒} (n : NearlyInternal f) (z : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) :
    I.vol.intC (fun x => f (x - c)) = J.vol.intC f := by
  rw [I.intC_eq, J.intC_eq (n.mono (subset_univ _))]
  · exact h.shift k n (fun x e => not_ne_iff.mp fun t => e.not_ge (z x t))
  · exact n.comp (NearlyInternalOn.id.sub (.const _)) (mapsTo_univ ..)

def U : CIvl := ⟨-1, 1, (neg_nonpos.mpr zero_le_one).trans zero_le_one⟩

theorem Umass : ‖U.vol.mass‖ ≤ 1 := by
  rw [CIvl.mass_vol]
  change ‖(1 : 𝓡) - -1‖ ≤ 1
  trop []

theorem Upad {r} (h : r < 1) : U.Pads 0 r :=
  ⟨⟨(neg_nonpos.mpr zero_le_one), zero_le_one⟩, by simpa [U], by simpa [U]⟩

abbrev square (H : CIvl) := H.vol.prod H.vol

/-- Normalization for a one-dimensional spot integral. -/
def ink (r : ℝ) : 𝓒 := Spot.weight r

theorem norm_ink {r} (h : 0 < r) : ‖ink r‖ = r := by
  simpa [ink] using Spot.norm_weight h

theorem un_ink {r} (h : 0 < r) (x) :
    (ink r)⁻¹ * (ink r * x) = x :=
  inv_mul_cancel_left₀ (norm_pos_iff.mp (by rw [norm_ink h]; exact h)) _

namespace Block
variable {P : ℝ} {L : 𝓡} {A : ℝ} (B : Block P L A)

def ker := core U B.K

theorem ni : NearlyInternal B.K :=
  (B.amp.reg.mul ((RegularOn.const _).mul B.phase.reg).wave).ni

theorem ni_ker : NearlyInternal B.ker :=
  U.vol.intC_niOn (B.ni.comp (by unfold atAngle; fun_prop) (mapsTo_univ ..))

include B in theorem pad : U.Pads 0 (crop P) := Upad (by trop [B.cond])

theorem slot (p) : NearlyInternal (fun φ => B.K (atAngle p φ)) :=
  B.ni.comp (by unfold atAngle; fun_prop) (mapsTo_univ ..)

theorem width {p φ} (h : B.a (atAngle p φ) ≠ 0) :
    ‖p‖ ≤ crop P ∧ ‖φ‖ ≤ crop P := by
  obtain ⟨⟨x, y⟩, x'⟩ := p
  have k := B.supp _ h
  unfold atAngle at k
  constructor <;> trop [k]

theorem shift_ker {J : CIvl} {c} (pad : J.Pads c (crop P)) (p) :
    J.vol.intC (fun φ => B.K (atAngle p (φ - c))) = B.ker p := by
  unfold ker core
  exact shift (f := fun φ => B.K (atAngle p φ)) pad B.pad (B.slot p)
    (fun _ h => (B.width (p := p) (left_ne_zero_of_mul h)).2)

theorem small {p} (h : B.ker p ≠ 0) : ‖p‖ ≤ crop P := by
  obtain ⟨_, _, e⟩ := intC_witness h
  exact (B.width (left_ne_zero_of_mul e)).1

section
variable (high : High P L)
include high

private theorem line (v) (hv : ‖v‖ ≤ 1) (p) :
    CSymbol (beat P L) (fun t : 𝓡 => B.a (p + t • v)) A :=
  (B.amp.shrink (by trop [high.facts])).affine p
    ((ContinuousLinearMap.id 𝓡 𝓡).smulRight v)
    (fun t => show ‖t • v‖ ≤ _ by trop [hv])

theorem vanish (big : P⁻¹ ≤ ‖dirDerivWithin univ angle B.φ 0‖) (p) :
    B.ker p = 0 := by
  have hv : ‖angle‖ ≤ 1 := by unfold angle; trop []
  have e t : atAngle p 0 + t • angle = atAngle p t := by simp [angle, atAngle]
  unfold ker core
  conv => lhs; arg 2; ext t; rw [← e]
  exact line_vanish high B.phase (B.line high _ hv _) hv big _
    (fun _ h => B.supp _ h) B.pad (fun t h => by
      rw [sub_zero]; rw [e] at h; exact (B.width h).2)

theorem cancellation {I : CIvl} {s} (pad : I.Pads s (beat P L))
    {w : 𝓡 → 𝓒} {D} (sym : CSymbol (beat P L) w D)
    (supp : ∀ y, w y ≠ 0 → ‖y - s‖ ≤ beat P L)
    (x x' y₀) :
    I.vol.intC (fun y => w y * B.ker ((x, y - y₀), x')) = 0 := by
  rcases le_total P⁻¹ ‖dirDerivWithin univ angle B.φ 0‖ with big | little
  · simp only [B.vanish high big, mul_zero, intC_zero]
  obtain ⟨big, _⟩ := B.cert high.cert little
  unfold ker core
  simp_rw [← U.vol.intC_const_mul]
  rw [intC_swap]
  · refine (U.vol.intC_congr (fun φ _ => ?_)).trans U.vol.intC_zero
    let p := (x, x', -y₀, φ)
    have hv : ‖radial‖ ≤ 1 := by unfold radial; trop []
    have h := line_vanish high B.phase (sym.mul (B.line high _ hv p)) hv big p
      (fun _ n => B.supp _ (right_ne_zero_of_mul n)) pad
      (fun _ n => supp _ (left_ne_zero_of_mul n))
    refine Eq.trans (I.vol.intC_congr (fun y _ => ?_)) h
    have e : p + y • radial = atAngle ((x, y - y₀), x') φ := by
      simp [p, radial, atAngle, neg_add_eq_sub]
    rw [e, mul_assoc]; rfl
  · exact ((sym.ni.mono (subset_univ _)).liftLeft).mul
      (B.ni.comp (by unfold atAngle; fun_prop) (mapsTo_univ ..))

end

def slice (z : 𝓡) (p : Plane × Plane) : Pair :=
  (((p.1.1, z), p.1.2), p.2)

def center (z : 𝓡) : Point := ((0, z), 0, 0, 0)

def combine (z : 𝓡) (p : Duo) : Point :=
  ((p.1.1, z), (p.2.1, p.2.2.1), p.1.2.1, p.2.2.2 + p.1.2.2)

/-- Lift to kernel between triples with angular variables α and β
in row and column triples respectively. Insert an extra cutoff for α. -/
def lift (z : 𝓡) (p : Duo) :=
  spotC (crop P) 0 p.1.2.2 * B.K (combine z p)

private theorem triple_op (high : High P L) (m : Mixed axisRow axisCol P B.φ 0)
    {z} (hz : ‖z‖ ≤ crop P) (H : Cube P) :
    OpBound H.vol H.vol (B.lift z) (fee P L A 1000) := by
  obtain ⟨W, φ, r, c, s, v, u⟩ := of_mixed B.cond B.phase m
  have e (x y) : W.pt (center z) x y = combine z (x, y) := by
    rw [Wing.pt, r, c]
    change (((0 + x.1, z + 0) + 0), 0 + 0 + (y.1, y.2.1),
      0 + x.2.1 + 0, 0 + x.2.2 + y.2.2) = _
    simp only [combine, zero_add, add_zero, add_comm x.2.2]
  let last : Duo →L[𝓡] 𝓡 :=
    (ContinuousLinearMap.snd ..).comp
      ((ContinuousLinearMap.snd ..).comp (.fst ..))
  have sp : CSymbol (crop P) (fun p : Duo => spotC (crop P) 0 p.1.2.2) 1 :=
    (cutoff (cpos B.cond) 0).linear last (fun p => show ‖p.1.2.2‖ ≤ _ by trop [])

  have cen : ‖center z‖ ≤ crop P := by unfold center; trop [hz]
  refine (Wing.bound v u s high cen ((W.pull (center z) B.amp).times sp) ?_ H).congr ?_
  · rintro ⟨t, y, α⟩ ⟨t', z', β⟩ h
    rw [e] at h
    have p := B.supp _ (left_ne_zero_of_mul h)
    have q := Spot.locC (cpos B.cond) (right_ne_zero_of_mul h)
    dsimp only [combine] at p q
    constructor <;> trop [p, q]

  · intro p _
    simp only [lift, K, oscill, Wing.ker, e, φ]
    ac_rfl

/-- Integrating out the lift's two angles recovers the original
kernel up to a normalization. -/
private theorem lower (z) (p : Plane × Plane) :
    U.vol.intC (fun α => U.vol.intC (fun β =>
      B.lift z ((p.1.1, p.1.2, α), (p.2.1, p.2.2, β)))) =
      ink (crop P) * B.ker (slice z p) := by
  rw [ink, ← Spot.integralC (cpos B.cond) B.pad, ← intC_mul_const]
  apply intC_congr
  intro α _
  change U.vol.intC (fun β =>
    spotC (crop P) 0 α * B.K (atAngle (slice z p) (β + α))) = _
  rw [intC_const_mul]
  by_cases e : spotC (crop P) 0 α = 0
  · simp [e]
  have pad : U.Pads (-α) (crop P) := B.pad.move (by trop [Spot.locC (cpos B.cond) e])
  rw [← B.shift_ker pad]; simp only [sub_neg_eq_add]

theorem slice_support {z p} (h : B.ker (slice z p) ≠ 0) :
    ‖z‖ ≤ crop P ∧ ‖p.1‖ ≤ crop P ∧ ‖p.2‖ ≤ crop P := by
  have t := B.small h
  unfold slice at t
  exact ⟨by trop [t], by rw [Prod.norm_def]; trop [t], by trop [t]⟩

private theorem crude (H : CIvl) (z) :
    OpBound (square H) (square H) (fun p => B.ker (slice z p)) ((crop P) ^ 2 * A) := by
  have n : NearlyInternalOn (fun p => B.ker (slice z p)) ((square H).base ×ˢ (square H).base) :=
    B.ni_ker.comp (by unfold slice; fun_prop) (mapsTo_univ ..)
  have bound p : ‖B.ker p‖ ≤ A := by
    refine le_trans ((Volume.supset U.vol univ).complex ((B.slot p).mono (subset_univ _)) B.amp.nn
      ?_ (fun _ _ _ => trivial)) (mul_le_of_le_one_left B.amp.nn Umass)
    intro _ _
    rw [K, oscill, norm_mul, norm_wave, mul_one]
    exact B.amp.norm _
  have vol : (square H).Volume {p | ‖p‖ ≤ crop P} ((crop P) ^ 2) :=
    .pair (cpos B.cond).le (fun x hx y hy => by
      change ‖_‖ ≤ _ at hx hy
      trop [hx, hy])
  exact OpBound.schur n (mul_nonneg vol.nn B.amp.nn)
    (fun _ hx => vol.cabs' (n.holdLeft hx) B.amp.nn (fun _ _ => bound _)
      (fun _ _ k => (B.slice_support k).2.2))
    (fun _ hy => vol.cabs' (n.holdRight hy) B.amp.nn (fun _ _ => bound _)
      (fun _ _ k => (B.slice_support k).2.1))

variable {H : CIvl} (hpad : H.Pads 0 (crop P))
include hpad

/-- Estimate on a constant-z slice by deflating the triple kernel
(i.e., integrating out a variable) on both sides. -/
theorem slice_op (z) :
    OpBound (square H) (square H) (fun p => B.ker (slice z p))
      (fee P L A 4000) := by
  have nn := show 0 ≤ fee P L A 4000 by trop [B.cond, delta_pos L, B.amp.nn]
  rcases le_or_gt ‖L‖ (P ^ 3000) with low | hi
  · exact (B.crude H z).mono (by unfold fee delta; trop [B.cond, B.amp.nn, low])
  have high : High P L := ⟨B.cond, hi⟩
  rcases le_total P⁻¹ ‖dirDerivWithin univ angle B.φ 0‖ with big | sm
  · exact .vanishes nn (fun _ _ _ _ => B.vanish high big _)
  by_cases hz : ‖z‖ ≤ crop P
  swap
  · exact .vanishes nn (fun _ _ _ _ => not_ne_iff.mp fun n => hz ((B.slice_support n).1))
  have t := B.triple_op high (B.cert high.cert sm).2 hz ⟨H, H, U, hpad, hpad, B.pad⟩
  have e := IsCPull.assoc H.vol H.vol U.vol
  have d := ((t.pull e).pull_right e).flip.deflate.flip.deflate
  refine ((d.const_mul (ink (crop P))⁻¹).mono ?_).congr ?_
  · trop [B.cond, delta_pos L, B.amp.nn, norm_ink (cpos B.cond), Umass]
  intro p _
  dsimp only
  rw [B.lower z p, un_ink (cpos B.cond)]

theorem block_op :
    OpBound ((square H).prod H.vol) (square H) B.ker
      (fee P L A 4000) := by
  let g (p : (𝓡 × Plane) × Plane) := B.ker (slice p.1.1 (p.1.2, p.2))
  have vol := Volume.ball H (cpos B.cond).le 0
  have gather : OpBound (H.vol.prod (square H)) (square H) g _ :=
    OpBound.gather vol
      (B.ni_ker.comp (by unfold slice; fun_prop) (mapsTo_univ ..))
      (by trop [B.cond, delta_pos L, B.amp.nn])
      (fun z _ => B.slice_op hpad z)
      (fun _ _ n => by simpa using (B.slice_support n).1)
  have e := (IsCPull.assoc H.vol H.vol H.vol).comp
    ((IsCPull.swap H.vol H.vol).prod_fst _)
  exact (gather.pull e).mono (by trop [B.cond, delta_pos L, B.amp.nn])

end Block

/-! ## Pulling the block to physical coordinates -/

variable {R S : CRect} {I J : CIvl} {P A : ℝ} {L : 𝓡}

theorem left (I : CIvl) : I.lo ∈ I.set := ⟨le_rfl, I.le⟩

namespace Frame
variable (F : Frame)

abbrev jacobian := ‖F.w‖ * ‖F.d‖

def lens (x₀ x) := F.coords (x - x₀)

/-- The coordinates `F.zoom q` on everything except angle. -/
def near (q : Point) (p : Pair) : Pair :=
  ((F.lens q.1 p.1.1, p.1.2 - q.2.2.1), F.lens q.2.1 p.2)

private theorem affine {b : 𝓡} (hb : b ≠ 0) {f}
    (maps : MapsTo f I.set J.set) (a : 𝓡) (eq : ∀ x, f x = a + x * b⁻¹) :
    IsCPull I.vol J.vol f (√‖b‖) := by
  rw [funext eq] at maps ⊢
  simpa using CIvl.pull_affine (inv_ne_zero hb) maps

variable {F} (w : F.w ≠ 0) (d : F.d ≠ 0)
include w d

theorem pull {x} (maps : MapsTo (F.lens x) R.set (I.set ×ˢ I.set)) :
    IsCPull R.vol (square I) (F.lens x) (√F.jacobian) := by
  let g (p : Plane) := (F.lens x (p.2, p.1)).1
  have h₁ : IsCPull (R.z.vol.prod R.t.vol) (R.z.vol.prod I.vol)
      (fun p => (p.1, g p)) (√‖F.w‖) := by
    apply IsCPull.fiber _ (Real.sqrt_nonneg _)
    · intro z hz
      refine affine w (fun t ht => (@maps (t, z) ⟨ht, hz⟩).1) (g (z, 0)) ?_
      intro t
      dsimp [g, lens, coords]; ring
    · exact (F.ni_coords.after
        ((NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst).sub (.const x))).fst
  have h₂ : IsCPull R.z.vol I.vol (fun z => (z - x.2) / F.d) (√‖F.d‖) :=
    affine d (fun z hz => (@maps (R.t.lo, z) ⟨left _, hz⟩).2) (-x.2 / F.d) (by intro; ring)
  have k := ((IsCPull.swap ..).comp ((h₂.prod_fst _).comp h₁)).comp (IsCPull.swap ..)
  exact k.mono (by trop [])

omit w d in
private theorem range_k (F : Frame) (R : CRect) (x) :
    KSet (F.lens x '' R.set) :=
  (show KSet R.set from kSet_Icc.prod kSet_Icc).image
    (F.ni_coords.after (NearlyInternalOn.id.sub (.const x)))

/-- Physical-coordinate block estimate, via pullback from a huge box. -/
theorem pull_ker (B : Block P L A) (q : Point) :
    OpBound (R.vol.prod I.vol) S.vol (fun p => B.ker (F.near q p))
      (F.jacobian * fee P L A 4000) := by
  let f y := y - q.2.2.1
  have k : KSet (f '' I.set) := kSet_Icc.image (NearlyInternalOn.id.sub (.const _))
  obtain ⟨a, ha⟩ := k.isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ := ((F.range_k R q.1).union (F.range_k S q.2.1)).isBounded.subset_closedBall 0
  obtain ⟨H, pad⟩ := CIvl.pads_origin (max (crop P) (max a b))
  have y : MapsTo f I.set H.set := by
    intro y hy
    have := ha (mem_image_of_mem _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact pad.mem (by trop [this])

  have plane : Metric.closedBall (0 : Plane) b ⊆ H.set ×ˢ H.set := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ⟨pad.mem (by trop [hx]), pad.mem (by trop [hx])⟩
  have x : MapsTo (F.lens q.1) R.set (H.set ×ˢ H.set) :=
    fun _ hx => plane (hb (.inl (mem_image_of_mem _ hx)))
  have z : MapsTo (F.lens q.2.1) S.set (H.set ×ˢ H.set) :=
    fun _ hx => plane (hb (.inr (mem_image_of_mem _ hx)))
  have y' := affine one_ne_zero y (-q.2.2.1) (fun t => by simp [f, neg_add_eq_sub])
  have block := B.block_op (pad.mono (le_max_left ..))
  exact ((block.pull ((pull w d x).prod y')).pull_right (pull w d z)).mono
    (by trop [B.cond, delta_pos L, B.amp.nn])

end Frame
end OscillatoryIntegral.RayFold

end

end OAI.Analysis.AsymptoticField
