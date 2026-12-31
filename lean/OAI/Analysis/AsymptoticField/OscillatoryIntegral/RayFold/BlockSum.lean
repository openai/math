module

public import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.NormalizedBlock
public import OAI.Analysis.AsymptoticField.RadialBesov.RadialGain

/-!
# Reassembling blocks

Transfer the block estimates to the kernel cropped on both
sides and additionally in the angular integration variable.
Average the latter crops out. For cancellation we are already
done since this is local; for the operator estimate we use
localization on both sides. We finish with the half-order
estimate (`result`, Paper II §A10.4).
-/

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure OAI.Analysis.AsymptoticField.RadialBesov
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace OscillatoryIntegral.RayFold
open scoped Fast

variable [Scale]

open CMeasure

variable {R S : CRect} {I J : CIvl} {F : Frame} {P A : ℝ} {L : 𝓡}

def range (R S : CRect) (I : CIvl) : Set Pair :=
  (R.set ×ˢ I.set) ×ˢ S.set

theorem in_box {p φ} (hp : p ∈ range R S I) (hφ : φ ∈ J.set) :
    atAngle p φ ∈ box R S I J := ⟨hp.1.1, hp.2, hp.1.2, hφ⟩

structure Data (R S : CRect) (I J : CIvl) (F : Frame) (P : ℝ) (L : 𝓡) (A : ℝ) where
  a : Point → 𝓒
  φ : Point → 𝓡
  ambient : Set Point
  good : Good R S I J F P L a φ A ambient

namespace Data
variable (d : Data R S I J F P L A)

def K := oscill L d.a d.φ
def ker := core J d.K

include d in
theorem nn : 0 ≤ A :=
  (d.good.jetNorm ((R.t.lo, R.z.lo), (S.t.lo, S.z.lo), I.lo, J.lo)
    (d.good.inside ⟨⟨left _, left _⟩, ⟨left _, left _⟩, left _, left _⟩)).nonneg

theorem ni : NearlyInternalOn d.K (box R S I J) :=
  (d.good.reg_amp.mul ((RegularOn.const _).mul d.good.reg_phase).wave).ni.mono d.good.inside

private theorem ne {p} (n : d.K p ≠ 0) : d.a p ≠ 0 := left_ne_zero_of_mul n

theorem ni' : NearlyInternalOn (fun p : Pair × 𝓡 => d.K (atAngle p.1 p.2)) (range R S I ×ˢ J.set) :=
  d.ni.comp (by unfold atAngle; fun_prop) (fun _ hp => in_box hp.1 hp.2)

theorem ni_ker : NearlyInternalOn d.ker (range R S I) := J.vol.intC_niOn d.ni'

theorem support {p} (hp : p ∈ range R S I) (n : d.ker p ≠ 0) :
    ‖F.coords p.1.1 - F.coords p.2‖ ≤ P := by
  obtain ⟨_, h, e⟩ := intC_witness n
  rw [← F.coords_sub]
  exact (d.good.signal _ (d.good.inside (in_box hp h)) (d.ne e)).1

def focus (c : Point) (p : Point) := spotC (crop P) c (F.pack p) * d.K p
/-- Crop all variables of `K` and then integrate in angle. -/
def piece (c : Point) := core J (d.focus c)

private theorem pad {q} (hq : q ∈ box R S I J) (n : d.K q ≠ 0) :
    J.Pads q.2.2.2 (crop P) := by
  obtain ⟨_, _, l, r, _⟩ := d.good.signal _ (d.good.inside hq) (d.ne n)
  exact ⟨hq.2.2.2, by rw [norm_sub_rev]; trop [d.good.cond, l],
    by rw [norm_sub_rev]; trop [d.good.cond, r]⟩

/-- The cropped piece is zero or given by a block,
using as center any live point of the cropped amplitude. -/
theorem block (c : Point) :
    (∀ p ∈ range R S I, d.piece c p = 0) ∨
    ∃ B : Block P L A, ∃ q : Point,
      ∀ p ∈ range R S I, d.piece c p = B.ker (F.near q p) := by
  by_cases ex : ∃ q ∈ box R S I J, d.focus c q ≠ 0
  swap
  · left; intro p hp; by_contra n
    obtain ⟨_, h, e⟩ := intC_witness n
    exact ex ⟨_, in_box hp h, e⟩
  obtain ⟨q, hq, n⟩ := ex
  have k : d.K q ≠ 0 := right_ne_zero_of_mul n
  have close := Spot.locC (cpos d.good.cond) (left_ne_zero_of_mul n)
  let z := c - F.pack q
  have hz : ‖z‖ ≤ crop P := (norm_sub_rev ..).trans_le close
  obtain ⟨B, patch⟩ := RayFold.block d.good hq (d.ne k) hz
  refine .inr ⟨B, q, fun p hp => ?_⟩
  rw [← B.shift_ker (d.pad hq k)]
  unfold piece core
  apply J.vol.intC_congr
  intro φ hφ
  dsimp only
  rw [show atAngle (F.near q p) (φ - q.2.2.2) = F.zoom q (atAngle p φ) from rfl]
  refine Eq.trans ?_ (patch _ (in_box hp hφ))
  let x := atAngle p φ
  have e : spotC (crop P) c (F.pack x) = spotC (crop P) z (F.zoom q x) := by
    rw [spotC, spotC, show F.zoom q x = F.pack x - F.pack q from F.packL.map_sub x q]
    simp only [z, sub_sub_sub_cancel_right]
  exact congrArg (· * d.K x) e

/-- Coordinates on rows (unprimed spacetime and radius). -/
def aim (F : Frame) (p : Row) : Row := (F.coords p.1, p.2)

theorem ni_aim (F : Frame) : NearlyInternal (aim F) :=
  (F.ni_coords.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd

/-- Crop rows. -/
def onRow (u : Row) (p : Pair) :=
  spotC (crop P) u (aim F p.1) * d.ker p

/-- Crop rows and columns. -/
def doubly (u : Row) (v : Plane) (p : Pair) :=
  spotC (crop P) v (F.coords p.2) * d.onRow u p

/-- Crop rows and columns and angle. -/
def part (u : Row) (v : Plane) (θ : 𝓡) :=
  d.piece (atAngle (u, v) θ)

private theorem factor (u : Row) (v : Plane) (θ : 𝓡) (p : Pair) (φ : 𝓡) :
    d.focus (atAngle (u, v) θ) (atAngle p φ) =
      spotC (crop P) φ θ *
      (spotC (crop P) v (F.coords p.2) *
        (spotC (crop P) u (aim F p.1) * d.K (atAngle p φ))) := by
  let x := spot (crop P) (F.coords p.1.1 - u.1)
  let y := spot (crop P) (p.1.2 - u.2)
  let z := spot (crop P) (F.coords p.2 - v)
  let t := spot (crop P) (φ - θ)
  rw [Spot.symmC _ φ θ]
  change ((x * (z * (y * t)) : 𝓡) : 𝓒) * _ =
    (t : 𝓒) * ((z : 𝓒) * (((x * y : 𝓡) : 𝓒) * _))
  simp only [map_mul]
  ac_rfl

variable (u : Row) (v : Plane)

theorem ni_foc :
    NearlyInternalOn (fun x : (𝓡 × Pair) × 𝓡 =>
      d.focus (atAngle (u, v) x.1.1) (atAngle x.1.2 x.2))
      ((J.set ×ˢ range R S I) ×ˢ J.set) := by
  let X := (𝓡 × Pair) × 𝓡
  let D := (J.set ×ˢ range R S I) ×ˢ J.set
  have f : NearlyInternalOn (fun x : X => atAngle (u, v) x.1.1) D := by unfold atAngle; fun_prop
  have g : NearlyInternalOn (fun x : X => atAngle x.1.2 x.2) D := by unfold atAngle; fun_prop
  have e : NearlyInternal F.pack := (RegularOn.id.clm F.packL).ni
  have c := (Spot.regC (crop P)).ni.after (f.prod (e.after g))
  exact c.mul (d.ni.comp g (fun _ h => in_box h.1.2 h.2))

theorem ni_part :
    NearlyInternalOn (fun x => d.part u v x.1 x.2) (J.set ×ˢ range R S I) :=
  J.vol.intC_niOn (d.ni_foc u v)

/-- Angular partition of unity. -/
theorem average {p} (hp : p ∈ range R S I) :
    d.doubly u v p =
      (ink (crop P))⁻¹ * J.vol.intC (fun θ => d.part u v θ p) := by
  rw [← un_ink (cpos d.good.cond) (d.doubly ..)]
  congr 1
  simp only [doubly, onRow, ker, part, piece, core, ← intC_const_mul]
  conv_rhs => rw [intC_swap _ _ ((d.ni_foc u v).comp
    ((NearlyInternalOn.id.fst.prod (.const p)).prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨⟨h.1, hp⟩, h.2⟩))]
  apply intC_congr
  intro φ hφ

  simp only [d.factor, intC_mul_const]
  by_cases n : d.K (atAngle p φ) = 0
  · simp [n]
  rw [ink, Spot.integralC (c := φ) (cpos d.good.cond) (d.pad (in_box hp hφ) n)]

/-- Local estimate by averaging the block estimates. -/
theorem doubly_op :
    OpBound (R.vol.prod I.vol) S.vol (d.doubly u v)
      (F.jacobian * fee P L A 4200) := by
  have ha : 0 ≤ F.jacobian * fee P L A 4000 := by trop [d.nn, d.good.cond, delta_pos L]
  have slice θ :
      OpBound (R.vol.prod I.vol) S.vol (d.part u v θ)
        (F.jacobian * fee P L A 4000) := by
    rcases d.block (atAngle (u, v) θ) with z | ⟨B, q, h⟩
    · exact .vanishes ha (fun _ hx _ hy => z _ ⟨hx, hy⟩)
    · exact (Frame.pull_ker d.good.width d.good.depth B q).congr (fun _ => h _)
  have m := OpBound.average (ρ := J.vol) ((d.ni_part u v).comp
    (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)) ha (fun θ _ => slice θ)
  refine (((m.const_mul (ink (crop P))⁻¹).congr (fun _ => d.average u v)).mono ?_)
  rw [CIvl.mass_vol]
  trop [norm_ink (cpos d.good.cond), show ‖J.len‖ =
    1 from d.good.angle, d.nn, d.good.cond, delta_pos L]

/-- Global estimate from local estimates: first uncrop columns
and then uncrop rows, using propagation of the kernel to apply
`OpBound.localize` each time. -/
theorem operator :
    OpBound (R.vol.prod I.vol) S.vol d.ker
      (F.jacobian * fee P L A 4900) := by
  have kr : KSet (R.vol.prod I.vol).base := (CRect.compact R).prod kSet_Icc
  have ks : KSet S.vol.base := CRect.compact S
  have xr := (ni_aim F).mono (subset_univ (R.vol.prod I.vol).base)
  have ys := F.ni_coords.mono (subset_univ S.vol.base)
  have pc : crop P < P ^ 2 := by trop [d.good.cond]
  have px : P < P ^ 2 := by trop [d.good.cond]
  have singly (u : Row) : OpBound (R.vol.prod I.vol) S.vol (d.onRow u)
      (F.jacobian * fee P L A 4500) := by
    have n : NearlyInternalOn (d.onRow u) ((R.vol.prod I.vol).base ×ˢ S.vol.base) :=
      ((Spot.regC _).ni.after ((NearlyInternalOn.const u).prod xr.liftLeft)).mul d.ni_ker
    refine ((OpBound.localize ks kr ys xr.fst (cpos d.good.cond) pc n.swapPair ?_
      (fun v => (d.doubly_op u v).flip)).flip).mono ?_
    · intro y hy x hx h
      rw [norm_sub_rev]
      exact (d.support (p := (x, y)) ⟨hx, hy⟩ (right_ne_zero_of_mul h)).trans_lt px
    · rw [show Spot.dim Plane = 2 from rfl]
      trop [d.good.cond, delta_pos L, d.nn]

  refine (OpBound.localize kr ks xr (ys.prod (.const I.lo)) (cpos d.good.cond) pc
    d.ni_ker ?_ singly).mono ?_
  · intro x hx y hy h
    unfold aim
    have e : ‖x.2 - I.lo‖ ≤ 1 :=
      (col_step (I.uIcc_eq ▸ hx.2)).trans
        (show ‖I.hi - I.lo‖ = 1 from d.good.radial).le
    exact max_lt ((d.support (p := (x, y)) ⟨hx, hy⟩ h).trans_lt px)
      (e.trans_lt (d.good.cond.trans px))
  · rw [show Spot.dim Row = 3 from rfl]
    trop [d.good.cond, delta_pos L, d.nn]

/-- At high frequency the kernel has exact radial cancellation
at the beat scale. Indeed all blocks have that property; use angular
partition of unity where the row and column crops are ineffective. -/
theorem cancellation (high : High P L) {t} (pad : I.Pads t (beat P L))
    {w} {D} (sym : CSymbol (beat P L) (w : 𝓡 → 𝓒) D)
    (supp : ∀ y, w y ≠ 0 → ‖y - t‖ ≤ beat P L)
    {x z} (hx : x ∈ R.set) (hz : z ∈ S.set) :
    I.vol.intC (fun y => w y * d.ker ((x, y), z)) = 0 := by
  let p y : Pair := ((x, y), z)
  have mem y (hy : y ∈ I.set) : p y ∈ range R S I := ⟨⟨hx, hy⟩, hz⟩
  let u := aim F (x, t)
  let v := F.coords z
  have vanish θ : I.vol.intC (fun y => w y * d.part u v θ (p y)) = 0 := by
    rcases d.block (atAngle (u, v) θ) with zero | ⟨B, q, k⟩
    · refine (I.vol.intC_congr ?_).trans I.vol.intC_zero
      intro y hy
      dsimp only; rw [part, zero _ (mem y hy), mul_zero]
    · refine (I.vol.intC_congr ?_).trans
        (B.cancellation high pad sym supp (F.lens q.1 x) (F.lens q.2.1 z) q.2.2.1)
      intro y hy
      dsimp only; rw [part, k _ (mem y hy)]
      rfl

  have zro : I.vol.intC (fun y => J.vol.intC (fun θ => w y * d.part u v θ (p y))) = 0 := by
    rw [intC_swap]
    · simp only [vanish, intC_zero]
    · have n : NearlyInternalOn (fun z => (z.2, p z.1)) (I.set ×ˢ J.set) := by unfold p; fun_prop
      have k := (d.ni_part u v).comp n (fun _ h => ⟨h.2, mem _ h.1⟩)
      exact (sym.ni.after NearlyInternalOn.id.fst).mul k
  rw [← mul_zero ((ink (crop P))⁻¹), ← zro, ← I.vol.intC_const_mul]
  apply intC_congr
  intro y hy
  dsimp only
  rw [J.vol.intC_const_mul, mul_left_comm _ (w y), ← d.average u v (mem y hy)]
  by_cases n : w y = 0
  · rw [n, zero_mul, zero_mul]
  have h₁ : ‖F.coords z - v‖ < crop P := by simpa [v] using (cpos d.good.cond)
  have h₂ : ‖aim F (x, y) - u‖ < crop P := by
    dsimp [u, aim]
    rw [Prod.norm_def]
    simp only [sub_self]
    trop [high.facts, supp y n]
  simp only [p, doubly, onRow, Spot.oneC h₁, Spot.oneC h₂, one_mul]

end Data

/-!
## Finishing the spacetime oscillatory estimate

Use a beat-scale approximate identity cut off near the
radial endpoints. By the cancellation property, it falls under
the radial gain lemma. Combined with the kernel estimate for
both spacetime orientations, we arrive at the claimed
11/6 frequency gain, with polynomial dependence on condition
parameters.
-/

open RadialGain

section Weight

variable {r v : ℝ}

def bump (v) (a y : 𝓡) := 1 - spotC v a y

def guard (I : CIvl) (v) (y : 𝓡) := bump v I.lo y * bump v I.hi y

/-- Approximate identity in the radial variable on scale r.
The guard makes the window vanish near endpoints (on scale v > r). -/
def weight (I : CIvl) (r v) (p : 𝓡 × 𝓡) :=
  (ink r)⁻¹ * guard I v p.1 * spotC r p.2 p.1

private theorem bump_sym (pos : 0 < v) (a) : CSymbol v (bump v a) 1 :=
  (CSymbol.one.sub (cutoff pos a)).mono (max_le le_rfl le_rfl)

private theorem guard_sym (pos : 0 < v) : CSymbol v (guard I v) 1 :=
  (bump_sym pos _).times (bump_sym pos _)

variable (hr : 0 < r) (rv : r < v)
include rv

private theorem pad {y} (hy : y ∈ I.set) (n : guard I v y ≠ 0) :
    I.Pads y r := by
  have k a (h : bump v a y ≠ 0) : r < ‖a - y‖ := by
    rw [norm_sub_rev]
    exact rv.trans_le (le_of_not_gt fun e => h (by rw [bump, Spot.oneC e, sub_self]))
  exact ⟨hy, k _ (left_ne_zero_of_mul n), k _ (right_ne_zero_of_mul n)⟩

include hr

private theorem sym (s) : CSymbol r (fun y => weight I r v (y, s)) r⁻¹ :=
  ((CSymbol.const _).times ((guard_sym (hr.trans rv)).shrink rv.le) |>.times
    (cutoff hr s)).mono (by rw [norm_inv, norm_ink hr])

omit rv in
private theorem width {y s} (h : weight I r v (y, s) ≠ 0) : ‖y - s‖ ≤ r :=
  Spot.locC hr (right_ne_zero_of_mul h)

private theorem int {y} (hy : y ∈ I.set) :
    I.vol.intC (fun s => weight I r v (y, s)) = guard I v y := by
  unfold weight
  simp_rw [Spot.symmC _ _ y]
  rw [intC_const_mul]
  by_cases n : guard I v y = 0
  · simp [n]
  rw [Spot.integralC hr (pad rv hy n), ← ink, mul_assoc, mul_comm _ (ink r), un_ink hr]

omit rv hr in
private theorem end_cost (I : CIvl) (pos : 0 < v) (a) :
    I.vol.l2 (spotC v a) ≤ √v := by
  simpa using (Volume.ball I pos.le a).two ((cutoff pos a).ni.mono (subset_univ _))
    zero_le_one (fun _ _ => Spot.normC pos _ _) (fun _ _ => Spot.locC pos)

theorem window (I : CIvl) :
    Window I (weight I r v) (Spot.radius r) √v := by
  have pos := hr.trans rv
  have n : NearlyInternalOn (weight I r v) (I.set ×ˢ I.set) :=
    ((NearlyInternalOn.const _).mul ((guard_sym pos).ni.after NearlyInternalOn.id.fst)).mul
      ((Spot.regC r).ni.after (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst))
  refine ⟨Spot.radius_pos r, n, fun y hy => ?_, ?_⟩
  · have ny := n.holdLeft hy
    refine ((Volume.ball I hr.le y).two (ny.mul ((NearlyInternalOn.const (Spot.radius r)).add
      ((NearlyInternalOn.const y).sub NearlyInternalOn.id).abs).ofReal)
      zero_le_one ?_ ?_).trans (by trop [hr, rv])
    · intro s _
      by_cases e : weight I r v (y, s) = 0
      · simp [e]
      trop [hr, width hr e, Spot.norm_radius hr, (sym (I := I) hr rv s).norm y]
    · intro s _ h
      change ‖s - y‖ ≤ _
      rw [norm_sub_rev]
      exact width hr (left_ne_zero_of_mul h)
  · have ni a : NearlyInternalOn (spotC v a) I.vol.base := (cutoff pos a).ni.mono (subset_univ _)
    have b := bump_sym pos I.lo
    have m := (b.ni.mono (subset_univ _)).mul (ni I.hi)
    refine le_trans ?_ ((I.vol.l2_add (ni I.lo) m).trans
      (max_le (end_cost I pos _) ((I.vol.l2_mono m (ni I.hi) ?_).trans (end_cost I pos _))))
    · refine (I.vol.l2_congr (fun y hy => ?_)).le
      rw [int hr rv hy, guard]
      unfold bump
      ring
    · intro y _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (b.norm y)

end Weight

theorem cancels (d : Data R S I J F P L A)
    (high : High P L) {v} (hv : beat P L < v) :
    Cancels I R.vol S.vol d.ker (weight I (beat P L) v) := by
  intro t _ x hx z hz
  by_contra k
  obtain ⟨y, hy, n⟩ := intC_witness k
  have w := left_ne_zero_of_mul n
  have pd := pad hv hy (right_ne_zero_of_mul (left_ne_zero_of_mul w))
  have pd' : I.Pads t (beat P L) := pd.move (by rw [norm_sub_rev]; exact width high.bpos w)
  exact k (d.cancellation high pd' (sym high.bpos hv t) (fun _ => width high.bpos) hx hz)

theorem result {a Φ ambient}
    (h : Good R S I J F P L a Φ A ambient)
    {f B} (hf : BPlus S.vol I f B) :
    BMinus R.vol I (RayFold.op S J (oscill L a Φ) f) (cost F P L * A * B) := by
  let d : Data R S I J F P L A := ⟨_, _, _, h⟩
  rcases le_or_gt ‖L‖ (P ^ 3000) with low | hi
  · obtain ⟨n, b⟩ := OpBound.diag d.operator h.radial hf NearlyInternalOn.id.snd (fun _ hp => hp.2)
    refine (BMinus.of_l2 (CRect.compact R) h.radial n b).mono ?_
    unfold fee cost delta
    trop [low, h.cond, d.nn, hf.nonneg]
  let t : Data S R I J F P L A := ⟨_, _, _, transpose_good h⟩
  have high : High P L := ⟨h.cond, hi⟩
  have hv : beat P L < P * beat P L := by trop [high.facts]
  refine (estimate d.operator t.operator h.radial hf
    (window high.bpos hv I) (cancels d high hv) (CRect.compact R)).mono ?_
  unfold fee cost
  trop [high.facts, d.nn, hf.nonneg]

end OscillatoryIntegral.RayFold

end

end OAI.Analysis.AsymptoticField
