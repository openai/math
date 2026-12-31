module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Paint
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.MemoryPhysical
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Motions of a snapshot

The `lab` position later will rotate the memory portrait by the
`facing` (and scale by a depth-dependent size). Two deformations of
that formula are crucial: a **ripple** (chunk twist), and a **chase**
(axial leaf motion with the visit counterrotating). We prove the
needed properties, for positions and regularized distances.

## Facing

The absolute orientation to restore in the lab. Under a ripple in
one chunk the sum telescopes, leaving only frequencies already in
the sparse memory. In particular under a ripple through all depths,
just one turn at the very base level.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite PlanarIsometry
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Asymptotic

open Set
open scoped FastCol Hyper

variable [Scale]

theorem Hyper.sum_cInt {α : Type} [Nonempty α] {S : Hyper (Finset α)} (hs : S.card.Poly)
    {f : Hyper α → 𝓡} (nf : NearlyInternalOn f S.carrier) (h : ∀ x ∈ S, f x ∈ cInt) :
    S.sum f ∈ cInt := by
  obtain ⟨F, hF⟩ := nf
  let G i x := ⌊F i x + 1 / 2⌋
  have g : RepOn (fun i x => (G i x : ℝ)) f S.carrier :=
    fun _ _ hx hx' => repInt_round (hF hx hx') (h _ hx)
  refine ⟨fun i => ∑ j ∈ S.seq i, G i j, ?_⟩
  simpa only [Int.cast_sum] using RepOn.hyperSum g hs S.mk_seq

end PressureFeedback.Asymptotic

namespace PressureFeedback.LaunchDepth
open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Asymptotic.Hyper

variable [Scale]

namespace Visit
variable {v w : LaunchDepth.Visit} {s : Single}

/-- Orientation restoring a snapshot to the lab. -/
def facing (v : LaunchDepth.Visit) (s : Single) : 𝓡 :=
  (v.depth.range.sum fun i => (s.m.colNat - 1) * v.angle i) - v.angle v.depth

theorem Family.facing {I : Type} {I₀} [Model I I₀] {v : I → LaunchDepth.Visit} {S}
    (h : LaunchDepth.Visit.Family v S) (fit : ∀ i ∈ S, s.fits (v i).depth) :
    NearlyInternalOn (fun i => Visit.facing (v i) s) S :=
  (NearlyInternalOn.hyperSum_var (by ni_hyper; exact h.depth)
      (fun i hi => (fit i hi).small.poly.card_range)
      ((NearlyInternalOn.const _).mul (h.angle.mono fun _ hp => ⟨hp.1, trivial⟩))).sub
    (h.angle.comp (NearlyInternalOn.id.prod h.depth) fun _ hi => ⟨hi, trivial⟩)

theorem Same.facing (e : v.Same LaunchDepth.Mask.clear w) (fit : s.fits v.depth)
    (nv : NearlyInternal v.angle) (nw : NearlyInternal w.angle) :
    (Visit.facing v) s - (Visit.facing w) s ∈ cInt := by
  let m := s.m.colNat - 1
  have c : m ∈ cInt := cInt.sub_mem s.m_small.poly.colNat_mem cInt.one_mem
  have h := fit.small.poly.card_range
  have i := (NearlyInternalOn.const m).mul (nv.mono (subset_univ v.depth.range.carrier))
  have j := (NearlyInternalOn.const m).mul (nw.mono (subset_univ v.depth.range.carrier))
  rw [Visit.facing, Visit.facing, ← e.depth, sub_sub_sub_comm, ← Hyper.sum_sub h i j]
  refine cInt.sub_mem (Asymptotic.Hyper.sum_cInt h (i.sub j) ?_) (e.angle _ le_rfl (.inl rfl))
  intro k hk
  rw [← mul_sub]
  exact cInt.mul_mem c (e.angle _ (Hyper.mem_range.mp hk).le (.inr (by
    unfold Asymptotic.Hyper.hides LaunchDepth.Mask.clear
    transfer t
    decide)))

variable {l r : Hyper ℕ}

theorem fits_cut (fr : s.fits r) (i l : Hyper ℕ) : s.fits (min i r - l) :=
  fr.mono (by transfer t; omega)

/-- Accumulated facing change under a chunk twist. -/
theorem facing_turn (fit : s.fits v.depth) (nv : NearlyInternal v.angle)
    (l) (fr : s.fits r) (θ) :
    (Visit.facing (v.turn (s.ripple l r θ))) s =
      (Visit.facing v) s + (s.len (min v.depth r - l) * θ - θ) - s.ripple l r θ v.depth := by
  let f i := s.len (min i r - l) * θ
  have nf : NearlyInternal f :=
    (s.ni_len.comp (by ni_hyper) (fun i _ => fits_cut fr i l)).mul (.const _)
  have z : f 0 = θ := by
    unfold f
    rw [show min 0 r - l = 0 by transfer t; omega, s.len_zero, one_mul]
  let m := s.m.colNat - 1
  have eq : (fun i => m * s.ripple l r θ i) = (fun i => f (i + 1) - f i) := by
    funext i
    dsimp only [f, m]
    rw [Single.ripple]
    split <;> rename_i h
    · rw [show min (i + 1) r - l = (min i r - l) + 1 by transfer t [h]; omega,
        s.len_add (fits_cut fr i l) s.fits_one, s.len_one, min_eq_left h.2.le]
      rw [sub_mul, one_mul, mul_comm _ s.m.colNat, mul_assoc]
    · rw [show min (i + 1) r - l = min i r - l by transfer t [h]; omega, sub_self, mul_zero]
  have n := fit.small.poly
  simp only [facing, LaunchDepth.Visit.turn_depth, LaunchDepth.Visit.turn_angle, mul_add]
  rw [Hyper.sum_add n.card_range
    ((NearlyInternalOn.const m).mul (nv.mono (subset_univ _)))
    ((NearlyInternalOn.const m).mul ((s.ni_ripple l fr θ).mono (subset_univ _))),
    eq, Hyper.sum_range_sub n (nf.mono (subset_univ _)), z]
  rw [← sub_sub, add_sub_right_comm _ _ (v.angle v.depth)]

/-- Facing under full ripple. -/
theorem facing_full (fit : s.fits v.depth) (nv : NearlyInternal v.angle)
    (fr : s.fits r) (lt : v.depth < r) (θ) :
    (Visit.facing (v.turn (s.ripple 0 r θ))) s = (Visit.facing v) s - θ := by
  rw [facing_turn fit nv _ fr, Single.ripple, ite_eq_left ⟨zero_le, lt⟩,
    min_eq_left lt.le, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]

end Visit

namespace Shade

variable (sh : LaunchDepth.Shade 𝓡)

/-- Fits in angle, i.e. sine and cosine. -/
structure Osc (f : 𝓡 → 𝓡) : Prop where
  cos : sh.fit (fun z => (O2.proper (f z)).cos) 0
  sin : sh.fit (fun z => (O2.proper (f z)).sin) 0

variable {sh} {f g : 𝓡 → 𝓡}

theorem Osc.const (a : 𝓡) : (Shade.Osc sh) (fun _ => a) := ⟨sh.const _, sh.const _⟩

theorem Osc.add (h : (Shade.Osc sh) f) (k : (Shade.Osc sh) g) :
    (Shade.Osc sh) (fun z => f z + g z) := by
  constructor
  · simp only [O2.proper_add, O2.cos_mul, O2.sign_proper, one_mul]
    exact sh.sub (sh.mul0 h.cos k.cos) (sh.mul0 h.sin k.sin)
  · simp only [O2.proper_add, O2.sin_mul, O2.sign_proper, one_mul]
    exact sh.add (sh.mul0 h.sin k.cos) (sh.mul0 h.cos k.sin)

theorem Osc.neg (h : (Shade.Osc sh) f) : (Shade.Osc sh) (fun z => -(f z)) := by
  constructor
  · simpa only [O2.proper_neg, O2.cos_inv] using h.cos
  · simpa only [O2.proper_neg, O2.sin_inv, O2.sign_proper, neg_one_mul] using sh.neg h.sin

theorem Osc.sub (h : (Shade.Osc sh) f) (k : (Shade.Osc sh) g) :
    (Shade.Osc sh) (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Osc.rotate (h : (Shade.Osc sh) f) {p : 𝓡 → AsymptoticVector3}
    (k : ∀ i, sh.fit (fun z => p z i) 0) (i) :
    sh.fit (fun z => O2.rotate (f z) (p z) i) 0 := by
  fin_cases i
  · exact sh.sub (sh.mul0 h.cos (k 0)) (sh.mul0 (sh.mul0 h.sin (sh.const 1)) (k 1))
  · exact sh.add (sh.mul0 h.sin (k 0)) (sh.mul0 (sh.mul0 h.cos (sh.const 1)) (k 1))
  · exact k 2

end Shade

theorem Memory.Sparse.facing {M : LaunchDepth.Memory} {sh} (h : M.Sparse sh)
    {v : LaunchDepth.Visit} (fit : M.s.fits v.depth) (nv : NearlyInternal v.angle)
    (l) {r} (fr : M.s.fits r) :
    (Shade.Osc sh) (fun z => Visit.facing (v.turn (M.s.ripple l r z)) M.s) := by
  have f {i} (fi : M.s.fits i) : (Shade.Osc sh) (fun z => M.s.len i * z) := ⟨h.cos fi, h.sin fi⟩
  have g := f M.s.fits_zero
  simp only [M.s.len_zero, one_mul] at g
  simp only [Visit.facing_turn fit nv _ fr]
  refine ((Shade.Osc.const _).add ((f (Visit.fits_cut fr _ _)).sub g)).sub ?_
  by_cases e : l ≤ v.depth ∧ v.depth < r
  · simp only [Single.ripple, ite_eq_left e]
    exact f (fit.mono (by transfer t; omega))
  · simp only [Single.ripple, ite_eq_right e]
    exact .const _

end PressureFeedback.LaunchDepth

/-!
## Regularized pair distance in a twist

We need a **single threshold**, independent of label separation, below
which *all* the regularized inverse distances have sparse frequencies.

If at one twist a pair appears near enough to worry about regularization,
use label sharp separation. Linearizing then works at every twist with a
common normalized input to the frame. We kept precisely the denominators
needed for this in memory. For other pairs use directly the sparse inverse
distance (from painting) and expansion.
-/

namespace PressureFeedback.LaunchDepth.Memory

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open LaunchDepth.Geo

variable {M : LaunchDepth.Memory}

private theorem safe_near {p q} (hp : p ∈ strip (3 / 4)) (h : ‖q - p‖ < 1) :
    q ∈ strip edge := strip_near hp h (by unfold edge; tiny_linarith only) (by
  rw [show edge - 3 / 4 = 1 / 5 by unfold edge; tiny_linarith only]
  simp)

def basis (M : LaunchDepth.Memory) (v : LaunchDepth.Visit) (i : Bool) (p : AsymptoticVector3) :=
  M.frame LaunchDepth.Mask.clear (v.atZ M.s (p 2)) i (hor p)

def stretch (M : LaunchDepth.Memory) (a : Hyper ℕ) (d : AsymptoticVector3) :=
  Matrix.diagonal (M.scale (M.s.size a)⁻¹ a) *ᵥ d

namespace Shot
variable {v : LaunchDepth.Visit} (h : M.Shot v)
include h

theorem basis_iso (i p d) : ‖(Memory.basis M) v i p *ᵥ d‖ = ‖d‖ :=
  h.good.frame_iso (v := v.atZ M.s (p 2)) h.fit (LaunchDepth.Visit.ni_atZ h.ni h.fit _) _ _ _ _

theorem basis_line {d : AsymptoticVector3} (hd : ‖d‖ ≤ 1) (hz : ‖d 2‖ ≤ ‖M.s.len v.depth‖⁻¹)
    (i p) : BDisc (fun z : 𝓡 => Memory.basis M v i (p + z • d)) 1 := by
  simp only [basis, map_add, map_smul]
  have s := LaunchDepth.Visit.slide_const h.ni h.good.backdrop.pos.le
  have st := s.slide_atZ h.fit (p := fun z => (p + z • d) 2)
    (LaunchDepth.Memory.Varies.line (p 2) _ hz)
  exact h.good.frame_plot h.fit st _ _
    (LaunchDepth.Memory.Varies.line _ _ ((norm_hor_le _).trans hd))

theorem basis_half {d : AsymptoticVector3} (hd : ‖d‖ ≤ 1 / 2)
    (hz : ‖M.s.len v.depth‖ * ‖d 2‖ ≤ 1 / 2) {t : 𝓡} (ht : ‖t‖ ≤ 1) (i p) :
    ‖(Memory.basis M) v i (p + t • d) - (Memory.basis M) v i p‖ ≤ 1 / 2 := by
  obtain ⟨c, hc⟩ : ∃ c : 𝓡, ‖c‖ = 2 := NormSurj.exists_eq zero_lt_two
  have cp : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_two)
  have hr : ‖t / c‖ ≤ 1 / 2 := by
    rw [norm_div, hc]
    exact div_le_div_of_nonneg_right ht zero_le_two
  have a : ‖c • d‖ ≤ 1 := by
    rw [norm_smul, hc]
    tiny_linarith only [hd]
  have b : ‖(c • d) 2‖ ≤ ‖M.s.len v.depth‖⁻¹ := by
    rw [Pi.smul_apply, norm_smul, hc, ← one_div, le_div_iff₀' (zero_lt_one.trans_le
      (M.s.norm_len_ge h.fit)), mul_left_comm]
    tiny_linarith only [hz]
  have : CompleteSpace AsymptoticMatrix3 := inferInstanceAs
    (CompleteSpace (Fin 3 → AsymptoticVector3))
  have e := (Shot.basis_line h a b i p).norm_sub_le (hr.trans_lt (by norm_num)) (y := 0) (by simp)
  rw [smul_smul, div_mul_cancel₀ _ cp, zero_smul, add_zero, sub_zero, mul_one] at e
  exact e.trans hr

theorem cam_dirDerivWithin {l θ} (see : v.Sighting M.s l θ 0) {p} (hp : p ∈ strip edge) (i d) :
    dirDerivWithin univ d (cam M.s M.b l θ v.time i) p =
      (Memory.basis M) v i p *ᵥ (Memory.stretch M) v.depth d := by
  let r := (M.s.size v.depth)⁻¹
  have e : M.b.sight M.s r l θ 0 v.time i = cam M.s M.b l θ v.time i := by
    funext x
    rw [LaunchDepth.Backdrop.sight, shift_zero, LaunchDepth.Backdrop.Y, ← see.depth,
      inv_mul_cancel₀ (M.s.size_pos h.fit).ne', one_smul]
    rfl
  rw [← e, ← jacobianWithin_mulVec, ← h.good.jac_eq h.law see h.fit hp, LaunchDepth.Memory.A_diagonal,
    ← Matrix.mulVec_mulVec]
  rfl

/-- Uniform linearization of a short chord by a fixed-input frame. -/
theorem linearize {p q} (hp : p ∈ strip (3 / 4)) (hd : ‖q - p‖ ≤ 1 / 2)
    (hz : ‖M.s.len v.depth‖ * ‖q 2 - p 2‖ ≤ 1 / 2) (i) :
    ‖M.portrait v i q - M.portrait v i p - (Memory.basis M) v i p *ᵥ
      (Memory.stretch M) v.depth (q - p)‖ ≤
      1 / 2 * ‖(Memory.stretch M) v.depth (q - p)‖ := by
  obtain ⟨l, θ, see⟩ := LaunchDepth.Memory.realizeVisit M.s h.ni
  have reg := regular_cam h.law h.good.backdrop (l := l) (see.depth ▸ h.fit) θ v.time i
  have safe' (t : 𝓡) (ht : ‖t‖ ≤ 1) : p + t • (q - p) ∈ strip edge := by
    apply safe_near hp
    rw [add_sub_cancel_left]
    exact (um_smul_left ht hd).trans_lt (by norm_num)
  have hq : q ∈ strip edge := by
    simpa only [one_smul, add_sub_cancel] using safe' 1 norm_one.le
  let u := Memory.stretch M v.depth (q - p)
  have bound (t : 𝓡) (ht : t ∈ uIcc 0 1) :
      ‖dirDerivWithin univ (q - p) (cam M.s M.b l θ v.time i) (p + t • (q - p)) -
        (Memory.basis M) v i p *ᵥ u‖ ≤ 1 / 2 * ‖u‖ := by
    have nt := (dc_norm_step ht).trans norm_one.le
    rw [Shot.cam_dirDerivWithin h see (safe' t nt), ← Matrix.sub_mulVec]
    exact (norm_mulVec_le ..).trans
      (mul_le_mul_of_nonneg_right (Shot.basis_half h hd hz nt i p) (norm_nonneg _))
  rw [h.portrait_cam see (LaunchDepth.Memory.safe hp), h.portrait_cam see hq]
  simpa only [one_smul, add_sub_cancel, norm_one, one_mul] using
    reg.ni.dc_segment (x := p) (v := q - p)
      (fun y hy => (reg.diff y hy).hasFDerivWithinAt) (fun _ _ => trivial) bound

end Shot

open MovingDomain

theorem rad_cons (d x) : Plummer.rad d x = (clen (Matrix.vecCons d x))⁻¹ := by
  rw [clen_cons]; rfl

namespace Twist
variable {sh : LaunchDepth.Shade 𝓡} (w : M.Twist sh)

variable {p q : AsymptoticVector3} {d : 𝓡}

/-- Transfer sparseness from a model length with uniform relative error. -/
theorem perturb (i j) {u : 𝓡 → AsymptoticVector 4} (nu : ∀ z, 0 < ‖u z‖)
    (s : sh.fit (fun z => (clen (u z))⁻¹) 0)
    (close : ∀ z, ‖Matrix.vecCons d (w.pic j q z - w.pic i p z) - u z‖ ≤ 1 / 2 * ‖u z‖) :
    sh.fit (fun z => Plummer.rad d (w.pic j q z - w.pic i p z)) 0 := by
  simp only [rad_cons, clen]
  have r : (1 : ℝ) / 2 < 1 := by norm_num
  refine sh.relative_invcsqrt (b := fun z => u z ⬝ᵥ u z) ?_ s
    (fun z => asymptoticVector_dot_self_nonneg _)
      (fun z => asymptoticVector_dot_self_pos (norm_pos_iff.mp (nu z))) r
    (fun z => dot_relative r.le (close z))
  simp only [dot_cons]
  have f k := sh.sub (w.fit_pic j q k) (w.fit_pic i p k)
  exact sh.add (sh.sum fun k _ => sh.mul0 (f k) (f k)) (sh.const _)

theorem near (hd : d ≠ 0)
    (hp : p ∈ strip (3 / 4)) (h : ‖q - p‖ ≤ 1 / 2)
    (hz : ‖M.s.len w.depth‖ * ‖q 2 - p 2‖ ≤ 1 / 2) (i) :
    sh.fit (fun z => Plummer.rad d (w.pic i q z - w.pic i p z)) 0 := by
  let u := Memory.stretch M w.depth (q - p)
  have s : sh.fit (fun z => Plummer.rad d (Memory.basis M (w.twist z) i p *ᵥ u)) 0 :=
    (w.samples (p 2)).den i (hor p) u d
  simp only [rad_cons] at s
  refine Twist.perturb w i i ?_ s ?_
  · exact fun z => by rw [norm_cons]; exact (norm_pos_iff.mpr hd).trans_le (le_max_left ..)
  · intro z
    rw [Matrix.cons_sub_cons, norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _),
      norm_cons, Shot.basis_iso (w.valid z)]
    exact (Shot.linearize (w.valid z) hp h hz i).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))

theorem aligned (pair : M.PairSparse sh) (hd : d ≠ 0)
    (lt : ‖d‖ ≤ ‖M.s.wid w.depth‖ / 4) (hp : p ∈ strip (3 / 4)) (hq : q ∈ strip (3 / 4))
    (hz : |q 2 - p 2| ≤ 1 / 2) (i j) :
    sh.fit (fun z => Plummer.rad d (w.pic j q z - w.pic i p z)) 0 := by
  have r := norm_pos_iff.mpr (M.s.wid_pos w.shot.fit).ne'
  let x z := w.pic j q z - w.pic i p z
  by_cases h : ∀ z, ‖M.s.wid w.depth‖ / 2 ≤ ‖x z‖
  · refine Twist.perturb w i j (u := fun z => Matrix.vecCons 0 (x z)) ?_ ?_ ?_
    · intro z
      rw [norm_cons]
      exact ((half_pos r).trans_le (h z)).trans_le (le_max_right ..)
    · simp only [clen_cons_zero]
      exact pair w.shot.fit w.shot.ni _ w.fr j i hq hp
    · intro z
      rw [Matrix.cons_sub_cons, norm_cons, sub_zero, norm_cons]
      rw [show w.pic j q z - w.pic i p z = x z from rfl, sub_self]
      simp only [norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
      tiny_linarith only [lt, h z]
  obtain ⟨z, e⟩ := not_forall.mp h
  have e := lt_of_not_ge e
  obtain ⟨rfl, a⟩ := (w.valid z).sharp (LaunchDepth.Memory.safe hp)
    (LaunchDepth.Memory.safe hq) hz (e.trans (half_lt_self r))
  obtain ⟨a, b⟩ := max_le_iff.mp (a.trans_le e.le)
  refine Twist.near w hd hp ((mul_le_mul_iff_right₀ r).mp ?_)
    (b.trans (div_le_div_of_nonneg_right (M.s.norm_wid_le _) zero_le_two)) i
  rwa [mul_one_div]

theorem center (p q : AsymptoticVector3) : ∃ n ∈ cInt, |shift n q 2 - p 2| ≤ 1 / 2 := by
  obtain ⟨n, hn, h⟩ := exists_nearest_cInt (q 2 - p 2)
  exact ⟨-n, cInt.neg_mem hn, by rwa [shift_z, ← sub_eq_add_neg, sub_right_comm]⟩

theorem fit_rad (pair : M.PairSparse sh) (hd : d ≠ 0)
    (lt : ‖d‖ ≤ ‖M.s.wid w.depth‖ / 4) (hp : p ∈ strip (3 / 4)) (hq : q ∈ strip (3 / 4))
    (i j) : sh.fit (fun z => Plummer.rad d (w.pic i p z - w.pic j q z)) 0 := by
  obtain ⟨n, hn, h⟩ := center q p
  exact sh.congr (Twist.aligned w pair hd lt hq (shift_mem_strip n hp) h j i) fun z =>
    congrArg (fun x => Plummer.rad d (x - _))
      ((w.valid z).repeats (LaunchDepth.Memory.safe hp) ⟨n, hn, rfl⟩ i).symm

end Twist

theorem rad_smul {c : 𝓡} (hc : 0 < c) (d x) :
    Plummer.rad d (c • x) = c⁻¹ * Plummer.rad (d / c) x := by
  rw [rad_cons, rad_cons, ← mul_inv,
    ← abs_of_pos hc, ← clen_smul, Matrix.smul_cons, abs_of_pos hc,
    smul_eq_mul, mul_div_cancel₀ _ hc.ne']

theorem rad_rotate (t d x) : Plummer.rad d
    (O2.rotate t x) = Plummer.rad d x := by
  rw [Plummer.rad, O2.dotProduct_act]; rfl

/-!
## Chasing a leaf by a counterrotation

Fly by a leaf for less than one turn in sharp norm, counterrotating
any visit angles according to winding. This results in variation
purely **horizontally** in the label input of the original visit.

Positions are analytic discs by the exact horizontal formula of memory.
Remarkably, the *distance in sharp norm* of two labels (flying on the same
room leaves) stays unchanged, by the sharp separation property. This gives
analytic discs even for our inverse-length letter, without more estimates
on the movement of pairs.
-/

namespace Chase

def drift (L : Leaf) (t : 𝓡) (p : AsymptoticVector3) := shift (-t) (L.fly t p)

variable (L : Leaf) {p : AsymptoticVector3} {t : 𝓡}

theorem z (ht : ‖t‖ < 1) : drift L t p 2 = p 2 := by
  rw [drift, shift_z, Leaf.fly, Pi.add_apply, L.axial _ ht, add_neg_cancel_right]

theorem zero : drift L 0 p = p := by
  rw [drift, neg_zero, shift_zero, (LaunchDepth.Polar.fly L).start]; rfl

theorem stays (hp : p ∈ strip (3 / 4)) (ht : ‖t‖ < 1) :
    drift L t p ∈ strip edge := by
  refine shift_mem_strip _ (safe_near hp ?_)
  rw [Leaf.fly, add_sub_cancel_left]
  exact (L.small t ht p).trans_lt ht

theorem dist (p q) (ht : ‖t‖ < 1) :
    ‖drift L t q - drift L t p‖ = ‖q - p‖ := by
  rw [drift, drift, shift, shift, add_sub_add_right_eq_sub, ← dist_eq_norm,
    ((LaunchDepth.Polar.fly L).isometry ht).dist_eq, dist_eq_norm]

theorem equiv (hp : L.Periodic) (ht : ‖t‖ < 1) {n} (hn : n ∈ cInt) (p) :
    drift L t (shift n p) = shift n (drift L t p) := by
  rw [drift, drift, shift_commute n]
  rw [Leaf.fly, Leaf.fly, hp t ht n hn]
  exact congrArg (shift (-t)) (add_right_comm ..)

end Chase
open Chase

variable {v : LaunchDepth.Visit}

namespace Shot
variable (h : M.Shot v)
include h

theorem chase (L : Leaf) (p) (i) :
    Disc (fun t => M.portrait v i (drift L t p)) ∧
      ∀ t, ‖t‖ < 1 → ‖M.portrait v i (drift L t p) - M.portrait v i p‖ < ‖M.s.wid v.depth‖ := by
  -- The longitude is fixed, thus only the transverse input of the mark varies.
  let w := v.atZ M.s (p 2)
  let y t := hor (drift L t p)
  let x t := mk3 (M.mark LaunchDepth.Mask.clear w (y t)) (w.angle w.depth)
  have eq (t) (ht : ‖t‖ < 1) :
      M.portrait v i (drift L t p) = M.b.ψ i v.time (x t) := by
    rw [LaunchDepth.Memory.portrait, z _ ht]; rfl
  have vy : LaunchDepth.Memory.Varies y 1 := by
    simp only [y, drift, hor_shift, Leaf.fly, map_add]
    refine (.add (.const _ zero_le_one) (.of_disc
      (((Disc.const _).clm_apply (LaunchDepth.Polar.disp_disc L p).disc).bdisc ?_)))
    exact fun _ ht => (norm_hor_le _).trans ((L.small _ ht _).trans ht.le)
  have sat := LaunchDepth.Memory.disc_unit h.good.profile.sat_disc vy
  have f := disc h.good.backdrop i v.time
  constructor
  · have vm := (LaunchDepth.Memory.disc_smul (BDisc.const' (M.s.norm_wid_le w.depth)) sat)
    exact (LaunchDepth.Memory.disc_unit f (LaunchDepth.Memory.varies_mk3
      ((LaunchDepth.Memory.Varies.of_disc vm).add (.const _ zero_le_one))
      (.const _ zero_le_one))).disc.congr fun t ht => (eq t ht).symm
  · intro t ht
    have dx : ‖x t - x 0‖ < ‖M.s.wid v.depth‖ := by
      simp only [x, LaunchDepth.Memory.mark, ← mk3_sub,
        norm_mk3, add_sub_add_right_eq_sub, ← smul_sub,
        norm_smul, sub_self, norm_zero, max_lt_iff]
      have pos := norm_pos_iff.mpr (M.s.wid_pos h.fit).ne'
      refine ⟨mul_lt_of_lt_one_right pos ((sat.norm_sub_le ht (by simp)).trans_lt ?_), pos⟩
      simpa using ht
    have base := eq 0 (by simp)
    rw [Chase.zero] at base
    rw [eq t ht, base]
    refine (WDisc.norm_sub_of_line (fun v hv =>
      .of_bdisc (f trivial hv) (by simp)) (dx.trans_le (M.s.norm_wid_le _))).trans_lt ?_
    simpa using dx

theorem chase_aligned {p q} (hp : p ∈ strip (3 / 4)) (hq : q ∈ strip (3 / 4))
    (hz : |q 2 - p 2| ≤ 1 / 2) (i j) (L : Bool → Leaf) {t : 𝓡} (ht : ‖t‖ < 1) :
    ‖M.portrait v j (drift (L j) t q) - M.portrait v i (drift (L i) t p)‖ =
      ‖M.portrait v j q - M.portrait v i p‖ := by
  let b := ‖M.s.wid v.depth‖
  let x := M.portrait v j q - M.portrait v i p
  let y := M.portrait v j (drift (L j) t q) - M.portrait v i (drift (L i) t p)
  have small : ‖y - x‖ < b := by
    unfold y x
    rw [sub_sub_sub_comm]
    exact um_sub_lt ((Shot.chase h _ q _).2 t ht) ((Shot.chase h _ p _).2 t ht)
  rcases le_or_gt b ‖x‖ with le | lt
  · exact um_eq_of_near (small.trans_le le)
  have lt' := um_pass_lt small lt
  obtain ⟨rfl, e⟩ := h.sharp (LaunchDepth.Memory.safe hp) (LaunchDepth.Memory.safe hq) hz lt
  have e' := h.sharp (stays (L i) hp ht) (stays (L i) hq ht)
    (by rwa [z _ ht, z _ ht]) lt'
  rw [← e'.2, Chase.dist _ _ _ ht, z _ ht, z _ ht, e]

/-- Chasing preserves sharp distances. -/
theorem chase_pair {p q} (hp : p ∈ strip (3 / 4)) (hq : q ∈ strip (3 / 4))
    (i j) {L : Bool → Leaf} (hl : ∀ i, (L i).Periodic) {t : 𝓡} (ht : ‖t‖ < 1) :
    ‖M.portrait v j (drift (L j) t q) - M.portrait v i (drift (L i) t p)‖ =
      ‖M.portrait v j q - M.portrait v i p‖ := by
  obtain ⟨n, hn, e⟩ := Twist.center p q
  rw [h.repeats (stays (L j) hq ht) ⟨n, hn, rfl⟩, ← equiv _ (hl j) ht hn,
    Shot.chase_aligned h hp (shift_mem_strip n hq) e i j L ht,
      h.repeats (LaunchDepth.Memory.safe hq) ⟨n, hn, rfl⟩]

end Shot

/-- Chasing as counterrotation. -/
theorem counter (M : LaunchDepth.Memory) (v : LaunchDepth.Visit) (i) (L : Leaf) (t p) :
    M.portrait (v.atZ M.s (-t)) i (L.fly t p) = M.portrait v i (drift L t p) := by
  rw [LaunchDepth.Memory.portrait, LaunchDepth.Memory.portrait,
    drift, hor_shift, shift_z, add_comm _ (-t)]
  simp only [LaunchDepth.Visit.atZ, LaunchDepth.Visit.turn, mul_add, add_assoc]

end PressureFeedback.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
