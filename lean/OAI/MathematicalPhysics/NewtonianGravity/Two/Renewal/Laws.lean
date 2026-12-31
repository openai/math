module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Compensate
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

/-!
# Quantitative cancellation laws

Proof of `Toolkit`. We turn exact layout cancellation (Control) into the packet
law by zooming out by a factor N⁴: the shrinking chart can be made to absorb
this dilation without loss of control. Then we have a small frame, so through
this frame the total ideal response, jet-flat at zero, is negligible.

Likewise at the steps of an exposed path we have a small frame, so the jet
accuracy bought with Compensate suffices. (On the coboundary part of the split
the response even telescopes exactly.)

Ledger of some losses in this proof; powers here are of M. Fixed factors
(depending on layouts, the separated family, order, dimension, etc.) are
absorbed each time there's slack.

* Reading one constituent costs a fixed factor times **two** powers;
  add one for summation, one for slack. Thus source tick errors through
  their polynomial degree cost four powers. Their splitting outputs
  (cobounding field Y, rate, coordinates) are allowed five.
* Object to cancel on the packet: Y read through the affine placement
  with the N⁴ dilation absorbed. The ratio is still at least M⁻²,
  so allowing nine powers controls the jet at zero; thus ten to
  control within any fixed zone, by polynomiality.
* Through the small frame, use a pullback multiplier bounded
  (in jets) by a fixed factor times four powers, due to the ratio guarantee;
  the ideal total inside has a negligible jet at zero through order t,
  with derivatives locally controlled even with twelve powers.
  The same situation applies in the compensation proof to each
  compiled step and separated error. We let this reading cost the
  small tolerance δ amplified by eighteen powers.
* Amplification when accounting for all summations, coefficients
  and errors stays below thirty powers.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

namespace Laws

open Symp Filter
open Tick (Peak variation)
open scoped ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d k m t : ℕ}

/-- Scales. `t` is the order of cancellation and compensation.
We work eventually as `N` increases. Use `δ` for packet placement tolerance;
allow amplification by up to M³⁰. -/
structure Stage (t : ℕ) where
  N : ℝ
  M : ℝ
  δ : ℝ
  n : 1 ≤ N
  step : N ^ 2 ≤ M
  tiny : N⁻¹ ^ (t + 1) ≤ δ
  small : δ ≤ 1

def large (t : ℕ) : Filter (Stage t) := comap Stage.N atTop

lemma big : Tendsto Stage.N (large t) atTop := tendsto_comap

namespace Stage

variable (s : Stage t)

lemma np : 0 < s.N := one_pos.trans_le s.n

lemma inv : s.N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s.n

lemma nm : s.N ≤ s.M := (le_self_pow₀ s.n (by decide)).trans s.step

lemma one : 1 ≤ s.M := s.n.trans s.nm

lemma mp : 0 < s.M := one_pos.trans_le s.one

lemma pos : 0 < s.δ := (pow_pos (inv_pos.mpr s.np) _).trans_le s.tiny

end Stage

lemma grows : Tendsto Stage.M (large t) atTop :=
  tendsto_atTop_mono Stage.nm big

local notation "Aut" => PC d ≃ PC d
local notation "VF" => PC d → PC d

/-! ## Elementary estimates -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def carry (k : ℕ) (R : ℝ) : ℝ := (k + 1) * R ^ k

lemma shift {f : E → F} {x y : E} {R B : ℝ}
    (hf : IsPoly k f) (hb : CBound k f x B)
    (hR : 1 ≤ R) (hd : ‖y - x‖ ≤ R) (m : ℕ) :
    CBound m f y (carry k R * B) := by
  have ha : |R| = R := abs_of_nonneg (zero_le_one.trans hR)
  have hs : CScaled k R f x (R ^ k * B) := by
    refine ⟨hb.contDiffAt, fun i hi => ?_⟩
    rw [ha, mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hR hi) (hb.bound i hi)
      (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  rw [carry, mul_assoc, ← cScaled_one]
  exact (hf.cScaled_shift hs hd m).shrink (by rwa [ha, abs_one])

lemma seg_le {x y z : E} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hz : z ∈ segment ℝ x y) : ‖z‖ ≤ R :=
  mem_closedBall_zero_iff.mp ((convex_closedBall ..).segment_subset
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy) hz)

lemma sum_bound {ι : Type*} [Fintype ι] {f : ι → E → F} {x} {B}
    (h : ∀ i, CBound k (f i) x B) :
    CBound k (∑ i, f i) x (Fintype.card ι * B) := by
  rw [show (∑ i, f i) = fun y => ∑ i, f i y from funext (fun _ => Finset.sum_apply ..)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    CBound.sum (fun i (_ : i ∈ Finset.univ) => h i)

lemma smul {f : E → F} {x B} {a A : ℝ} (ha : |a| ≤ A) (hb : CBound k f x B) :
    CBound k (a • f) x (A * B) :=
  (hb.const_smul a).mono (mul_le_mul_of_nonneg_right ha hb.nonneg)

lemma add_sub {f g : E → F} {x A B}
    (hf : CBound k f x A) (hg : CBound k (g - f) x B) :
    CBound k g x (A + B) := by
  simpa only [Pi.sub_apply, add_sub_cancel] using hf.add hg

variable {R : ℝ}

lemma read {f : Aut} {X : VF} {x B a Q} (hf : Ratio f a) (ha : |a|⁻¹ ≤ Q)
    (hb : CBound (k + 1) f x R) (hX : CBound k X (f x) B) :
    CBound k (readField f X) x (readCost d k R * Q * B) :=
  (hX.readField hb hf).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (readCost_nonneg _ _ hb.nonneg)) hX.nonneg)

lemma lower {s : Stage t} {a} (ha : (s.M ^ 2)⁻¹ ≤ a) : |a|⁻¹ ≤ s.M ^ 2 := by
  rw [← inv_inv (s.M ^ 2)]
  exact inv_anti₀ (inv_pos.mpr (pow_pos s.mp _)) (ha.trans (le_abs_self a))

/-! ## Taylor estimate for readings -/

/-- At argument size at most `N⁻¹`, the scaled norm is negligible if the jet is,
using the higher derivative bound and high order t. -/
lemma scaled (s : Stage t) {X : E → F}
    (hb : ∀ z, ‖z‖ ≤ 1 → CBound (t + 1) X z (s.M ^ 12))
    (hj : jNorm t X 0 ≤ s.δ) {x} (hx : ‖x‖ ≤ s.N⁻¹) :
    CScaled (t + 1) s.N⁻¹ X x (s.M ^ 12 * s.δ + ↑(t + 1) * s.δ) := by
  have hy : ∀ z ∈ segment ℝ (0 : E) x, ‖z‖ ≤ 1 := fun _ =>
    seg_le (by rw [norm_zero]; exact zero_le_one) (hx.trans s.inv)
  refine cscaled_of_highest (by rwa [sub_zero]) s.pos.le
    (fun z hz => (hb z (hy z hz)).contDiffAt) ?_ ?_
  · exact fun i hi => mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (inv_nonneg.mpr s.np.le) s.inv) |>.trans
        ((iteratedFDeriv_le_jNorm _ (Nat.le_of_lt_succ hi)).trans hj)
  · exact fun z hz => mul_le_mul ((hb z (hy z hz)).bound _ le_rfl) s.tiny
      (pow_nonneg (inv_nonneg.mpr s.np.le) _) (pow_nonneg s.mp.le _)

/-- Reading through a small frame. -/
def TaylorRead (d k : ℕ) (s : Stage t) : Prop :=
  ∀ {X : PC d → PC d}, (∀ z, ‖z‖ ≤ 1 → CBound (t + 1) X z (s.M ^ 12)) →
    jNorm t X 0 ≤ s.δ →
    ∀ {f a}, Ratio f a → |a|⁻¹ ≤ s.M ^ 4 →
      ∀ {x}, CBound (k + 1) f x s.N⁻¹ →
        CBound k (readField f X) x (s.M ^ 18 * s.δ)

lemma taylorRead (d : ℕ) (h : k ≤ t) : ∀ᶠ s in large t, TaylorRead d k s := by
  have afford : ∀ᶠ s in large t,
      2 ^ k * (s.M ^ 4 * (‖mate d‖ * 1)) *
        (k.factorial * (s.M ^ 12 * s.δ + ↑(t + 1) * s.δ)) ≤ s.M ^ 18 * s.δ := by
    growth [grows, @Stage.pos t]
  refine afford.mono fun s hs X hb hj f a hf ha x bd => ?_
  have hsc := (scaled s hb hj bd.norm_le).of_le (h.trans (Nat.le_succ t))
  have hg := cScaled_one.mp (hsc.comp (cScaled_one.mpr (bd.of_le k.le_succ))
    (inv_pos.mpr s.np))
  have hadj := ((bd.mono s.inv).backward hf).mono
    (mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg (mate d)) zero_le_one))
  exact (hadj.clm_apply hg).mono hs

/-! ## Packet law -/

lemma diff_eq {A B : E →L[ℝ] E} (c : ℝ)
    (M : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) (x y : E) {D} (h : D = A - B) :
    c • M A x - c • M B y = c • (M D x + M B (x - y)) := by
  rw [h, map_sub, sub_apply, map_sub, sub_add_sub_cancel, smul_sub]

/-- Lipschitz estimate to pass between actual and ideal readings. -/
lemma lip (d k t : ℕ) (R : ℝ) :
    ∀ᶠ s in large t, ∀ {f g : PC d ≃ PC d} {a}, Ratio f a → Ratio g a → |a|⁻¹ ≤ s.M ^ 4 →
      ∀ {x}, CBound (k+1) f x R → CBound (k+1) g x R → CBound (k+1) (⇑f - ⇑g) x s.δ →
      ∀ {X}, (∀ z, ‖z‖ ≤ R → CBound (k+1) X z (s.M ^ 10)) →
        CBound k (readField f X - readField g X) x (s.M ^ 18 * s.δ) := by
  have afford : ∀ᶠ s in large t, s.M ^ 4 *
      (2 ^ k * (‖mate d‖ * s.δ) * (k.factorial * s.M ^ 10 * max 1 R ^ k) +
       2 ^ k * (‖mate d‖ * R) * (lipCoeff k R * s.M ^ 10 * s.δ)) ≤ s.M ^ 18 * s.δ := by
    growth [grows, @Stage.pos t]
  refine afford.mono fun s hs f g a hf hg ha x bf bg bsub X bx => ?_
  have diff := CBound.comp_sub
    (fun z hz => bx z (seg_le bf.norm_le bg.norm_le hz))
    ((bf.of_le k.le_succ).sub_center) ((bg.of_le k.le_succ).sub_center)
    (bsub.of_le k.le_succ)
  have first := (bsub.fderiv.clm (mate d)).clm_apply
    (((bx _ bf.norm_le).of_le k.le_succ).comp (bf.of_le k.le_succ))
  have second := (bg.fderiv.clm (mate d)).clm_apply diff
  rw [← abs_inv] at ha
  refine ((smul ha (first.add second)).mono hs).congr (.of_forall fun z => ?_)
  rw [readField_eq hf, readField_eq hg]
  exact diff_eq _ _ _ _ (fderiv_sub (hf.differentiable z) (hg.differentiable z))

lemma through {f : E → E} {g : E → F} {x} {B}
    (hf : CBound k f x 1) (hg : CBound k g (f x) B) :
    CBound k (fun z => g (f z)) x (k.factorial * B) := by
  simpa only [max_self, one_pow, mul_one] using hg.comp hf

lemma euler_bound {x : E} (hx : ‖x‖ ≤ 1) : CBound k euler x 1 := by
  have h := CBound.id (k := k) (x := x) |>.mono (max_le le_rfl hx)
  exact (h.const_smul _).mono (by norm_num)

variable (l : Layout d)

local infixl:60 " ⋆ " => Equiv.trans

/-- Packet cancellation in zoomed coordinates (`h` at unit scale). -/
def Core (k m : ℕ) (s : Stage t) : Prop :=
  ∀ {X χ}, IsPoly m X → HasRate X χ →
  CBound m X 0 (s.M ^ 9) → |χ| ≤ s.M ^ 5 →
  ∀ {x ψ a}, Ratio ψ a → |a|⁻¹ ≤ s.M ^ 4 → CBound (k+1) ψ x s.N⁻¹ →
  ∀ (g : Fin l.n → Aut), (∀ j, Ratio (g j) a) →
  (∀ j, CBound (k+1) (⇑(g j) - ⇑(ψ ⋆ (l.h j).equiv)) x s.δ) →
    CBound k (∑ j, (readField (g j) X - χ • readField ψ euler)) x (s.M ^ 30 * s.δ)

lemma core (hk : k ≤ t) (h : l.Cancels t m) :
    ∀ᶠ s in large t, Core l k m s := by
  obtain ⟨H, hH⟩ := family_bound (k := t+2) (fun j => (l.h j).isChart.contDiff) 1
  let B := (k+1).factorial * H
  let R := max 1 (max H (B + 1))
  have afford : ∀ᶠ s in large t,
      carry m R * s.M ^ 9 ≤ s.M ^ 10 ∧
      Fintype.card (Fin l.n) * (readCost d (t+1) H * |1|⁻¹ * s.M ^ 10 + s.M ^ 5 * 1) ≤ s.M ^ 12 ∧
      s.M ^ 18 * s.δ + (Fintype.card (Fin l.n) : ℝ) * (s.M ^ 18 * s.δ) ≤ s.M ^ 30 * s.δ := by
    growth [grows, @Stage.pos t]
  filter_upwards [taylorRead d hk, lip d k t R, afford] with s ht hl ⟨h₁, h₂, h₃⟩
  intro X χ poly rate bx bχ x ψ a hψ ha bψ g hg bg
  have zone (u : ℕ) (z) (hz : ‖z‖ ≤ R) : CBound u X z (s.M ^ 10) :=
    (shift poly bx (show 1 ≤ R from le_max_left ..) (by rwa [sub_zero]) u).mono h₁
  -- Ideal total.
  have total (z) (hz : ‖z‖ ≤ 1) : CBound (t+1) (l.total X χ) z (s.M ^ 12) := by
    refine (sum_bound fun j => ?_).mono h₂
    have hi := hH j z hz
    have hHz : H ≤ R := le_max_of_le_right (le_max_left ..)
    exact ((zone _ _ (hi.norm_le.trans hHz)).readField hi
      (l.h j).isChart).sub (smul bχ (euler_bound hz))
  have hj : jNorm t (l.total X χ) 0 ≤ s.δ := by
    have hc := total 0 (by rw [norm_zero]; exact zero_le_one)
    rw [← norm_jet ((hc.of_le t.le_succ).contDiffAt), h poly rate, norm_zero]
    exact s.pos.le
  refine (add_sub (ht total hj hψ ha bψ) ?_).mono h₃
  -- Deviation from ideal.
  rw [Layout.total, map_sum, ← Finset.sum_sub_distrib]
  refine sum_bound fun j => ?_
  rw [map_sub, map_smul, sub_sub_sub_cancel_right,
    ← readField_trans hψ (l.h j).isChart]
  have idl : CBound (k+1) (ψ ⋆ (l.h j).equiv) x B :=
    through (f := ψ) (bψ.mono s.inv) ((hH j _ (bψ.norm_le.trans s.inv)).of_le
      (Nat.succ_le_succ (hk.trans t.le_succ)))
  have hB : B + 1 ≤ R := le_max_of_le_right (le_max_right ..)
  exact hl (hg j) (hψ.trans_one (l.h j).isChart) ha
    ((add_sub idl ((bg j).mono s.small)).mono hB)
    (idl.mono ((le_add_of_nonneg_right zero_le_one).trans hB))
    (bg j) (zone _)

lemma closer {s : Stage t} {frame f : Aut} {j x}
    (h : l.Close k s.N s.δ frame j f x) :
    CBound (k+1) (⇑(f ⋆ dil (s.N ^ 4)⁻¹) - ⇑((frame ⋆ dil (s.N ^ 4)⁻¹) ⋆ (l.h j).equiv))
      x s.δ := by
  have hp := one_le_pow₀ s.n (n := 4)
  have hp' := one_pos.trans_le hp
  have hi := inv_pos.mpr hp'
  have bound := CBound.const_smul (s.N ^ 4)⁻¹ h
  rw [abs_of_pos hi] at bound
  refine (bound.mono (mul_le_of_le_one_left s.pos.le
    (inv_le_one_of_one_le₀ hp))).congr (.of_forall fun z => ?_)
  beta_reduce
  rw [Pi.sub_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    dil_apply hi.ne', dil_apply hi.ne', Layout.model, smul_sub, inv_smul_smul₀ hp'.ne']
  rfl

/-- Absorb the dilation. -/
lemma affine {s : Stage t} {A : Aut} (h : Shrunk s.N s.M R A)
    (m : ℕ) :
    let B := dil (s.N ^ 4) ⋆ A
    IsPoly 1 B ∧ AtLeast s.M B ∧ CBound m B 0 (R + 1) := by
  intro B
  have hp := one_le_pow₀ s.n (n := 4)
  have hp' := one_pos.trans_le hp
  obtain ⟨L, hL, hA⟩ := h.affine
  have eq : ⇑B = fun z => A 0 + s.N ^ 4 • L z := by
    funext z
    rw [show B z = A (dil _ z) from rfl, dil_apply hp'.ne', hA, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]
    exact (.add (.const _) ((IsPoly.linear L).const_smul _))
  · obtain ⟨a, ra, la⟩ := h.chart
    exact ⟨_, (ratio_dil hp'.ne').trans ra, le_trans
      (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) (one_le_pow₀ hp))
      (mul_le_mul_of_nonneg_left la (sq_nonneg _))⟩
  · rw [eq]
    refine ((CBound.const _).mono h.center).add
      (((CBound.id.clm L).const_smul _).mono ?_)
    rw [norm_zero, max_eq_left zero_le_one, mul_one, abs_of_pos hp']
    exact (mul_le_mul_of_nonneg_left hL hp'.le).trans
      (mul_inv_le_one_of_le₀ (pow_le_pow_right₀ s.n (by decide)) (pow_nonneg s.np.le _))

variable {L : Bool → Layout d}

def Packet (k m : ℕ) (R : ℝ) (L : Bool → Layout d) (s : Stage t) : Prop :=
  ∀ {Y χ}, IsPoly m Y → HasRate Y χ → CBound m Y 0 (s.M ^ 5) → |χ| ≤ s.M ^ 5 →
    PacketLaw k s.N s.M R s.δ (s.M ^ 30 * s.δ) L Y χ

lemma packet (hk : k ≤ t) (hl : ∀ p, (L p).Cancels t m) (hR : 1 ≤ R) :
    ∀ᶠ s in large t, Packet k m R L s := by
  have afford : ∀ᶠ s in large t,
      readCost d m (R + 1) * s.M ^ 2 * (carry m (R + 1) * s.M ^ 5) ≤ s.M ^ 9 ∧
      |(s.N ^ 4)⁻¹| * R ≤ s.N⁻¹ ∧ |((s.N ^ 4)⁻¹)^2|⁻¹ ≤ s.M ^ 4 := by
    growth [big, @Stage.step t]
  filter_upwards [eventually_all.mpr (fun p => core _ hk (hl p)), afford] with s core ⟨h₁, h₂, h₃⟩
  intro Y χ hp hr by' bχ p x frame rf bf f r h A hA
  -- Factor the placements at packet scale P: g close to frame ψ followed by
  -- a chart of the layout. B, applied next, is still affine and bounded.
  let P := s.N ^ 4
  have hP : P ≠ 0 := pow_ne_zero _ s.np.ne'
  let ψ := frame ⋆ dil P⁻¹
  let g j := f j ⋆ dil P⁻¹
  let B := dil P ⋆ A
  have rd := ratio_dil (d := d) (inv_ne_zero hP)
  have rg (j) : Ratio (g j) ((P⁻¹)^2) := (r j).one_trans rd
  have bψ : CBound (k+1) ψ x s.N⁻¹ := by
    rw [show ⇑ψ = fun z => P⁻¹ • frame z from funext fun _ => dil_apply (inv_ne_zero hP) _]
    exact (bf.const_smul _).mono h₂
  obtain ⟨poly, ⟨_, rb, lb⟩, bb⟩ := affine hA (m+1)
  change Ratio B _ at rb
  have hx : IsPoly m (readField B Y) := by
    simpa only [Nat.sub_self, Nat.mul_one, zero_add] using hp.readField rb poly
  have bx : CBound m (readField B Y) 0 (s.M ^ 9) :=
    (read rb (lower lb) bb (shift hp by' (hR.trans (le_add_of_nonneg_right zero_le_one))
      (by rw [sub_zero]; exact bb.norm_le) _)).mono h₁
  have eq (j) : f j ⋆ A = g j ⋆ B := Equiv.ext fun z => by
    change A _ = A (dil P (dil P⁻¹ (f j z)))
    rw [dil_apply hP, dil_apply (inv_ne_zero hP), smul_inv_smul₀ hP]
  have eu : readField ψ euler = readField frame euler := by
    rw [readField_trans rf rd, readField_dil_euler (inv_ne_zero hP)]
  simp only [eq, fun j => readField_trans (rg j) rb, ← eu]
  exact core p hx (hr.readField rb) bx bχ (rf.one_trans rd) h₃ bψ g rg
    (fun j => closer _ (h j))

/-! ## Chamber sources -/

variable {s : Stage t} {i : Fin d}

/-- Polynomial degree allowed for tick errors from sources.
Reading a degree-k sample through a quadratic map gives degree ≤ 1+2k. -/
def degree (k : ℕ) := 3 + k * 2

def Good (k : ℕ) (X : VF) (M : ℝ) : Prop :=
  IsPoly (degree k) X ∧ IsHam (std d) X ∧ CBound (degree k) X 0 M

lemma good_list {B} (l : List (VF)) (h : ∀ X ∈ l, Good k X B) :
    Good k l.sum (l.length * B) := by
  induction l with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨IsPoly.zero, isHam_const _ 0, CBound.zero⟩
  | cons X l ih =>
    obtain ⟨hp, hx, hb⟩ := h X List.mem_cons_self
    obtain ⟨pl, xl, bl⟩ := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
    rw [List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm]
    exact ⟨hp.add pl, hx.add xl, hb.add bl⟩

lemma centered {N M} {C : Aut} {z} (hc : Constituent N M C z) :
    IsPoly 2 (fun v => C v - z) :=
  hc.poly.sub (.const z)

lemma sources (d k t : ℕ) (R : ℝ) :
    ∀ᶠ s in large t, ∀ {F}, HasSource k s.N s.M R F →
      ∀ x : Tick d, Good k (F x) (s.M ^ 4) := by
  have afford : ∀ᶠ s in large t,
      readCost d (degree k) (R + 1) * s.M ^ 2 * ((k + 1) * 1) ≤ s.M ^ 3 := by growth [grows]
  refine afford.mono fun s hs F h x => ?_
  obtain ⟨l, hl, eq, mem⟩ := h x
  rw [eq]
  have step : ∀ X ∈ l, Good k X (s.M ^ 3) := by
    intro X hX
    obtain ⟨z, C, p, hz, hc, hp, rfl⟩ := mem X hX
    obtain ⟨_, rc, lc⟩ := hc.chart
    refine ⟨(hp.poly.readField rc hc.poly).mono (by unfold degree; omega),
      hp.ham.readField rc, ?_⟩
    have sm := hc.small.mono (inv_le_one_of_one_le₀ (one_le_pow₀ s.n))
    have bc : CBound (degree k + 1) C 0 (R + 1) :=
      add_sub ((CBound.const z).mono hz) ((centered hc).cBound_any sm _)
    exact (read rc (lower lc) bc (hp.poly.cBound_shift hp.small sm.norm_le _)).mono hs
  obtain ⟨poly, ham, bd⟩ := good_list l step
  refine ⟨poly, ham, bd.mono ?_⟩
  rw [pow_succ' _ 3]
  exact mul_le_mul_of_nonneg_right hl (pow_nonneg s.mp.le _)

/-! ## Transmitting estimates through compilation -/

local notation "act" => run Tick.equiv

variable {ι : Type}

/-- Guarantees on each compiled virtual step. U will be a separated family. -/
structure Step (s : Stage t) (B : ℝ) (U : ι → Tick d → VF) (a : Gen d × ℝ)
    (l : List (Tick d)) : Prop where
  short : (l.length : ℝ) ≤ s.N
  endpoint : act l = a.1.equiv a.2
  peak : Peak (t+2) 1 B l
  fine (j : ι) : jNorm t (variation l (U j)) 0 ≤ s.δ
  high (j : ι) (z) : ‖z‖ ≤ 1 → CBound (t+1) (variation l (U j)) z (s.M ^ 12)

def Code (s : Stage t) (B : ℝ) (U : ι → Tick d → VF) (n : ℕ)
    (c : Gen d × ℝ → List (Tick d)) : Prop :=
  ∀ a, Virtual n a → Step s B U a (c a)

variable {B : ℝ} {U : ι → Tick d → PC d → PC d} {n : ℕ} {c : Gen d × ℝ → List (Tick d)}
variable {w : Word d} {ψ : PC d ≃ PC d} {x : PC d}

lemma Code.endpoint (hc : Code s B U n c) (hw : ∀ a ∈ w, Virtual n a) :
    act (w.flatMap c) = w.equiv := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp hw
    rw [List.flatMap_cons, run_append, ih hw, (hc a ha).endpoint]
    exact (Word.equiv_append [a] _).symm

lemma start (hw : Exposed k n s.N w ψ x) : CBound (k+1) ψ x s.N⁻¹ :=
  hw.small [] List.nil_prefix

lemma advance {a} (hw : Exposed k n s.N (a :: w) ψ x) (hc : Code s B U n c) :
    Step s B U a (c a) ∧ Exposed k n s.N w (ψ ⋆ act (c a)) x := by
  obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp hw.virtual
  have step := hc a h₁
  rw [step.endpoint]
  exact ⟨step, h₂, fun v hv => hw.small (a :: v) (by simpa using hv)⟩

/-- Excursion bound via prefix control of a single compiled step. -/
lemma Code.pref (hc : Code s B U n c) (hk : k ≤ t)
    (hw : Exposed k n s.N w ψ x) {l} (hl : l <+: w.flatMap c) :
    CBound (k+1) (ψ ⋆ act l) x (max 1 ((k+1).factorial * B)) := by
  induction w generalizing ψ l with
  | nil =>
    rw [List.prefix_nil.mp hl]
    exact (start hw).mono (s.inv.trans (le_max_left ..))
  | cons a w ih =>
    obtain ⟨step, tail⟩ := advance hw hc
    rw [List.flatMap_cons] at hl
    rcases Synth.split_prefix hl with hl | ⟨_, htail, rfl⟩
    · have hp := (start hw).mono s.inv
      exact (through hp ((step.peak.bound hl hp.norm_le).of_le
        (Nat.succ_le_succ (hk.trans t.le_succ)))).mono (le_max_right ..)
    · rw [run_append]
      exact ih tail htail

lemma excursion (d k t : ℕ) (H : ℝ) (hH : 1 ≤ H) :
    ∀ᶠ s in large t, ∀ {f : PC d → PC d} {x}, CBound k f x H →
      CBound k f x s.N ∧
      ∀ {C z}, Constituent s.N s.M C z →
        CBound k (fun v => C (f v) - z) x (s.N ^ 2)⁻¹ := by
  have afford : ∀ᶠ s in large t, H ≤ s.N ∧
      k.factorial * (carry 2 H * (s.N ^ 3)⁻¹) * max 1 H ^ k ≤ (s.N ^ 2)⁻¹ := by growth [big]
  refine afford.mono fun s hs f x hf => ⟨hf.mono hs.1, fun {C z} hc => ?_⟩
  have hd : ‖f x - 0‖ ≤ H := by rw [sub_zero]; exact hf.norm_le
  exact ((shift (centered hc) hc.small hH hd k).comp hf).mono hs.2

/-- Negligible variation on the separated family: read the score field
of each compiled step through the frame at step entrance. -/
lemma Code.exposed (hc : Code s B U n c) (ht : TaylorRead d k s) (j : ι)
    (hw : Exposed k n s.N w ψ x) (ha : AtLeast s.M ψ) :
    CBound k (readField ψ (variation (w.flatMap c) (U j))) x
      (w.length * (s.M ^ 18 * s.δ)) := by
  induction w generalizing ψ with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, zero_mul, List.flatMap_nil, Tick.variation_nil, map_zero]
    exact CBound.zero
  | cons a w ih =>
    obtain ⟨step, tail⟩ := advance hw hc
    obtain ⟨_, r, low⟩ := ha
    have ra := Tick.run_ratio (c a)
    rw [List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm,
      List.flatMap_cons, Tick.variation_append, map_add, ← readField_trans r ra]
    exact (ht (step.high j) (step.fine j) r
      ((lower low).trans (pow_le_pow_right₀ s.one (by decide))) (start hw)).add
        (ih tail ⟨_, r.trans_one ra, low⟩)

variable [Fintype ι]

lemma Code.along (hc : Code s B U n c) (ht : TaylorRead d k s)
    {F Y} {b : ι → ℝ} (eq : F = cob Y + ∑ j, b j • U j) (hb : ‖b‖ ≤ s.M ^ 5)
    (hw : Exposed k n s.N w ψ x) (ha : AtLeast s.M ψ) (hl : (w.length : ℝ) ≤ s.M) :
    CBound k (readField ψ (variation (w.flatMap c) F) -
      (readField (ψ ⋆ w.equiv) Y - readField ψ Y)) x
      (Fintype.card ι * (s.M ^ 5 * (s.M * (s.M ^ 18 * s.δ)))) := by
  obtain ⟨_, r, low⟩ := ha
  rw [eq, map_add, map_add, Tick.variation_coboundary (cob Y) _ (X := Y) (fun _ => rfl),
    hc.endpoint hw.virtual, map_sub, ← readField_trans r w.isChart,
    add_sub_cancel_left, map_sum, map_sum]
  refine sum_bound fun j => ?_
  rw [map_smul, map_smul]
  exact smul (show ‖b j‖ ≤ _ from (norm_le_pi_norm b j).trans hb)
    ((hc.exposed ht j hw ⟨_, r, low⟩).mono
      (mul_le_mul_of_nonneg_right hl (mul_nonneg (pow_nonneg s.mp.le _) s.pos.le)))

/-- Put together, using Splits to fall under both the packet law
and the along-path bound. -/
lemma transmit {K : ℝ} (hk : k ≤ t) (hl : ∀ p, (L p).Cancels t (degree k + 1))
    (hs : Splits (degree k) i U K) (hR : 1 ≤ R) (B : ℝ) :
    ∀ᶠ s in large t, ∀ {n c}, Code s B U n c →
      Encodes k n s.N s.M R s.δ (s.M ^ 30 * s.δ) i L c := by
  have afford : ∀ᶠ s in large t, carry k R * 1 ≤ s.M ^ 5 ∧
      K * s.M ^ 4 ≤ s.M ^ 5 ∧
      (Fintype.card ι : ℝ) * (s.M ^ 5 * (s.M * (s.M ^ 18 * s.δ))) ≤ s.M ^ 30 * s.δ := by
    growth [grows, @Stage.pos t]
  filter_upwards [taylorRead d hk, packet hk hl hR, sources d k t R, afford,
    excursion d (k+1) t _ (le_max_left 1 ((k+1).factorial * B))]
    with s ht hp src ⟨a, b, due⟩ ex
  intro n c hc
  refine ⟨fun hv => (hc _ hv).short, hc.endpoint, ?_, ?_, ?_⟩
  · intro w ψ x hw l hl
    exact ex (hc.pref hk hw hl)
  · intro Y z hy hz
    refine hp (hy.poly.mono (by unfold degree; omega)) (hasRate_zero.mpr hy.ham)
      ((shift hy.poly hy.small hR ?_ _).mono a) ?_
    · rwa [zero_sub, norm_neg]
    · rw [abs_zero]; exact pow_nonneg s.mp.le _
  · intro F hF
    obtain ⟨Y, χ, u, eq, poly, rate, cal, by', bχ, bu⟩ := hs
      (fun x => (src hF x).1) (fun x => (src hF x).2.1)
      (pow_nonneg s.mp.le _) (fun x => (src hF x).2.2.jNorm_le)
    exact ⟨Y, χ, hp poly rate
      (cBound_iff.mpr ⟨poly.contDiff.contDiffAt, by'.trans b⟩) (bχ.trans b),
      cal, fun hw ha len => (hc.along ht eq (bu.trans b) hw ha len).mono due⟩

/-! ## Choosing scales and obtaining the code -/

def bits (n : ℕ) := n ^ 2

lemma enough : Tendsto bits atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 2 ≠ 0) _) tendsto_id

lemma code (hd : 2 ≤ d) (h : Separated U) {path : ℕ → Stage t}
    (hp : Tendsto path atTop (large t))
    (fits : ∀ᶠ n in atTop, (bits n + 1 : ℝ) ^ 10 ≤ (path n).N ∧
      (2 ^ bits n : ℝ)⁻¹ ≤ (path n).δ) :
    ∃ B, ∀ᶠ n in atTop, ∃ c, Code (path n) B U (bits n) c := by
  obtain ⟨B, hB, comp⟩ := h.compensate hd t
  obtain ⟨C, hC, hi⟩ := h.variation_bound (t+1) (zero_le_one.trans hB)
  have afford : ∀ᶠ s in large t, C * s.M ≤ s.M ^ 12 := by growth [grows]
  refine ⟨B, ?_⟩
  filter_upwards [enough.eventually comp, hp.eventually afford, fits] with n paid due fit
  have each (a) (ha : Virtual (bits n) a) : ∃ l, Step (path n) B U a l := by
    obtain ⟨l, eq, peak, len, fine⟩ := paid _ ha.2 ha.1 a.1
    have short := len.trans fit.1
    exact ⟨l, short, eq, peak, fun j => (fine j).trans fit.2, fun j z hz =>
      (hi _ peak j z hz).mono ((mul_le_mul_of_nonneg_left
        (short.trans (path n).nm) hC).trans due)⟩
  choose! c hc using each
  exact ⟨c, hc⟩

lemma base : (1 : ℝ) < 16 := by norm_num

variable {C : ℕ}

def order (k D C : ℕ) := 3 * C * (D + 30) + k

def path (k D : ℕ) (hC : 1 ≤ C) (n : ℕ) : Stage (order k D C) where
  N := 16 ^ n
  M := (16 ^ n) ^ (3 * C)
  δ := (((16 ^ n) ^ (3 * C)) ^ (D + 30))⁻¹
  n := one_le_pow₀ base.le
  step := pow_le_pow_right₀ (one_le_pow₀ base.le) (by omega)
  tiny := by
    rw [inv_pow, ← pow_mul (16 ^ n : ℝ)]
    have h := one_le_pow₀ (n := n) base.le
    exact inv_anti₀ (one_pos.trans_le (one_le_pow₀ h))
      (pow_le_pow_right₀ h ((Nat.le_add_right ..).trans (Nat.le_succ _)))
  small := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ base.le)))

lemma spacious (k D : ℕ) (hC : 1 ≤ C) :
    Tendsto (path k D hC) atTop (large _) ∧
    ∀ᶠ n in atTop, (bits n + 1 : ℝ) ^ 10 ≤ (path k D hC n).N ∧
      (2 ^ bits n : ℝ)⁻¹ ≤ (path k D hC n).δ := by
  have lim := tendsto_pow_atTop_atTop_of_one_lt base
  refine ⟨tendsto_comap_iff.mpr lim, Eventually.and ?_ ?_⟩
  · dsimp only [path, bits]
    growth [isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 20 base, lim]
  · refine (eventually_ge_atTop (4 * (3 * C * (D + 30)))).mono fun n hn => ?_
    dsimp only [path, bits]
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (by
        rw [sq, mul_left_comm 4 n]
        exact Nat.mul_le_mul_left n hn))

lemma cancel (D : ℕ) (M : ℝ) (hp : 0 < M) :
    (M ^ D)⁻¹ = M ^ 30 * (M ^ (D+30))⁻¹ := by
  rw [pow_add, mul_inv_rev, mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')]

end Laws

open Laws

public theorem toolkit : Toolkit := by
  intro d hd k D C hC i
  obtain ⟨L, h₁, h₂, hl⟩ := cancelling_pair hd (order k D C) (degree k + 1)
  refine ⟨L, h₁, h₂, fun R hR => ?_⟩
  obtain ⟨_, U, hu, K, -, hs⟩ := exists_split hd (show 3 ≤ degree k from Nat.le_add_right ..) i
  obtain ⟨hp, fit⟩ := spacious k D hC
  obtain ⟨B, hc⟩ := code hd hu hp fit
  have hk : k ≤ order k D C := Nat.le_add_left ..
  filter_upwards [hc, hp.eventually (transmit hk hl hs hR B)] with n got h
  obtain ⟨c, hc⟩ := got
  rw [Nat.cast_pow, Nat.cast_ofNat]
  intro N M
  refine ⟨c, ?_⟩
  rw [cancel D M (path k D hC n).mp]
  exact h hc

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
