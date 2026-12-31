module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# Stripping powers of a defining function

Quantitative Cᵏ estimates on a product, the cylinder and
the closed disk model; real manifolds, general field values.

* `Strip.frNorm_le_of_fst`
* `exists_eNorm_strip`
* `exists_jnorm_strip`

The elementary estimate comes from commuting derivatives
with the normal Euler operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

open scoped RealArith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Strip

lemma norm_le_of_euler_1d {g g' : ℝ → E} {x B : ℝ} (n : ℕ)
    (hg : ∀ r ∈ uIcc 0 x, HasDerivAt g (g' r) r)
    (hb : ∀ r ∈ uIcc 0 x, ‖r • g' r + ((n:ℝ)+1) • g r‖ ≤ B) :
    ‖g x‖ ≤ B := by
  let h := fun t => t^(n+1) • g (t*x)
  let h' := fun t => t^n • ((t*x) • g' (t*x) + ((n:ℝ)+1) • g (t*x))
  have hm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t*x ∈ uIcc 0 x := by
    simpa using (convex_uIcc 0 x).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt h (h' t) t := by
    convert ((hasDerivAt_id' t).pow (n+1)).smul
      ((hg _ (hm ht)).scomp t ((hasDerivAt_id' t).mul_const x)) using 1
    · rfl
    simp only [h', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply,
      one_mul, mul_one, Function.comp_apply, smul_add, smul_smul]
    rw [pow_succ, ← mul_assoc, mul_comm (t^n) (_ + _)]
  have hs (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖h' t‖ ≤ B := by
    simp only [h', norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2.le)).trans
      (hb _ (hm (Ico_subset_Icc_self ht)))
  simpa [h] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t ht).hasDerivWithinAt) hs 1 (right_mem_Icc.mpr zero_le_one)

variable {m p : ℕ} {M : Mfd m}
  {fr : M → Mat m p} {co : M → Mat p m}
  {x : M} {r B : ℝ} {z : ℝ × M} {g : ℝ × M → E} {k : ℕ}

def euler (M : Mfd m) (fr : M → Mat m p) (n : ℕ) (g : ℝ × M → E) (z : ℝ × M) : E :=
  z.1 • frD (line ×ᵐ M) (prodFrame lineFrame fr) ((0 : Fin 1).castAdd p) g z + ((n : ℝ)+1) • g z

lemma norm_le_of_euler (fr : M → Mat m p) (n : ℕ)
    (hg : ∀ t ∈ uIcc 0 r, CmAt (line ×ᵐ M) 1 g (t,x))
    (hb : ∀ t ∈ uIcc 0 r, ‖euler M fr n g (t,x)‖ ≤ B) :
    ‖g (r,x)‖ ≤ B := by
  refine norm_le_of_euler_1d (g := fun t => g (t,x))
    (g' := fun t => frD (line ×ᵐ M) (prodFrame lineFrame fr) ((0 : Fin 1).castAdd p) g (t,x)) n ?_ hb
  intro t ht
  rw [frD_prod_left _ _ reg_line (hg t ht), frD_line]
  exact (((cmAt_iff_contDiffAt line).mp ((hg t ht).slice_left reg_line)).differentiableAt
    one_ne_zero).hasDerivAt

lemma cmAt_fst {j : ℕ∞ω} : CmAt (line ×ᵐ M) j Prod.fst z :=
  (cd_fst (M := line) (N := M) reg_line z).cmAt

lemma frD_fst : frD (line ×ᵐ M) (prodFrame lineFrame fr) ((0 : Fin 1).castAdd p) Prod.fst z = 1 := by
  obtain ⟨t,x⟩ := z
  rw [frD_prod_left _ _ reg_line cmAt_fst, frD_line]
  exact (hasDerivAt_id t).deriv

def bump (n : ℕ) (i : Fin (1+p)) : ℕ :=
  Fin.addCases (fun _ => n+1) (fun _ => n) i

variable (H : IsDFrame M fr co)
include H

lemma frD_euler (n : ℕ) (hg : CmAt (line ×ᵐ M) 2 g z) (i : Fin (1+p)) :
    frD (line ×ᵐ M) (prodFrame lineFrame fr) i (euler M fr n g) z =
      euler M fr (bump n i) (frD (line ×ᵐ M) (prodFrame lineFrame fr) i g) z := by
  have h1 : CmAt (line ×ᵐ M) 1 g z := hg.of_le (by decide)
  have h0 : CmAt (line ×ᵐ M) 1
      (frD (line ×ᵐ M) (prodFrame lineFrame fr) ((0 : Fin 1).castAdd p) g) z :=
    hg.frD (isDFrame_line.prod H) _ le_rfl
  unfold euler
  rw [frD_add _ (cmAt_fst.smul h0) (cmAt_const.smul h1),
    frD_smul _ cmAt_fst h0, frD_const_smul _ h1]
  induction i using Fin.addCases with
  | left i =>
    rw [show i = 0 from Subsingleton.elim .., bump, Fin.addCases_left, frD_fst,
        Nat.cast_succ, add_smul ((n:ℝ)+1)]
    rw [add_assoc, add_comm, add_assoc]
  | right i =>
    obtain ⟨t,x⟩ := z
    rw [bump, Fin.addCases_right, frD_prod_right _ _ H.reg cmAt_fst]
    change frD M fr i (fun _ => t) x • _ + _ + _ = _
    rw [frD_const, zero_smul, zero_add]
    have hc := frD_prod_comm isDFrame_line H hg 0 i
    dsimp only at hc
    rw [hc]

lemma frNorm_le_of_euler (n : ℕ)
    (hg : ∀ t ∈ uIcc 0 r, CmAt (line ×ᵐ M) (k+1) g (t,x))
    (hb : ∀ t ∈ uIcc 0 r,
      frNorm (line ×ᵐ M) (prodFrame lineFrame fr) k (euler M fr n g) (t,x) ≤ B) :
    frNorm (line ×ᵐ M) (prodFrame lineFrame fr) k g (r,x) ≤ B := by
  induction k generalizing g n with
  | zero =>
    rw [frNorm_zero]
    refine norm_le_of_euler fr n (by simpa using hg) (fun t ht => ?_)
    exact (norm_le_frNorm ..).trans (hb t ht)
  | succ k ih =>
    have h2 (t) (ht : t ∈ uIcc 0 r) : CmAt (line ×ᵐ M) 2 g (t,x) :=
      (hg t ht).of_le (by rw [Nat.cast_succ, add_assoc]
                          exact le_add_self)
    rw [frNorm_succ_le_iff]
    constructor
    · exact norm_le_of_euler fr n (fun t ht => (h2 t ht).of_le (by decide))
        (fun t ht => (norm_le_frNorm ..).trans (hb t ht))
    · intro i
      apply ih (bump n i) (fun t ht =>
        (hg t ht).frD (isDFrame_line.prod H) i (by rw [Nat.cast_succ]))
      intro t ht
      have he : frD (line ×ᵐ M) (prodFrame lineFrame fr) i (euler M fr n g) =ᶠ[𝓝 (t,x)]
          euler M fr (bump n i) (frD (line ×ᵐ M) (prodFrame lineFrame fr) i g) :=
        ((h2 t ht).eventually (isDFrame_line.prod H).reg (by decide)).mono
          (fun _ h => frD_euler H n h i)
      rw [← frNorm_congr he]
      exact frNorm_frD.trans (hb t ht)

lemma frNorm_le_of_fst_one
    (hg : ∀ t ∈ uIcc 0 r, CmAt (line ×ᵐ M) (k+1) g (t,x))
    (hb : ∀ t ∈ uIcc 0 r,
      frNorm (line ×ᵐ M) (prodFrame lineFrame fr) (k+1) (fun z => z.1 • g z) (t,x) ≤ B) :
    frNorm (line ×ᵐ M) (prodFrame lineFrame fr) k g (r,x) ≤ B := by
  refine frNorm_le_of_euler H 0 hg (fun t ht => ?_)
  have h1 : CmAt (line ×ᵐ M) 1 g (t,x) := (hg t ht).of_le le_add_self
  have he : frD (line ×ᵐ M) (prodFrame lineFrame fr) ((0 : Fin 1).castAdd p)
      (fun z => z.1 • g z) =ᶠ[𝓝 (t,x)] euler M fr 0 g := by
    filter_upwards [h1.eventually (isDFrame_line.prod H).reg (by decide)] with z hz
    rw [euler, frD_smul _ cmAt_fst hz, frD_fst, Nat.cast_zero, zero_add, add_comm]
  rw [← frNorm_congr he]
  exact frNorm_frD.trans (hb t ht)

/-- A frame-jet bound through order k+n on `rⁿ • g` along a normal
segment suffices to bound `g` through order k, with constant 1. -/
lemma frNorm_le_of_fst (n : ℕ)
    (hg : ∀ t ∈ uIcc 0 r, CmAt (line ×ᵐ M) (k+n : ℕ) g (t,x))
    (hb : ∀ t ∈ uIcc 0 r,
      frNorm (line ×ᵐ M) (prodFrame lineFrame fr) (k+n) (fun z => z.1^n • g z) (t,x) ≤ B) :
    frNorm (line ×ᵐ M) (prodFrame lineFrame fr) k g (r,x) ≤ B := by
  induction n generalizing g k r with
  | zero =>
    simpa using hb r right_mem_uIcc
  | succ n ih =>
    have hk : (k:ℕ∞ω)+1 ≤ ((k+(n+1) : ℕ):ℕ∞ω) := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr (by omega)
    refine frNorm_le_of_fst_one H (fun t ht => (hg t ht).of_le hk) (fun t ht => ?_)
    apply ih
    · intro s hs
      rw [show k+1+n = k+(n+1) by omega]
      exact cmAt_fst.smul (hg s (uIcc_subset_uIcc left_mem_uIcc ht hs))
    · intro s hs
      simp only [smul_smul, ← pow_succ]
      rw [show k+1+n = k+(n+1) by omega]
      exact hb s (uIcc_subset_uIcc left_mem_uIcc ht hs)

end Strip

lemma S3.cdAt_foot {q : S3} (h : |z q| < 1) {k : ℕ∞ω} : CdAt S3 S2 k foot q := by
  have hx : xyz q ≠ 0 := by
    intro he
    have ha := sq_xyz_add_sq_z q
    rw [he, rad_zero] at ha
    rarith [mul_pos (sub_pos.mpr (abs_lt.mp h).1) (sub_pos.mpr (abs_lt.mp h).2), ha]
  exact (sph.cdAt_toSph hx).comp q ((cm_xyz q).cdAt (flat 3))

namespace ESU

/-- Vary z, keeping time and angular coordinates fixed in the collar. -/
def varyZ (r : ℝ) (p : ESU) : ESU :=
  (p.1, S3.latitude (S3.foot p.2) r)

lemma cdAt_varyZ {k : ℕ∞ω} {m : ℕ} {M : Mfd m} {p : M → ESU} {r : M → ℝ} {x : M}
    (hr : CmAt M k r x) (hp : CdAt M ESU k p x) (hr' : |r x| < 1) (hp' : |z (p x)| < 1) :
    CdAt M ESU k (fun x => varyZ (r x) (p x)) x := by
  have hw : CdAt M S2 k (S3.foot ∘ fun x => (p x).2) x :=
    CdAt.comp (M := M) (N := S3) (P := S2) (g := S3.foot) (f := fun x => (p x).2)
      x (S3.cdAt_foot hp') hp.snd
  have hh := hp.fst.prodMk (S3.cdAt_latitude hw hr (abs_lt.mp hr'))
  exact hh

lemma z_varyZ {r : ℝ} (hr : |r| ≤ 1) (p : ESU) : z (varyZ r p) = r :=
  S3.z_latitude _ (abs_le.mp hr)

lemma varyZ_z (p : ESU) : varyZ (z p) p = p :=
  Prod.ext rfl (S3.latitude_foot p.2)

lemma z_varyZ_segment {r : ℝ} {p : ESU} (hr : r ∈ uIcc 0 (z p)) : z (varyZ r p) = r :=
  z_varyZ (abs_le.mpr (by
    have hu : uIcc 0 (z p) ⊆ uIcc (-1) 1 :=
      uIcc_subset_uIcc (by norm_num) (by
        rw [uIcc_of_le (by norm_num)]
        exact S3.z_mem p.2)
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
    exact hu hr)) p

universe u

lemma exists_strip_collar (n k : ℕ) {s : Set ESU}
    (hs : IsCompact s) (hs' : ∀ p ∈ s, |z p| ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ESU → E) (p : ESU) (_ : p ∈ s) (B : ℝ),
      (∀ r ∈ uIcc 0 (z p), CmAt ESU (k+n : ℕ) g (varyZ r p)) →
      (∀ r ∈ uIcc 0 (z p), eNorm (k+n) (fun x => z x ^ n • g x) (varyZ r p) ≤ B) →
      eNorm k g p ≤ C * B := by
  let i : ESU → ℝ × ESU := fun p => (z p, p)
  let l : ℝ × ESU → ESU := fun rp => varyZ rp.1 rp.2
  let t := Icc (-(1/2) : ℝ) (1/2) ×ˢ s
  have ht : IsCompact t := isCompact_Icc.prod hs
  have hr (rp) (hrp : rp ∈ t) : |rp.1| < 1 :=
    lt_of_le_of_lt (abs_le.mpr hrp.1) (by norm_num)
  have hi (p) (_ : p ∈ s) : CdAt ESU (line ×ᵐ ESU) k i p :=
    ((cm_z p).cdAt line).prodMk (reg p)
  have hl (rp) (hrp : rp ∈ t) : CdAt (line ×ᵐ ESU) ESU (k+n : ℕ) l rp :=
    cdAt_varyZ Strip.cmAt_fst (cd_snd (M := line) reg rp) (hr rp hrp)
      (lt_of_le_of_lt (hs' _ hrp.2) (by norm_num))
  have H := isDFrame_line.prod isDFrame
  obtain ⟨C,hC,hc⟩ := IsDFrame.exists_frNorm_comp_all.{u} isDFrame H hs hi
  obtain ⟨D,hD,hd⟩ := IsDFrame.exists_frNorm_comp_all.{u} H isDFrame ht hl
  refine ⟨C*D, mul_pos hC hD, fun g p hp B hg hb => ?_⟩
  have hp' (r) (hr : r ∈ uIcc 0 (z p)) : (r,p) ∈ t :=
    ⟨by
      rw [← uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
      exact uIcc_subset_uIcc (by norm_num) (by
        rw [uIcc_of_le (by norm_num)]
        exact abs_le.mp (hs' p hp)) hr, hp⟩
  have hc' (r) (hr : r ∈ uIcc 0 (z p)) :
      CmAt (line ×ᵐ ESU) (k+n : ℕ) (g ∘ l) (r,p) :=
    (hg _ hr).comp (M := line ×ᵐ ESU) (p := l) (r,p) (hl _ (hp' _ hr))
  have hh := hc p hp (g ∘ l) ((hc' _ right_mem_uIcc).of_le
    (Nat.cast_le.mpr (Nat.le_add_right ..)))
  rw [show (g ∘ l) ∘ i = g from funext (fun p => congrArg g (varyZ_z p))] at hh
  rw [mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_left (Strip.frNorm_le_of_fst isDFrame n hc' ?_) hC.le)
  intro r hm
  let f := fun p => z p ^ n • g p
  have hh' := hd _ (hp' _ hm) f (((cm_z _).pow n).smul (hg _ hm))
  have he : f ∘ l =ᶠ[𝓝 (r,p)] (fun rp => rp.1^n • (g ∘ l) rp) := by
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds (hr _ (hp' _ hm)))]
      with rp hrp
    exact congrArg (fun r => r^n • g (l rp)) (z_varyZ (show |rp.1| < 1 from hrp).le rp.2)
  rw [← frNorm_congr he]
  exact hh'.trans (mul_le_mul_of_nonneg_left (hb r hm) hD.le)

lemma exists_strip_away (n k : ℕ) {s : Set ESU}
    (hs : IsCompact s) (hs' : ∀ p ∈ s, z p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ESU → E) (p : ESU) (_ : p ∈ s),
      CmAt ESU k g p →
      eNorm k g p ≤ C * eNorm k (fun x => z x ^ n • g x) p := by
  let a := fun p => (z p ^ n)⁻¹
  have ha (p) (hp : p ∈ s) : CmAt ESU k a p :=
    ((cm_z p).pow n).inv (pow_ne_zero _ (hs' _ hp))
  refine ⟨2^k * max 1 (eSup k a s), by positivity, fun g p hp hg => ?_⟩
  let f := fun p => z p ^ n • g p
  have he : (fun p => a p • f p) =ᶠ[𝓝 p] g := by
    filter_upwards [((cm_z (k := 0) p).continuousAt).eventually_ne (hs' p hp)] with x hx
    exact inv_smul_smul₀ (pow_ne_zero n hx) (g x)
  unfold eNorm
  rw [← frNorm_congr he]
  have hf : CmAt ESU k f p := ((cm_z p).pow n).smul hg
  have hb := isDFrame.frNorm_le_frSup hs ha hp
  exact (isDFrame.frNorm_smul (ha _ hp) hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb.trans (le_max_right ..)) (by positivity))
    frNorm_nonneg)

/-- Jet estimate using only samples along one normal segment.
(The case near a pole actually only needs the endpoint.) -/
lemma exists_strip_segment (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ESU → E) (p : ESU) (B : ℝ),
      (∀ r ∈ uIcc 0 (z p), CmAt ESU (k+n : ℕ) g (varyZ r p)) →
      (∀ r ∈ uIcc 0 (z p), eNorm (k+n) (fun x => z x ^ n • g x) (varyZ r p) ≤ B) →
      eNorm k g p ≤ C * B := by
  let s : Set ESU := {0} ×ˢ univ
  have hs : IsCompact s := isCompact_singleton.prod isCompact_univ
  have hz := (cm_z (k := 0)).continuous.abs
  obtain ⟨C,hC,hc⟩ := exists_strip_collar.{u} n k
    (hs.inter_right (isClosed_le hz (continuous_const (y := 1/2)))) (fun _ hp => hp.2)
  obtain ⟨D,hD,hd⟩ := exists_strip_away.{u} n k
    (hs.inter_right (isClosed_le (continuous_const (y := 1/2)) hz))
    (fun _ hp => abs_pos.mp (lt_of_lt_of_le (by norm_num) hp.2))
  refine ⟨max C D, by positivity, ?_⟩
  intro E _ _ g p B hg hb
  let x : ESU := (0, p.2)
  let g' := g ∘ shift p.1
  have hx : x ∈ s := ⟨rfl,trivial⟩
  have hx' : shift p.1 x = p := Prod.ext (zero_add _) rfl
  have hxr (r) : shift p.1 (varyZ r x) = varyZ r p :=
    congrArg (varyZ r) hx'
  have hg' (r) (hr : r ∈ uIcc 0 (z x)) :
      CmAt ESU (k+n : ℕ) g' (varyZ r x) :=
    CmAt.comp _ (by rw [hxr]; exact hg _ hr) (cd_shift p.1 _)
  have hb' (r) (hr : r ∈ uIcc 0 (z x)) :
      eNorm (k+n) (fun p => z p ^ n • g' p) (varyZ r x) ≤ B := by
    refine (eNorm_shift p.1 _ (fun p => z p ^ n • g p) _).trans_le ?_
    rw [hxr]
    exact hb _ hr
  have hB : 0 ≤ B := frNorm_nonneg.trans (hb _ left_mem_uIcc)
  have he : eNorm k g' x = eNorm k g p :=
    (eNorm_shift p.1 _ g x).trans (congrArg _ hx')
  rw [← he]
  rcases le_total |z x| (1/2) with h | h
  · exact (hc g' x ⟨hx,h⟩ B hg' hb').trans (mul_le_mul_of_nonneg_right (le_max_left ..) hB)
  · have h₁ := hg' _ right_mem_uIcc
    have h₂ := hb' _ right_mem_uIcc
    rw [varyZ_z] at h₁ h₂
    refine (hd g' x ⟨hx,h⟩ (h₁.of_le (Nat.cast_le.mpr (Nat.le_add_right ..)))).trans ?_
    exact mul_le_mul (le_max_right ..) ((frNorm_mono (Nat.le_add_right ..)).trans h₂)
      frNorm_nonneg (by positivity)

end ESU

lemma IsDFrame.frNorm_eq_of_closure
    {m p k : ℕ} {M : Mfd m} {fr : M → Mat m p} {co : M → Mat p m}
    {f g : M → E} {x : M} {s : Set M}
    (H : IsDFrame M fr co) (hf : CmAt M k f x) (hg : CmAt M k g x)
    (hs : IsOpen s) (hx : x ∈ closure s) (he : EqOn f g s) :
    frNorm M fr k f x = frNorm M fr k g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[s] x)
    ((hf.continuousAt_frNorm H).continuousWithinAt)
    ((hg.continuousAt_frNorm H).continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact frNorm_congr (he.eventuallyEq_of_mem (hs.mem_nhds hy))

open ESU
universe v

/-- If `zⁿ • g = f` on the closed half, an eNorm estimate for `f`
at time t gives one for `g`, losing n derivatives. -/
lemma exists_eNorm_strip (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f g : ESU → E),
      (∀ p ∈ half, CmAt ESU (k+n : ℕ) f p) →
      (∀ p ∈ half, CmAt ESU (k+n : ℕ) g p) →
      (∀ p ∈ half, z p ^ n • g p = f p) →
      ∀ p ∈ half, ∀ B : ℝ,
        (∀ x ∈ half, x.1 = p.1 → eNorm (k+n) f x ≤ B) →
        eNorm k g p ≤ C * B := by
  obtain ⟨C,hC,h⟩ := exists_strip_segment.{v} n k
  refine ⟨C,hC,?_⟩
  intro E _ _ f g hf hg he p hp B hb
  have hm (r) (hr : r ∈ uIcc 0 (z p)) : varyZ r p ∈ half := by
    change 0 ≤ z _
    rw [z_varyZ_segment hr]
    rw [uIcc_of_le (show 0 ≤ z p from hp)] at hr
    exact hr.1
  refine h g p B (fun r hr => hg _ (hm r hr)) ?_
  intro r hr
  have hx := hm r hr
  have ho : IsOpen phys := isOpen_lt continuous_const (cm_z (k := 0)).continuous
  exact (isDFrame.frNorm_eq_of_closure
    (((cm_z _).pow n).smul (hg _ hx)) (hf _ hx)
    ho (SlabLaw.closure_phys.symm ▸ hx) (fun x h => he _ (show 0 ≤ z x from le_of_lt h))).trans_le
      (hb _ hx rfl)

namespace Strip

lemma half_stereo {p : ESU} (hp : p ∈ half) : p ∈ stereo.source :=
  mem_stereo.mpr (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hp))

lemma cm_stereo {p : ESU} {k : ℕ∞ω} {f : V 4 → E} (hp : p ∈ half)
    (hf : ContDiffAt ℝ k f (stereo p)) : CmAt ESU k (f ∘ stereo) p :=
  (isChart_stereo.cdAt (half_stereo hp)).cmAt.postcomp hf

lemma tube_iff {x : V 4} : x ∈ tube ↔ 0 ≤ defZ x := by
  change sp x ⬝ᵥ sp x ≤ 1 ↔ 0 ≤ _
  rw [defZ, sub_nonneg, sph.factor, le_div_iff₀ (sph.one_add_dot_pos _), one_mul,
      show (2:ℝ) = 1+1 by norm_num, add_le_add_iff_left]

lemma maps_stereo : MapsTo stereo half tube := fun _ hp =>
  tube_iff.mpr (by rw [defZ_stereo (half_stereo hp)]; exact hp)

lemma onto_stereo : SurjOn stereo half tube := fun x hx =>
  ⟨stereo.symm x, show 0 ≤ z _ by rw [z_stereo_symm]; exact tube_iff.mp hx,
    stereo.right_inv (by rw [stereo_target]; trivial)⟩

lemma compare_stereo (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ half, ∀ f : V 4 → E,
      CmAt ESU k (f ∘ stereo) p →
        eNorm k (f ∘ stereo) p ≤ C * jnorm k f (stereo p) ∧
        jnorm k f (stereo p) ≤ C * eNorm k (f ∘ stereo) p := by
  obtain ⟨C,hC,h⟩ := exists_compare_stereo k E (by norm_num : (-1:ℝ) < 0)
  refine ⟨C,hC,fun p hp f hf => ?_⟩
  have he : (f ∘ stereo) ∘ stereo.symm = f :=
    funext fun x => congrArg f (stereo.right_inv (by rw [stereo_target]; trivial))
  simpa only [he] using h p hp _ hf

end Strip

/-- If `defZ^n • g = f` on the tube, a jnorm estimate for `f`
at time t gives one for `g`, losing n derivatives. -/
lemma exists_jnorm_strip (n k : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : V 4 → E),
      (∀ p ∈ tube, ContDiffAt ℝ (k+n : ℕ) f p) →
      (∀ p ∈ tube, ContDiffAt ℝ (k+n : ℕ) g p) →
      (∀ p ∈ tube, defZ p ^ n • g p = f p) →
      ∀ p ∈ tube, ∀ B : ℝ,
        (∀ x ∈ tube, x 0 = p 0 → jnorm (k+n) f x ≤ B) →
        jnorm k g p ≤ C * B := by
  obtain ⟨A,hA,ha⟩ := Strip.compare_stereo (k+n) E
  obtain ⟨C,hC,h⟩ := exists_eNorm_strip.{v} n k
  obtain ⟨D,hD,hd⟩ := Strip.compare_stereo k E
  refine ⟨D*(C*A), by positivity, ?_⟩
  intro f g hf hg he x hx B hb
  obtain ⟨p,hp,rfl⟩ := Strip.onto_stereo hx
  have hf' (q) (hq : q ∈ half) : CmAt ESU (k+n : ℕ) (f ∘ stereo) q :=
    Strip.cm_stereo hq (hf _ (Strip.maps_stereo hq))
  have hg' (q) (hq : q ∈ half) : CmAt ESU (k+n : ℕ) (g ∘ stereo) q :=
    Strip.cm_stereo hq (hg _ (Strip.maps_stereo hq))
  rw [mul_assoc, mul_assoc]
  have hi : CmAt ESU k (g ∘ stereo) p := (hg' p hp).of_le (Nat.cast_le.mpr (Nat.le_add_right ..))
  refine (hd p hp g hi).2.trans (mul_le_mul_of_nonneg_left
    (h _ _ hf' hg' ?_ p hp _ ?_) hD.le)
  · intro q hq
    rw [← defZ_stereo (Strip.half_stereo hq)]
    exact he _ (Strip.maps_stereo hq)
  · intro q hq ht
    exact (ha q hq f (hf' q hq)).1.trans (mul_le_mul_of_nonneg_left
      (hb _ (Strip.maps_stereo hq) (by rw [stereo_apply, stereo_apply, vecT_zero, vecT_zero, ht]))
        hA.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
