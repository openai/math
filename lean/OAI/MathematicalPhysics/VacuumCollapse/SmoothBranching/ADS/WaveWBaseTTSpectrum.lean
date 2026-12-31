module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTRotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier

/-!
# Spin-two harmonics

The spatial spectrum for TT:
* top pairing; spin-addition bound
* change of frame; commuting projections
* characterization and pairing normalization for positive-gap modes
* amplitude detection and estimates.

The sign convention in `TT.Index` is: `true` for positive,
`false` for its negative-frequency partner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open MeasureTheory Matrix Set
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance] S3.topGroup

namespace Spin

open S3

/-! ## Top pairing

To put a pure degree n vector field of double-spin m into the
other frame one merely multiplies each value by the spin matrix.
We calculate the spectral projection in the other frame at degree
n+m (the highest allowed by spin-addition). This gives an
elementary way to characterize "top pairing" modes.
-/

variable {m n k : ℕ}

private lemma nz (n : ℕ) : (n+1:ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero

lemma project_biSpin_out (h : n+m < k ∨ k+n < m) :
    project k (biSpin m n) = 0 := by
  ext q ⟨a,c⟩ ⟨b,d⟩
  rw [project_entry (ci (continuous_biSpin m n))]
  change project k ((fun p => spin m p a b) * (fun p => spin n p c d)) q = 0
  rcases h with h | h
  · rw [((spin_deg m a b).mul (spin_deg n c d)).high k (by omega)]
    rfl
  let g p := (kernel k q p : ℂ) * spin n p c d
  have hg : Through (k+n) g :=
    ((kernel_deg k q).clm Complex.ofRealCLM).mul (spin_deg n c d)
  refine (integral_congr_ae ?_).trans ((spin_deg m a b).orthogonal_mul hg.1 (hg.high m h))
  exact .of_forall fun p => mul_left_comm ..

lemma project_biSpin_top (m n : ℕ) (q : S3) :
    project (n+m) (biSpin m n) q = biSpin m n q * cup m n * (cup m n)ᴴ := by
  have H : biSpin m n q * cup m n = cup m n * spin (n+m) q := (cup_spin m n q).symm
  rw [H]
  ext ⟨a,c⟩ ⟨b,d⟩
  rw [project_entry (ci (continuous_biSpin m n))]
  change project (n+m) (fun p => spin m p a b * spin n p c d) q = _
  rw [project_eq_synth (f := fun p => spin m p a b * spin n p c d)
    (ci ((spin_deg m a b).1.mul (spin_deg n c d).1)),
    synth, Finset.sum_comm]
  simp only [hat, of_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [triple, ← mul_assoc, mul_div_cancel₀ _ (nz _)]
  exact mul_right_comm ..

section Shell

abbrev Slots (m n : ℕ) := Matrix (Ix m × Ix n) (Ix n) ℂ

variable (X : Slots m n)

/-- Scalar degree n spin field from coefficients. -/
private def shell (q : S3) : CV (m+1) :=
  fun a => ∑ i : Ix n, (X * spin n q⁻¹) (a,i) i

private lemma paired_shell (B : Pair m n) :
    paired m n B = shell (cup m n * B) := by
  unfold paired shell
  simp only [Matrix.mul_assoc]

private lemma deg_shell : HasDegree n (shell X) := by
  let L : CM (n+1) →ₗ[ℝ] CV (m+1) := {
    toFun := fun D a => ∑ i : Ix n, (X * D) (a,i) i
    map_add' := fun _ _ => by
      funext a; simp only [Matrix.mul_add, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by
      funext a; simp only [Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum,
        RingHom.id_apply]
  }
  exact (hasDegree_spin n).inv.clm L.toContinuousLinearMap

private lemma other_shell (q : S3) (a) :
    other m (shell X) q a = ∑ i : Ix n, (biSpin m n q⁻¹ * X) (a,i) i := by
  simp only [other, mulVec, dotProduct, shell, Matrix.mul_apply, Finset.mul_sum,
    Fintype.sum_prod_type, biSpin, kroneckerMap_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc, mul_right_comm _ (X _ _)]

private lemma project_other_shell (k : ℕ) (q : S3) (a) :
    project k (other m (shell X)) q a =
      ∑ i : Ix n, (project k (biSpin m n) q⁻¹ * X) (a,i) i := by
  let L : Matrix (Ix m × Ix n) (Ix m × Ix n) ℂ →ₗ[ℝ] CV (m+1) := {
    toFun := fun D a => ∑ i : Ix n, (D * X) (a,i) i
    map_add' := fun _ _ => by
      funext a; simp only [Matrix.add_mul, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by
      funext a; simp only [Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum,
        RingHom.id_apply]
  }
  have e : other m (shell X) = fun p => L.toContinuousLinearMap (biSpin m n p⁻¹) :=
    funext fun p => funext fun b => other_shell X p b
  have c : Continuous (fun p => biSpin m n p⁻¹) := (continuous_biSpin m n).comp continuous_inv
  rw [e, project_clm (ci c), project_inv]
  rfl

private lemma project_other_shell_top :
    project (n+m) (other m (shell X)) = other m (paired m n ((cup m n)ᴴ * X)) := by
  ext q a
  rw [project_other_shell, project_biSpin_top, paired_shell, other_shell]
  simp only [Matrix.mul_assoc]

private lemma project_other_shell_out (h : n+m < k ∨ k+n < m) :
    project k (other m (shell X)) = 0 := by
  ext q a
  rw [project_other_shell, project_biSpin_out h]
  simp

/-! Scalar coefficients and inner products. -/

private def block (a : Ix m) : CM (n+1) :=
  of fun i j => ((n:ℂ)+1)⁻¹ * X (a,j) i

private lemma shell_synth (q : S3) (a) :
    shell X q a = synth n (block X a) q⁻¹ := by
  simp only [shell, Matrix.mul_apply, synth, block, of_apply, Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (nz n), one_mul]
  exact Finset.sum_comm

private lemma exists_shell {f : S3 → CV (m+1)} (hf : HasDegree n f) :
    ∃ X : Slots m n, f = shell X := by
  let H a := hat n (fun p => f p⁻¹ a)
  let X : Slots m n := of fun t i => ((n:ℂ)+1) * H t.1 i t.2
  have hb (a) : block X a = H a := by
    ext; exact inv_mul_cancel_left₀ (nz n) _
  refine ⟨X, ?_⟩
  ext q a
  have d : HasDegree n (fun p => f p⁻¹ a) := hf.inv.clm (ContinuousLinearMap.proj a)
  rw [shell_synth, hb]
  simpa only [inv_inv] using congrFun d.eq_synth q⁻¹

lemma int_synth_sq (D E : CM (n+1)) :
    ∫ q, conj (synth n D q) * synth n E q ∂prob3 =
      ((n:ℂ)+1) * ∑ i, ∑ j, conj (D i j) * E i j := by
  have hi : Continuous (fun q => conj (synth n D q)) := (continuous_synth n D).star
  rw [int_synth (ci hi)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := congrArg (fun M => conj (M i j)) (hat_synth n D)
  simp only [hat, of_apply, ← integral_conj, map_mul, starRingEnd_self_apply] at e
  rw [← e, mul_comm]
  simp only [mul_comm _ (spin n _ _ _)]

private lemma int_shell (Y : Slots m n) :
    ∫ q, star (shell X q) ⬝ᵥ shell Y q ∂prob3 = (Xᴴ * Y).trace / ((n:ℂ)+1) := by
  have hi (a) : Continuous (fun q => conj (shell X q a) * shell Y q a) :=
    ((continuous_apply a).comp (deg_shell X).1).star.mul
      ((continuous_apply a).comp (deg_shell Y).1)
  change ∫ q, ∑ a, conj (shell X q a) * shell Y q a ∂prob3 = _
  rw [integral_finsetSum _ (fun a _ => ci (hi a))]
  have h (a) : ∫ q, conj (shell X q a) * shell Y q a ∂prob3 =
      ((n:ℂ)+1) * ∑ i, ∑ j, conj (block X a i j) * block Y a i j := by
    simp only [shell_synth]
    exact (int_inv _).trans (int_synth_sq ..)
  simp only [h, block, of_apply, trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [map_mul, map_inv₀, map_add, map_natCast, map_one, ← mul_assoc,
    mul_inv_cancel₀ (nz n), one_mul, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_right_comm ..

end Shell

variable {f : S3 → CV (m+1)}

lemma int_paired (A B : Pair m n) :
    ∫ q, star (paired m n A q) ⬝ᵥ paired m n B q ∂prob3 = (Aᴴ * B).trace / ((n:ℂ)+1) := by
  rw [paired_shell, paired_shell, int_shell, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cup _ _)ᴴ, cup_isometry, Matrix.one_mul]

lemma spin_other (f : S3 → CV (m+1)) (q : S3) :
    spin m q *ᵥ other m f q = f q := by
  rw [other, mulVec_mulVec, ← spin_mul, mul_inv_cancel, spin_one, one_mulVec]

lemma other_injective : Function.Injective (other m) :=
  Function.LeftInverse.injective (g := fun g q => spin m q *ᵥ g q) fun f => funext (spin_other f)

lemma band (hf : HasDegree n f) (hg : HasDegree k (other m f)) (h : n+m < k ∨ k+n < m) :
    f = 0 := by
  obtain ⟨X,rfl⟩ := exists_shell hf
  apply other_injective
  rw [← hg.2, project_other_shell_out X h]
  funext q; exact (mulVec_zero _).symm

lemma deg_paired (A : Pair m n) : HasDegree n (paired m n A) := by
  rw [paired_shell]
  exact deg_shell _

lemma other_paired (A : Pair m n) :
    HasDegree (n+m) (other m (paired m n A)) := by
  constructor
  · exact ((continuous_spin m).comp continuous_inv).matrix_mulVec (deg_paired A).1
  · rw [paired_shell, project_other_shell_top, ← Matrix.mul_assoc, cup_isometry, Matrix.one_mul,
      paired_shell]

lemma exists_paired (hf : HasDegree n f) (hg : HasDegree (n+m) (other m f)) :
    ∃ A, f = paired m n A := by
  obtain ⟨X,rfl⟩ := exists_shell hf
  exact ⟨_, other_injective (hg.2.symm.trans (project_other_shell_top X))⟩

end Spin

namespace TT

open Spin

local notation "SpaceF" => S3 → CM 3

variable {f g : SpaceF} {m n k : ℕ}

/-! ## Mirror and the second degree -/

lemma rot_eq (q : S3) : Reflection.rot q = -S3.rotate q⁻¹ := by
  rfl

lemma mirrorPoint_turn (q : S3) (A : CM 3) :
    mirrorPoint q A = turn q A := by
  simp only [mirrorPoint, rot_eq, turn, rot3]
  rw [S3.rotate_inv, Matrix.map_neg _ Complex.ofReal_neg, transpose_neg, neg_mul,
    neg_mul, mul_neg, neg_neg]
  rfl

lemma mirror_turn (f : SpaceF) (q) :
    mirror f q = turn q (f (S3.mirror q)) := mirrorPoint_turn ..

lemma flip_turn (f : ESU → CM 3) (x) :
    flip f x = turn x.2 (f (ESU.mirror x)) := mirrorPoint_turn ..

lemma slice_flip (f : ESU → CM 3) (t) : slice t (flip f) = mirror (slice t f) := rfl

lemma mirror_mirror (f : SpaceF) : mirror (mirror f) = f := by
  funext q; rw [mirror_turn, mirror_turn, S3.mirror_mirror, S3.mirror, turn_neg_left, turn_turn_inv]

lemma flip_flip (f : ESU → CM 3) : flip (flip f) = f :=
  funext fun x => congrFun (mirror_mirror (slice x.1 f)) x.2

lemma mirror_bar (f : SpaceF) : mirror (bar f) = bar (mirror f) := by
  funext q
  rw [mirror_turn, bar, turn_conj, bar, mirror_turn]

lemma mirror_zero : mirror 0 = 0 := by funext q; rw [mirror_turn]; exact turn_zero q

lemma mirror_add (f g : SpaceF) : mirror (f+g) = mirror f + mirror g := by
  funext q
  rw [mirror_turn, Pi.add_apply, Pi.add_apply, turn_add, mirror_turn, mirror_turn]

lemma mirror_smul (z : ℂ) (f : SpaceF) : mirror (z • f) = z • mirror f := by
  funext q
  rw [mirror_turn, Pi.smul_apply, Pi.smul_apply, turn_smul, mirror_turn]

noncomputable def mirrorL : (SpaceF) →ₗ[ℂ] (SpaceF) where
  toFun := mirror
  map_add' := mirror_add
  map_smul' := mirror_smul

noncomputable def blin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

noncomputable def matB : CM 3 →L[ℝ] CM 3 →L[ℝ] CM 3 := blin (LinearMap.mul ..)

section
variable {d : ℕ} {M : Mfd d} {A B : M → CM 3} {r : ℕ∞ω} {x : M} {q : M → S3}

lemma mat_cmAt (ha : CmAt M r A x) (hb : CmAt M r B x) :
    CmAt M r (fun x => A x * B x) x :=
  ((cmAt_const (y := matB)).clm_apply ha).clm_apply hb

lemma turn_right (q : S3) (A : CM 3) :
    turn q A = rot3 q * A * rot3 q⁻¹ := by rw [rot3_inv, turn]

lemma turn_cmAt (hq : CdAt M S3 r q x) (h : CmAt M r A x) :
    CmAt M r (fun x => turn (q x) (A x)) x := by
  simp only [turn_right]
  have h1 := S3.rot3_deg
  exact mat_cmAt (mat_cmAt ((h1.cm _).comp x hq) h) ((h1.inv.cm _).comp x hq)

end

lemma turn_cont {M : Type*} [TopologicalSpace M] {A : M → CM 3} {q : M → S3}
    (hq : Continuous q) (h : Continuous A) :
    Continuous (fun x => turn (q x) (A x)) := by
  simp only [turn_right]
  have h1 := S3.rot3_deg
  exact ((h1.1.comp hq).matrix_mul h).matrix_mul (h1.inv.1.comp hq)

lemma continuous_mirror (h : Continuous f) : Continuous (mirror f) := by
  rw [funext (mirror_turn f)]
  exact turn_cont continuous_id' (h.comp (S3.cd_mirror (k := 0)).continuous)

lemma cm_mirror {r} (h : Cm S3 r f) : Cm S3 r (mirror f) := by
  rw [funext (mirror_turn f)]
  exact fun x => turn_cmAt (S3.reg x) (h.comp S3.cd_mirror x)

lemma cmAt_flip {r} {f : ESU → CM 3} {x} (h : CmAt ESU r f (ESU.mirror x)) :
    CmAt ESU r (flip f) x := by
  rw [funext (flip_turn f)]
  exact turn_cmAt (cd_snd S3.reg x) (h.comp x (ESU.cd_mirror x))

/-! ## Other frame -/

/-- Change frame without relocating the point q. -/
def twin (f : SpaceF) (q : S3) : CM 3 :=
  turn q⁻¹ (f q)

lemma continuous_twin (h : Continuous f) : Continuous (twin f) := turn_cont continuous_inv h

lemma twin_eq (f : SpaceF) (q : S3) : twin f q = mirror f (S3.mirror q) := by
  rw [mirror_turn, S3.mirror_mirror, S3.mirror, turn_neg_left, twin]

private lemma mirror_factor (q : S3) : S3.mirror q = (-1) * q⁻¹ := by
  rw [S3.antipode_mul, one_mul]; rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : S3 → E)

lemma integral_pre_mirror :
    ∫ q, u (S3.mirror q) ∂area3 = ∫ q, u q ∂area3 := by
  rw [S3.int_area, S3.int_area]
  simp only [mirror_factor]
  rw [S3.int_inv (fun x => u (-1 * x)), S3.int_left]

lemma project_pre_mirror (n : ℕ) :
    S3.project n (fun q => u (S3.mirror q)) = fun q => S3.project n u (S3.mirror q) := by
  simp only [mirror_factor]
  rw [S3.project_inv n (fun x => u (-1 * x)), S3.project_left]

lemma deg_pre_mirror {u : S3 → E} (hu : S3.HasDegree n u) :
    S3.HasDegree n (fun q => u (S3.mirror q)) := by
  simp only [mirror_factor]
  exact (hu.left _).inv

end

lemma Both.twin_deg (h : Both n k f) : S3.HasDegree k (twin f) :=
  (funext (twin_eq f)) ▸ deg_pre_mirror h.2

lemma both_of_twin (hf : S3.HasDegree n f) (ht : S3.HasDegree k (twin f)) :
    Both n k f :=
  ⟨hf, by simpa only [twin_eq, S3.mirror_mirror] using deg_pre_mirror ht⟩

lemma Both.swap (h : Both n k f) : Both k n (mirror f) :=
  ⟨h.2, (mirror_mirror f).symm ▸ h.1⟩

lemma Both.zero (n k) : Both n k 0 :=
  ⟨.zero _, by rw [mirror_zero]; exact .zero _⟩

lemma Both.add (hf : Both n k f) (hg : Both n k g) : Both n k (f+g) :=
  ⟨hf.1.add hg.1, by rw [mirror_add]; exact hf.2.add hg.2⟩

lemma deg_smul (hf : S3.HasDegree n f) (c : ℂ) : S3.HasDegree n (c • f) :=
  hf.clm (c • ContinuousLinearMap.id ℝ _)

lemma Both.smul (hf : Both n k f) (c : ℂ) : Both n k (c • f) :=
  ⟨deg_smul hf.1 c, by rw [mirror_smul]; exact deg_smul hf.2 c⟩

noncomputable def barL : CM 3 →L[ℝ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.map (starRingEnd ℂ)
    map_add' := fun _ _ => Matrix.ext fun _ _ => map_add (starRingEnd ℂ) _ _
    map_smul' := fun _ _ => Matrix.ext fun _ _ => Complex.conjCLE.map_smul _ _
  }

lemma both_bar (hf : Both n k f) : Both n k (bar f) :=
  ⟨hf.1.clm barL, by rw [mirror_bar]; exact hf.2.clm barL⟩

lemma Both.cm {r} (hf : Both n k f) : Cm S3 r f := hf.1.cm

lemma Both.antipode (hf : Both n k f) (q : S3) : f (-q) = (-1:ℂ)^n • f q := by
  rw [hf.1.parity, ← Complex.coe_smul]
  simp

lemma untwin (f : SpaceF) (q : S3) : turn q (twin f q) = f q := turn_turn_inv ..

lemma Both.parity (hf : Both n k f) (h : f ≠ 0) : n % 2 = k % 2 := by
  have e : (-1:ℂ)^n = (-1:ℂ)^k := by
    refine smul_left_injective ℂ h (funext fun q => ?_)
    beta_reduce
    rw [Pi.smul_apply, Pi.smul_apply, ← hf.antipode, ← untwin f (-q), turn_neg_left,
      hf.twin_deg.parity, ← Complex.coe_smul, turn_smul, untwin]
    simp
  rw [neg_one_pow_eq_pow_mod_two n, neg_one_pow_eq_pow_mod_two k] at e
  rcases Nat.mod_two_eq_zero_or_one n with hn|hn <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk|hk <;>
    rw [hn,hk] at e ⊢ <;> norm_num at e

section
variable (L : CM 3 →L[ℂ] CV (m+1)) (hL : ∀ q A, L (turn q A) = S3.spin m q *ᵥ L A)

include hL

lemma Both.part (hf : Both n k f) :
    S3.HasDegree n (fun q => L (f q)) ∧ S3.HasDegree k (other m (fun q => L (f q))) := by
  have e : other m (fun q => L (f q)) = fun q => L (twin f q) :=
    funext fun q => (hL q⁻¹ _).symm
  rw [e]
  exact ⟨hf.1.clm (L.restrictScalars ℝ), hf.twin_deg.clm (L.restrictScalars ℝ)⟩

lemma Both.part_zero (hf : Both n k f) (h : n+m < k ∨ k+n < m) (q) : L (f q) = 0 :=
  let ⟨a,b⟩ := hf.part L hL
  congrFun (band a b h) q

end

lemma Both.stf (hf : Both n k f) (h : n+2 < k) (q) : IsSTF (f q) :=
  (isSTF_parts _).mpr ⟨hf.part_zero tracePart tracePart_turn (by omega) q,
    hf.part_zero vectorPart vectorPart_turn (by omega) q⟩

lemma Both.zero_stf (hf : Both n k f) (hs : ∀ q, IsSTF (f q)) (h : n+4 < k ∨ k+n < 4) :
    f = 0 := by
  ext1 q
  obtain ⟨a,b⟩ := (isSTF_parts _).mp (hs q)
  exact parts_zero a b (hf.part_zero ofSTFL ofSTFL_turn h q)

lemma Both.triangle (hf : Both n k f) (hs : ∀ q, IsSTF (f q)) (hne : f ≠ 0) : 4 ≤ n+k := by
  by_contra h; exact hne (hf.zero_stf hs (by omega))

lemma Both.high (hf : Both n k f) (h : n+4 < k) : f = 0 :=
  hf.zero_stf (hf.stf (by omega)) (.inl h)

lemma mirror_zero_iff : mirror f = 0 ↔ f = 0 :=
  ⟨fun h => by rw [← mirror_mirror f, h, mirror_zero], fun h => h.symm ▸ mirror_zero⟩

lemma Both.band (hf : Both n k f) (hne : f ≠ 0) :
    n ≤ k+4 ∧ k ≤ n+4 ∧ n%2=k%2 :=
  ⟨not_lt.mp fun h => hne (mirror_zero_iff.mp (hf.swap.high h)),
    not_lt.mp fun h => hne (hf.high h), hf.parity hne⟩

/-! ## Projector commutation and finite decomposition -/

lemma twin_left (f : SpaceF) (n) :
    twin (leftProject n f) = S3.project n (twin f) := by
  ext1 q
  rw [twin_eq, leftProject, mirror_mirror, funext (twin_eq f), project_pre_mirror]

lemma left_integral (hf : Continuous f) (n) (p) :
    leftProject n f p =
      ∫ q, S3.kernel n 1 q • turn q⁻¹ (f (q*p)) ∂prob3 := by
  let L := (turnL p).restrictScalars ℝ
  rw [← untwin (leftProject n f) p, twin_left, S3.project]
  have hi : Continuous (fun q => S3.kernel n p q • twin f q) :=
    (S3.continuous_kernel n p).smul (continuous_twin hf)
  refine (L.integral_comp_comm (S3.ci hi)).symm.trans ((S3.int_right p _).symm.trans ?_)
  refine integral_congr_ae (.of_forall fun q => ?_)
  beta_reduce
  rw [map_smul, ← S3.kernel_right n p 1 q, one_mul]
  change S3.kernel n p (q*p) • turn p (turn (q*p)⁻¹ (f (q*p))) = _
  rw [← turn_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

lemma project_integral {u : S3 → SpaceF} (hu : Continuous (Function.uncurry u)) (n) (p) :
    S3.project n (fun q => ∫ r, u r q ∂prob3) p = ∫ r, S3.project n (u r) p ∂prob3 := by
  unfold S3.project
  simp_rw [← integral_smul]
  exact integral_integral_swap (S3.ci (((S3.continuous_kernel n p).comp continuous_fst).smul
    (hu.comp continuous_swap)))

lemma project_comm (hf : Continuous f) (n k) :
    leftProject k (S3.project n f) = S3.project n (leftProject k f) := by
  let u q p := S3.kernel k 1 q • turn q⁻¹ (f (q*p))
  have hu : Continuous (Function.uncurry u) :=
    ((S3.continuous_kernel k 1).comp continuous_fst).smul
      (turn_cont continuous_fst.inv (hf.comp continuous_mul))
  have e (q) : S3.project n (u q) =
      fun p => S3.kernel k 1 q • turn q⁻¹ (S3.project n f (q*p)) := by
    let L := S3.kernel k 1 q • (turnL q⁻¹).restrictScalars ℝ
    have h : Continuous (fun p => f (q*p)) := hf.comp (continuous_const.mul continuous_id')
    exact (S3.project_clm (S3.ci h) L n).trans (by rw [S3.project_left]; rfl)
  ext1 p
  rw [left_integral (S3.continuous_project (S3.ci hf) _), funext (left_integral hf k),
    project_integral hu]
  simp only [e]

lemma deg_left (hf : Continuous f) (k) : S3.HasDegree k (mirror (leftProject k f)) := by
  rw [leftProject, mirror_mirror]
  exact S3.project_deg (S3.ci (continuous_mirror hf)) k

lemma cont_left (hf : Continuous f) (k) : Continuous (leftProject k f) := by
  rw [← mirror_mirror (leftProject k f)]
  exact continuous_mirror (deg_left hf k).1

lemma both_project (hf : Continuous f) (n k) : Both n k (project n k f) := by
  constructor
  · rw [project, project_comm hf]
    exact S3.project_deg (S3.ci (cont_left hf _)) _
  · exact deg_left (S3.continuous_project (S3.ci hf) n) k

lemma both_left (hf : S3.HasDegree n f) (k) : Both n k (leftProject k f) := by
  rw [← hf.2]
  exact both_project hf.1 _ _

lemma through_mirror (hf : S3.HasDegree n f) : S3.Through (n+4) (mirror f) :=
  S3.through_iff.mpr ⟨continuous_mirror hf.1, fun k hk =>
    mirror_zero_iff.mp ((both_left hf k).high hk)⟩

lemma sum_left (hf : S3.HasDegree n f) :
    (∑ k ∈ Finset.range (n+5), leftProject k f) = f :=
  (map_sum mirrorL _ _).symm.trans
    ((congrArg mirror (through_mirror hf).2).trans (mirror_mirror f))

lemma Both.left (hf : Both n k f) (l) :
    leftProject l f = if l=k then f else 0 := by
  rw [leftProject, hf.2.project_of_deg]
  split
  · exact mirror_mirror _
  · exact mirror_zero

lemma project_swap (hf : Continuous f) (n k) :
    project n k (mirror f) = mirror (project k n f) := by
  rw [project, project_comm (continuous_mirror hf), leftProject, mirror_mirror,
    project, leftProject, mirror_mirror]

lemma mirror_stf (hs : ∀ q, IsSTF (f q)) (q) : IsSTF (mirror f q) := by
  rw [mirror_turn, isSTF_turn_iff]
  exact hs _

/-- A linear test for the STF constraint. -/
noncomputable def flaw : CM 3 →L[ℝ] CM 3 :=
  ContinuousLinearMap.id ℝ _ - (toSTFL.comp ofSTFL).restrictScalars ℝ

lemma stf_iff (A : CM 3) : IsSTF A ↔ flaw A = 0 := by
  change _ ↔ A - toSTF (ofSTF A) = 0
  rw [sub_eq_zero]
  exact ⟨fun h => (toSTF_ofSTF h).symm, fun h => h.symm ▸ isSTF_toSTF _⟩

lemma stf_s3_project (hf : Continuous f) (hs : ∀ q, IsSTF (f q)) (n q) :
    IsSTF (S3.project n f q) := by
  have e := congrFun (S3.project_clm (S3.ci hf) flaw n) q
  rw [show (fun x => flaw (f x)) = 0 from funext fun x => (stf_iff _).mp (hs x),
    S3.project_zero] at e
  exact (stf_iff _).mpr e.symm

lemma stf_left (hf : Continuous f) (hs : ∀ q, IsSTF (f q)) (k) :
    ∀ q, IsSTF (leftProject k f q) :=
  mirror_stf (stf_s3_project (continuous_mirror hf) (mirror_stf hs) k)

/-! ## Pairing -/

noncomputable def hsB : CM 3 →L[ℝ] CM 3 →L[ℝ] ℂ :=
  blin <| LinearMap.mk₂ ℝ (fun A B => (Aᴴ * B).trace)
    (fun _ _ _ => by rw [conjTranspose_add, Matrix.add_mul, trace_add])
    (fun _ _ _ => by rw [conjTranspose_smul, star_trivial, smul_mul, trace_smul])
    (fun _ _ _ => by rw [Matrix.mul_add, trace_add])
    (fun _ _ _ => by rw [Matrix.mul_smul, trace_smul])

lemma hs_turn (A B) (q) : hsB (turn q A) (turn q B) = hsB A B := trace_turn_turn ..

lemma hs_conj (A B) : conj (hsB A B) = hsB B A := by
  change star ((Aᴴ * B).trace) = (Bᴴ * A).trace
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

lemma hs_smul (c : ℂ) (A B) : hsB A (c • B) = c * hsB A B := by
  change (Aᴴ * (c • B)).trace = _
  rw [Matrix.mul_smul, trace_smul]; rfl

lemma cont_hs (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun q => hsB (f q) (g q)) := (hsB.continuous.comp hf).clm_apply hg

lemma ip (f g : SpaceF) : sliceIP f g = ∫ q, hsB (f q) (g q) ∂area3 := rfl

lemma ip_conj (f g : SpaceF) : conj (sliceIP f g) = sliceIP g f := by
  simp only [ip, ← integral_conj, hs_conj]

lemma ip_zero (f : SpaceF) : sliceIP f 0 = 0 := by simp [ip]

lemma ip_add {h : SpaceF} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    sliceIP f (g+h) = sliceIP f g + sliceIP f h := by
  simp only [ip, Pi.add_apply, map_add]
  exact integral_add (S3.ci (cont_hs hf hg)) (S3.ci (cont_hs hf hh))

lemma ip_sub {h : SpaceF} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    sliceIP f (g-h) = sliceIP f g - sliceIP f h := by
  simp only [ip, Pi.sub_apply, map_sub]
  exact integral_sub (S3.ci (cont_hs hf hg)) (S3.ci (cont_hs hf hh))

lemma ip_sum {ι : Type*} {s : Finset ι} {u : ι → SpaceF}
    (hf : Continuous f) (hu : ∀ i ∈ s, Continuous (u i)) :
    sliceIP f (∑ i ∈ s, u i) = ∑ i ∈ s, sliceIP f (u i) := by
  simp only [ip, Finset.sum_apply, map_sum]
  exact integral_finsetSum _ fun i hi => S3.ci (cont_hs hf (hu i hi))

lemma ip_smul (c : ℂ) (f g : SpaceF) : sliceIP f (c • g) = c * sliceIP f g := by
  simp only [ip, Pi.smul_apply, hs_smul, integral_const_mul]

lemma ip_mirror (f g : SpaceF) : sliceIP (mirror f) (mirror g) = sliceIP f g := by
  simp only [ip, mirror_turn, hs_turn]
  exact integral_pre_mirror (fun q => hsB (f q) (g q))

lemma ip_proj (hf : Continuous f) (hg : Continuous g) (n) :
    sliceIP f (S3.project n g) = sliceIP (S3.project n f) g := by
  rw [ip, ip, S3.int_area, S3.int_area, S3.int_project hf hg]

lemma ip_left (hf : Continuous f) (hg : Continuous g) (k) :
    sliceIP f (leftProject k g) = sliceIP (leftProject k f) g := by
  rw [← ip_mirror, leftProject, mirror_mirror, ip_proj (continuous_mirror hf)
    (continuous_mirror hg), ← ip_mirror, mirror_mirror, leftProject]

lemma ip_deg_ne (hf : S3.HasDegree m f) (hg : S3.HasDegree n g) (h : m ≠ n) :
    sliceIP f g = 0 := by
  rw [← hf.2, ← ip_proj hf.1 hg.1, hg.project_of_deg, ite_eq_right h, ip_zero]

lemma Both.orthogonal {l} (hf : Both m k f) (hg : Both n l g) (h : (m,k) ≠ (n,l)) :
    sliceIP f g = 0 := by
  by_cases e : m=n
  · rw [← ip_mirror]
    exact ip_deg_ne hf.2 hg.2 (fun e' => h (Prod.ext e e'))
  exact ip_deg_ne hf.1 hg.1 e

lemma hs_re (A) : (hsB A A).re = hsSq A := by rw [← Complex.ofReal_re (hsSq A), ofReal_hsSq]; rfl

lemma sq_norm_le (A) : ‖A‖^2 ≤ (hsB A A).re := by
  rw [hs_re]
  apply (Real.le_sqrt (norm_nonneg _) (hsSq_nonneg _)).mp
  exact (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr fun i j =>
    (Real.le_sqrt (norm_nonneg _) (hsSq_nonneg _)).mpr (sq_le_hsSq A i j)

lemma ip_bound_sq (hf : Continuous f) :
    ∫ q, ‖f q‖^2 ∂area3 ≤ (sliceIP f f).re := by
  have hi := cont_hs hf hf
  change _ ≤ RCLike.re (sliceIP f f)
  rw [ip, ← integral_re (S3.ci hi)]
  exact integral_mono (S3.ci (hf.norm.pow 2)) (S3.ci hi).re fun _ => sq_norm_le _

lemma ip_detect (hf : Continuous f) (h : sliceIP f f = 0) : f = 0 := by
  have hle := ip_bound_sq hf
  rw [h, Complex.zero_re] at hle
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (S3.ci (hf.norm.pow 2))).mp (hle.antisymm (integral_nonneg fun _ => sq_nonneg _))
  apply (hf.ae_eq_iff_eq area3 continuous_zero).mp
  filter_upwards [hae] with q hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)

lemma ip_bound (hf : Continuous f) :
    ∫ q, ‖f q‖ ∂prob3 ≤ 1 + (sliceIP f f).re := by
  have e := ip_bound_sq hf
  rw [S3.int_area, smul_eq_mul] at e
  calc
    _ ≤ ∫ q, 1 + ‖f q‖^2 ∂prob3 := integral_mono (S3.ci hf.norm)
      (S3.ci (continuous_const.add (hf.norm.pow 2))) (fun q => by
        dsimp; linarith [sq_nonneg (‖f q‖ - 1/2)])
    _ ≤ _ := by
      rw [integral_add (g := fun q => ‖f q‖^2) (integrable_const _) (S3.ci (hf.norm.pow 2)),
        integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl ((le_mul_of_one_le_left
        (integral_nonneg fun _ => sq_nonneg _) (by nlinarith [Real.two_le_pi])).trans e)

/-! ## Positive-gap modes -/

lemma both_paired (n) (B : Pair 4 n) :
    Both n (n+4) (fun q => toSTF (paired 4 n B q)) := by
  refine both_of_twin ((deg_paired B).clm (toSTFL.restrictScalars ℝ)) ?_
  have h : twin (fun q => toSTF (paired 4 n B q)) =
      fun q => toSTF (other 4 (paired 4 n B) q) := funext fun q => (toSTF_spin ..).symm
  rw [h]
  exact (other_paired B).clm (toSTFL.restrictScalars ℝ)

lemma both_harmonic (n B) : Both n (n+4) (harmonic n B) := (both_paired n _).smul _

lemma both_spatial (k : GMode) : Both k.1 (k.1+4) k.spatial := both_harmonic ..

lemma exists_harmonic (hf : Both n (n+4) f) : ∃ B, f = harmonic n B := by
  have hs := hf.stf (by omega)
  obtain ⟨h1,h2⟩ := hf.part ofSTFL ofSTFL_turn
  obtain ⟨B,e⟩ := exists_paired h1 h2
  refine ⟨(modeScale n : ℂ)⁻¹ • rebase 4 n wallTurn⁻¹ wallTurn B, ?_⟩
  have nz : (modeScale n : ℂ) ≠ 0 := by exact_mod_cast (modeScale_pos n).ne'
  funext q
  rw [harmonic_smul, harmonic, rebase_rebase, mul_inv_cancel, inv_mul_cancel, rebase_one,
    inv_smul_smul₀ nz, ← e]
  exact (toSTF_ofSTF (hs q)).symm

lemma spatial_span (hf : Both n (n+4) f) :
    ∃ c : GMode.SpatialIx n → ℂ, f = ∑ j, c j • GMode.spatial ⟨n,j⟩ := by
  obtain ⟨B,rfl⟩ := exists_harmonic hf
  refine ⟨fun j => B j.1 j.2, ?_⟩
  funext q; rw [GMode.harmonic_eq_sum_spatial, Finset.sum_apply]; rfl

/-- Squared norm of a mode. -/
def power (n : ℕ) : ℝ := 512 * π^4 * ((n+3:ℝ)^3 - (n+3:ℝ))

lemma one_le_power (n) : 1 ≤ power n := by
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith [Real.two_le_pi]))) ?_
  linarith [show (0:ℝ) ≤ n by positivity, sq_nonneg (n:ℝ), show (0:ℝ) ≤ n^3 by positivity]

lemma power_pos (n) : 0 < power n := lt_of_lt_of_le zero_lt_one (one_le_power n)

lemma power_ne (n) : (power n : ℂ) ≠ 0 := by exact_mod_cast (power_pos n).ne'

lemma power_le (k : GMode) : power k.1 ≤ 512 * π^4 * k.freq^3 := by
  unfold power GMode.freq
  push_cast
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

lemma power_modeScale (n) :
    power n = 2 * π^2 * modeScale n^2 / (n+1:ℝ) := by
  rw [power, modeScale, mul_pow, Real.sq_sqrt (by positivity)]
  apply (eq_div_iff (by positivity)).mpr
  ring

lemma ip_harmonic (n A B) :
    sliceIP (harmonic n A) (harmonic n B) = power n * (Aᴴ * B).trace := by
  simp only [sliceIP, harmonic, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_toSTF_toSTF, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, S3.int_area, int_paired, trace_rebase_rebase,
    Complex.real_smul, power_modeScale]
  push_cast
  ring

lemma ip_spatial (k l : GMode) :
    sliceIP k.spatial l.spatial = if k=l then (power k.1 : ℂ) else 0 := by
  by_cases e : k.1 = l.1
  · obtain ⟨n,i,j⟩ := k
    obtain ⟨m,a,b⟩ := l
    obtain rfl : n=m := e
    rw [GMode.spatial, GMode.spatial, ip_harmonic, conjTranspose_single, trace_single_mul]
    simp [single, eq_comm]
  rw [ip_deg_ne (both_spatial k).1 (both_spatial l).1 e, ite_eq_right (by rintro rfl; contradiction)]

/-! ## Negative-gap modes -/

lemma bar_twice {α : Type*} (u : α → CM 3) : bar (bar u) = u :=
  funext fun _ => Matrix.ext fun _ _ => starRingEnd_self_apply _

lemma cont_bar (hf : Continuous f) : Continuous (bar f) :=
  barL.continuous.comp hf

lemma ip_bar (f g : SpaceF) : sliceIP (bar f) (bar g) = conj (sliceIP f g) := by
  unfold sliceIP
  rw [← integral_conj]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, bar, map_apply,
    map_sum, map_mul]
  rfl

def dual (f : SpaceF) : SpaceF := bar (mirror f)

lemma dual_twice (f : SpaceF) : dual (dual f) = f := by
  rw [dual, dual, mirror_bar, mirror_mirror, bar_twice]

lemma cont_dual (hf : Continuous f) : Continuous (dual f) :=
  cont_bar (continuous_mirror hf)

lemma cm_dual {r} (hf : Cm S3 r f) : Cm S3 r (dual f) :=
  (cm_const (y := barL)).clm_apply (cm_mirror hf)

lemma dual_zero : dual 0 = 0 := by
  rw [dual, mirror_zero]
  exact funext fun _ => map_zero barL

lemma dual_add (f g : SpaceF) : dual (f+g) = dual f + dual g := by
  rw [dual, mirror_add]
  exact funext fun _ => map_add barL _ _

lemma dual_smul (c : ℂ) (f : SpaceF) : dual (c • f) = conj c • dual f := by
  rw [dual, mirror_smul]; exact funext fun _ => Matrix.ext fun _ _ => map_mul (starRingEnd ℂ) _ _

lemma ip_dual (f g : SpaceF) : sliceIP (dual f) (dual g) = conj (sliceIP f g) := by
  rw [dual, dual, ip_bar, ip_mirror]

lemma both_dual (hf : Both m k f) : Both k m (dual f) := both_bar hf.swap

/-! ## Signed modes and amplitudes -/

abbrev Index := Bool × GMode

def pitch (j : Index) : ℕ := j.2.freq
def sign (j : Index) : ℤ := if j.1 then 1 else -1
def note (j : Index) : ℤ := sign j * pitch j

def right (j : Index) : ℕ := if j.1 then j.2.1 else j.2.1+4
def left (j : Index) : ℕ := if j.1 then j.2.1+4 else j.2.1
def wave (j : Index) : SpaceF := if j.1 then j.2.spatial else dual j.2.spatial
def amp (j : Index) (f : SpaceF) : ℂ := sliceIP (wave j) f / power j.2.1

lemma both_wave (j : Index) : Both (right j) (left j) (wave j) := by
  rcases j with ⟨_|_,k⟩
  · exact both_dual (both_spatial k)
  · exact both_spatial k

lemma ip_cross (k l : GMode) : sliceIP k.spatial (dual l.spatial) = 0 :=
  (both_spatial k).orthogonal (both_dual (both_spatial l)) (by simp; omega)

lemma ip_wave (i j : Index) :
    sliceIP (wave i) (wave j) = if i=j then (power i.2.1 : ℂ) else 0 := by
  rcases i with ⟨_|_,k⟩ <;> rcases j with ⟨_|_,l⟩ <;>
    simp [wave, ip_dual, ip_spatial, ip_cross]
  · split <;> simp
  · rw [← ip_conj, ip_cross, map_zero]

lemma amp_wave (i j) : amp i (wave j) = if i=j then 1 else 0 := by
  rw [amp, ip_wave]; split
  · exact div_self (power_ne _)
  · exact zero_div _

lemma cont_wave (i) : Continuous (wave i) := (both_wave i).1.1

lemma amp_zero (i) : amp i 0 = 0 := by rw [amp, ip_zero, zero_div]

lemma amp_add (hf : Continuous f) (hg : Continuous g) (i) :
    amp i (f+g) = amp i f + amp i g := by rw [amp, ip_add (cont_wave i) hf hg, add_div]; rfl

lemma amp_sub (hf : Continuous f) (hg : Continuous g) (i) :
    amp i (f-g) = amp i f - amp i g := by rw [amp, ip_sub (cont_wave i) hf hg, sub_div]; rfl

lemma amp_smul (c : ℂ) (f : SpaceF) (i) :
    amp i (c • f) = c * amp i f := by rw [amp, ip_smul, mul_div_assoc]; rfl

lemma dual_wave (i) : dual (wave i) = wave (!i.1,i.2) := by
  rcases i with ⟨_|_,k⟩
  · exact dual_twice _
  · rfl

lemma amp_dual (i) (f : SpaceF) :
    amp i (dual f) = conj (amp (!i.1,i.2) f) := by
  rw [amp, ← dual_twice (wave i), dual_wave, ip_dual, amp, map_div₀, Complex.conj_ofReal]

lemma ip_project (hf : Continuous f) (hg : Continuous g) (m k) :
    sliceIP f (project m k g) = sliceIP (project m k f) g := by
  rw [project, ip_left hf (S3.continuous_project (S3.ci hg) m),
    ip_proj (cont_left hf k) hg, project, project_comm hf]

lemma left_zero (k) : leftProject k 0 = 0 := by
  rw [leftProject, mirror_zero, S3.project_zero, mirror_zero]

lemma Both.project_eq (hf : Both m k f) (n l) :
    project n l f = if m=n ∧ k=l then f else 0 := by
  rw [project, hf.1.project_of_deg]
  split
  · subst n; rw [hf.left]; simp [eq_comm]
  · rw [left_zero, ite_eq_right]; grind

lemma amp_project (hf : Continuous f) (m k i) :
    amp i (project m k f) = if right i=m ∧ left i=k then amp i f else 0 := by
  rw [amp, ip_project (cont_wave i) hf, (both_wave i).project_eq]
  split
  · rfl
  · rw [← ip_conj, ip_zero, map_zero, zero_div]

/-- The two transverse-tracefree gaps. -/
def Gap (m k : ℕ) : Prop := k=m+4 ∨ m=k+4

lemma gap_wave (i) : Gap (right i) (left i) := by
  rcases i with ⟨_|_,k⟩
  · exact .inr rfl
  · exact .inl rfl

lemma detect_positive (hf : Both n (n+4) f) (h : ∀ i, amp i f = 0) : f = 0 := by
  obtain ⟨c,e⟩ := spatial_span hf
  refine ip_detect hf.1.1 ?_
  rw [show sliceIP f f = _ from congrArg (sliceIP f) e,
    ip_sum (u := fun i => c i • GMode.spatial ⟨n,i⟩) hf.1.1
    (fun i _ => continuous_const.smul (both_spatial _).1.1)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : sliceIP (GMode.spatial ⟨n,i⟩) f = 0 :=
    (div_eq_zero_iff.mp (h (true,⟨n,i⟩))).resolve_right (power_ne _)
  rw [ip_smul, ← ip_conj, hi, map_zero, mul_zero]

lemma detect_gap (hf : Both n k f) (hg : Gap n k) (h : ∀ i, amp i f = 0) : f = 0 := by
  rcases hg with rfl | rfl
  · exact detect_positive hf h
  · have e := detect_positive (both_dual hf) (by simp [amp_dual, h])
    rw [← dual_twice f, e, dual_zero]

lemma project_ext (hf : Continuous f) (hg : Continuous g)
    (e : ∀ n k, project n k f = project n k g) : f = g := by
  refine S3.project_ext hf hg fun n => ?_
  rw [← sum_left (S3.project_deg (S3.ci hf) n), ← sum_left (S3.project_deg (S3.ci hg) n)]
  exact Finset.sum_congr rfl fun k _ => e n k

/-- Weak (continuous) analogue of spatial TT. -/
def Gapped (f : SpaceF) : Prop :=
  Continuous f ∧ ∀ n k, ¬Gap n k → project n k f = 0

lemma mirror_sub (f g : SpaceF) : mirror (f-g) = mirror f - mirror g := map_sub mirrorL _ _

lemma Both.sub (hf : Both m k f) (hg : Both m k g) : Both m k (f-g) :=
  ⟨hf.1.sub hg.1, by rw [mirror_sub]; exact hf.2.sub hg.2⟩

lemma Gapped.ext (hf : Gapped f) (hg : Gapped g) (e : ∀ i, amp i f = amp i g) : f = g := by
  refine project_ext hf.1 hg.1 fun n k => ?_
  by_cases h : Gap n k
  · have a := both_project hf.1 n k
    have b := both_project hg.1 n k
    exact sub_eq_zero.mp (detect_gap (a.sub b) h (by simp [amp_sub a.1.1 b.1.1,
      amp_project hf.1, amp_project hg.1,e]))
  rw [hf.2 n k h, hg.2 n k h]

/-! ## Estimates -/

lemma int_wave (i : Index) : ∫ q, ‖wave i q‖ ∂prob3 ≤ 2 * power i.2.1 := by
  refine (ip_bound (cont_wave i)).trans ?_
  rw [ip_wave, ite_eq_left rfl, Complex.ofReal_re]
  linarith [one_le_power i.2.1]

lemma one_le_pitch (i) : 1 ≤ (pitch i : ℝ) := by
  unfold pitch GMode.freq
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.2.1]

lemma pitch_le (i) : (pitch i : ℝ) ≤ 3 * (right i + 1) ∧
    (right i:ℝ) + 1 ≤ 3 * pitch i := by
  unfold right pitch GMode.freq
  split <;> push_cast <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.2.1]

lemma wave_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i q, qNorm j (wave i) q ≤ C * pitch i ^ (j+6) := by
  refine ⟨3^(j+3) * (2 * (512 * π^4)), by positivity, fun i q =>
    frNorm_le_iff.mpr fun w hw => ?_⟩
  have hi := S3.bound_Qderivs_project (S3.ci (cont_wave i)) (right i) w q
  rw [(both_wave i).1.2] at hi
  refine hi.trans ?_
  calc
    _ ≤ (3 * (pitch i:ℝ))^(j+3) * (2 * power i.2.1) :=
      mul_le_mul ((pow_le_pow_right₀ (by simp) (Nat.add_le_add_right hw 3)).trans
        (pow_le_pow_left₀ (by positivity) (pitch_le i).2 _))
        (int_wave i) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      have hp : power i.2.1 ≤ 512 * π^4 * pitch i ^ 3 := power_le _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
        (by positivity)).trans_eq ?_
      ring

def gain : ℝ := 4 * π^2 * (‖hsB‖ + 1)

lemma gain_pos : 0 < gain := by unfold gain; positivity

lemma amp_bound (hf : Continuous f) {w B : ℝ} (hw : 0 ≤ w) (hb : ∀ q, w * ‖f q‖ ≤ B) (i) :
    w * ‖amp i f‖ ≤ gain * B := by
  have hB := (mul_nonneg hw (norm_nonneg _)).trans (hb 1)
  rw [amp, norm_div, Complex.norm_of_nonneg (power_pos _).le, ← mul_div_assoc, ip, S3.int_area,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm]
  apply (div_le_iff₀ (power_pos _)).mpr
  have h : w * ‖∫ q, hsB (wave i q) (f q) ∂prob3‖ ≤ (‖hsB‖+1) * (2 * power i.2.1) * B := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw).trans ?_
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ q, ‖hsB‖ * ‖wave i q‖ * B ∂prob3 := by
        apply integral_mono (S3.ci (continuous_const.mul (cont_hs (cont_wave i) hf).norm))
          (S3.ci ((continuous_const.mul (cont_wave i).norm).mul continuous_const))
        intro q
        dsimp
        refine (mul_le_mul_of_nonneg_left (hsB.le_opNorm₂ ..) hw).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hb q) (by positivity)
      _ ≤ _ := by
        rw [integral_mul_const, integral_const_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by simp) (int_wave i)
          (integral_nonneg fun _ => norm_nonneg _) (by positivity)) hB
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold gain
  ring

lemma amp_s3_self (hf : Continuous f) (i) : amp i (S3.project (right i) f) = amp i f := by
  rw [amp, ip_proj (cont_wave i) hf, (both_wave i).1.2]; rfl

lemma qSup_bound (hf : Cm S3 ∞ f) (j : ℕ) (l) (hl : l.length ≤ j) (q) :
    ‖Qderivs l f q‖ ≤ qSup j f univ :=
  (norm_frDs_le_frNorm hl).trans (S3.isDFrame.frNorm_le_frSup isCompact_univ
    (fun x _ => hf.of_le (by exact_mod_cast le_top (a := (j:ℕ∞))) x) (mem_univ _))

lemma amp_rapid (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, Cm S3 ∞ f → ∀ l, 2*j+2 ≤ l → ∀ i,
      pitch i ^ j * ‖amp i f‖ ≤ C * qSup l f univ := by
  refine ⟨3 ^ j * (gain * 4 ^ (j+1)), by have := gain_pos; positivity, fun f hf l hl i => ?_⟩
  have h := S3.rapid_bound hf j [] (fun w hw => qSup_bound hf l w (by simp at hw; omega)) (right i)
  simp only [Qderivs_nil] at h
  have a := amp_bound (S3.continuous_project (S3.ci hf.continuous) _) (by positivity) h i
  rw [amp_s3_self hf.continuous] at a
  rw [mul_assoc, mul_assoc gain]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (pitch_le i).1 j).trans ?_)
    (norm_nonneg _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by omega)) (by positivity)

lemma spatial_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : GMode,
      qSup j k.spatial univ ≤ C * k.freq ^ (j+20) := by
  obtain ⟨C,hc,h⟩ := wave_est j
  exact ⟨C,hc,fun k => frSup_le (by positivity) fun q _ =>
    (h (true,k) q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pitch _) (by omega))
      hc.le)⟩

lemma spatial_IP (k l : GMode) :
    sliceIP k.spatial l.spatial =
      if k = l then 512 * π^4 * ((k.freq : ℂ)^3 - k.freq) else 0 := by
  rw [ip_spatial, power, GMode.freq]
  push_cast
  rfl

end TT

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
