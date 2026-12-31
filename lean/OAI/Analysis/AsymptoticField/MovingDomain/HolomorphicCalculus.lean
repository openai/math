module

public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.NI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

section Pair

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Differentiating -/

variable {D : Set 𝓒} {F : 𝓒 → Y × Y} {z : 𝓒}

omit [Model Y Y₀] in
lemma dirDerivWithin_cartesian (f : 𝓒 → Y) (v z : 𝓒) :
    dirDerivWithin univ v f z = cre v • dirDerivWithin univ 1 f z +
      cim v • dirDerivWithin univ cI f z := by
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir,
    Algebra.smul_def (_ : 𝓡),
    Algebra.smul_def (_ : 𝓡), mul_one, cre_add_cim]

namespace HolPair

theorem deriv [ModelVectorSpace Y Y₀] (h : HolPair F D)
    (ho : IsOpen D) (v : 𝓒) : HolPair (dirDerivWithin univ v F) D := by
  refine ⟨h.reg.cds_univ ho [v], fun z hz => ?_⟩
  have hr := h.regAt ho hz
  have he : EqOn (dirDerivWithin univ cI F)
      (fun z => (-(dirDerivWithin univ 1 F z).2, (dirDerivWithin univ 1 F z).1)) D :=
        fun z hz => h.cr z hz
  rw [hr.dirDerivWithin_comm cI v, hr.dirDerivWithin_comm 1 v, dirDerivWithin_congr_open ho hz he]
  chain_cd [hr.cd 1]
  rfl

theorem dirDerivWithin_eq (h : HolPair F D) (hz : z ∈ D) (v : 𝓒) :
    dirDerivWithin univ v F z = cre v • dirDerivWithin univ 1 F z +
      cim v • (-(dirDerivWithin univ 1 F z).2, (dirDerivWithin univ 1 F z).1) := by
  rw [dirDerivWithin_cartesian F v z, h.cr z hz]

theorem dirDerivWithin_rot (h : HolPair F D) (hz : z ∈ D) (v : 𝓒) :
    dirDerivWithin univ (cI * v) F z =
      (-(dirDerivWithin univ v F z).2, (dirDerivWithin univ v F z).1) := by
  rw [h.dirDerivWithin_eq hz (cI * v), h.dirDerivWithin_eq hz v]
  ext <;> simp [cre_mul, cim_mul]
  abel

theorem comp (h : HolPair F D) {D'} {g : 𝓒 → 𝓒} (hg : Hol g D')
    (ho : IsOpen D) (ho' : IsOpen D') (hm : MapsTo g D' D) :
    HolPair (fun z => F (g z)) D' := by
  refine ⟨h.reg.comp hg.reg hm, fun z hz => ?_⟩
  have hr := (h.regAt ho (hm hz)).cdr.dirDerivWithin_after (hg.reg.regAt (ho'.mem_nhds hz)).cdr
  simp only [hr, hg.cr z hz]
  exact h.dirDerivWithin_rot (hm hz) _

theorem norm_dirDerivWithin_le [ModelVectorSpace Y Y₀] (h : HolPair F D) (hz : z ∈ D) (v : 𝓒) :
    ‖dirDerivWithin univ v F z‖ ≤ ‖v‖ * ‖dirDerivWithin univ 1 F z‖ := by
  have : IsUltrametricDist (Y × Y) := ModelVectorSpace.ultraDist
  rw [h.dirDerivWithin_eq hz v]
  apply um_add
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_cre_le v) (norm_nonneg _)
  · have e (p : Y × Y) : ‖(-p.2, p.1)‖ = ‖p‖ := by simp [Prod.norm_def, max_comm]
    rw [norm_smul, e]
    exact mul_le_mul_of_nonneg_right (norm_cim_le v) (norm_nonneg _)

end HolPair

theorem slit_add_small {x y : 𝓡} (hx : x ∈ slit) (hy : ‖y‖ < 1) : x + y ∈ slit := by
  obtain ⟨r, hr, h⟩ := hx
  obtain ⟨a, hra, ha⟩ := exists_between hr
  refine ⟨a, ha, (abs_add_le ..).trans ((add_le_add h ?_).trans (show
    fixed r + fixed (a - r) ≤ fixed a by rw [← fixed_add, add_sub_cancel]))⟩
  have hp := sub_pos.mpr hra
  exact (col_abs_lt (fixed_nonneg_iff.mpr hp.le) (by rwa [norm_fixed hp.ne'])).le

theorem disk_add_small {w} (hz : z ∈ disk) (hw : ‖w‖ < 1) : z + w ∈ disk :=
  slit_down (slit_add_small (mem_disk.mp hz) (y := cabs w) (by rwa [norm_cabs]))
    (by rw [abs_of_nonneg (cabs_nonneg _)]; exact (cabs_add_le ..).trans (le_abs_self _))

theorem jetThick_disk : JetThick disk (Metric.closedBall 0 1) :=
  fun _ hz _ hv _ ht => disk_add_small hz (by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hv)).trans_lt ht)

variable {f : 𝓡 → Y} {A : ℝ}

theorem Arc.deriv [ModelVectorSpace Y Y₀] (hf : Arc f F) :
    Arc (dirDerivWithin univ 1 f) (dirDerivWithin univ 1 F) := by
  refine ⟨hf.hol.deriv isOpen_disk 1, fun x hx => ?_⟩
  have hr : RegularAt (fun t : 𝓡 => (t : 𝓒)) x := .ofReal .id
  have h := dirDerivWithin_congr_open isOpen_slit hx (f := fun t : 𝓡 => F t)
    (g := fun t => (f t, 0)) (fun _ ht => hf.real _ ht) 1
  have hz := hf.hol.regAt isOpen_disk (ofReal_mem_disk.mpr hx)
  have he : dirDerivWithin univ 1 (fun t : 𝓡 => (t : 𝓒)) x = 1 := by chain_cd; simp
  rw [hz.cdr.dirDerivWithin_after hr.cdr, he] at h
  rw [h]
  chain_cd [hf.reg.regAt (isOpen_slit.mem_nhds hx)]
  rfl

/-! ## Pullback -/

theorem Arc.comp {g : 𝓡 → 𝓡} {G : 𝓒 → 𝓒} (hf : Arc f F)
    (hg : Hol G disk) (hm : MapsTo G disk disk) (he : ∀ x ∈ slit, G x = g x) :
    Arc (fun x => f (g x)) (fun z => F (G z)) := by
  refine ⟨hf.hol.comp hg isOpen_disk isOpen_disk hm, fun x hx => ?_⟩
  have hd := hm (ofReal_mem_disk.mpr hx)
  rw [he x hx] at hd ⊢
  exact hf.real _ (ofReal_mem_disk.mp hd)

theorem LineExtensionBound.fare_comp {g : 𝓡 → 𝓡} {G : 𝓒 → 𝓒} (hf : Fare f A)
    (hg : Hol G disk) (hm : MapsTo G disk disk) (he : ∀ x ∈ slit, G x = g x) :
    Fare (fun x => f (g x)) A := by
  obtain ⟨_, ha, hb⟩ := hf.extends
  exact (ha.comp hg hm he).fare (fun _ hz => hb _ (hm hz))

theorem Hol.affine (a b : 𝓒) (D : Set 𝓒) : Hol (fun z => a + z * b) D := by
  refine ⟨by fun_prop, fun z _ => ?_⟩
  have h (v : 𝓒) : dirDerivWithin univ v (fun z => a + z * b) z = v * b := by chain_cd; simp
  rw [h, h, one_mul]

theorem LineExtensionBound.fare_scale (hf : Fare f A) {c : 𝓡} (hc : |c| ≤ 1) :
    Fare (fun x => f (x * c)) A := by
  refine hf.fare_comp (Hol.affine 0 c disk) (fun _ hz => ?_) (by intro; simp)
  simpa only [zero_add] using disk_mul hz (w := c) (by simpa)

theorem Arc.id : Arc (fun x => x) (fun z => (cre z, cim z)) := by
  refine ⟨⟨.prod (.cre .id) (.cim .id), fun z _ => ?_⟩, by simp⟩
  apply HolPair.cr_of_cdat
  · jets
  · jets
  simp

@[jet_rule]
theorem LineExtensionBound.fare_id : Fare (fun x => x) 1 :=
  Arc.id.fare (fun z hz => max_le ((norm_cre_le z).trans (norm_le_of_disk hz))
    ((norm_cim_le z).trans (norm_le_of_disk hz)))

end Pair

section Scalar

variable {D D' : Set 𝓒} {F G : 𝓒 → 𝓒} {z w : 𝓒} {a b c d x y : 𝓡}

/-! ## Scalar calculus -/

namespace Hol

theorem regAt (h : Hol F D) (ho : IsOpen D) (hz : z ∈ D) : RegularAt F z :=
  h.reg.regAt (ho.mem_nhds hz)

theorem const (a : 𝓒) (D : Set 𝓒) : Hol (fun _ => a) D :=
  ⟨.const _, fun _ _ => by rw [dirDerivWithin_const, dirDerivWithin_const, mul_zero]⟩

theorem id (D : Set 𝓒) : Hol (fun z => z) D :=
  ⟨.id, fun _ _ => by rw [dirDerivWithin_id_univ, dirDerivWithin_id_univ, mul_one]⟩

theorem mono (h : Hol F D) (hs : D' ⊆ D) : Hol F D' :=
  ⟨h.reg.mono hs, fun _ hz => h.cr _ (hs hz)⟩

theorem add (hf : Hol F D) (hg : Hol G D) (ho : IsOpen D) :
    Hol (fun z => F z + G z) D := by
  refine ⟨hf.reg.add hg.reg, fun z hz => ?_⟩
  have e := (hf.regAt ho hz).cdr.dirDerivWithin_add (hg.regAt ho hz).cdr
  rw [e, e, hf.cr _ hz, hg.cr _ hz]
  ring

theorem sub (hf : Hol F D) (hg : Hol G D) (ho : IsOpen D) :
    Hol (fun z => F z - G z) D := by
  refine ⟨hf.reg.sub hg.reg, fun z hz => ?_⟩
  have e := (hf.regAt ho hz).cdr.dirDerivWithin_sub (hg.regAt ho hz).cdr
  rw [e, e, hf.cr _ hz, hg.cr _ hz]
  ring

theorem mul (hf : Hol F D) (hg : Hol G D) (ho : IsOpen D) :
    Hol (fun z => F z * G z) D := by
  refine ⟨hf.reg.mul hg.reg, fun z hz => ?_⟩
  have e := (hf.regAt ho hz).cdr.dirDerivWithin_mul (hg.regAt ho hz).cdr
  rw [e, e, hf.cr _ hz, hg.cr _ hz]
  ring

theorem inv (h : Hol F D) (ho : IsOpen D) (hn : ∀ z ∈ D, F z ≠ 0) :
    Hol (fun z => (F z)⁻¹) D := by
  refine ⟨h.reg.inv hn, fun z hz => ?_⟩
  have e := (h.regAt ho hz).cdr.dirDerivWithin_inv (hn _ hz)
  rw [e, e, h.cr _ hz]
  ring

theorem pow (h : Hol F D) (ho : IsOpen D) (n : ℕ) :
    Hol (fun z => F z ^ n) D := by
  induction n with
  | zero => simpa using const 1 D
  | succ _ ih => simp only [pow_succ]; exact ih.mul h ho

theorem sum {ι : Type*} {g : ι → 𝓒 → 𝓒} (ho : IsOpen D) (h : ∀ i, Hol (g i) D)
    (s : Finset ι) : Hol (fun z => ∑ i ∈ s, g i z) D := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction g (Hol · D)
    (fun _ _ hf hg => hf.add hg ho) (const 0 D) (fun i _ => h i)

theorem congr (h : Hol F D) (ho : IsOpen D) (he : EqOn G F D) : Hol G D := by
  refine ⟨h.reg.congr he, fun z hz => ?_⟩
  rw [dirDerivWithin_congr_open ho hz he, dirDerivWithin_congr_open ho hz he, h.cr _ hz]

end Hol

/-- Holomorphic derivative. -/
def cz (F : 𝓒 → 𝓒) := dirDerivWithin univ 1 F

lemma Hol.dirDerivWithin_eq (h : Hol F D) (hz : z ∈ D) (v) :
    dirDerivWithin univ v F z = cz F z * v := by
  rw [dirDerivWithin_cartesian F v, h.cr _ hz, cz, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← add_mul, cre_add_cim, mul_comm]

lemma Hol.cdat (h : Hol F D) (ho : IsOpen D) (hz : z ∈ D) (v) :
    HasRegularDerivAlongAt z v F (cz F z * v) :=
  ⟨h.regAt ho hz, h.dirDerivWithin_eq hz v⟩

lemma Hol.differentiate (h : Hol F D) (ho : IsOpen D) : Hol (cz F) D := by
  refine ⟨h.reg.cds_univ ho [1], fun z hz => ?_⟩
  have e : EqOn (dirDerivWithin univ cI F)
    (fun x => cI * dirDerivWithin univ 1 F x) D := fun x hx => h.cr x hx
  rw [cz, (h.regAt ho hz).dirDerivWithin_comm, dirDerivWithin_congr_open ho hz e]
  chain_cd [(h.regAt ho hz).cd 1]
  ring

lemma Hol.divide (h : Hol F D) (g : Hol G D) (ho : IsOpen D)
    (hn : ∀ z ∈ D, G z ≠ 0) : Hol (fun z => F z / G z) D := by
  simp only [div_eq_mul_inv]
  exact h.mul (g.inv ho hn) ho

/-- Cartesian coordinates. -/
def zz (x y : 𝓡) := (x : 𝓒) + cI * y

@[simp] lemma cre_zz (x y) : cre (zz x y) = x := by simp [zz, cre_mul]
@[simp] lemma cim_zz (x y) : cim (zz x y) = y := by simp [zz, cim_mul]
@[simp] lemma zz_cre_cim (z) : zz (cre z) (cim z) = z := by
  rw [zz, mul_comm]; exact cre_add_cim z
@[simp] lemma zz_zero (x) : zz x 0 = x := by simp [zz]
lemma zz_sub (x y u v) : zz x y - zz u v = zz (x - u) (y - v) := by
  simp only [zz, map_sub]
  ring

/-- Fold the complexification back onto one complex scalar. -/
def pairFold : (𝓒 × 𝓒) →L[𝓡] 𝓒 :=
  ContinuousLinearMap.fst .. + (ContinuousLinearMap.mul 𝓡 𝓒 cI).comp
    (ContinuousLinearMap.snd ..)

theorem HolPair.fold {H : 𝓒 → 𝓒 × 𝓒} (h : HolPair H D) (ho : IsOpen D) :
    Hol (fun z => pairFold (H z)) D := by
  refine ⟨h.reg.clm _, fun z hz => ?_⟩
  have hd := (h.regAt ho hz).cdr
  rw [hd.dirDerivWithin_clm, hd.dirDerivWithin_clm, h.cr z hz]
  let q := AsymptoticField.dirDerivWithin univ 1 H z
  change -q.2 + cI * q.1 = cI * (q.1 + cI * q.2)
  rw [mul_add, ← mul_assoc, cI_mul_cI, neg_one_mul, add_comm]

theorem HolPair.hol {H : 𝓒 → 𝓡 × 𝓡} (h : HolPair H D) (ho : IsOpen D) :
    Hol (fun z => (H z).1 + cI * (H z).2) D :=
  (h.clm ho cOfRealCLM).fold ho

/-- Compatibility with CR for functions valued in pairs via real/imaginary parts. -/
theorem hol_iff_pair (ho : IsOpen D) :
    Hol F D ↔ HolPair (fun z => (cre (F z), cim (F z))) D := by
  constructor
  · intro h
    let L := cre.prod cim
    change HolPair (fun z => L (F z)) D
    refine ⟨h.reg.clm L, fun z hz => ?_⟩
    have g := (h.regAt ho hz).cdr.dirDerivWithin_clm L
    rw [g, g, h.cr _ hz]
    simp [L, cre_mul, cim_mul]
  · intro h
    exact (h.hol ho).congr ho (fun z _ => (zz_cre_cim (F z)).symm)

theorem Hol.comp (hf : Hol F D) (hg : Hol G D') (ho : IsOpen D) (ho' : IsOpen D')
    (hm : MapsTo G D' D) : Hol (fun z => F (G z)) D' :=
  (hol_iff_pair ho').mpr (((hol_iff_pair ho).mp hf).comp hg ho ho' hm)

section
variable {f : 𝓡 → 𝓡} {A : ℝ}

theorem Hol.arc (h : Hol F disk) (he : ∀ x ∈ slit, F x = f x) :
    Arc f (fun z => (cre (F z), cim (F z))) :=
  ⟨(hol_iff_pair isOpen_disk).mp h, fun x hx => by simp [he _ hx]⟩

theorem Hol.fare (h : Hol F disk) (he : ∀ x ∈ slit, F x = f x)
    (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) : Fare f A :=
  (h.arc he).fare (fun z hz => (norm_eq_max _).symm.le.trans (hb z hz))

end

/-! ## Integrals -/

/-- Parameter integral, regular integrand with merely NI parameter
profile. Includes variable weights of integration by lifting to the
graph. -/
lemma Hol.integrate_profile
    {P : Type} [NormedAddCommGroup P] [NormedSpace 𝓡 P]
    {P₀ : ℕ → Type} [Model P P₀] {S : Set P}
    {f : 𝓒 → P → 𝓒} {g : 𝓡 → P}
    (hr : RegularOn (fun p : 𝓒 × P => f p.1 p.2) (D ×ˢ S))
    (hf : ∀ y ∈ S, Hol (fun z => f z y) D)
    (hg : NearlyInternalOn g (uIcc a b)) (hm : MapsTo g (uIcc a b) S) (ho : IsOpen D) :
    Hol (fun z => intervalIntegral a b fun t => f z (g t)) D := by
  have hn (vs) : NearlyInternalOn (fun p : 𝓒 × 𝓡 => cds univ vs (fun z => f z (g p.2)) p.1)
      (D ×ˢ uIcc a b) :=
    (hr.sliceCds_left_prod ho vs).ni.compRight hg hm
  obtain ⟨r, e⟩ := (isNIFunctional_intervalIntegral a b).regularOn_open ho
    (fun t ht => (hf (g t) (hm ht)).reg) hn
  refine ⟨r, fun z hz => ?_⟩
  have de (v : 𝓒) :
      dirDerivWithin univ v (fun z => intervalIntegral a b fun t => f z (g t)) z =
        intervalIntegral a b fun t => dirDerivWithin univ v (fun z => f z (g t)) z :=
    e z hz [v]
  have d : NearlyInternalOn (fun t => dirDerivWithin univ 1 (fun z => f z (g t)) z) (uIcc a b) :=
    (hn [1]).holdLeft hz
  rw [de, de, ← intervalIntegral_const_mul d]
  exact intervalIntegral_congr fun t ht => (hf (g t) (hm ht)).cr z hz

lemma Hol.integrate
    {f : 𝓒 → 𝓡 → 𝓒}
    (hr : RegularOn (fun p : 𝓒 × 𝓡 => f p.1 p.2) (D ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Hol (fun z => f z t) D) (ho : IsOpen D) :
    Hol (fun z => intervalIntegral a b (f z)) D :=
  Hol.integrate_profile hr hf .id (fun _ h => h) ho

lemma cd_zz_h (x y) : HasRegularDerivAlongAt x 1 (fun u => zz u y) 1 :=
  (HasRegularDerivAlongAt.id.ofReal.add (HasRegularDerivAlongAt.const _)).of_eq (by simp)

lemma cd_zz_v (x y) : HasRegularDerivAlongAt y 1 (zz x) cI :=
  ((HasRegularDerivAlongAt.const _).add
    ((HasRegularDerivAlongAt.const _).mul HasRegularDerivAlongAt.id.ofReal)).of_eq (by simp)

/-- FTC on a horizontal line. -/
lemma Hol.run (h : Hol F D) (ho : IsOpen D)
    (hm : ∀ x ∈ uIcc a b, zz x y ∈ D) :
    intervalIntegral a b (fun x => cz F (zz x y)) = F (zz b y) - F (zz a y) := by
  refine intervalIntegral_eq_sub (h.reg.ni.comp (by unfold zz; fun_prop) hm) fun x hx => ?_
  exact (((h.cdat ho (hm x hx) 1).comp (f := fun u => zz u y) (cd_zz_h x y)).of_eq
    (mul_one _)).hasDerivAt.hasDerivWithinAt

lemma Hol.climb (h : Hol F D) (ho : IsOpen D)
    (hm : ∀ y ∈ uIcc c d, zz x y ∈ D) :
    cI * intervalIntegral c d (fun y => cz F (zz x y)) = F (zz x d) - F (zz x c) := by
  have hn : NearlyInternalOn (zz x) (uIcc c d) := by unfold zz; fun_prop
  rw [← intervalIntegral_const_mul ((h.differentiate ho).reg.ni.comp hn hm)]
  exact intervalIntegral_eq_sub (h.reg.ni.comp hn hm) fun y hy =>
    (((h.cdat ho (hm y hy) _).comp (cd_zz_v x y)).of_eq
      (mul_comm ..)).hasDerivAt.hasDerivWithinAt

/-- Cauchy integral theorem for rectangles in an open set. -/
lemma Hol.rectangle (h : Hol F D) (ho : IsOpen D)
    (hm : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, zz x y ∈ D) :
    (intervalIntegral a b fun x => F (zz x d)) - (intervalIntegral a b fun x => F (zz x c)) =
      cI * ((intervalIntegral c d fun y => F (zz b y)) -
        intervalIntegral c d fun y => F (zz a y)) := by
  have pair {G} (g : Hol G D) : NearlyInternalOn (fun p => G (zz p.1 p.2)) (uIcc a b ×ˢ uIcc c d) :=
    g.reg.ni.comp (by unfold zz; fun_prop) (fun _ hp => hm _ hp.1 _ hp.2)
  have u := pair h
  have hn := pair (h.differentiate ho)
  rw [← intervalIntegral_sub (u.holdRight right_mem_uIcc) (u.holdRight left_mem_uIcc),
      ← intervalIntegral_sub (u.holdLeft right_mem_uIcc) (u.holdLeft left_mem_uIcc),
      intervalIntegral_congr (fun x hx => (h.climb ho (hm x hx)).symm),
      intervalIntegral_const_mul hn.intervalIntegral_const, intervalIntegral_swap hn]
  exact congrArg _ (intervalIntegral_congr fun y hy => h.run ho (fun _ hx => hm _ hx y hy))

/-- Horizontal shift if sides match. -/
lemma Hol.move (h : Hol F D) (ho : IsOpen D)
    (hm : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, zz x y ∈ D)
    (he : ∀ y ∈ uIcc c d, F (zz a y) = F (zz b y)) :
    (intervalIntegral a b fun x => F (zz x d)) = intervalIntegral a b fun x => F (zz x c) := by
  rw [← sub_eq_zero, h.rectangle ho hm, intervalIntegral_congr he, sub_self, mul_zero]

/-! ## Divided differences and primitives on convex domains -/

/-- Mean of derivative, giving a removable divided difference. -/
def ddz (F : 𝓒 → 𝓒) (z w : 𝓒) :=
  intervalIntegral 0 1 fun t => cz F (z + t * (w - z))

/-- Integrate over a segment to obtain the primitive. -/
def primz (F : 𝓒 → 𝓒) (z w : 𝓒) :=
  intervalIntegral 0 1 fun t => (w - z) * F (z + t * (w - z))

@[simp] lemma ddz_self (F : 𝓒 → 𝓒) (z) : ddz F z z = cz F z := by
  simp [ddz, intervalIntegral_const]

@[simp] lemma primz_self (F : 𝓒 → 𝓒) (z) : primz F z z = 0 := by
  simp [primz]

namespace Hol
variable (h : Hol F D) (ho : IsOpen D) (hc : Convex 𝓡 D) (hz : z ∈ D)

include hc hz

lemma line_mem (hw : w ∈ D) (ht : x ∈ uIcc 0 1) : z + x * (w - z) ∈ D := by
  rw [uIcc_of_le zero_le_one] at ht
  simpa only [Algebra.smul_def] using hc.add_smul_sub_mem hz hw ht

include h

private lemma reg_line : RegularOn (fun p : 𝓒 × 𝓡 => F (z + p.2 * (p.1 - z))) (D ×ˢ uIcc 0 1) :=
  h.reg.comp (by fun_prop) (fun _ hp => line_mem hc hz hp.1 hp.2)

private lemma reg_prim :
    RegularOn (fun p : 𝓒 × 𝓡 => (p.1 - z) * F (z + p.2 * (p.1 - z))) (D ×ˢ uIcc 0 1) :=
  (RegularOn.id.fst.sub (.const _)).mul (h.reg_line hc hz)

include ho

private lemma hol_line (ht : x ∈ uIcc 0 1) : Hol (fun w => F (z + x * (w - z))) D :=
  h.comp ((Hol.const ..).add ((Hol.const ..).mul ((Hol.id _).sub (.const ..) ho) ho) ho)
    ho ho (fun _ hw => line_mem hc hz hw ht)

/-- Divided difference remains holomorphic even at the diagonal. -/
lemma dd : Hol (ddz F z) D :=
  integrate ((h.differentiate ho).reg_line hc hz)
    (fun _ => (h.differentiate ho).hol_line ho hc hz) ho

lemma primitive : Hol (primz F z) D :=
  integrate (h.reg_prim hc hz) (fun _ ht =>
    ((Hol.id _).sub (.const ..) ho).mul (h.hol_line ho hc hz ht) ho) ho

variable (hw : w ∈ D)
include hw

private lemma cd_line (ht : x ∈ uIcc 0 1) :
    HasRegularDerivAlongAt x 1 (fun t : 𝓡 => F (z + t * (w - z)))
      ((w - z) * cz F (z + x * (w - z))) := by
  let d := (HasRegularDerivAlongAt.const z).add
    ((HasRegularDerivAlongAt.id (x := x) (v := 1)).ofReal.mul (.const (w - z)))
  refine ((h.cdat ho (line_mem hc hz hw ht) _).comp (f := fun t : 𝓡 => z + t * (w - z)) d).of_eq ?_
  simp [mul_comm]

lemma dd_formula :
    (w - z) * ddz F z w = F w - F z := by
  have hn : NearlyInternalOn (fun t : 𝓡 => z + t * (w - z)) (uIcc 0 1) := by fun_prop
  have hm := fun t ht => line_mem hc hz hw (x := t) ht
  rw [ddz, ← intervalIntegral_const_mul ((h.differentiate ho).reg.ni.comp hn hm),
    intervalIntegral_eq_sub (h.reg.ni.comp hn hm) (fun _ ht =>
      (h.cd_line ho hc hz hw ht).hasDerivAt.hasDerivWithinAt)]
  simp

lemma cz_primz : cz (primz F z) w = F w := by
  have hn : NearlyInternalOn (fun t : 𝓡 => (t : 𝓒) * F (z + t * (w - z))) (uIcc 0 1) :=
    NearlyInternalOn.id.ofReal.mul ((h.reg_line hc hz).ni.holdLeft hw)
  refine ((h.reg_prim hc hz).cds_intervalIntegral_const_open ho hw [1]).trans
    ((intervalIntegral_eq_sub hn ?_).trans ?_)
  · intro t ht
    apply HasDerivAt.hasDerivWithinAt
    apply HasRegularDerivAlongAt.hasDerivAt
    refine (HasRegularDerivAlongAt.id.ofReal.mul (h.cd_line ho hc hz hw ht)).of_eq (Eq.symm ?_)
    let sub := (HasRegularDerivAlongAt.id (x := w) (v := 1)).sub (.const z)
    let aff := (HasRegularDerivAlongAt.const z).add ((HasRegularDerivAlongAt.const (t : 𝓒)).mul sub)
    refine (sub.mul ((h.cdat ho (line_mem hc hz hw ht) _).comp
      (f := fun u => z + t * (u - z)) aff)).eqn.trans ?_
    rw [map_one]; ring
  · simp

end Hol

end Scalar

/-! ## Chebyshev test and stencil -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : 𝓡 → Y} {A : ℝ}

/-- Fourier cosine coefficient with averaging normalization on period $2π$. -/
def cosCoef (g : 𝓡 → Y) (k : 𝓡) : Y :=
  intervalIntegral 0 (2 * cpi) (fun t => ((2 * cpi)⁻¹ * ccos (k * t)) • g t)

/-- Chebyshev coefficient on $[-a,a]$. -/
def cheb (f : 𝓡 → Y) (a : ℝ) : 𝓡 → Y :=
  cosCoef (fun t => f (fixed a * ccos t))

/-- Parameters of an inscribed ellipse. -/
structure Ellipse (a r : ℝ) : Prop where
  apos : 0 < a
  rpos : 0 < r
  small : a * Real.cosh r < 1

/-- Real test for extending to the standard disk. -/
def Cheb (f : 𝓡 → Y) (A : ℝ) : Prop :=
  ∀ ⦃a r⦄, Ellipse a r → ∀ ⦃k⦄, k ∈ cInt →
    ‖cheb f a k‖ ≤ A * ‖cexp (-fixed r * |k|)‖

/-- A universal stencil: fixed functions recovering the derivative
at zero for every admissible arc, with cost one. Both weight and
argument map regular everywhere and globally bounded. -/
structure Stencil where
  weight : 𝓡 → 𝓡
  arg : 𝓡 → 𝓡
  weight_regular : Regular weight
  arg_regular : Regular arg
  weight_norm : ∀ t, ‖weight t‖ ≤ 1
  arg_mem : ∀ t, arg t ∈ slit
  derivative {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {f : 𝓡 → Y} {A : ℝ} :
    Fare f A → dirDerivWithin univ 1 f 0 = intervalIntegral 0 1 (fun t => weight t • f (arg t))

/-! ## Ellipses and coefficients -/

/-- Closed interval for one Chebyshev test. -/
def ellPane (a : ℝ) : Set 𝓡 := Icc (-fixed a) (fixed a)

variable {a r : ℝ}

omit [Scale] in
theorem Ellipse.lt (h : Ellipse a r) : a < 1 :=
  (le_mul_of_one_le_right h.apos.le (Real.one_le_cosh _)).trans_lt h.small

theorem Ellipse.sub (h : Ellipse a r) : ellPane a ⊆ slit :=
  fun _ hx => ⟨a, h.lt, abs_le.mpr hx⟩

theorem Ellipse.mem_pane (h : Ellipse a r) (t : 𝓡) :
    fixed a * ccos t ∈ ellPane a := by
  have ha := fixed_nonneg_iff.mpr h.apos.le
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (abs_ccos_le_one t)

theorem Ellipse.mem_slit (h : Ellipse a r) (t : 𝓡) : fixed a * ccos t ∈ slit :=
  h.sub (h.mem_pane t)

local notation "P" => (2 * cpi)

namespace Ellipse

variable [ModelVectorSpace Y Y₀]

theorem ni (h : Ellipse a r) (hf : NearlyInternalOn f slit) (k : 𝓡) :
    NearlyInternalOn (fun t => (P⁻¹ * ccos (k * t)) • f (fixed a * ccos t)) (uIcc 0 P) :=
  NearlyInternalOn.smul ((NearlyInternalOn.const _).mul ((NearlyInternalOn.const _).mul .id).ccos)
    (hf.comp ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos) (fun t _ => h.mem_slit t))

theorem cheb_clm {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
    [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Y]
    (h : Ellipse a r) (hf : NearlyInternalOn f slit) (L : Y →L[𝓡] Z) (k : 𝓡) :
    cheb (fun t => L (f t)) a k = L (cheb f a k) := by
  simp only [cheb, cosCoef, ← map_smul, intervalIntegral_clm (h.ni hf k)]

theorem norm_cheb_sub_core (h : Ellipse a r) {g : 𝓡 → Y}
    (hf : NearlyInternalOn f slit) (hg : NearlyInternalOn g slit)
    (hb : ∀ t, ‖f (fixed a * ccos t) - g (fixed a * ccos t)‖ ≤ A) (k : 𝓡) :
    ‖cheb f a k - cheb g a k‖ ≤ A := by
  unfold cheb cosCoef
  rw [← intervalIntegral_sub (h.ni hf k) (h.ni hg k)]
  have hn : ‖P‖ = 1 := by rw [norm_mul, norm_ofNat_col, norm_cpi, one_mul]
  refine norm_intervalIntegral_le_short ((h.ni hf k).sub (h.ni hg k))
    (by rw [sub_zero, hn]) (fun t _ => ?_)
  rw [← smul_sub, norm_smul, norm_mul, norm_inv, hn, inv_one, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ccos_le_one _)).trans (hb t)

open Filter Topology in
theorem cheb_limit {ι : Type*} {l : Filter ι} (h : Ellipse a r)
    {f : 𝓡 → Y} {g : ι → 𝓡 → Y} (hf : NearlyInternalOn f slit)
      (hg : ∀ᶠ i in l, NearlyInternalOn (g i) slit)
    (ht : TendstoUniformlyOn g f l (ellPane a)) (k : 𝓡) :
    Tendsto (fun i => cheb (g i) a k) l (𝓝 (cheb f a k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ, hg] with i he hi
  rw [dist_comm, dist_eq_norm]
  exact (h.norm_cheb_sub_core hf hi (fun t => le_of_lt (by
    simpa only [dist_eq_norm] using he _ (h.mem_pane t))) k).trans_lt hδε

end Ellipse

/-! ## Reflection and cosine coefficients -/

section

variable {T k : 𝓡} {g : 𝓡 → 𝓒}

theorem pcf_reflect (hg : NearlyInternal g) (hp : Function.Periodic g T) (hk : k ∈ cInt) :
    pcf T (fun t => g (-t)) k = pcf T g (-k) := by
  have hn := (NearlyInternalOn.cchar T (.const k) .id).mul hg
  rw [pcf, pcf, neg_neg, ← intervalIntegral_period hn
    ((cchar_periodic _ hk).mul hp) (-T), neg_add_cancel,
    intervalIntegral_symm (hn.mono (subset_univ _))]
  have h := intervalIntegral_comp_neg (a := 0) (b := T) (hn.mono (subset_univ _))
  rw [neg_zero] at h
  rw [← h]
  exact congrArg _ (intervalIntegral_congr fun _ _ => by rw [cchar_neg, cchar_neg_left])

theorem pcf_even (hg : NearlyInternal g) (hp : Function.Periodic g T) (he : ∀ t, g (-t) = g t)
    (hk : k ∈ cInt) :
    pcf T g (-k) = pcf T g k := by
  simp only [← pcf_reflect hg hp hk, he]

theorem cchar_two_cpi (k t : 𝓡) : cchar P k t = wave (k * t) := by
  rw [cchar, mul_div_cancel_left₀ k (mul_ne_zero two_ne_zero cpi_ne_zero)]

theorem cosCoef_eq_pcf (hg : NearlyInternal g) (hp : Function.Periodic g P) (he : ∀ t, g (-t) = g t)
    {k : 𝓡} (hk : k ∈ cInt) :
    cosCoef g k = pcf P g k := by
  apply mul_left_cancel₀ (two_ne_zero' 𝓒)
  rw [two_mul, two_mul]
  conv_rhs => lhs; rw [← pcf_even hg hp he hk]
  have hs := hg.mono (subset_univ (uIcc 0 P))
  have hn (k) := (NearlyInternalOn.cchar P (.const k) .id).mul hs
  have h := ((NearlyInternalOn.const P⁻¹).mul ((NearlyInternalOn.const k).mul .id).ccos).smul hs
  rw [pcf, pcf, neg_neg, ← smul_add, ← intervalIntegral_add (hn _)
    (hn _), ← intervalIntegral_smul ((hn _).add (hn _)),
    cosCoef, ← intervalIntegral_add h h]
  refine intervalIntegral_congr (fun t _ => ?_)
  rw [← add_mul, ← star_cchar, cchar_two_cpi, ccos, ← two_cre, two_mul (_ : 𝓒),
    add_mul, smul_add, mul_smul, Algebra.smul_def (cre _)]

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
