module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow
public import OAI.Analysis.AsymptoticField.ConormalBounds.Flow
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.Param

/-!
# Conormal layer on the folding torus
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open ConormalBounds
open scoped StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Torus and eigencoordinates (Paper II A5.1–2)
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol

section Coordinates

variable (x y : Lab) (p q : Plane) (θ t : 𝓡)

@[simp] theorem loc_0 : loc p θ 0 = u p := rfl
@[simp] theorem loc_1 : loc p θ 1 = θ := rfl
@[simp] theorem loc_2 : loc p θ 2 = v p := rfl

theorem foot_eq : foot x = x 0 • eu + x 2 • ev := rfl

@[simp] theorem foot_loc : foot (loc p θ) = p := uv_split p
@[simp] theorem u_foot : u (foot x) = x 0 := by simp [foot_eq]
@[simp] theorem v_foot : v (foot x) = x 2 := by simp [foot_eq]

theorem lab_ext {x y : Lab} (hp : foot x = foot y) (hθ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · simpa using congrArg u hp
  · exact hθ
  · simpa using congrArg v hp

@[simp] theorem loc_foot : loc (foot x) (x 1) = x := lab_ext (foot_loc ..) rfl

@[simp] theorem foot_ce0 : foot (asymptoticUnitVec 0) = eu := by simp [foot_eq, asymptoticUnitVec]
@[simp] theorem foot_ce1 : foot (asymptoticUnitVec 1) = 0 := by simp [foot_eq, asymptoticUnitVec]
@[simp] theorem foot_ce2 : foot (asymptoticUnitVec 2) = ev := by simp [foot_eq, asymptoticUnitVec]

/-- Coordinate choice as one linear map. -/
def locL : Plane × 𝓡 →L[𝓡] Lab :=
  ContinuousLinearMap.pi
    ![u.comp (.fst ..), .snd .., v.comp (.fst ..)]

theorem locL_apply : locL (p, θ) = loc p θ := by ext i; fin_cases i <;> rfl

theorem loc_add : loc (p + q) (θ + t) = loc p θ + loc q t :=
  lab_ext (by simp) rfl
theorem loc_sub : loc (p - q) (θ - t) = loc p θ - loc q t :=
  lab_ext (by simp) rfl

theorem norm_rad : ‖rad p‖ = ‖p‖ := by
  rw [← norm_cmag p]
  have h := norm_mono (rad_nonneg _) (rad_le_cmag p)
  rw [norm_mul] at h
  exact le_antisymm (by simpa using h) (norm_mono (cmag_nonneg _) (cmag_le_rad p))

theorem norm_eu : ‖eu‖ = 1 := by rw [← norm_rad, rad_eu, norm_one]
theorem norm_ev : ‖ev‖ = 1 := by rw [← norm_rad, rad_ev, norm_one]

theorem norm_u_le : ‖u p‖ ≤ ‖p‖ := by
  rw [← norm_abs_eq_norm, ← norm_rad p]
  exact norm_mono (abs_nonneg _) (abs_u _)

theorem norm_v_le : ‖v p‖ ≤ ‖p‖ := by
  rw [← norm_abs_eq_norm, ← norm_rad p]
  exact norm_mono (abs_nonneg _) (abs_v _)

theorem norm_foot_le : ‖foot x‖ ≤ ‖x‖ := by
  rw [foot_eq]
  have : IsUltrametricDist Plane := ModelVectorSpace.ultraDist
  exact um_add (um_smul_right (norm_le_pi_norm ..) norm_eu.le)
    (um_smul_right (norm_le_pi_norm ..) norm_ev.le)

theorem norm_loc : ‖loc p θ‖ = max ‖p‖ ‖θ‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    fin_cases i
    · exact le_max_of_le_left (norm_u_le p)
    · exact le_max_right ..
    · exact le_max_of_le_left (norm_v_le p)
  · exact max_le (by simpa using norm_foot_le (loc p θ)) (norm_le_pi_norm (loc p θ) 1)

@[simp] theorem blink_0 : blink x 0 = -x 0 := rfl
@[simp] theorem blink_1 : blink x 1 = x 1 := rfl
@[simp] theorem blink_2 : blink x 2 = -x 2 := rfl

@[simp] theorem foot_blink : foot (blink x) = -foot x := by
  apply uv_ext <;> simp

@[simp] theorem blink_blink : blink (blink x) = x :=
  lab_ext (by simp) rfl

@[simp] theorem blink_loc : blink (loc p θ) = loc (-p) θ :=
  lab_ext (by simp) (Eq.refl θ)

def blinkL : Lab →L[𝓡] Lab :=
  locL.comp ((-foot).prod (.proj 1))

@[simp] theorem blinkL_apply : blinkL x = blink x := by
  change locL (-foot x, x 1) = _
  rw [locL_apply, ← blink_loc, loc_foot]

@[simp] theorem blink_add : blink (x + y) = blink x + blink y := by
  simpa only [blinkL_apply] using blinkL.map_add x y
@[simp] theorem blink_smul : blink (t • x) = t • blink x := by
  simpa only [blinkL_apply] using blinkL.map_smul t x

@[simp] theorem blink_ce0 : blink (asymptoticUnitVec 0) =
    -asymptoticUnitVec 0 := lab_ext (by simp) (by simp [asymptoticUnitVec])
@[simp] theorem blink_ce1 : blink (asymptoticUnitVec 1) = asymptoticUnitVec 1 := lab_ext (by simp) rfl
@[simp] theorem blink_ce2 : blink (asymptoticUnitVec 2) =
    -asymptoticUnitVec 2 := lab_ext (by simp) (by simp [asymptoticUnitVec])

variable (g : Plane → Plane)

@[simp] theorem foot_cyl : foot (cyl g x) = g (foot x) := foot_loc ..
@[simp] theorem cyl_1 : cyl g x 1 = x 1 := rfl
@[simp] theorem cyl_loc : cyl g (loc p θ) = loc (g p) θ := by simp [cyl]

end Coordinates

section Regularity

theorem fderiv_blink (x) : fderiv 𝓡 blink x = blinkL :=
  (funext blinkL_apply) ▸ blinkL.fderiv

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {s : Set X} {p : X → Plane} {θ : X → 𝓡} {y : X → Lab}

@[fun_prop] theorem niOn_loc (hp : NearlyInternalOn p s) (ht : NearlyInternalOn θ s) :
    NearlyInternalOn (fun x => loc (p x) (θ x)) s := by
  simp only [← locL_apply]
  exact (hp.prod ht).clm _

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

@[fun_prop] theorem regularOn_loc (hp : RegularOn p s) (ht : RegularOn θ s) :
    RegularOn (fun x => loc (p x) (θ x)) s := by
  simp only [← locL_apply]
  exact (hp.prod ht).clm _

@[fun_prop] theorem regularOn_blink (hy : RegularOn y s) :
    RegularOn (fun x => blink (y x)) s := by
  simp only [← blinkL_apply]
  exact hy.clm _

theorem regular_blink : Regular blink := regularOn_blink RegularOn.id

theorem regular_cyl {g} (hg : Regular g) : Regular (cyl g) :=
  regularOn_loc (hg.after (RegularOn.id.clm _)) (RegularOn.id.apply 1)

end Regularity

section Periods

variable {h : Lab}

theorem Period.loc {p θ} (hp : Deck p) (ht : θ ∈ cInt) : Period (loc p θ) :=
  ⟨by simpa, ht⟩

theorem Period.blink (hh : Period h) : Period (blink h) :=
  ⟨by rw [foot_blink]; exact hh.1.neg, hh.2⟩

end Periods

section Invariance

variable {Y Z : Type} {f : Lab → Y}

theorem Per.sub {x y} (hf : Per f) (h : Period (x - y)) : f x = f y := by
  simpa only [add_sub_cancel] using hf y (x - y) h

theorem Per.blink (hf : Per f) : Per (fun x => f (blink x)) := by
  intro x h hh
  dsimp only
  rw [blink_add]
  exact hf _ _ hh.blink

theorem Per.map (hf : Per f) (g : Y → Z) : Per (fun x => g (f x)) :=
  fun _ _ h => congrArg g (hf _ _ h)

theorem Per.map₂ {W : Type} {g : Lab → Z} (hf : Per f) (hg : Per g) (m : Y → Z → W) :
    Per (fun x => m (f x) (g x)) :=
  fun _ _ h => congrArg₂ m (hf _ _ h) (hg _ _ h)

theorem Per.sub' [Sub Y] {g : Lab → Y} (hf : Per f) (hg : Per g) :
    Per (fun x => f x - g x) := hf.map₂ hg _

theorem Per.mul [Mul Y] {g : Lab → Y} (hf : Per f) (hg : Per g) :
    Per (fun x => f x * g x) := hf.map₂ hg _

theorem Per.const (y : Y) : Per (fun _ => y) := fun _ _ _ => rfl

theorem Axisym.foot_eq (hf : Axisym f) {x y} (h : foot x = foot y) : f x = f y := by
  have e : x = y + (x 1 - y 1) • asymptoticUnitVec 1 :=
    lab_ext (by simp [h]) (by simp [asymptoticUnitVec])
  exact (congrArg f e).trans (hf ..)

theorem Axisym.map (hf : Axisym f) (g : Y → Z) : Axisym (fun x => g (f x)) :=
  fun _ _ => congrArg g (hf ..)

theorem Axisym.const (y : Y) : Axisym (fun _ => y) := fun _ _ => rfl

theorem Per.limit [UniformSpace Y] [T2Space Y] {f : Lab → Y}
    {u : ℕ → Lab → Y} (hu : ∀ n, Per (u n))
    (ht : TendstoUniformlyOn u f Filter.atTop univ) : Per f :=
  fun x v hv => tendsto_nhds_unique (ht.tendsto_at (mem_univ (x + v)))
    ((ht.tendsto_at (mem_univ x)).congr (fun n => (hu n x v hv).symm))

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem cds_cv (f : Lab → Y) (v) : cds univ [v] f = cv (fun _ => v) f :=
  funext fun _ => dirDerivWithin_univ ..

theorem Per.fderiv (hf : Per f) : Per (fderiv 𝓡 f) :=
  fun _ _ h => by rw [← fderiv_comp_add_right, funext (fun x => hf x _ h)]

theorem Axisym.fderiv (hf : Axisym f) : Axisym (fderiv 𝓡 f) :=
  fun _ θ => by rw [← fderiv_comp_add_right, funext (fun x => hf x θ)]

variable {w : Lab → Lab}

theorem Per.cv (hf : Per f) (hw : Per w) : Per (cv w f) := by
  intro x z hz
  unfold ConormalBounds.cv
  rw [hf.fderiv x z hz, hw x z hz]

theorem Axisym.cv (hf : Axisym f) (hw : Axisym w) : Axisym (cv w f) := by
  intro x θ
  unfold ConormalBounds.cv
  rw [hf.fderiv x θ, hw x θ]

theorem Per.vv (hf : Per f) : Per (vv f) :=
  hf.cv (.const _)

theorem Axisym.vv (hf : Axisym f) : Axisym (vv f) :=
  hf.cv (.const _)

variable {Y₀ : ℕ → Type} [Model Y Y₀]

theorem regular_cv (hf : Regular f) (hw : Regular w) : Regular (cv w f) :=
  ((hf.tangent uniqueDiffOn_univ).comp (RegularOn.id.prod hw)
    (fun _ h => ⟨h, trivial⟩)).congr fun _ _ => by simp [cv]

theorem regular_vv (hf : Regular f) : Regular (vv f) := regular_cv hf (.const _)

theorem Axisym.dv_angle (ha : Axisym f) (hf : Regular f) (x) :
    _root_.fderiv 𝓡 f x (asymptoticUnitVec 1) = 0 := by
  rw [← (hf.regAt Filter.univ_mem).diff.lineDeriv_eq_fderiv, lineDeriv, funext (ha x), deriv_const]

theorem cv_after {g u : Lab → Lab} (hf : Regular f) (hg : Regular g) {x} {m : 𝓡}
    (hd : cv w g x = m • u (g x)) :
    cv w (fun y => f (g y)) x = m • cv u f (g x) := by
  unfold cv at *
  rw [fderiv_fun_comp x (hf.regAt Filter.univ_mem).diff (hg.regAt Filter.univ_mem).diff,
    ContinuousLinearMap.comp_apply, hd, map_smul]

theorem vv_after {g : Lab → Lab} (hf : Regular f) (hg : Regular g) {x} {m : 𝓡}
    (hd : vv g x = m • asymptoticUnitVec 2) :
    vv (fun y => f (g y)) x = m • vv f (g x) :=
  cv_after hf hg hd

theorem fderiv_comp_blink (hf : Regular f) (x v) :
    fderiv 𝓡 f (blink x) (blink v) = fderiv 𝓡 (fun y => f (blink y)) x v := by
  rw [fderiv_fun_comp x (hf.regAt Filter.univ_mem).diff
    (regular_blink.regAt Filter.univ_mem).diff, fderiv_blink]
  rw [ContinuousLinearMap.comp_apply, blinkL_apply]

theorem vv_blink (hf : Regular f) (x) :
    vv (fun y => f (blink y)) x = -vv f (blink x) := by
  unfold vv cv
  rw [← fderiv_comp_blink hf, blink_ce2, map_neg]

theorem vv_of_odd (hf : Regular f) (ho : ∀ x, f (blink x) = -f x) (x) :
    vv f (blink x) = vv f x := by
  apply neg_injective
  rw [← vv_blink hf, funext ho]
  simp [vv, cv]

theorem vv_of_even (hf : Regular f) (ho : ∀ x, f (blink x) = f x) (x) :
    vv f (blink x) = -vv f x := by
  apply neg_injective
  rw [← vv_blink hf, funext ho, neg_neg]

end Invariance

section Algebra

theorem leaf_eq (b x) : leaf b x = asymptoticUnitVec 0 + b x • asymptoticUnitVec 2 := by
  ext i
  fin_cases i <;> simp [asymptoticUnitVec, leaf]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f g : Lab → Y} {b : Lab → 𝓡} (l : Lab → Lab)

/-- The other meridian derivative (the u direction). -/
abbrev uu := cv (fun _ => asymptoticUnitVec 0) (Y := Y) (X := Lab)

theorem Per.uu (hp : Per f) : Per (uu f) := hp.cv (.const _)

theorem dirDerivWithin_cv (f : Lab → Y) (d) :
    dirDerivWithin univ d f = cv (fun _ => d) f := cds_cv f d

theorem cv_leaf : cv (leaf b) f = fun x => uu f x + b x • vv f x := by
  funext x
  simp [cv, leaf_eq, uu, vv]

theorem uu_eq (b : Lab → 𝓡) : uu f = fun x => cv (leaf b) f x - b x • vv f x := by
  simp [cv_leaf]

theorem cv_const_mul {f : Lab → 𝓡} (c) (x) :
    cv l (fun y => c * f y) x = c * cv l f x := by
  simpa only [dirDerivWithin_univ] using! dirDerivWithin_smul_post f c x (l x)

theorem vv_const_mul {f : Lab → 𝓡} (c) (x) :
    vv (fun y => c * f y) x = c * vv f x :=
  cv_const_mul _ c x

variable {Y₀ : ℕ → Type} [Model Y Y₀]

theorem regular_uu (hf : Regular f) : Regular (uu f) := regular_cv hf (.const _)

private theorem ctx (hf : Regular f) (x) : CDR f univ x :=
  hf.cdr uniqueDiffOn_univ trivial

theorem vv_add (hf : Regular f) (hg : Regular g) (x) :
    vv (fun y => f y + g y) x = vv f x + vv g x := by
  simpa only [dirDerivWithin_cv] using! (ctx hf x).dirDerivWithin_add (ctx hg x) (asymptoticUnitVec 2)

theorem cv_sub (hf : Regular f) (hg : Regular g) (x) :
    cv l (fun y => f y - g y) x = cv l f x - cv l g x := by
  simpa only [dirDerivWithin_univ] using! (ctx hf x).dirDerivWithin_sub (ctx hg x) (l x)

theorem vv_sub (hf : Regular f) (hg : Regular g) (x) :
    vv (fun y => f y - g y) x = vv f x - vv g x :=
  cv_sub _ hf hg x

theorem cv_smul (hb : Regular b) (hf : Regular f) (x) :
    cv l (fun y => b y • f y) x = b x • cv l f x + cv l b x • f x := by
  rw [add_comm]
  simpa only [dirDerivWithin_univ] using! (ctx hb x).dirDerivWithin_smul (ctx hf x) (l x)

theorem cv_mul {f : Lab → 𝓡} (hb : Regular b) (hf : Regular f) (x) :
    cv l (fun y => b y * f y) x = b x * cv l f x + cv l b x * f x :=
  cv_smul _ hb hf x

variable [ModelVectorSpace Y Y₀]

theorem cv_comm (hf : Regular f) (v w) :
    cv (fun _ => v) (cv (fun _ => w) f) =
      cv (fun _ => w) (cv (fun _ => v) f) := by
  simp only [← dirDerivWithin_cv]
  funext x
  exact (hf.regAt Filter.univ_mem).dirDerivWithin_comm ..

theorem vv_cv_leaf (hf : Regular f) (hb : Regular b) :
    vv (cv (leaf b) f) = fun x => cv (leaf b) (vv f) x + vv b x • vv f x := by
  have e : vv (uu f) = uu (vv f) := cv_comm hf _ _
  funext x
  rw [cv_leaf, cv_leaf, vv_add (regular_uu hf) (hb.smul (regular_vv hf)), e, add_assoc]
  exact congrArg _ (cv_smul _ hb (regular_vv hf) x)

end Algebra

/-- A compact representative cube. -/
def cube : Set Lab :=
  (fun q => loc q.2 q.1) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1)

theorem kSet_cube : KSet cube :=
  (kSet_Icc.prod (kSet_Icc.prod kSet_Icc)).image
    (niOn_loc NearlyInternalOn.id.snd NearlyInternalOn.id.fst)

theorem mod_period (x : Lab) : ∃ y ∈ cube, Period (x - y) := by
  have one (t : 𝓡) : ∃ a ∈ Icc 0 (1 : 𝓡), t - a ∈ cInt := by
    simpa only [div_one] using exists_period_lift one_pos t
  obtain ⟨a, ha, h₁⟩ := one (foot x).1
  obtain ⟨b, hb, h₂⟩ := one (foot x).2
  obtain ⟨t, ht, h₃⟩ := one (x 1)
  refine ⟨loc (a, b) t, ⟨(t, a, b), ⟨ht, ha, hb⟩, rfl⟩, ?_, h₃⟩
  rw [map_sub, foot_loc]
  exact ⟨h₁, h₂⟩

theorem cube_nonempty : cube.Nonempty := (mod_period 0).imp (fun _ => And.left)

theorem Per.exists_norm_max {f : Lab → 𝓡} (hp : Per f) (hf : NearlyInternal f) :
    ∃ x, ∀ y, ‖f y‖ ≤ ‖f x‖ := by
  obtain ⟨x, _, hx⟩ := kSet_cube.exists_max_norm cube_nonempty (hf.mono (subset_univ _))
  refine ⟨x, fun y => ?_⟩
  obtain ⟨z, hz, h⟩ := mod_period y
  rw [hp.sub h]
  exact hx z hz

/-!
## Conormal frames (Paper II A5.2)
-/

section
open IsUltrametricDist Filter

variable {b : Lab → 𝓡} {K : 𝓡} {A B : ℝ}
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f g : Lab → Y}

theorem leaf_mem : leaf b ∈ alf b K := by simp [alf]
theorem angle_mem : (fun _ => asymptoticUnitVec 1) ∈ alf b K := by simp [alf]
theorem normal_mem : (fun _ => K⁻¹ • asymptoticUnitVec 2) ∈ alf b K := by simp [alf]

theorem leaf_split (b : Lab → 𝓡) (x w : Lab) :
    w 0 • leaf b x + w 1 • asymptoticUnitVec 1 + (w 2 - w 0 * b x) • asymptoticUnitVec 2 = w := by
  ext i
  fin_cases i <;> simp [asymptoticUnitVec, leaf_eq]

theorem Frame.ne (hb : Frame b K) : K ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hb.large)

namespace Con

theorem le (h : Con b K f A) (x) : ‖f x‖ ≤ A := (h.co x).le
theorem nonneg (h : Con b K f A) : 0 ≤ A := (h.co 0).nonneg

theorem mono (h : Con b K f A) (hab : A ≤ B) : Con b K f B :=
  ⟨h.reg, h.per, fun x => (h.co x).mono hab⟩

theorem const {z : Y} (hz : ‖z‖ ≤ A) : Con b K (fun _ => z) A :=
  ⟨.const _, .const _, fun _ => coAt_const hz⟩

theorem zero : Con b K (fun _ => (0 : Y)) 0 := const (by simp)

section Add
variable [ModelVectorSpace Y Y₀]

theorem add (hf : Con b K f A) (hg : Con b K g B) :
    Con b K (fun x => f x + g x) (max A B) :=
  ⟨hf.reg.add hg.reg, hf.per.map₂ hg.per _,
    fun x => (hf.co x).add (hg.co x)⟩

theorem add_same (hf : Con b K f A) (hg : Con b K g A) :
    Con b K (fun x => f x + g x) A :=
  max_self A ▸ hf.add hg

theorem neg (hf : Con b K f A) :
    Con b K (fun x => -f x) A :=
  ⟨hf.reg.neg, hf.per.map _, fun x => (hf.co x).neg⟩

theorem sub (hf : Con b K f A) (hg : Con b K g B) :
    Con b K (fun x => f x - g x) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sub_same (hf : Con b K f A) (hg : Con b K g A) :
    Con b K (fun x => f x - g x) A :=
  max_self A ▸ hf.sub hg

theorem smul {a : Lab → 𝓡} (ha : Con b K a A) (hf : Con b K f B) :
    Con b K (fun x => a x • f x) (A * B) :=
  ⟨ha.reg.smul hf.reg, ha.per.map₂ hf.per _,
    fun x => (ha.co x).smul (hf.co x)⟩

theorem const_smul (c : 𝓡) (hf : Con b K f A) :
    Con b K (fun x => c • f x) (‖c‖ * A) :=
  smul (const le_rfl) hf

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Lab → Y} (ha : 0 ≤ A)
    (hf : ∀ i ∈ s, Con b K (F i) A) :
    Con b K (fun x => ∑ i ∈ s, F i x) A := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction F (Con b K · A) (fun _ _ => add_same) (zero.mono ha) hf

end Add

section Scalar
variable {f g : Lab → 𝓡}

theorem mul (hf : Con b K f A) (hg : Con b K g B) :
    Con b K (fun x => f x * g x) (A * B) :=
  hf.smul hg

theorem const_mul (c : 𝓡) (hf : Con b K f A) :
    Con b K (fun x => c * f x) (‖c‖ * A) :=
  hf.const_smul c

theorem mul_const (c : 𝓡) (hf : Con b K f A) :
    Con b K (fun x => f x * c) (A * ‖c‖) :=
  hf.mul (const le_rfl)

theorem inv (hf : Con b K f A) (ha : 0 < A) (h : ∀ x, A ≤ ‖f x‖) :
    Con b K (fun x => (f x)⁻¹) A⁻¹ := by
  have ne x : f x ≠ 0 := norm_pos_iff.mp (ha.trans_le (h x))
  exact ⟨hf.reg.inv (fun x _ => ne x), hf.per.map _, fun x => (hf.co x).inv (ne x) (h x)⟩

theorem div (hf : Con b K f A) (hg : Con b K g B) (hb : 0 < B) (h : ∀ x, B ≤ ‖g x‖) :
    Con b K (fun x => f x / g x) (A / B) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb h)
end Scalar

section Pi
variable {ι : Type} [Fintype ι] {Z : ι → Type} {Z₀ : ι → ℕ → Type}
  [∀ i, Model (Z i) (Z₀ i)] [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, NormedSpace 𝓡 (Z i)]
variable {p : Lab → ∀ i, Z i}

theorem apply (hp : Con b K p A) (i : ι) :
    Con b K (fun x => p x i) A :=
  ⟨hp.reg.apply i, hp.per.map (· i), fun x => (hp.co x).apply i⟩

theorem pi (ha : 0 ≤ A) (hp : ∀ i, Con b K (fun x => p x i) A) :
    Con b K (fun x i => p x i) A :=
  ⟨RegularOn.pi (fun i => (hp i).reg), fun _ _ h => funext fun i => (hp i).per _ _ h,
    fun _ => CoAt.pi ha (fun i => (hp i).co _)⟩
end Pi

end Con

section Fields

/-- A class stable under differentiation by the letters need only
be estimated in order zero. -/
theorem coAt_of_stable {P : Set (Lab → Lab)} {x : Lab} (good : (Lab → Y) → Prop)
    (hf : good f) (h : ∀ f, good f → RegularAt f x ∧ ‖f x‖ ≤ A ∧ ∀ l ∈ P, good (cv l f)) :
    CoAt P f x A := by
  refine ⟨fun ls hl => ?_⟩
  have hh : good (cvs ls f) := by
    induction ls with
    | nil => exact hf
    | cons l ls ih =>
      rw [List.forall_mem_cons] at hl
      exact (h _ (ih hl.2)).2.2 l hl.1
  exact ⟨(h _ hh).1, (h _ hh).2.1⟩

private theorem normal_cost (hK : 1 ≤ ‖K‖) : ‖K⁻¹ • (asymptoticUnitVec 2 : Lab)‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_asymptoticUnitVec, mul_one]
  exact inv_le_one_of_one_le₀ hK

theorem norm_asymptoticUnitVec_le (i : Fin 3) :
    ‖asymptoticUnitVec i‖ ≤ 1 := (norm_asymptoticUnitVec _).le

theorem con_leaf (hb : Con b K b 1) : Con b K (leaf b) 1 := by
  rw [funext (leaf_eq b)]
  apply Con.add_same (Con.const (norm_asymptoticUnitVec_le _))
  simpa only [one_mul] using hb.smul (Con.const (norm_asymptoticUnitVec_le 2))

theorem Frame.fields (hb : Frame b K) {w} (hw : w ∈ alf b K) : Con b K w 1 := by
  rcases hw with rfl | rfl | h
  · exact con_leaf hb.con
  · exact .const (norm_asymptoticUnitVec_le _)
  · rw [mem_singleton_iff.mp h]
    exact .const (normal_cost hb.large)

theorem Con.cv (hf : Con b K f A) (hb : Frame b K) {w} (hw : w ∈ alf b K) :
    Con b K (cv w f) A :=
  ⟨regular_cv hf.reg (hb.fields hw).reg, hf.per.cv (hb.fields hw).per, fun x => (hf.co x).cv hw⟩

theorem Con.angle (hf : Con b K f A) :
    Con b K (ConormalBounds.cv (fun _ => asymptoticUnitVec 1) f) A :=
  ⟨regular_cv hf.reg (.const _), hf.per.cv (.const _), fun x => (hf.co x).cv angle_mem⟩

variable [ModelVectorSpace Y Y₀]

theorem Con.vv (hf : Con b K f A) (hb : Frame b K) :
    Con b K (vv f) (‖K‖ * A) := by
  simpa only [ConormalBounds.cv, map_smul, smul_inv_smul₀ hb.ne] using!
    (hf.cv hb normal_mem).const_smul K

/-- If the vertical derivative is also good then we can take any one
unscaled derivative. -/
theorem con_const_cv (hb : Frame b K) (hf : Con b K f A)
    (hv : Con b K (vv f) A) (d : Lab) :
    Con b K (cv (fun _ => d) f) (‖d‖ * A) := by
  have c (i) : Con b K (fun _ => d i) ‖d‖ := .const (norm_le_pi_norm _ _)
  have hc := (c 2).sub_same (by simpa only [mul_one] using (c 0).mul hb.con)
  have h := (((c 0).smul (hf.cv hb leaf_mem)).add_same ((c 1).smul hf.angle)).add_same
    (hc.smul hv)
  simpa only [vv, cv, ← map_smul, ← map_add, leaf_split] using! h

theorem con_const_cv_small (hb : Frame b K) (hf : Con b K f A)
    {d : Lab} (hd : ‖d‖ ≤ ‖K‖⁻¹) : Con b K (cv (fun _ => d) f) A := by
  have hg : A ≤ ‖K‖ * A := le_mul_of_one_le_left hf.nonneg hb.large
  apply (con_const_cv hb (hf.mono hg) (hf.vv hb) d).mono
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hf.nonneg
    ((le_inv_mul_iff₀' (norm_pos_iff.mpr hb.ne)).mp (by simpa))

theorem Con.cjet (hf : Con b K f A) (hb : Frame b K) (x) :
    JetBound {d | ‖d‖ ≤ ‖K‖⁻¹} f x A := by
  apply CoAt.cjet
  refine coAt_of_stable (Con b K · A) hf (fun _ hg => ⟨(hg.co x).reg, hg.le x, ?_⟩)
  rintro _ ⟨d, hd, rfl⟩
  exact con_const_cv_small hb hg hd

theorem Con.coarse {f : Lab → 𝓡} (hf : Con b K f A) (hb : Frame b K) :
    Coarse ‖K‖⁻¹ f A :=
  ⟨inv_pos.mpr (norm_pos_iff.mpr hb.ne), hf.reg, hf.per, hf.cjet hb⟩

theorem deriv_bound (hb : Frame b K) (hf : Con b K f A)
    (hv : Con b K (vv f) A) (x) :
    ‖fderiv 𝓡 f x‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_bound _ hf.nonneg (fun d => ?_)
  rw [mul_comm]
  exact (con_const_cv hb hf hv d).le x

end Fields

theorem Frame.deriv (hb : Frame b K) (x) : ‖fderiv 𝓡 b x‖ ≤ 1 :=
  deriv_bound hb hb.con hb.con_vv x

theorem deriv_leaf (hb : Regular b) (x w : Lab) :
    fderiv 𝓡 (leaf b) x w = fderiv 𝓡 b x w • asymptoticUnitVec 2 := by
  rw [funext (leaf_eq b), fderiv_const_add, fderiv_smul_const (hb.regAt univ_mem).diff]
  rfl

theorem Frame.chart (hb : Frame b K) : CoChart (alf b K) univ 1 where
  pos := zero_lt_one
  thick _ _ := subset_univ _
  reg _ hw := (hb.fields hw).reg
  norm _ hw x _ := (hb.fields hw).le x
  diff _ hw x _ := by
    rcases hw with rfl | rfl | h
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => ?_
      rw [deriv_leaf hb.con.reg, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_asymptoticUnitVec_le _)).trans
        ((fderiv 𝓡 b x).le_of_opNorm_le (hb.deriv x) d)
    · simp
    · rw [mem_singleton_iff.mp h]
      simp

theorem Frame.chart_fields (hb : Frame b K) :
    ∀ w ∈ alf b K, ∃ A, ∀ y ∈ univ, CoAt (alf b K) w y A :=
  fun _ hw => ⟨1, fun _ _ => (hb.fields hw).co _⟩

section
variable [ModelVectorSpace Y Y₀]

theorem Con.interp (hf : Con b K f A) (hb : Frame b K) (h : ∀ x, ‖f x‖ ≤ B) :
    Con b K f B :=
  ⟨hf.reg, hf.per, fun x =>
    hb.chart.interp hf.reg (fun _ _ => hf.co _) (fun _ _ => h _) (mem_univ x)⟩

theorem Con.disc (hf : Con b K f A) (hb : Frame b K) {w} (hw : w ∈ alf b K) (x) :
    Disc (fun z => f (coFlow w z x)) :=
  hb.chart.disc hf.reg (fun _ _ => hf.co _) hw (mem_univ x)

theorem con_of_disc (hb : Frame b K) (hf : Regular f) (hp : Per f)
    (h : ∀ x, ‖f x‖ ≤ A)
    (hd : ∀ w ∈ alf b K, ∀ x, Disc fun z => f (coFlow w z x)) :
    Con b K f A :=
  ⟨hf, hp, fun x => hb.chart.of_disc hb.chart_fields hf (fun _ _ => h _)
    (fun _ hw _ _ => hd _ hw _) (mem_univ x)⟩

end

section CoarseToLayer

/-!
A converse to `Con.cjet`: all unit-scale jets suffice, even for a partial-order
alphabet. We only need one fewer order on the slope.
-/

theorem coLe_leaf {x k} (hb : CoLe k (alf b K) b x 1) :
    CoLe k (alf b K) (leaf b) x 1 := by
  rw [funext (leaf_eq b)]
  apply CoLe.add_same ((coAt_const (norm_asymptoticUnitVec_le _)).coLe _)
  simpa only [mul_one] using hb.smul ((coAt_const (norm_asymptoticUnitVec_le 2)).coLe _)

theorem coLe_field {x k} (hb : CoLe k (alf b K) b x 1) (hK : 1 ≤ ‖K‖)
    {w} (hw : w ∈ alf b K) :
    CoLe k (alf b K) w x 1 := by
  rcases hw with rfl | rfl | h
  · exact coLe_leaf hb
  · exact (coAt_const (norm_asymptoticUnitVec_le _)).coLe _
  · rw [mem_singleton_iff.mp h]
    exact (coAt_const (normal_cost hK)).coLe _

/-- Testing all ordinary derivatives suffices at any point where the letters
are controlled to the requisite lower order. -/
theorem coLe_of_cjet [ModelVectorSpace Y Y₀] {x k}
    (hf : JetBound {d | ‖d‖ ≤ 1} f x A)
    {P : Set (Lab → Lab)} (hw : ∀ w ∈ P, CoLe k P w x 1) :
    CoLe (k + 1) P f x A := by
  refine ((CJet.coAt hf).coLe _).comp_expansion (f := id) ⟨RegularAt.id, fun w h => ?_⟩
  refine ⟨Fin 3, inferInstance, fun i y => w y i, fun i _ => asymptoticUnitVec i, ?_, ?_, ?_⟩
  · exact (hw w h).apply
  · exact fun _ => ⟨_, norm_asymptoticUnitVec_le _, rfl⟩
  · filter_upwards with y
    ext i
    simp [cv, Finset.sum_apply, asymptoticUnitVec, Pi.single_apply]

theorem co_of_cjet [ModelVectorSpace Y Y₀] {x} (hb : Frame b K)
    (hf : JetBound {d | ‖d‖ ≤ 1} f x A) :
    CoAt (alf b K) f x A :=
  coAt_iff_coLe.mpr fun _ => (coLe_of_cjet hf
    (fun _ hw => ((hb.fields hw).co x).coLe _)).pred

theorem con_of_cjet [ModelVectorSpace Y Y₀] (hb : Frame b K) (hf : Regular f) (hp : Per f)
    (hj : ∀ x, JetBound {d | ‖d‖ ≤ 1} f x A) :
    Con b K f A :=
  ⟨hf, hp, fun _ => co_of_cjet hb (hj _)⟩

end CoarseToLayer

end

/-!
## Families and selection principles for a conormal layer

In the folding solve we will blend many layer fields in one and the same
frame (integration of an evolution equation, retarded sums of increments).
We work on near-internal families, without joint smoothness in the index.
-/

open scoped Topology
open Filter IsUltrametricDist

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {s : Set I}
variable {b : Lab → 𝓡} {K : 𝓡} {A : ℝ}

theorem Frame.nhds (hb : Frame b K) : {d : Lab | ‖d‖ ≤ ‖K‖⁻¹} ∈ 𝓝 0 :=
  um_box_mem_nhds (inv_pos.mpr (norm_pos_iff.mpr hb.ne))

variable {l r : 𝓡} {f : Lab → 𝓡 → Y}

theorem con_intervalIntegral (hb : Frame b K)
    (hf : ∀ i ∈ uIcc l r, Con b K (fun x => f x i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (univ ×ˢ uIcc l r)) :
    Con b K (fun x => intervalIntegral l r (f x)) (‖r - l‖ * A) := by
  obtain ⟨hr, j, -⟩ := regularOn_intervalIntegral_cjet hn (fun i hi => (hf i hi).reg) hb.nhds .univ
    (fun i hi _ _ => (hf i hi).cjet hb _)
  apply con_of_disc hb hr
  · exact fun _ _ hp => intervalIntegral_congr fun i hi => (hf i hi).per _ _ hp
  · exact fun x => (j x trivial).norm
  · intro w hw x
    exact fun _ => (BDisc.ci (fun i hi => hb.chart.bdisc (hf i hi).reg (fun _ _ => (hf i hi).co _)
      hw (mem_univ x)) (fun _ _ => hn.holdLeft trivial)).tate

/-- NI-preserving families, on arbitrary parameters, remain NI after
differentiating in labels. The version allowing arbitrary parameters
also accommodates evaluation at variable points. -/
theorem ni_cv {f : Lab → I → Y} (hb : Frame b K)
    (hf : ∀ i ∈ s, Con b K (fun x => f x i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (univ ×ˢ s)) (d : Lab) :
    NearlyInternalOn (fun p => fderiv 𝓡 (fun x => f x p.2) p.1 d) (univ ×ˢ s) := by
  simpa only [cds, dirDerivWithin, fderivWithin_univ] using
    hn.cds_cjet (fun i hi => (hf i hi).reg) isOpen_univ hb.nhds
      .univ (fun i hi _ _ => (hf i hi).cjet hb _) [d]

theorem cv_intervalIntegral (hb : Frame b K)
    (hf : ∀ i ∈ uIcc l r, Con b K (fun x => f x i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (univ ×ˢ uIcc l r)) (v) (x) :
    ConormalBounds.cv v (fun x => intervalIntegral l r (f x)) x =
      intervalIntegral l r (fun i => ConormalBounds.cv v (fun x => f x i) x) := by
  obtain ⟨-, -, h⟩ := regularOn_intervalIntegral_cjet hn (fun i hi => (hf i hi).reg) hb.nhds .univ
    (fun i hi _ _ => (hf i hi).cjet hb _)
  simpa only [cds_singleton, dirDerivWithin_univ, cv] using h x trivial [v x]

theorem con_limit (hb : Frame b K) {u : ℕ → Lab → Y}
    (hu : ∀ n, Con b K (u n) A) {f} (ht : TendstoUniformlyOn u f atTop univ) :
    Con b K f A ∧ ∀ d, TendstoUniformlyOn
      (fun n => cv (fun _ => d) (u n)) (cv (fun _ => d) f) atTop univ := by
  obtain ⟨hr, hj, hd⟩ := regularOn_limit_cjet isOpen_univ hb.nhds
    JetThick.univ.step (fun n => (hu n).reg)
    (fun n _ _ => (hu n).cjet hb _) ht
  refine ⟨con_of_disc hb hr ?_ ?_ ?_, fun d => ?_⟩
  · exact Per.limit (fun n => (hu n).per) ht
  · exact fun x => (hj x trivial).norm
  · intro w hw x
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact Disc.of_tendsto (fun n => (hu n).disc hb hw x)
      (fun _ _ => ht.tendsto_at (mem_univ _))
  · simpa only [cds_cv] using hd [d]

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
