module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.RegularAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

/-!
# Basic calculus on the focus cone

Spatial dilations `dilate` and projection `hat`; domain lemmas;
conormal estimates for radius and direction (by rescaling into a
fixed compact set).
-/

open Topology Gauge

variable {x : Pt} {s : ℝ}

theorem rad_nonneg (x : Pt) : 0 ≤ rad x := len_nonneg _
theorem rad_pos : 0 < rad x ↔ X.tail x ≠ 0 := len_pos

theorem continuous_rad : Continuous rad :=
  continuous_len.comp X.continuous_tail

theorem cat_rad (hx : 0 < rad x) : CAt ⊤ rad x :=
  (contDiffAt_len (rad_pos.mp hx)).comp x X.contDiff_tail.contDiffAt

theorem cat_dir (hx : 0 < rad x) : CAt ⊤ dir x :=
  (contDiffAt_ang (rad_pos.mp hx)).comp x X.contDiff_tail.contDiffAt

@[simp] theorem dilate_time : dilate s x 0 = x 0 := X.cons_zero ..
@[simp] theorem tail_dilate : X.tail (dilate s x) = s • X.tail x := X.tail_cons ..
@[simp] theorem hat_time : hat x 0 = x 0 := X.cons_zero ..
@[simp] theorem tail_hat : X.tail (hat x) = dir x := X.tail_cons ..

@[simp] theorem dilate_one : dilate 1 x = x := by
  apply X.ext_tail <;> simp

theorem dilate_mul {t : ℝ} : dilate (s*t) x = dilate s (dilate t x) := by
  apply X.ext_tail <;> simp [mul_smul]

theorem rad_dilate_abs : rad (dilate s x) = |s| * rad x := by
  simp only [rad, tail_dilate, len_smul]

theorem rad_dilate (hs : 0 ≤ s) : rad (dilate s x) = s * rad x := by
  rw [rad_dilate_abs, abs_of_nonneg hs]

theorem rad_hat (hx : 0 < rad x) : rad (hat x) = 1 := by
  rw [rad, tail_hat]; exact len_ang (rad_pos.mp hx)

theorem dir_dilate (hs : 0 < s) : dir (dilate s x) = dir x := by
  rw [dir, tail_dilate, ang_smul hs]; rfl

theorem hat_dilate (hs : 0 < s) : hat (dilate s x) = hat x := by
  rw [hat, dir_dilate hs, dilate_time]; rfl

@[simp] theorem dilate_hat : dilate (rad x) (hat x) = x := by
  apply X.ext_tail
  · simp
  · simp only [tail_dilate, tail_hat]
    exact len_smul_ang _

theorem hat_of_unit (hx : rad x = 1) : hat x = x := by
  simpa only [hx, dilate_one] using (dilate_hat (x := x))

theorem cat_hat (hx : 0 < rad x) : CAt ⊤ hat x :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.xcons (cat_dir hx)

theorem cat_dilate_joint (p : Pt × ℝ) :
    CAt ⊤ (fun z : Pt × ℝ => dilate z.2 z.1) p := by
  have t : CAt ⊤ (fun z : Pt × ℝ => z.1 0) p :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.comp p contDiffAt_fst
  exact t.xcons (contDiffAt_snd.smul contDiffAt_fst.xtail)

theorem cat_dilate : CAt ⊤ (dilate s) x :=
  (cat_dilate_joint (x, s)).comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem der_dilate (x : Pt) (s : ℝ) :
    HasDerivAt (fun t => dilate t x) (X.cons 0 (X.tail x)) s := by
  apply (hasDerivAt_const s (x 0)).xcons
  simpa only [one_smul] using (hasDerivAt_id' s).smul_const (X.tail x)

open Veil

namespace Hub
open scoped Price

variable (h : Hub)

theorem open_times : IsOpen h.times :=
  isOpen_lt (continuous_id.sub continuous_const).abs continuous_const

theorem open_dom : IsOpen h.dom :=
  isOpen_lt (((continuous_apply 0).sub continuous_const).abs.add
    (continuous_const.mul continuous_rad)) continuous_const

theorem open_punct : IsOpen h.punct :=
  h.open_dom.inter (isOpen_lt continuous_const continuous_rad)

theorem open_cyl : IsOpen h.cyl :=
  h.open_times.preimage (continuous_apply 0)

theorem open_cone : IsOpen h.cone :=
  h.open_cyl.inter (isOpen_lt continuous_const continuous_rad)

theorem dom_sub : h.dom ⊆ diamond h.t h.R := fun _ hx => (le_of_lt (a := _ + _) (b := h.R) hx)

theorem dom_cyl : h.dom ⊆ h.cyl := by
  intro x hx
  change |x 0 - h.t| + 4 * rad x < h.R at hx
  show |x 0 - h.t| < h.R
  price [rad_nonneg x]

theorem punct_cone : h.punct ⊆ h.cone :=
  fun _ hx => ⟨h.dom_cyl hx.1, hx.2⟩

theorem rad_dom (hx : x ∈ h.dom) : rad x < h.R / 4 := by
  change |x 0 - h.t| + 4 * rad x < h.R at hx; price

variable {h}

theorem Good.rad_le (hh : h.Good) (hx : x ∈ h.punct) : rad x ≤ 1 := by
  price [hh.small, h.rad_dom hx.1]

theorem hat_unit (hx : x ∈ h.cone) : hat x ∈ h.unit := ⟨by simpa [cyl] using hx.1, rad_hat hx.2⟩

@[simp] theorem dilate_cyl : dilate s x ∈ h.cyl ↔ x ∈ h.cyl := by simp [cyl]

theorem dilate_cone (hs : 0 < s) : dilate s x ∈ h.cone ↔ x ∈ h.cone := by
  simp [cone, rad_dilate hs.le, mul_pos_iff_of_pos_left hs]

theorem dilate_dom (hs : |s| ≤ 1) (hx : x ∈ h.dom) : dilate s x ∈ h.dom := by
  change |x 0 - h.t| + 4 * rad x < h.R at hx
  show |dilate s x 0 - h.t| + 4 * rad (dilate s x) < h.R
  rw [dilate_time, rad_dilate_abs]; price [rad_nonneg x]

variable (h)

/-- Compact box for bounded-time bounded-radius estimates. -/
def barrel (r : ℝ) : Set Pt := {x | |x 0 - h.t| ≤ h.R ∧ rad x ≤ r}

theorem compact_barrel (r : ℝ) : IsCompact (h.barrel r) := by
  apply ((isCompact_Icc (a := h.t - h.R) (b := h.t + h.R)).prod
    (isCompact_len_le 3 r) |>.image X.continuous_cons).of_isClosed_subset
  · exact (isClosed_le ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_rad continuous_const)
  · rintro x ⟨hx, hr⟩
    refine ⟨(x 0, X.tail x), ⟨?_, hr⟩, X.cons_tail _⟩
    show h.t - h.R ≤ x 0 ∧ x 0 ≤ h.t + h.R
    change |x 0 - h.t| ≤ h.R at hx
    price

theorem barrel_mem (hx : x ∈ h.cyl) (hr : rad x ≤ s) : x ∈ h.barrel s :=
  ⟨(show |x 0 - h.t| < h.R from hx).le, hr⟩

theorem compact_diamond : IsCompact (diamond h.t h.R) := by
  apply (h.compact_barrel h.R).of_isClosed_subset
  · exact isClosed_le (((continuous_apply 0).sub continuous_const).abs.add
      (continuous_const.mul continuous_rad)) continuous_const
  · intro x hx
    change |x 0 - h.t| + 4 * rad x ≤ h.R at hx
    show |x 0 - h.t| ≤ h.R ∧ rad x ≤ h.R
    price [rad_nonneg x]

end Hub

variable {h : Hub} {g : W}

theorem chop_mem (hx : x ∈ h.cone) : chop h g x = g x := Set.indicator_of_mem hx _
theorem chop_out (hx : x ∉ h.cone) : chop h g x = 0 := Set.indicator_of_notMem hx _

theorem chop_germ (hx : x ∈ h.cone) : chop h g =ᶠ[𝓝 x] g :=
  Filter.eventually_of_mem (h.open_cone.mem_nhds hx) fun _ hx => chop_mem hx

@[simp] theorem cost_time : cost x 0 = 1 := ite_eq_left rfl
@[simp] theorem cost_space (i : Fin 3) : cost x i.succ = (rad x)⁻¹ := ite_eq_right (Fin.succ_ne_zero _)

/-! ### Conormal costs -/

section
variable {G : Gauge} {x : ℋ Pt}

theorem drift_time : G.Drift ⊤ (fun y => y 0) x (cost x) 1 := by
  apply Drift.coord_self 0
  simp only [cost_time, one_mul]; exact Dom.const _

theorem sym_tail_scale {r : ℋ ℝ} (hr : Ev (0 < r ∧ rad x ≤ r)) :
    G.Sym ⊤ X.tail x (fun i => if i = 0 then 1 else r⁻¹) r := by
  apply Drift.sym
  · apply Drift.pi; intro i
    apply Drift.coord_self i.succ
    apply (Dom.const _).congr_right
    evt [hr]
    simp [mul_inv_cancel₀ hr.1.ne']
  · apply Dom.of_le
    evt [hr]
    rw [abs_of_pos hr.1]
    exact (norm_le_len _).trans hr.2

theorem sym_tail (hx : Ev (0 < rad x)) : G.Sym ⊤ X.tail x (cost x) (rad x) :=
  sym_tail_scale (hx.mono fun h => ⟨h, le_rfl⟩)

private theorem sym_test (hx : Ev (0 < rad x)) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : X 3 → F} (hg : COn ⊤ g (shell 3)) :
    G.Sym ⊤ (fun y => g ((rad x)⁻¹ • X.tail y)) x (cost x) 1 := by
  apply Sym.smooth _ hg
  · apply Safe.of_compact (isCompact_shell 3)
    evt [hx]
    exact ang_mem (rad_pos.mp hx)
  · apply ((Sym.const Dom.refl).smul (sym_tail hx)).mono
    apply Dom.refl.congr_right
    evt [hx]
    rw [inv_mul_cancel₀ hx.ne']

theorem sym_dir (hx : Ev (0 < rad x)) : G.Sym ⊤ dir x (cost x) 1 := by
  apply (sym_test hx (g := ang) (fun _ h => contDiffAt_ang (ne_zero_of_mem_shell h))).congr
  evt [hx]
  exact Filter.Eventually.of_forall fun y => (ang_smul (inv_pos.mpr hx) _).symm

theorem drift_hat (hx : Ev (0 < rad x)) : G.Drift ⊤ hat x (cost x) 1 :=
  (drift_time.prodMk (sym_dir hx).drift).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem sym_rad (hx : Ev (0 < rad x)) : G.Sym ⊤ rad x (cost x) (rad x) := by
  have h := sym_test (G := G) hx (g := len) (fun _ h => contDiffAt_len (ne_zero_of_mem_shell h))
  have hz := (Sym.const (Dom.refl (a := rad x))).mul h
  simp only [mul_one] at hz
  apply hz.congr
  evt [hx]
  apply Filter.Eventually.of_forall
  intro y
  simp only [len_smul, abs_of_pos (inv_pos.mpr hx), mul_inv_cancel_left₀ hx.ne']
  rfl

theorem sym_rad_pow (hx : Ev (0 < rad x)) (d : ℝ) :
    G.Sym ⊤ (fun y => rad y ^ d) x (cost x) (rad x ^ d) :=
  (sym_rad hx).drift.rpow Dom.refl hx d

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
