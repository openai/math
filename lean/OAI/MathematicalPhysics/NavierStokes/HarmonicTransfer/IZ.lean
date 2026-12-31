module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set
open scoped FastPack

/-! ## Fixed-time norm on one label -/

section Slice

variable [Scale] {w : Width} {i : Label} {t : 𝓡}

namespace TrigonometricField

public theorem line_iff (ht : t ∈ timeTile.dom) (f : TrigonometricField slab) (r : ℝ) :
    (∀ z, ‖f (t, z)‖ ≤ r) ↔ ‖TrigonometricField.lslice t f‖ ≤ r := by
  constructor
  · intro h
    apply TrigonometricField.norm_le
    intro z hz
    rw [TrigonometricField.lslice_apply f ht hz]
    exact h z
  · intro h z
    rw [← TrigonometricField.lslice_apply f ht (show z ∈ zTile.dom from trivial)]
    exact (TrigonometricField.norm_apply_le _ _).trans h

variable {f : TrigonometricField slab}

public theorem ZSlow.norm_slice_dz_sub (hf : ZSlow w i f) (ht : t ∈ timeTile.dom) :
    ‖lslice t (dz f - (cI * w.κ i) • f)‖ ≤ w.zMax * ‖lslice t f‖ := by
  apply (line_iff ht _ _).mp
  intro z
  have h := (line_iff ht f _).mpr le_rfl
  exact (hf.dz_sub (x := (t, z)) ⟨ht, trivial⟩
    (fun u _ => by rw [Frame.setZ_base]; exact h u)).trans
    (mul_le_mul_of_nonneg_right (zRate_le _ _) (norm_nonneg _))

theorem ZSlow.norm_slice_dz (hf : ZSlow w i f) (hi : w.κ i ≠ 0) (ht : t ∈ timeTile.dom) :
    ‖lslice t (dz f)‖ = ‖w.κ i‖ * ‖lslice t f‖ := by
  have h := hf.norm_slice_dz_sub ht
  rw [map_sub, map_smul] at h
  trop [Width.zMax_lt_norm_κ hi, w.zMax_pos, h]

public theorem norm_eq_of_line {f g : TrigonometricField slab}
    (h : ∀ t ∈ timeTile.dom, ∀ r, (∀ z, ‖g (t, z)‖ ≤ r) ↔ ∀ z, ‖f (t, z)‖ ≤ r) :
    ‖g‖ = ‖f‖ := le_antisymm
  (TrigonometricField.norm_le fun _ hx => (h _ hx.1 _).mpr (fun _ => f.norm_apply_le _) _)
  (TrigonometricField.norm_le fun _ hx => (h _ hx.1 _).mp (fun _ => g.norm_apply_le _) _)

end TrigonometricField

namespace Packet

public theorem norm_eq_of_coeff {f g : Skt} (h : ∀ l, ‖g l‖ = ‖f l‖) : ‖g‖ = ‖f‖ := le_antisymm
  (Pack.norm_le fun l => (h l).le.trans (f.norm_apply_le l))
  (Pack.norm_le fun l => (h l).ge.trans (g.norm_apply_le l))

theorem norm_cr (hi : w.κ i ≠ 0) (hm : Label.m i = 0) :
    ‖Label.cr i‖ = ‖w.κ i‖ := by
  rcases Label.cases i with h | h | h
  · simp [Label.cr, h, hm, Width.norm_κ_eq w h.not_low, h.norm_k]
  · simp [Label.cr, h.not_isK, h, hm, Width.norm_κ_eq w h.not_low, h.norm_k]
  · cases w
    · have hi' : i ≠ 0 := by rintro rfl; exact hi (map_zero _)
      simp [Label.cr, h.not_isK, h.not_isD, h.norm_k hi']
    · exact (hi (Width.κ_wide_low h)).elim

variable {f : Skt}

public theorem ZSlow.red_line (hf : ZSlow w f) (hi : w.κ i ≠ 0)
    (ht : t ∈ timeTile.dom) (r : ℝ) :
    (∀ z, ‖red f i (t, z)‖ ≤ r) ↔ ∀ z, ‖f i (t, z)‖ ≤ r := by
  rw [red_apply]
  split
  · next hm =>
      rw [TrigonometricField.line_iff ht, TrigonometricField.line_iff ht,
        map_smul, norm_smul, (hf i).norm_slice_dz hi ht,
        norm_inv, norm_cr hi hm, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hi)]
  · rfl

public theorem nonzero_κ (w : Width) (hi : ¬i.low) : w.κ i ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (w.one_lt_norm_κ hi))

public theorem ZSlow.norm_red_coeff (hf : ZSlow w f) (hi : ¬i.low) : ‖red f i‖ = ‖f i‖ :=
  TrigonometricField.norm_eq_of_line fun _ => hf.red_line (nonzero_κ w hi)

public theorem ZSlow.norm_red (hf : ZSlow w f) (hk : kp f = f) : ‖red f‖ = ‖f‖ := by
  refine norm_eq_of_coeff fun i => ?_
  by_cases hi : i.isK
  · exact hf.norm_red_coeff hi.not_low
  · rw [← hk, red_kp, kp_apply, kp_apply, ite_eq_right hi, ite_eq_right hi]

end Packet

end Slice

/-! ## Restricted Neumann series -/

section

variable {X : Type*} [NormedAddCommGroup X]

structure Neumann (s : Set X) (F : X → X) (r : ℝ) : Prop where
  maps : MapsTo F s s
  bound : ∀ x ∈ s, ‖F x‖ ≤ r * ‖x‖
  nonneg : 0 ≤ r
  lt : r < 1

namespace Neumann

def res (F : X → X) (x : X) := ∑' n : ℕ, F^[n] x

variable {s : Set X} {F : X → X} {r : ℝ} {x : X}

theorem iterate (h : Neumann s F r) (hx : x ∈ s) (n : ℕ) :
    ‖F^[n] x‖ ≤ r ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.bound _ (h.maps.iterate n hx)).trans
      (mul_le_mul_of_nonneg_left ih h.nonneg)

variable [CompleteSpace X]

theorem summable (h : Neumann s F r) (hx : x ∈ s) : Summable (fun n => F^[n] x) :=
  ((summable_geometric_of_lt_one h.nonneg h.lt).mul_right ‖x‖).of_norm_bounded (h.iterate hx)

theorem sub {K : Type*} [NontriviallyNormedField K] [NormedSpace K X]
    {L : X →L[K] X} (h : Neumann s L r) (hx : x ∈ s) :
    res L x - L (res L x) = x := by
  unfold res
  rw [L.map_tsum (h.summable hx), (h.summable hx).tsum_eq_zero_add]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, add_sub_cancel_right]

theorem rig [IsUltrametricDist X] [Scale] [NormedSpace 𝓡 X]
    (h : Neumann s F r) (hf : RigOn F s) : RigOn (res F) s := by
  refine RigOn.tsum (fun n => ?_) fun _ => h.summable
  induction n with
  | zero => exact .id
  | succ n ih => exact ih.comp hf h.maps

end Neumann

end

/-! ## Primitive on high labels -/

variable [Scale]

namespace Packet

variable {i : Label} {w u : Width} {f : Skt}

namespace IZ

def symbol (w : Width) (i : Label) : 𝓒 := (cI * w.κ i)⁻¹

theorem symbol_star (w : Width) (i : Label) :
    symbol w (-i) = star (symbol w i) := by
  rw [symbol, symbol, map_neg, map_neg, star_inv₀, star_mul', star_cI, star_ofReal,
    mul_neg cI, neg_mul cI]

theorem symbol_zero (hi : w.κ i = 0) : symbol w i = 0 := by
  simp [symbol, hi]

theorem norm_Iκ (w : Width) (i : Label) : ‖cI * w.κ i‖ = ‖w.κ i‖ := by
  simp [norm_mul, norm_algebraMap']

theorem symbol_norm (w : Width) (i : Label) : ‖symbol w i‖ = ‖w.κ i‖⁻¹ := by
  rw [symbol, norm_inv, norm_Iκ]

theorem bound_symbol (w : Width) (i : Label) : ‖symbol w i‖ ≤ 1 := by
  by_cases hi : w.κ i = 0
  · simp [symbol_zero hi]
  rw [symbol_norm]
  exact inv_le_one_of_one_le₀ (Width.one_le_norm_κ hi)

def main (w : Width) : Skt →L[𝓒] Skt := Pack.scale (symbol w) (bound_symbol w)

def step (w : Width) : Skt →L[𝓒] Skt :=
  Pack.partL 𝓒 (fun i => w.κ i ≠ 0) - dz.comp (main w)

theorem main_apply (w : Width) (f : Skt) (i) :
    main w f i = symbol w i • f i := by
  rw [main, Pack.scale_apply]

theorem main_zero (f : Skt) (hi : w.κ i = 0) : main w f i = 0 := by
  rw [main_apply, symbol_zero hi, zero_smul]

theorem main_macro (w : Width) (hf : Macro u f) : Macro u (main w f) :=
  hf.scale _

theorem main_good (w : Width) (hf : Good u f) : Good u (main w f) :=
  hf.scale _ (symbol_star w)

theorem step_eq (w : Width) (f : Skt) :
    step w f = f.part (fun i => w.κ i ≠ 0) - dz (main w f) := rfl

theorem step_apply (w : Width) (f : Skt) (i : Label) :
    step w f i = -(TrigonometricField.dz (main w f i) - (cI * w.κ i) • main w f i) := by
  rw [step_eq, Pack.sub_apply, neg_sub]
  congr 1
  by_cases hi : w.κ i = 0
  · rw [Pack.part_neg (fun i => w.κ i ≠ 0) _ (not_not.mpr hi), main_zero f hi, smul_zero]
  · have hn : cI * w.κ i ≠ 0 := by rwa [← norm_ne_zero_iff, norm_Iκ, norm_ne_zero_iff]
    rw [Pack.part_pos (fun i => w.κ i ≠ 0) _ hi, main_apply, symbol, smul_inv_smul₀ hn]

theorem map_macro (w : Width) :
    MapsTo (step w) {f | Macro u f} {f | Macro u f} :=
  fun _ hf => (Macro.part hf _).sub (main_macro w hf).dz

theorem map_good (w : Width) :
    MapsTo (step w) {f | Good u f} {f | Good u f} := by
  intro f hf
  change Good u (step w f)
  rw [step_eq]
  exact (Good.part hf (by simp)).sub (main_good w hf).dz

theorem neumann (w : Width) : Neumann {f | Macro w f} (step w) ‖rho‖ where
  maps := map_macro w
  bound f hf := by
    refine Pack.norm_le fun i => ?_
    rw [step_apply, norm_neg]
    refine (((main_macro w hf).z i).norm_dz_sub).trans ?_
    rw [main_apply, norm_smul, symbol_norm, ← mul_assoc]
    refine mul_le_mul ?_ (f.norm_apply_le i) (norm_nonneg _) (norm_nonneg _)
    by_cases hi : w.κ i = 0
    · rw [hi, norm_zero, inv_zero, mul_zero]
      exact norm_nonneg _
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (norm_pos_iff.mpr hi)).mpr (Width.zMax_le_mul_κ hi)
  nonneg := norm_nonneg _
  lt := by tfast

end IZ

/-- Axial primitive on labels with nonzero axial carrier.
Right inverse there for inputs with macro structure. See `IZ.dz_iz`. -/
public def iz (w : Width) (f : Skt) : Skt :=
  IZ.main w (Neumann.res (IZ.step w) f)

/-- Undo reduction on labels with nonzero axial carrier. See `IZ.red_unred`. -/
public def unred (w : Width) (f : Skt) : Skt := gz (iz w f)

namespace IZ

public theorem iz_macro (w : Width) (hf : Macro u f) : Macro u (iz w f) :=
  main_macro w (Macro.tsum fun n => (map_macro w).iterate n hf)

public theorem iz_good (w : Width) (hf : Good u f) : Good u (iz w f) :=
  main_good w (Good.tsum fun n => (map_good w).iterate n hf)

public theorem iz_zero (f : Skt) (hi : w.κ i = 0) : iz w f i = 0 := by
  rw [iz, main_zero _ hi]

public theorem rig_iz (w : Width) : RigOn (iz w) {f | Macro w f} :=
  ((neumann w).rig (rigOn_cclm (step w))).cmap (main w)

public theorem dz_iz (hf : Macro w f) :
    dz (iz w f) = f.part (fun i => w.κ i ≠ 0) := by
  refine Pack.ext fun i => ?_
  by_cases hi : w.κ i = 0
  · change TrigonometricField.dz _ = _
    rw [iz_zero f hi, map_zero, Pack.part_neg (fun i => w.κ i ≠ 0) _ (not_not.mpr hi)]
  rw [Pack.part_pos (fun i => w.κ i ≠ 0) _ hi, iz]
  have h := DFunLike.congr_fun ((neumann w).sub hf) i
  rw [step_eq, Pack.sub_apply, Pack.sub_apply, Pack.part_pos
    (fun i => w.κ i ≠ 0) _ hi, sub_sub_cancel] at h
  exact h

public theorem red_unred (hf : Macro w f) :
    red (unred w f) = f.part (fun i => w.κ i ≠ 0) := by
  rw [unred, red_gz, dz_iz hf]

public theorem unred_zero (f : Skt) (hi : w.κ i = 0) : unred w f i = 0 := by
  rw [unred, gz_apply, iz_zero f hi, map_zero, smul_zero, ite_self]

section

variable (w)

public theorem rig_unred : RigOn (unred w) {f | Macro w f} :=
  (rig_iz w).cmap gz

public theorem unred_macro (hf : Macro u f) : Macro u (unred w f) := (iz_macro w hf).gz
public theorem unred_good (hf : Good u f) : Good u (unred w f) := (iz_good w hf).gz

end

/-! Fixed-time estimates follow from isometry. -/

public theorem line_iz (hf : Macro w f) (i : Label) {t} (ht : t ∈ timeTile.dom)
    {r : ℝ} (h : ∀ z, ‖f i (t, z)‖ ≤ r) : ∀ z, ‖iz w f i (t, z)‖ ≤ r := by
  by_cases hi : w.κ i = 0
  · intro z; rw [iz_zero _ hi, TrigonometricField.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (h z)
  rw [TrigonometricField.line_iff ht] at h ⊢
  refine (le_mul_of_one_le_left (norm_nonneg _) (Width.one_le_norm_κ hi)).trans ?_
  rw [← ((iz_macro w hf).z i).norm_slice_dz hi ht]
  change ‖TrigonometricField.lslice t (dz (iz w f) i)‖ ≤ r
  rwa [dz_iz hf, Pack.part_pos (fun i => w.κ i ≠ 0) _ hi]

public theorem line_unred (hf : Macro w f) (i : Label) {t} (ht : t ∈ timeTile.dom)
    {r : ℝ} (h : ∀ z, ‖f i (t, z)‖ ≤ r) : ∀ z, ‖unred w f i (t, z)‖ ≤ r := by
  by_cases hi : w.κ i = 0
  · intro z; rw [unred_zero _ hi, TrigonometricField.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (h z)
  rwa [← (unred_macro w hf).z.red_line hi ht,
    red_unred hf, Pack.part_pos (fun i => w.κ i ≠ 0) _ hi]

end IZ

/-! ## Undoing reduction on K -/

/-- Undo reduction on K labels. Uses the wide-frequency convention,
which works for all macro packets by widening. -/
public def rawK (f : Skt) : Skt := kp (unred .wide f)

public theorem rig_rawK (w : Width) : RigOn rawK {f | Macro w f} :=
  ((IZ.rig_unred .wide).mono fun _ h => Macro.wide h).cmap kp

public theorem Macro.rawK (hf : Macro w f) : Macro w (rawK f) :=
  (IZ.unred_macro _ hf).kp

public theorem Good.rawK (hf : Good w f) : Good w (rawK f) :=
  (IZ.unred_good _ hf).kp

public theorem kp_rawK (f : Skt) : kp (rawK f) = rawK f := kp_kp _

public theorem red_rawK (hf : Macro w f) : red (rawK f) = kp f := by
  rw [rawK, red_kp, IZ.red_unred hf.wide]
  refine Pack.ext fun i => ?_
  rw [kp_apply, kp_apply]
  split
  · next hi => exact Pack.part_pos _ _ (nonzero_κ _ hi.not_low)
  · rfl

end Packet

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
