module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Dilation at the common corner
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom] {a : K} {x : KV 4}

namespace Tip

lemma srad_scale (ha : 0 ≤ a) (x : KV 4) : srad (a • x) = a * srad x := by
  unfold srad
  rw [ksp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, K.sqrt_mul (sq_nonneg _), K.sqrt_sq ha]

lemma scale_mem (ha : 0 < a) (hx : x ∈ punctured) : a • x ∈ punctured :=
  show 0 < _ by rw [srad_scale ha.le]; exact mul_pos ha hx

lemma scale_map_discAF {p} (ha : 0 < a) :
    Set.MapsTo (a • ·) (discAF p x) (discAF p (a • x)) := by
  intro y hy
  simp only [discAF, Set.mem_ofPred, ← smul_sub, srad_scale ha.le, mul_inv_rev,
    mul_smul, inv_smul_smul₀ ha.ne']
  exact hy

lemma shiftT_scale (a t : K) (x : KV 4) : shiftT (a*t) (a • x) = a • shiftT t x := by
  rw [shiftT, shiftT, ksp_smul, ← ktx_smul, mul_add]
  rfl

lemma parity_scale (a : K) (x : KV 4) : parity (a • x) = a • parity x := by
  rw [parity, parity, ksp_smul, ← ktx_smul, smul_neg]
  rfl

end Tip

open Tip

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {p q : ℝ} {k : ℤ} {f : KV 4 → E}

lemma InTune.scale (hf : InTune k q f) (ha : 0 < a) {b : ℝ} (hb : Price b (a^k)) :
    InTune k (b+q) (fun x => f (a • x)) := by
  intro x hx
  have h := hb.smul (hf _ (scale_mem ha hx))
  rwa [srad_scale ha.le, mul_zpow, zpow_neg, mul_smul,
    smul_inv_smul₀ (zpow_ne_zero _ ha.ne')] at h

lemma Note.scale [Neck.TateTheory] [Reps E R] (hf : Note p k f) (ha : 0 < a) :
    Note p k (fun x => f (a • x)) where
  lifts := hf.lifts.comp ((LiftsOn.const _).smul .id) (fun _ => scale_mem ha)
  hol _ hx := (hf.hol _ (scale_mem ha hx)).comp ((Hol.const _).smul .id) (scale_map_discAF ha)
  sta _ hx t := by beta_reduce; rw [← shiftT_scale]; exact hf.sta _ (scale_mem ha hx) _
  bounded := let ⟨_, h⟩ := hf.bounded; let ⟨_, hb⟩ := exists_price (a^k); ⟨_, h.scale ha hb⟩
  tone n := by
    obtain ⟨c,hc,he⟩ := hf.tone n
    refine ⟨fun z => a^k • c (K.log a + z), ?_, ?_⟩
    · exact (hc.comp ((Neck.Tate.const _).add .id) (fun _ hz => (Price.log a).add hz)).const_smul _
    intro r hr
    rw [← ktx_smul, mul_zero, smul_smul, he _ (mul_pos ha hr),
      K.log_mul ha.ne' hr.ne', mul_zpow, mul_smul, smul_comm]

lemma Tip.Chord.scale [Neck.TateTheory] {f : SS.Ten} (hf : Chord p k f) (ha : 0 < a) :
    Chord p k (fun x => f (a • x)) where
  toNote := hf.toNote.scale ha
  symm _ hx := hf.symm _ (scale_mem ha hx)
  even _ hx := by simpa [EvenAt, parity_scale] using hf.even _ (scale_mem ha hx)

namespace Tip
open Ext Filter
variable [ArcTheory]

omit [ArcTheory] in
private lemma dif_scale (f : KV 4 → E) (a : K) (x v : KV 4) :
    difZ (fun y => f (a • y)) x v = difZ f (a • x) (a • v) :=
  difZ_congr_line (.of_forall fun t => by rw [smul_add, smul_comm a t])

lemma D_scale (h : HolAt f (a • x)) (i) :
    Cal.D i (fun y => f (a • y)) x = a • Cal.D i f (a • x) :=
  (dif_scale ..).trans (h.difZ_dir_smul ..)

lemma DD_scale (h : HolAt f (a • x)) (i j) :
    Cal.D i (Cal.D j (fun y => f (a • y))) x = a^2 • Cal.D i (Cal.D j f) (a • x) := by
  let v : KV 4 := Pi.single j 1
  have he : (fun y => difZ f y (a • v)) =ᶠ[nhdsZ (a • x)] (fun y => a • difZ f y v) :=
    h.eventually.mono fun _ hy => hy.difZ_dir_smul ..
  change difZ (fun z => difZ _ z v) x _ = a^2 • difZ (fun z => difZ f z v) (a • x) _
  simp_rw [dif_scale]
  have hv := h.holAt_difZ_const v
  rw [dif_scale (fun y => difZ f y (a • v)), difZ_congr he, hv.difZ_const_smul, hv.difZ_dir_smul,
    smul_smul, ← sq]

variable {g h : SS.Ten}

lemma dm_scale (hg : HolAt g (a • x)) :
    EE.Spot.dm (fun y => g (a • y)) x = a • EE.Spot.dm g (a • x) := by
  ext i j k
  exact D_scale ((Cal.niceM_zoom.mpr hg) j k) i

lemma ddm_scale (hg : HolAt g (a • x)) :
    EE.Spot.ddm (fun y => g (a • y)) x = a^2 • EE.Spot.ddm g (a • x) := by
  ext i j k l
  exact DD_scale ((Cal.niceM_zoom.mpr hg) k l) i j

lemma linDensity_scale (Λ : K) (hg : HolAt g (a • x)) (hh : HolAt h (a • x)) :
    EE.Spot.linDensity (a^2 * Λ) (EE.Spot.vol (fun y => g (a • y))) (fun y => g (a • y))
      (fun y => h (a • y)) x =
      a^2 • EE.Spot.linDensity Λ (EE.Spot.vol g) g h (a • x) := by
  rw [EE.Spot.linDensity, EE.Spot.linDensity, dm_scale hg, dm_scale hh, ddm_scale hg, ddm_scale hh]
  simpa only [one_smul, one_mul, one_pow] using!
    EE.linDensity_rescale (ι := Fin 4) (one_mul (1 : K)) a 1 Λ _ _ _ _ _ _ _ _

lemma chop_scale (hh : HolAt h (a • x)) :
    chop level (fun y => h (a • y)) x = a^2 • chop level h (a • x) := by
  simpa only [chop, mul_zero] using! linDensity_scale (g := level) 0 (HolAt.const _) hh

end Tip

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
