module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Asset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Probe
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep

/-!
# Probe aperture and differentiation

Paper III RZ.n. In Col it suffices to know standard-band on values:
each standard mode has full unit-cost aperture along the probe.
This combines with a given mixed aperture, without losing any
rates; the modes of all differentiated fields are just the
derivatives of the modes.

We also collect basic aperture facts on label derivatives,
and real representatives of the probe coefficients.
Functions here are sections in offset coordinates.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR
open Set Analysis.AsymptoticField Filter
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

theorem Resolve.shrink [Params]
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {s : Screen} {I J : Set 𝓡} {Ω U : Set AsymptoticVector3}
    {f : Pt → E} (h : Resolve s I Ω f) (i : J ⊆ I) (w : U ⊆ Ω) :
    Resolve s J U f :=
  let sub : scope J U ⊆ scope I Ω := prod_mono i (prod_mono w Subset.rfl)
  let ⟨r, A, a⟩ := h.wide
  { reg := h.reg.mono sub
    wide := ⟨r, A, fun x hx => a x (sub hx)⟩
    quiet _ _ ht hp := h.quiet (i ht) (w hp)
    period x hx := h.period x (sub hx)
    near x hx := h.near x (sub hx) }

namespace Cache

abbrev Pt₀ := ℝ × (Fin 3 → ℝ) × (Index → ℝ)
fast_space 𝓡 (AsymptoticVector3 × Ang)
fast_space 𝓡 Pt
scoped instance (priority := high) : FiniteDimensional 𝓡 Pt := inferInstance
@[reducible] scoped instance (priority := high) : Model Pt (fun _ => Pt₀) := inferInstance
scoped instance (priority := high) : ModelVectorSpace Pt (fun _ => Pt₀) := inferInstance

end Cache

open scoped Cache

@[simp] theorem scope_all : scope univ univ = univ := by simp [scope]

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def knob : 𝓡 →L[𝓡] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (0, 0, Pi.single probe z)
    map_add' := fun x y => by simp [Pi.single_add]
    map_smul' := fun x y => by simp [← Pi.single_smul]
  }

theorem cycle_eq (x : Pt) (z : 𝓡) :
    cycle x z = knob z + x := by
  rw [add_comm]
  rcases x with ⟨a, b, c⟩
  change (a, b, c + Pi.single probe z) = (a, b, c) + (0, 0, Pi.single probe z)
  simp only [Prod.mk_add_mk, add_zero]

@[simp] theorem cycle_zero (x) : cycle x 0 = x := by simp [cycle_eq]

theorem cycle_cycle (x z w) : cycle (cycle x z) w = cycle x (z + w) := by
  simp only [cycle_eq, map_add]
  rw [← add_assoc, add_comm (knob w)]

variable {x : Pt} {f : Pt → E} {I : Set 𝓡} {Ω : Set AsymptoticVector3}

theorem cycle_mem (hx : x ∈ scope I Ω) (z) : cycle x z ∈ scope I Ω :=
  ⟨hx.1, hx.2.1, trivial⟩

theorem reg_cycle (h : RegularOn f (scope I Ω)) (B : Set 𝓡) :
    RegularOn (fun p => f (cycle p.1 p.2)) (scope I Ω ×ˢ B) := by
  refine h.comp ?_ fun _ hx => cycle_mem hx.1 _
  simp only [cycle_eq]
  exact (RegularOn.id.snd.clm knob).add RegularOn.id.fst

theorem regular_spin (h : RegularOn f (scope I Ω)) (hx : x ∈ scope I Ω) :
    Regular fun z => f (cycle x z) :=
  (reg_cycle h univ).holdLeft hx

theorem cds_cycle {z} (vs) :
    cds univ vs (fun y => f (cycle y z)) x = cds univ vs f (cycle x z) := by
  simp only [cycle_eq] at *
  exact cds_comp_add_left f (knob z) vs

theorem cjet_cycle {z P A} (h : JetBound P f (cycle x z) A) :
    JetBound P (fun y => f (cycle y z)) x A := by
  simp only [cycle_eq] at *
  exact JetBound.comp_affine (knob z) (.id 𝓡 Pt) h fun _ hv => hv

/-! ## The probe-muted field -/

variable [ModelVectorSpace E E₀]

theorem reg_mean (h : RegularOn f (scope I Ω)) (o : IsOpen (scope I Ω)) :
    RegularOn (mean f) (scope I Ω) :=
  RegularOn.intervalIntegral_const_open (reg_cycle h _) o

theorem cds_mean (h : RegularOn f (scope I Ω)) (o : IsOpen (scope I Ω))
    (hx : x ∈ scope I Ω) (vs) :
    cds univ vs (mean f) x = mean (cds univ vs f) x := by
  unfold mean
  rw [RegularOn.cds_intervalIntegral_const_open (f := fun x z => f (cycle x z)) (reg_cycle h _) o hx]
  exact intervalIntegral_congr fun z _ => cds_cycle _

theorem mean_const (h : ∀ z, f (cycle x z) = f x) : mean f x = f x := by
  simp [mean, h]

theorem mean_apply [FiniteDimensional 𝓡 E] {d : ℕ} {f : Pt → Fin d → E} (h : RegularOn f (scope I Ω))
    (hx : x ∈ scope I Ω) (i) :
    mean f x i = mean (fun y => f y i) x :=
  (intervalIntegral_clm ((regular_spin h hx).ni.mono (subset_univ _)) (.proj i)).symm

theorem mean_label_fees
    (o : IsOpen Ω) (h : RegularOn f (scope I Ω))
    {t p P A} (ht : t ∈ I) (hp : p ∈ Ω)
    (j : ∀ β, JetBound P (fun y => f (t, y, β)) p A) (β) :
    JetBound P (fun y => mean f (t, y, β)) p A := by
  simpa only [sub_zero, norm_one, one_mul] using!
    JetBound.ci (f := fun y z => f (cycle (t, y, β) z)) (a := 0) (b := 1)
      ((reg_cycle h _).comp
        (((RegularOn.const t).prod (RegularOn.id.fst.prod (.const β))).prod RegularOn.id.snd)
        (fun _ h => ⟨⟨ht, h.1, trivial⟩, h.2⟩)) o hp (fun z _ => j (β + Pi.single probe z))

end

/-! ## Mode projection -/

def song (m : 𝓡) (f : Pt → 𝓡) (x : Pt) : 𝓒 :=
  pcf 1 (fun z => (f (cycle x z) : 𝓒)) m

structure Voice (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → 𝓡) : Prop where
  open_scope : IsOpen (scope I Ω)
  reg : RegularOn f (scope I Ω)
  band (x) : x ∈ scope I Ω → StdBandR (fun z => f (cycle x z))

namespace Voice
variable {f : Pt → 𝓡} {x : Pt} {I : Set 𝓡} {Ω : Set AsymptoticVector3}

private theorem int_reg (h : Voice I Ω f) (m : 𝓡) :
    RegularOn (fun p => cchar 1 (-m) p.2 * (f (cycle p.1 p.2) : 𝓒)) (scope I Ω ×ˢ uIcc 0 1) :=
  .mul (.cchar _ (.const _) RegularOn.id.snd) (reg_cycle h.reg _).ofReal

theorem song_reg (h : Voice I Ω f) (m) : RegularOn (song m f) (scope I Ω) := by
  unfold song
  simp only [pcf, inv_one, one_smul]
  exact RegularOn.intervalIntegral_const_open (h.int_reg _) h.open_scope

theorem cds_song (h : Voice I Ω f) (m) (hx : x ∈ scope I Ω) (vs) :
    cds univ vs (song m f) x = song m (cds univ vs f) x := by
  simpa only [song, cds_cycle] using!
    RegularOn.cds_pcf_real (F := fun y z => f (cycle y z)) (reg_cycle h.reg _) h.open_scope hx vs m

theorem song_zero (h : Voice I Ω f) (hx : x ∈ scope I Ω) :
    song 0 f x = ((mean f x : 𝓡) : 𝓒) := by
  unfold song
  rw [pcf_zero, inv_one, one_smul]
  exact intervalIntegral_ofReal ((regular_spin h.reg hx).ni.mono (subset_univ _))

theorem song_cjet (h : Voice I Ω f) (hx : x ∈ scope I Ω) {P A}
    (j : ∀ z, JetBound P f (cycle x z) A) (m) :
    JetBound P (song m f) x A := by
  unfold song
  simp only [pcf, inv_one, one_smul]
  have a := JetBound.ci (f := fun x z => cchar 1 (-m) z * (f (cycle x z) : 𝓒))
    (P := P) (A := A) (h.int_reg _) h.open_scope hx
  rw [sub_zero, norm_one, one_mul] at a
  exact a fun z _ => by simpa using
    (JetBound.const (cchar 1 (-m) z)).mul (cjet_cycle (j z)).ofReal

theorem derive (h : Voice I Ω f) (vs) : Voice I Ω (cds univ vs f) where
  open_scope := h.open_scope
  reg := h.reg.cds_univ h.open_scope vs
  band x hx := by
    simpa only [cds_cycle] using!
      StdBandR.diffList (F := fun y z => f (cycle y z)) h.open_scope (reg_cycle h.reg _) h.band hx vs

theorem sing (h : Voice I Ω f) (hx : x ∈ scope I Ω) {m} (hm : m ∈ cInt) (z) :
    song m f (cycle x z) = cchar 1 m z * song m f x := by
  unfold song
  simp only [cycle_cycle]
  exact pcf_translate (h.band x hx).ni (h.band x hx).periodic hm z

/-! ## Full aperture -/

private theorem cjet_char (m : ℤ) (z) :
    JetBound {v | ‖v‖ ≤ 1} (cchar 1 m) z 1 := by
  let c := 2 * cpi * (m : 𝓡) / 1
  change JetBound _ (fun y => wave (c * y)) z _
  exact JetBound.comp_linear (c • ContinuousLinearMap.id 𝓡 𝓡) (cjet_wave _) (by
    intro v hv
    change ‖c * v‖ ≤ 1
    rw [norm_mul]
    refine ProductBound.le_one ?_ (norm_nonneg _) hv
    unfold c
    rw [div_one, norm_mul, norm_mul, norm_ofNat_col, norm_cpi, one_mul, one_mul]
    exact IsUltrametricDist.norm_intCast_le_one _ m)

private theorem unbundle {P A} {g : Pt → 𝓒} (r : RegularAt g x)
    (j : JetBound (P ×ˢ {v | ‖v‖ ≤ 1}) (fun w => g (cycle w.1 w.2)) (x, 0) A) :
    JetBound (sunny P) g x A := by
  let L := knob.comp (ContinuousLinearMap.snd 𝓡 Pt 𝓡) + ContinuousLinearMap.fst 𝓡 Pt 𝓡
  have s : SurjOn L (P ×ˢ {v | ‖v‖ ≤ 1}) (sunny P) := by
    rintro _ ⟨d, hd, z, hz, rfl⟩
    exact ⟨(d, z), ⟨hd, hz⟩, (cycle_eq d z).symm⟩
  have e : 0 + L (x, 0) = x := by
    change 0 + (knob 0 + x) = x
    simp
  refine JetBound.of_affine 0 L e r ?_ s
  simp only [cycle_eq] at j
  simp only [zero_add]
  exact j

theorem song_sunny (h : Voice I Ω f) (hx : x ∈ scope I Ω) {P A}
    (j : ∀ z, JetBound P f (cycle x z) A) (m : ℤ) :
    JetBound (sunny P) (song m f) x A := by
  have p := h.song_cjet hx j m
  refine unbundle p.reg ?_
  rw [← one_mul A]
  refine (JetBound.mul (.comp_linear (.snd ..) (cjet_char m _) fun _ hv => hv.2)
    (.comp_linear (.fst ..) p fun _ hv => hv.1)).congr ?_
  filter_upwards [(h.open_scope.prod isOpen_univ).mem_nhds
    (show (x, (0:𝓡)) ∈ scope I Ω ×ˢ univ from ⟨hx, trivial⟩)] with w hw
  exact h.sing hw.1 (by simp) _

theorem value (h : Voice I Ω f) (hx : x ∈ scope I Ω) {A}
    (b : ∀ m : ℤ, ‖song m f x‖ ≤ A) : ‖f x‖ ≤ A := by
  simpa using (h.band x hx).norm_le b 0

theorem cjet_sunny (h : Voice I Ω f) (hx : x ∈ scope I Ω) {P A}
    (j : ∀ z, JetBound P f (cycle x z) A) :
    JetBound (sunny P) f x A := by
  refine ⟨h.reg.regAt (h.open_scope.mem_nhds hx), fun vs hv =>
    (h.derive vs).value hx fun m => ?_⟩
  rw [← h.cds_song _ hx]
  exact (h.song_sunny hx j m).bound vs hv

theorem wide [Params] (h : Voice I Ω f) {s} (r : Rates s I Ω rough f) :
    Wide s I Ω f := by
  obtain ⟨r, A, j⟩ := r
  exact ⟨r, A, fun x hx => h.cjet_sunny hx fun z => j _ (cycle_mem hx z)⟩

/-- Difference from the untranslated field costs only the
nonconstant modes. -/
theorem difference (h : Voice I Ω f) (hx : x ∈ scope I Ω) {A}
    (b : ∀ m : ℤ, m ≠ 0 → ‖song m f x‖ ≤ A) :
    ‖mean f x - f x‖ ≤ A := by
  have p := h.band x hx
  have q := StdBand.const ((mean f x : 𝓡) : 𝓒)
  suffices e : ‖(((mean f x : 𝓡) : 𝓒) - (f (cycle x 0) : 𝓒))‖ ≤ A by
    rwa [cycle_zero, ← map_sub, norm_algebraMap'] at e
  refine (q.sub p).norm_le (fun m => ?_) 0
  rw [pcf_sub q.niOn p.niOn, pcf_const one_ne_zero _ (by simp)]
  change ‖_ - song m f x‖ ≤ A
  split
  · rename_i z
    rw [z, h.song_zero hx, sub_self, norm_zero]
    exact (norm_nonneg _).trans (b 1 one_ne_zero)
  · rename_i z
    rw [zero_sub, norm_neg]
    exact b m (fun e => z (Int.cast_eq_zero.mpr e))

end Voice

/-! ## Label derivative -/
variable {x : Pt} {I : Set 𝓡} {Ω : Set AsymptoticVector3}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section

theorem label_dirDerivWithin {f : Pt → E} (h : RegularAt f x) (v) :
    dirDerivWithin univ v (fun p => f (x.1, p, x.2.2)) x.2.1 = dirDerivWithin univ (0, v, 0) f x :=
  (h.holdLeft.dirDerivWithin_left v).trans (h.dirDerivWithin_right _)

def step (j : Fin 3) : Pt := (0, asymptoticUnitVec j, 0)

variable {f : Pt → AsymptoticVector3}

theorem labJac_apply (h : RegularAt f x) (i j) :
    labJac f x i j = dirDerivWithin univ (step j) (fun y => f y i) x := by
  unfold labJac
  rw [jacobianWithin_apply, label_dirDerivWithin h, h.cdr.dirDerivWithin_apply]
  rfl

theorem labJac_reg (h : RegularOn f (scope I Ω)) (o : IsOpen (scope I Ω)) :
    RegularOn (labJac f) (scope I Ω) := by
  exact RegularOn.of_entry fun i j =>
    ((h.apply i).cds_univ o [step j]).congr fun _ hx =>
      labJac_apply (h.regAt (o.mem_nhds hx)) i j

theorem mean_matrix {f : Pt → AsymptoticMatrix3} (h : RegularOn f (scope I Ω))
    (hx : x ∈ scope I Ω) (i j) :
    mean f x i j = mean (fun y => f y i j) x :=
  let h' : RegularOn (Y := Fin 3 → AsymptoticVector3) f (scope I Ω) := h
  (congrFun (mean_apply h' hx i) j).trans (mean_apply (h'.apply i) hx j)

theorem labJac_mean (h : RegularOn f (scope I Ω)) (o : IsOpen (scope I Ω))
    (hx : x ∈ scope I Ω) :
    labJac (mean f) x = mean (labJac f) x := by
  ext i j
  rw [mean_matrix (labJac_reg h o) hx, labJac, jacobianWithin_apply,
    label_dirDerivWithin ((reg_mean h o).regAt (o.mem_nhds hx))]
  change cds univ [step j] (mean f) x i = _
  rw [cds_mean h o hx, mean_apply (h.cds_univ o _) hx]
  refine intervalIntegral_congr fun z _ => ?_
  dsimp only
  rw [labJac, jacobianWithin_apply, label_dirDerivWithin (h.regAt (o.mem_nhds (cycle_mem hx z)))]
  rfl
end

/-! ## Quiet -/
variable [k : Params] {s : Screen}

section
variable {f : Pt → E}

theorem Hush.derive (hs : s.Ok) (o : IsOpen (scope I Ω))
    (q : Hush s I Ω f) (vs) : Hush s I Ω (cds univ vs f) := by
  intro t p ht hp a α β
  have hx : (t, p, β) ∈ scope I Ω := ⟨ht, hp, trivial⟩
  rw [show (t, p, α) = (t, p, β) + (0, 0, α-β) by simp]
  rw [← cds_comp_add_right]
  refine cds_congr_nhds ?_ vs
  filter_upwards [hs.hush_near o hx a]
  rintro ⟨_, _, _⟩ ⟨hy, b⟩
  simp only [Prod.mk_add_mk, add_zero]
  exact q hy.1 hy.2.1 b _ _

omit [Params] in
theorem Loop.derive (o : IsOpen (scope I Ω))
    (p : Loop I Ω f) (vs) : Loop I Ω (cds univ vs f) := by
  intro x hx i
  rw [← cds_comp_add_right]
  exact cds_congr_nhds (eventually_of_mem (o.mem_nhds hx) fun y hy => p y hy i) vs

end

/-! ## Cap radii -/

theorem Screen.Ok.phase_bound (hs : s.Ok) (p v : AsymptoticVector3) (i) :
    ‖s.phase p v i‖ ≤ bill 855 * ‖hor v‖ := by
  rw [Screen.phase, norm_mul]
  exact mul_le_mul (hs.freq i).2 ((norm_dotProduct_le ..).trans (by
    rw [hs.axis_big, one_mul])) (norm_nonneg _) (Real.exp_pos _).le

theorem in_sunny {r v : ℝ} {p : AsymptoticVector3} {d : Pt} (h : d ∈ air r v)
    (bounds : ∀ i, ‖d.2.2 i + s.phase p d.2.1 i‖ ≤
      if i = probe then 1 else (angular i)⁻¹) :
    d ∈ sunny (cap s r v p) := by
  let z := d.2.2 probe + s.phase p d.2.1 probe
  refine ⟨cycle d (-z), ⟨h.1, h.2.1, h.2.2, ?_⟩, z, by simpa using bounds probe,
    by rw [cycle_cycle, neg_add_cancel, cycle_zero]⟩
  intro i
  simp only [cycle, Pi.add_apply]
  by_cases e : i = probe
  · subst i
    rw [Pi.single_eq_same, add_right_comm]
    change ‖z + -z‖ ≤ _
    rw [add_neg_cancel, norm_zero]
    exact inv_nonneg.mpr (angular_pos _).le
  · rw [Pi.single_eq_of_ne e, add_zero]
    simpa [e] using bounds i

variable [Separated k]

theorem Screen.Ok.mem_cap (hs : s.Ok) {r v : ℝ} {p : AsymptoticVector3} {d : Pt}
    (time : ‖d.1‖ ≤ Real.exp (-r)) (width : ‖d.2‖ ≤ v⁻¹)
    (small : ‖d.2‖ ≤ (bill 877.01)⁻¹) : d ∈ cap s r v p := by
  have q : ‖d.2.1‖ ≤ ‖d.2‖ := le_max_left ..
  have a := norm_hor_le d.2.1
  refine ⟨time, (a.trans (q.trans small)).trans (by trop []),
    (norm_le_pi_norm _ _).trans (q.trans width), fun i => ?_⟩
  have cheap : angular i ≤ bill 877 := by
    unfold angular
    split
    · exact le_rfl
    split <;> trop []
  refine (IsUltrametricDist.norm_add_le_max ..).trans
    ((max_le ?_ ?_).trans ((inv_le_inv₀ (Real.exp_pos _) (angular_pos i)).mpr cheap))
  · exact (norm_le_pi_norm _ _).trans
      ((show ‖d.2.2‖ ≤ ‖d.2‖ from le_max_right ..).trans (small.trans (by trop [])))
  · exact (hs.phase_bound ..).trans
      ((mul_le_mul_of_nonneg_left (a.trans (q.trans small)) (Real.exp_pos _).le).trans (by trop []))

theorem Screen.Ok.cap_floor (hs : s.Ok) (r : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, {d | ‖d‖ ≤ δ} ⊆ cap s r v p := by
  refine ⟨min (Real.exp (-r)) (min v⁻¹ (bill 877.01)⁻¹), ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨Real.exp_pos _, inv_pos.mpr hv, by trop []⟩
  intro p d hd
  rw [mem_ofPred_eq] at hd
  have h := le_min_iff.mp hd
  have h₂ := le_min_iff.mp h.2
  have u : ‖d.1‖ ≤ ‖d‖ := le_max_left ..
  have v₂ : ‖d.2‖ ≤ ‖d‖ := le_max_right ..
  exact hs.mem_cap (u.trans h.1) (v₂.trans h₂.1) (v₂.trans h₂.2)

theorem Screen.Ok.spatial (hs : s.Ok) (r : ℝ) (p : AsymptoticVector3)
    {u : AsymptoticVector3} (hu : ‖u‖ ≤ (bill 875)⁻¹) :
    (0, u, 0) ∈ sunny (cap s r (bill 875) p) := by
  have h := (norm_hor_le _).trans hu
  refine in_sunny ⟨(norm_zero.trans_le (Real.exp_pos _).le), ?_, (norm_le_pi_norm _ _).trans hu⟩ ?_
  · exact h.trans (by trop [])
  intro i
  simp only [Pi.zero_apply, zero_add, angular]
  refine (hs.phase_bound _ _ _).trans ?_
  split
  · trop [h]
  · split <;> trop [h]

end PressureFeedback.VR

end

/-! ## Probe coefficient representatives -/

public noncomputable section

namespace PressureFeedback.ChamberPackets

open Analysis.AsymptoticField Set Filter
open scoped FastVector

variable [Scale] {N : RepresentativeSequence ℕ} {m : 𝓡}

lemma represents_pair (n : Represents (fun i => (N i : ℝ)) m) {L l} (z : Represents L (l:𝓡)) :
    Represents (fun i => cosine (N i) (L i)) (cre (cchar 1 m l)) ∧
    Represents (fun i => sine (N i) (L i)) (cim (cchar 1 m l)) := by
  rw [cchar, mul_comm 2 cpi, div_one]
  have h := ((represents_cpi.mul (Represents.natCast 2)).mul n).mul z
  exact ⟨h.ccos, h.csin⟩

lemma represents_coeff (U : RepresentativeSequence (World → ℝ))
    (Z : RepresentativeSequence World) (w : 𝓡 → 𝓡)
    (j : RepOn (fun i ξ => U i (probeShift ξ (Z i))) w univ)
    (cts : Ev i, Continuous (U i))
    (n : Represents (fun i => (N i : ℝ)) |m|) (o : Ev i, 0 < N i) :
    Represents (fun i => mode (N i) (U i) (Z i))
      (2 * cre (pcf 1 (fun ξ => (w ξ : 𝓒)) m)) := by
  have h := (regular_cchar 1 (-m)).ni.mul (show NearlyInternal w from ⟨_, j⟩).ofReal
  have e (l) : cre (cchar 1 (-m) l) = cre (cchar 1 |m| l) := by
    rcases le_total 0 m with a|a
    · rw [abs_of_nonneg a, ← star_cchar, cre_star]
    · rw [abs_of_nonpos a]
  have hu := h.mono (subset_univ (uIcc 0 1))
  rw [pcf, inv_one, one_smul, ← intervalIntegral_clm hu
    cre, ← smul_eq_mul, ← intervalIntegral_smul hu.cre]
  simp only [cre_mul, cre_ofReal, cim_ofReal, mul_zero, sub_zero, e, smul_eq_mul, ← mul_assoc]
  refine RepOn.intervalIntegral ?_ Represents.zero Represents.one (cts.mono fun i a =>
    ((kernel_cont _).smul (a.comp (probeShift_cont _))).continuousOn)
  intro L l _ z
  refine (((Represents.natCast 2).mul (represents_pair n z).1).mul (j trivial z)).congr
    (o.mono fun i a => ?_)
  dsimp only
  rw [probeKernel, ite_eq_right a.ne']
  rfl

lemma represents_coeff_zero (U : RepresentativeSequence (World → ℝ))
    (Z : RepresentativeSequence World) (w : 𝓡 → 𝓡)
    (j : RepOn (fun i ξ => U i (probeShift ξ (Z i))) w univ)
    (cts : Ev i, Continuous (U i)) :
    Represents (fun i => mode 0 (U i) (Z i))
      (cre (pcf 1 (fun ξ => (w ξ : 𝓒)) 0)) := by
  have h : NearlyInternal w := ⟨_, j⟩
  rw [pcf_zero, inv_one, one_smul, ← intervalIntegral_clm (h.ofReal.mono (subset_univ _)) cre]
  simp only [mode, probeKernel, ite_true, one_smul, cre_ofReal]
  exact RepOn.intervalIntegral (fun _ _ _ hx => j trivial hx) Represents.zero Represents.one
    (cts.mono fun _ h => (h.comp (probeShift_cont _)).continuousOn)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
