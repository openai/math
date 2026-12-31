module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Console
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Alias

/-!
# Low-background radiation test

The calculation for macrosmooth insertions, and saturation to retain
its accuracy for certain actual inputs. Here ε = tick; dust = ε^(3/2); e the frequency
exponent costing the smooth insertion (usually just below −1).

* Mesh of plane frequencies. `Setting.quadrature`: the mesh models
  spectral integrals, even on somewhat fast test functions (we'll
  need this later). `Setting.frozen`: the principal stress data on
  this mesh already cancel the gas plus variation (up to variation squared).
* Taylor and parity arguments for reading the detector on a wire:
  up to variation squared, use the local operator and vertex at
  the updated background. Up to ε², stress sees only principal
  values when given a `Parity` relation.
* Applying beam estimates. `Dry`: the smooth test, with clipping
  errors negligible. Thus get the needed defect and principal value
  comparison from Half. Sum the budgets on wires:
  `Dry.glitch_row`, `Dry.cancellation`.
* Saturation. `Promoter.run`: obtain tickets over the disk, with
  numerical `Green` tests at low insertions from the inlet and at
  stencil samples.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace First.Cov
open scoped Dominance StableAttractors.Price

open Torus Beam Gauge Filter Stat Roll MeasureTheory
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr slot_nonempty Root.matAxes

/-! ## Mesh of plane frequencies -/

section
variable [Trial]

/-- Mesh label: wire without polarization. -/
abbrev Chip := ClassId × (Beam.box seats)
def chip (i : Wire) : Chip := (i.1, i.2.1)

def spat (n : Z 3) : X 3 := tick • lat n

/-- Punctured (wavelength units) spatial frequency from patch frequency `spat`. -/
def pitch (x : X 4) (i : Chip) : X 3 := u (spot x x i.1) • spat i.2

/-- Density weight in patch frequency: the factor u is u^(-2) from the
density times u^3 from the Jacobian. -/
def weightAt (b j : Cell) (x : X 4) (c : ClassId) (η : X 3) : ℝ :=
  u (spot x x c) * patchAmp b j (pick x c) (spot x x c, η) ^ 2

/-- Chip weight to be used with dust² (mesh volume in patch frequency). -/
def amount (b j : Cell) (x : X 4) (i : Chip) : ℝ :=
  weightAt b j x i.1 (spat i.2)

/-- Patch amplitude on chip; call the chip active if this is nonzero. -/
def spark (b j : Cell) (x : X 4) (i : Chip) :=
  patchAmp b j (pick x i.1) (spot x x i.1, spat i.2)

/-- Real plane jet factor, using the principal data with insertion:
updated metric and amplitude including first variation. -/
def tuneJet (b j : Cell) (x : X 4) (i : Wire) (w : List (Fin 4)) : Mat 4 :=
  let g := b.g x + j.g x
  let k := Ray.cov g 0 (pitch x (chip i))
  let η := spat i.2.1
  (w.map k).prod • spark b j x (chip i) • frame g η i.2.2

/-- Complex plane jet prediction through order-two derivatives, without dust. -/
def tunePlane (b j : Cell) (x : X 4) (i : Wire) : Tay.Jt ℂ := fun a =>
  Complex.I ^ Tay.deg a * tuneJet b j x i a.1.word a.2.1 a.2.2

end

lemma spot_u_pos [Trial] {x y : X 4} (hy : y ≠ 0) (c : ClassId) : 0 < u (spot x y c) := by
  apply div_pos (len_pos.mpr _) (S_pos _)
  contrapose! hy
  rw [← lab_patch (pick x c) y, lab, show atPatch _ _ = spot x y c from rfl, hy, smul_zero]

/-- Contribution to density from one patch class. -/
def sliceAmp [Trial] (b j : Cell) (x : X 4) (c : ClassId) : X 3 → ℝ :=
  term (patchAmp b j (pick x c)) (pick x c) x

section
variable [Run]

/-! ### Budgets for many slots -/

section
variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
  {E : Type} [NormedAddCommGroup E] {f : ℋ (I → E)} {t : ℋ ℝ}

lemma budget_sum (h : ∀ i : ℋ I, N.g.Dom (f i) t) :
    N.g.Dom (∑ i, f i) (Fintype.card I * t) :=
  Dom.dhsum_card fun i _ => h i

lemma budget_class {f : ℋ (ClassId → E)}
    (h : ∀ i : ℋ ClassId, N.g.Dom (f i) t) : N.g.Dom (∑ i, f i) t := by
  have hc : N.Mag 0 (Fintype.card ClassId : ℋ ℝ) := by simpa [ClassId] using N_per
  dominance only [hc, budget_sum h]

variable (hc : N.Bd 3 (Fintype.card I : ℋ ℝ))
include hc

lemma dust_sum (h : ∀ i : ℋ I, N.g.Dom (f i) (dust ^ 2 * t)) :
    N.g.Dom (∑ i, f i) t :=
  (budget_sum h).trans (by dominance only [hc, dust_mag])

lemma dust_row (h : ∀ i : ℋ I, N.g.Dom (f i) (dust * t)) : Row f t := by
  have h₁ : N.g.Dom (rss f ^ 2) (t ^ 2) := by
    simp only [rss_sq]
    exact dust_sum hc fun i => by dominance only [h i]
  unfold Row
  dominance only [h₁]

end

/-! ### Density in the smooth setting -/

/-- Context: background, variation (smooth through every fixed order on a Run),
nonzero event. -/
structure Setting (e : ℝ) (b j : ℋ Cell) (x : ℋ (X 4)) : Prop where
  le : e ≤ -1
  bg : Background b
  var : Variation j 1 (freq ^ e)
  ne : Ev (x ≠ 0)

namespace Setting
variable {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
include h

lemma coast : InBank (b.g x + j.g x) := by
  refine (h.bg.climate.banked h.ne).perturb ?_ (show (-1 : ℝ) < 0 by norm_num) ?_
  · evt [h.bg.inputs.symm, Inputs.symm h.var, h.ne] with a c d
    exact fun i j => congrArg₂ (· + ·) (a _ d i j) (c _ d i j)
  · simp only [add_sub_cancel_left]
    dominance only [h.le, nfreq, (Inputs.metric h.var _ h.ne).val]

lemma amp_spec (i : ℋ ℤ) :
    (∀ p : ℋ Phase, N.g.Sym ⊤ (patchAmp b j i) p 1 1) ∧
    Ev (tsupport (patchAmp b j i) ⊆ {p | Path.scene spanR p}) := by
  have h₀ := background_focus h.bg i
  obtain ⟨ha, sa, -⟩ := h₀.amp_spec
  obtain ⟨hd, sd, -⟩ := h₀.damp_spec (variation_focus h.var i)
    (by dominance only []) ⟨0, by dominance only []⟩ ⟨e, by dominance only [nfreq]⟩
  constructor
  · intro p
    refine Sym.add ((ha p).mono ?_) ((hd p).mono ?_) <;> dominance only [w_unit p.1, h.le, nfreq]
  · evt [sa, sd, span_scene h₀.climate] with ha hd hs
    refine Set.Subset.trans ?_ (fun _ => hs _)
    exact (tsupport_add _ _).trans (Set.union_subset ha hd)

lemma amp_scene {i : ℋ ℤ} {p : ℋ Phase} (hp : Ev (p ∈ tsupport (patchAmp b j i))) :
    Ev (Path.scene spanR p) := by
  evt [(h.amp_spec i).2, hp] with s v
  exact s v

lemma density_sum :
    Ev (∀ ξ, density b j x ξ = ∑ c, sliceAmp b j x c ξ) := by
  have hm : Ev (∀ (i : ℤ) (p : Phase), patchAmp b j i p ≠ 0 → Large p.1) := by
    refine Ev.forall_iff.mpr fun i => Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
    exact (h.amp_scene (i := i) (hp.mono fun hp => subset_tsupport _ hp)).mono fun h => h.1.large
  evt [h.bg.density_eq h.var (by dominance only [nfreq, h.le]), mem_patches, hm, h.ne]
    with he hP hm hx
  intro ξ
  rw [he]
  apply sum_pick
  intro i hi
  apply hP x x (by constructor <;> linarith only [len_pos.mpr hx])
  let p := (atPatch i x, (u (atPatch i x))⁻¹ • ξ)
  apply hm i p
  contrapose! hi
  simp [term, show patchAmp b j i (_, _) = 0 from hi]

end Setting

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Quadrature and stress -/

/-- Integrand in patch frequencies when integrating against `sliceAmp`. -/
def swung [Trial] (b j : Cell) (x : X 4) (c : ClassId) (f : X 3 → F) (η : X 3) : F :=
  weightAt b j x c η • f (u (spot x x c) • η)

omit [Run] in
lemma integral_swung [Trial] (b j : Cell) {x : X 4} (hx : x ≠ 0) (c : ClassId)
    (f : X 3 → F) (hint : Integrable (swung b j x c f)) :
    Integrable (fun ξ => sliceAmp b j x c ξ • f ξ) ∧
    ∫ ξ, sliceAmp b j x c ξ • f ξ = ∫ η, swung b j x c f η := by
  let v := u (spot x x c)
  have hv : 0 < v := spot_u_pos hx c
  have he : (fun ξ => sliceAmp b j x c ξ • f ξ) =
      (fun ξ => (v⁻¹ ^ 3) • swung b j x c f (v⁻¹ • ξ)) := by
    ext1 ξ
    unfold swung
    rw [show u _ = v from rfl, smul_inv_smul₀ hv.ne', smul_smul]
    congr 1
    change (_ / v)^2 = _ * (v * _)
    field_simp
    rfl
  rw [he]
  refine ⟨(hint.comp_smul (inv_pos.mpr hv).ne').smul (v⁻¹ ^ 3), ?_⟩
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity)]
  have hr : Module.finrank ℝ (X 3) = 3 := by simp [X]
  rw [hr, smul_inv_smul₀ (by positivity)]

/-- Patch-frequency estimates: support band; differentiating costs
exponent l (below 1 in application, so Poisson error negligible). -/
structure GridSym (l q : ℝ) (g : ℋ (X 3 → F)) : Prop where
  supp : Ev (tsupport g ⊆ band spanR)
  sym : ∀ η : ℋ (X 3), Ev (η ∈ tsupport g) →
    N.g.Sym ⊤ g η (fun _ => N.val ^ l) (N.val ^ q)

omit [Run] in
lemma phase_slot {A B : Type} [Zero A] [Zero B] {f : Phase → A} {g : X 3 → B}
    {z : X 4} {ξ : X 3} (h : ξ ∈ tsupport g) (he : ∀ y, f (z, y) = 0 → g y = 0) :
    (z, ξ) ∈ tsupport f :=
  tsupport_comp_subset_preimage _ (continuous_const.prodMk continuous_id)
    (a := ξ) (closure_mono (fun y => mt (he y)) h)

lemma Setting.grid {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
    (c : ℋ ClassId) {l q : ℝ} {f : ℋ (X 3 → F)} (hl : 0 ≤ l)
    (hf : ∀ ξ : ℋ (X 3), N.Mag 0 ξ → N.g.Sym ⊤ f ξ (fun _ => N.val ^ l) (N.val ^ q)) :
    GridSym l q (swung b j x c f) := by
  have ha (v : ℋ (X 3)) (hv : Ev (v ∈ tsupport (swung b j x c f))) :
      Ev (Path.scene spanR (spot x x c, v)) := by
    apply h.amp_scene (i := pick x c)
    evt [hv] with hv
    refine phase_slot hv fun y he => ?_
    simp [swung, weightAt, he]
  constructor
  · exact Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => (ha v hv).mono And.right
  intro v hv
  have hp := sail.active_scene (ha v hv)
  have hu : N.Mag 0 (u (spot x x c)) := u_mag hp.large
  have hh : N.Mag 0 v := hp.hard
  have hm : N.Mag 0 (u (spot x x c) • v) := by dominance only [hu, hh]
  have hg : N.g.Sym ⊤ (fun y => f (u (spot x x c) • y)) v (fun _ => N.val ^ l) (N.val ^ q) :=
    thenSym (fits_dilation (ContinuousLinearMap.id _ _) (by dominance only [hu]) _ _) (hf _ hm)
  have hr : N.g.Sym ⊤ (fun y => patchAmp b j (pick x c) (spot x x c, y)) v 1 1 :=
    thenSym (fits_pair (Fits.const _) Fits.id) ((h.amp_spec _).1 _)
  have hw : N.g.Sym ⊤ (weightAt b j x c) v 1 1 :=
    mulUnit (Sym.const (by dominance only [hu])) ((hr.pow 2).mono (by dominance only []))
  have hw' : N.g.Sym ⊤ _ v (fun _ => N.val ^ l) 1 :=
    hw.cost fun i => by simp only [Pi.one_apply]; dominance only [hl]
  exact (hw'.smul hg).mono (by dominance only [])

namespace GridSym
variable {l q : ℝ} {g : ℋ (X 3 → F)} (h : GridSym l q g)
include h

lemma supp' : Ev (tsupport g ⊆ Metric.closedBall 0 spanR) := by
  evt [h.supp] with s
  intro y hy
  simpa only [Metric.mem_closedBall, dist_zero_right] using (norm_le_len y).trans (s hy).2

lemma compact : Ev (HasCompactSupport g) :=
  h.supp'.mono fun h => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h

lemma integral : Ev (Integrable g) := by
  have hc : Ev (∀ x, ContinuousAt g x) := Ev.forall_iff.mpr fun x =>
    ((Sym.of_tsupport (h.sym x)).uc 0 le_top).mono fun h => h.continuousAt
  evt [hc, h.compact] with hc hs
  exact (continuous_iff_continuousAt.mpr hc).integrable_of_hasCompactSupport hs

lemma vol : N.Modt (volume.real (tsupport g)) := by
  have hv := slow_volume (K := N) sail.pos (by dominance only [sail.bd]) h.supp'
  exact ⟨0, by dominance only [hv]⟩

end GridSym

end

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Finite Poisson sum on our slot lattice (without mesh-volume factor). -/
def lattice [Trial] (b : X 3 → F) (h : X 3) : F :=
  ∑ j : Beam.box seats, wave (-lat j) h • b (spat j)

omit [Run] in
lemma dust_sq [Trial] : dust ^ 2 * freq ^ 3 = 1 := by
  rw [dust, ← Real.rpow_mul_natCast freq_pos.le, ← Real.rpow_natCast, ← Real.rpow_add freq_pos]
  norm_num

section
omit [Run]

private def dipole (v x : X 3) : ℝ := v ⬝ᵥ x

private lemma dipole_uc (v x : ℋ (X 3)) : UCAt ⊤ (dipole v) x :=
  fun _ _ => Ev.all (dotProductBilin ℝ ℝ v).toContinuousLinearMap.contDiff.contDiffAt

private lemma dipole_grd (v : X 3) : SP.grd (dipole v) = (fun _ => v) := by
  ext x i
  change fderiv ℝ (dotProductBilin ℝ ℝ v).toContinuousLinearMap _ _ = _
  rw [ContinuousLinearMap.fderiv]
  change v ⬝ᵥ Pi.single i 1 = _
  simp

end

variable [FiniteDimensional ℂ F]

lemma seats_cover : Ev (10 * spanR * freq ≤ (seats : ℝ)) := by
  evt [sail.pos] with r
  have h := freq_pos
  exact le_trans (by price) (Nat.le_ceil (20 * spanR * freq))

/-- No significant aliasing within radius 6 (staying away from the period 2π).
Support allows truncation to our slot lattice. -/
private lemma GridSym.poisson {l q : ℝ} {b : ℋ (X 3 → F)} (hb : GridSym l q b) (hl : l < 1)
    {h : ℋ (X 3)} (hr : Ev (‖h‖ ≤ 6)) :
    N.Negl (lattice b h - freq^3 • SP.osc (dipole (freq • -h)) b) := by
  refine (SP.negl_alias (φ := dipole (-h)) (Ev.all freq_pos)
    (by dominance only [nfreq]) (by dominance only []) hl
    hb.compact hb.vol ⟨q, by dominance only []⟩ hb.sym (by
      simp only [dipole_grd, norm_neg]
      exact fun _ _ => ⟨dipole_uc _ _, Sym.const (by dominance only [hr]), hr⟩)).congr ?_
  evt [hb.supp', seats_cover] with hb hs
  have hp := freq_pos
  have he : (fun x => freq * dipole (-h) x) = (dipole (freq • -h) : X 3 → ℝ) := by
    ext; simp [dipole]
  have hw (k : Z 3) : SP.cis (freq * dipole (-h) (freq⁻¹ • lat k)) = wave (-lat k) h := by
    simp [SP.cis, dipole, wave, hp.ne', dotProduct_comm h]
  rw [he]
  simp_rw [hw]
  rw [tsum_eq_sum (s := Beam.box seats), ← Finset.sum_attach]
  · rfl
  intro k hk
  change _ • b (spat k) = _
  apply smul_eq_zero_of_right
  contrapose! hk
  have hm := hb (subset_tsupport _ hk)
  rw [Metric.mem_closedBall, dist_zero_right, spat, tick, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_lat] at hm
  exact (memCube _ _).mpr (le_trans (by price) hs)

/-- Decay away from a wavelength-scale neighborhood of zero.
Used for pickup commutation with a rough activation. -/
lemma lattice_decay {h : ℋ (X 3)} (hr : Ev (‖h‖ ≤ 6)) (hf : ¬ N.Bd (-1) h)
    {q : ℝ} {b : ℋ (X 3 → F)} (hb : GridSym 0 q b) : N.Negl (lattice b h) := by
  have hm : N.Modt (N.val ^ q) := ⟨q, by dominance only []⟩
  have ht := hb.poisson zero_lt_one hr
  have hs := SP.negl_osc_iso (φ := dipole (freq • -h))
    (by dominance only []) hb.compact hb.vol hm hb.sym (by
      simp only [dipole_grd]
      exact fun _ _ => ⟨dipole_uc _ _, Sym.const (by dominance only [])⟩)
    (by simp only [dipole_grd]; intro _ _ x; apply hf; dominance only [x, nfreq])
  intro e
  have hs' : N.Bd e (freq ^ 3 • SP.osc (dipole (freq • -h)) b) := by
    dominance only [nfreq, hs (e-3)]
  simpa only [sub_add_cancel] using (ht e).add hs'

lemma GridSym.cube {l q : ℝ} {g : ℋ (X 3 → F)} (h : GridSym l q g) (hl : l < 1) :
    N.Negl ((∑ k : Beam.box seats, dust ^ 2 • g (spat k)) - ∫ η, g η) := by
  have h₀ := h.poisson hl (h := 0) (.all (by norm_num))
  intro e
  have hs : N.Bd e (dust ^ 2 • (lattice g 0 - freq^3 • SP.osc (dipole (freq • -0)) g)) := by
    dominance only [h₀ e, dust_mag]
  apply hs.congr
  evt []
  rw [smul_sub, smul_smul, dust_sq, one_smul, ← Finset.smul_sum]
  simp only [lattice, wave, dotProduct_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul, SP.osc, SP.cis, dipole, neg_zero, smul_zero, zero_dotProduct]

namespace Setting
variable {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
include h

/-- Our mesh sum against a test, with chip weights, recovers integration
against density to negligible error. Allows tests of polynomial cost and
nonnegative rate exponent l below 1. Need these hypotheses only in
the hard range. -/
lemma quadrature {l q : ℝ} {f : ℋ (X 3 → F)} (h₀ : 0 ≤ l) (hl : l < 1)
    (hf : ∀ ξ : ℋ (X 3), N.Mag 0 ξ → N.g.Sym ⊤ f ξ (fun _ => N.val ^ l) (N.val ^ q)) :
    Ev (Integrable (fun ξ => density b j x ξ • f ξ)) ∧
    N.Negl ((∑ i, dust ^ 2 • amount b j x i • f (pitch x i))
      - ∫ ξ, density b j x ξ • f ξ) := by
  have hi : Ev (∀ c, Integrable (swung b j x c f)) :=
    Ev.forall_dep.mpr fun c => (h.grid c h₀ hf).integral
  constructor
  · evt [hi, h.density_sum, h.ne] with hi hd hx
    simp only [hd, Finset.sum_smul]
    exact integrable_finsetSum _ fun i _ => (integral_swung _ _ hx _ _ (hi i)).1
  have hn : N.Negl (∑ c, ((∑ k : Beam.box seats, dust^2 • swung b j x c f (spat k))
      - ∫ η, swung b j x c f η)) :=
    fun p => Scale.bd_iff_dom.mpr (budget_class fun c => ((h.grid c h₀ hf).cube hl p).dom)
  refine hn.congr ?_
  evt [hi, h.density_sum, h.ne] with hi hd hx
  rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp only [hd, Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => (integral_swung _ _ hx _ _ (hi i)).1]
  simp only [fun i => (integral_swung _ _ hx _ _ (hi i)).2]
  rfl

end Setting

lemma kernel_sym {g : ℋ (Mat 4)} {ξ : ℋ (X 3)} (h : Path.Spot g ξ) :
    N.g.Sym ⊤ (Red.kernel g) ξ 1 1 := by
  have hv : N.g.Sym ⊤ (Ray.vel g 0) ξ 1 1 :=
    (thenSym (fits_pair (Fits.const g) Fits.id) h.vel_sym :)
  apply Sym.pi; intro i; apply Sym.pi; intro j
  refine ((mulUnit (hv.apply i) (hv.apply j)).div (hv.apply 0) ?_ ?_).mono (by dominance only [])
  all_goals dominance only [h.vlo]

def injectMX : Mat 4 →L[ℝ] Tay.MX ℂ := (Tay.cx_linear.mk' _).toContinuousLinearMap

omit [Run] in
lemma down_injectMX (a : Mat 4) : down (injectMX a) = a := rfl

/-- Thus testing against the stress kernel here recovers gas and its
variation, up to variation squared (moment lemma from Roll). -/
lemma Setting.stress {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
    {a : ℋ Red.Anchor} (ha : Red.Banked a b) :
    N.Bd (2 * e) (
      (∑ i, dust^2 • amount b j x i • Red.kernel (b.g x + j.g x) (pitch x i))
      - (Red.G b x + Red.dG b j x)) := by
  obtain ⟨hi, hq⟩ := h.quadrature (l := 0) (q := 0)
    (f := fun ξ => injectMX (Red.kernel (b.g x + j.g x) ξ)) le_rfl zero_lt_one (fun _ hξ => by
      simp only [Real.rpow_zero]
      exact (kernel_sym ⟨h.coast, hξ⟩).clm injectMX)
  have hc := (hq (2 * e)).dom.clm down
  have hm := h.bg.moment ha h.var (e := e) (by dominance only [nfreq]) (by linarith only [h.le]) h.ne
  have hh := hc.add (hm.trans (by dominance only [nfreq]))
  apply Scale.bd_iff_dom.mpr
  refine hh.congr ?_
  evt [hi] with hi
  rw [map_sub, map_sum, ← down.integral_comp_comm hi]
  simp only [map_smul, down_injectMX]
  abel

end

/-! ### Principal TT identity on each chip -/

open Tay

lemma mixQ_zero {R : Type} [RCLike R] (g : Jt ℝ) (a b : Jt R) :
    mixQ g 0 a b = quad g a b := by
  have h : cub g (0 : Jt R) a b = 0 := (cub_linear₁ _ _ _).map_zero
  rw [mixQ, cxj_linear.map_zero, h, smul_zero, add_zero]

lemma mirror_plane (k : X 4) (a : Mat 4) :
    conj ∘ plane k (cx a) = plane (-k) (cx a) := by
  rw [← neg_one_smul ℝ k]
  ext1 i
  rw [Function.comp_apply, plane, plane, expo_smul]
  simp [Tay.scale, expo, cx, Complex.real_smul]
  ring

lemma watt_plane {g : Mat 4} (hg : g.IsMetric) (k : X 4) (a : Mat 4) :
    watt (Tay.base g) 0 (plane k (cx a)) = (2 : ℝ) • qsym g k a (-k) a := by
  rw [watt, mirror_plane, mixQ_zero, quad_plane hg, qsym_cx]
  rfl

def purePlane (g : Mat 4) (ξ : X 3) (a : Polar) : Jt ℂ :=
  plane (Ray.cov g 0 ξ) (cx (Root.pol g (Ray.cov g 0 ξ) a))

lemma pure_stress {g : Mat 4} (hg : Temporal g) {ξ : X 3} (hξ : ξ ≠ 0) :
    ∑ a, watt (Tay.base g) 0 (purePlane g ξ a) = -(fluxwt g ξ • Red.kernel g ξ) := by
  have hv := Path.Venue.mk hg hξ
  have hc := hv.null
  have hn := hv.vp.ne'
  simp only [purePlane, watt_plane hg.lorentz.isMetric,
    fun a => hc.qsym_null (Root.polar_spec.kernel hc a)]
  ext i j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, fluxwt, Red.kernel]
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Root.polar_spec.two hc, ← Ray.vel]
  field_simp
  ring

lemma flux_dilate (g : Mat 4) {r : ℝ} (hr : 0 ≤ r) (η : X 3) :
    fluxwt g (r • η) = r * fluxwt g η := by
  rw [fluxwt, Ray.vel_dil_null _ hr, fluxwt, Pi.smul_apply, smul_eq_mul]
  ring

section
variable [Trial]

/-- Tune amplitude relative to pure plane. -/
def volty (b j : Cell) (x : X 4) (i : Chip) :=
  spark b j x i * (Real.sqrt (fluxwt (b.g x + j.g x) (spat i.2)))⁻¹

lemma tuneJet_eq (b j : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) (w : List (Fin 4)) :
    tuneJet b j x i w =
    let g := b.g x + j.g x
    let k := Ray.cov g 0 (pitch x (chip i))
    volty b j x (chip i) • (w.map k).prod • Root.pol g k i.2.2 := by
  have hp := spot_u_pos (x := x) hx i.1
  simp only [tuneJet, pitch, chip, Ray.cov_dil_null _ hp.le, Root.polar_spec.homo _ _ hp.ne',
    frame, volty, Pi.smul_apply]
  rw [← mul_smul, ← mul_smul, ← mul_smul]
  congr 1
  ring

lemma tunePlane_eq (b j : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) :
    tunePlane b j x i =
      volty b j x (chip i) • purePlane (b.g x + j.g x) (pitch x (chip i)) i.2.2 := by
  ext1 a
  simp [tunePlane, tuneJet_eq b j hx, purePlane, plane, expo, cx, Complex.real_smul]
  ring

def tapWire (i : Chip) (a : Polar) : Wire := (i.1, i.2, a)

lemma sum_tapWire {E : Type} [AddCommMonoid E] (f : Wire → E) :
    ∑ i, f i = ∑ i, ∑ a, f (tapWire i a) := by
  simp only [Fintype.sum_prod_type]
  rfl

/-- Good conditions for the frozen TT calculation. -/
structure Gleam (b j : Cell) (x : X 4) : Prop where
  ne : x ≠ 0
  temporal : Temporal (b.g x + j.g x)
  hard (i : Chip) : spark b j x i ≠ 0 → pitch x i ≠ 0

namespace Gleam
variable {b j : Cell} {x : X 4} (h : Gleam b j x)
include h

lemma amount_eq (i : Chip) :
    amount b j x i = volty b j x i ^ 2 * fluxwt (b.g x + j.g x) (pitch x i) := by
  change _ * spark b j x i ^ 2 = _
  by_cases hs : spark b j x i = 0
  · simp [volty, hs]
  have hi : spat i.2 ≠ 0 := right_ne_zero_of_smul (h.hard i hs)
  have hf := (Path.Venue.mk h.temporal hi).fw
  rw [volty, mul_pow, inv_pow, Real.sq_sqrt hf.le, pitch, flux_dilate _ (spot_u_pos h.ne _).le]
  field_simp

lemma watt_chip (i : Chip) :
    ∑ a, watt (Tay.base (b.g x + j.g x)) 0 (tunePlane b j x (tapWire i a))
      = -(amount b j x i • Red.kernel (b.g x + j.g x) (pitch x i)) := by
  simp only [tunePlane_eq b j h.ne, watt_smul, tapWire, chip]
  rw [h.amount_eq, ← Finset.smul_sum]
  by_cases hs : spark b j x i = 0
  · simp [volty, hs]
  rw [pure_stress h.temporal (h.hard i hs), smul_neg, smul_smul]

end Gleam

/-- Frozen TT stress: principal waves, vertex at constant metric.
After summing over polarizations we get the negative stress mesh sum. -/
def frozenWatt (b j : Cell) (x : X 4) :=
  ∑ i, dust ^ 2 • watt (Tay.base (b.g x + j.g x)) 0 (tunePlane b j x i)

lemma Gleam.frozen_eq {b j : Cell} {x : X 4} (h : Gleam b j x) :
    frozenWatt b j x =
    -(∑ i, dust^2 • amount b j x i • Red.kernel (b.g x + j.g x) (pitch x i)) := by
  rw [frozenWatt, sum_tapWire, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, h.watt_chip, smul_neg]

lemma chip_nonempty : Nonempty Chip :=
  ⟨chip (Classical.ofNonempty : Wire)⟩

end

attribute [local instance] chip_nonempty

section
variable [Run]

namespace Setting
variable {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
include h

lemma spark_air (i : ℋ Chip) (hi : Ev (spark b j x i ≠ 0)) :
    Path.Active (spot x x i.1, spat i.2) :=
  sail.active_scene (h.amp_scene (i := pick x i.1) (hi.mono fun hv => subset_tsupport _ hv))

lemma pitch_mag (i : ℋ Chip) (hi : Ev (spark b j x i ≠ 0)) :
    N.Mag 0 (pitch x i) := by
  have ha := h.spark_air i hi
  have h₁ : N.Mag 0 (spat i.2) := ha.hard
  have h₂ : N.Mag 0 (u (spot x x i.1)) := u_mag ha.large
  unfold pitch
  dominance only [h₁, h₂]

lemma gleam : Ev (Gleam b j x) := by
  have hh : Ev (∀ i, spark b j x i ≠ 0 → pitch x i ≠ 0) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => by dominance only [h.pitch_mag i hi]
  evt [h.ne, h.coast.temporal, hh] with hn ht hh
  exact ⟨hn, ht, hh⟩

/-- Principal stress models minus (gas plus variation). -/
lemma frozen {a : ℋ Red.Anchor} (ha : Red.Banked a b) :
    N.Bd (2 * e) (frozenWatt b j x + (Red.G b x + Red.dG b j x)) := by
  refine (h.stress ha).neg.congr ?_
  evt [h.gleam] with hg
  rw [hg.frozen_eq]
  abel

lemma tune_jet (i : ℋ Wire) (w : List (Fin 4)) :
    N.g.Dom (tuneJet b j x i w) 1 := by
  by_cases hi : Ev (spark b j x (chip i) ≠ 0)
  · have hp := (Path.Spot.mk h.coast (h.pitch_mag _ hi)).cov_sym.val
    have hh : N.Mag 0 (spat i.2.1) := (h.spark_air _ hi).hard
    have hf := (Path.Spot.mk h.coast hh).frame_sym.val
    have hm : N.g.Dom (frame (b.g x + j.g x) (spat i.2.1) i.2.2) 1 := hf.entry i.2.2
    have hs := ((h.amp_spec (pick x i.1)).1 (spot x x i.1, spat i.2.1)).val
    have hk : N.g.Dom (w.map (Ray.cov (b.g x + j.g x) 0 (pitch x (chip i)))).prod 1 := by
      simpa using Dom.list_prod w (fun j _ => hp.entry j)
    exact (hk.smul (hs.smul hm)).trans (by dominance only [])
  · have he : Ev (tuneJet b j x i w = 0) := by
      evt [Ev.not_iff.mpr hi] with hi
      simp [tuneJet, not_not.mp hi]
    dominance only [he]

end Setting
end

/-! ## Detector comparisons

`Chord`: conditions on metric jets. First the Taylor argument for
`sharp` (defect vertex without mass) and `watt` (paired stress):
up to variation squared we can move to the updated metric (retaining
the original gauge reference). Then parity comparison sends the latter
to principal stress. End with jet costs for applying in `Setting`. -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.entry₂ {G : Gauge} {s : ℋ ℝ} {E : Type} [SeminormedAddCommGroup E]
    {ι κ : Type} [Fintype ι] [Fintype κ] {x : ℋ (ι → κ → E)} (h : G.Dom x s)
    (i : ℋ ι) (j : ℋ κ) : G.Dom (x i j) s :=
  (h.entry i).entry j

lemma taylor₂ {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {x v : ℋ E} {s : ℋ ℝ} (hv : G.Dom v s) {f : ℋ (E → F)}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → G.Sym ⊤ f (x+t • v) 1 1) :
    G.Dom (f (x+v) - f x - fderiv ℝ f x v) (s^2) := by
  have h := taylor_step (x := x) (f := f) (k := ⊤) (c := 1) (m := ⊤)
    1 (Drift.const x) (Sym.const hv) (Drift.const v) (fun t ht => by simpa using hf t ht)
  simpa only [tape_evalAt_one, ← sub_sub] using h.val

variable [Run]

/-- Jet upper and determinant lower cost. -/
structure Chord (g : ℋ (Jt ℝ)) : Prop where
  bd : N.g.Dom g 1
  det : N.g.Dom (1 : ℋ ℝ) (met g).det

namespace Chord
variable {g : ℋ (Jt ℝ)} (h : Chord g)
include h

lemma valid : Ev ((met g).det ≠ 0) := by dominance only [h.det]

lemma l_sym {g₀ : ℋ (Jt ℝ)} (h₀ : Chord g₀) (i : Tay.Slot) :
    N.g.Sym ⊤ (fun y => l g₀ y i) g 1 1 :=
  (thenSym (g := Function.uncurry l) (f := fun y => (g₀, y))
    (fits_pair (Fits.const _) Fits.id) (l_est h₀.bd h₀.det h.bd h.det)).apply i

lemma q_sym (i j : Tay.Slot) : N.g.Sym ⊤ (fun y => Tay.q y i j) g 1 1 :=
  ((q_est h.bd h.det).apply i).apply j

lemma t_sym (i j k : Tay.Slot) : N.g.Sym ⊤ (fun y => t y i j k) g 1 1 :=
  (((t_est h.bd h.det).apply i).apply j).apply k

lemma lin_sym {g₀ : ℋ (Jt ℝ)} (h₀ : Chord g₀)
    {a : ℋ (Jt ℂ)} (ha : N.g.Dom a 1) :
    N.g.Sym ⊤ (fun y => lin g₀ y a) g 1 1 := by
  unfold lin
  apply Sym.sum
  intro i _
  have ht := (h.l_sym h₀ i).clm injectMX
  exact ((Sym.const (ha.entry i)).smul ht).mono (by dominance only [])

lemma quad_sym {a b : ℋ (Jt ℂ)} (ha : N.g.Dom a 1) (hb : N.g.Dom b 1) :
    N.g.Sym ⊤ (fun y => quad y a b) g 1 1 := by
  unfold quad
  apply Sym.sum
  intro i _
  apply Sym.sum
  intro j _
  have ht := (h.q_sym i j).clm injectMX
  exact ((Sym.const ((ha.entry i).mul (hb.entry j))).smul ht).mono (by dominance only [])

lemma cub_small {a b : ℋ (Jt ℝ)} {c : ℋ (Jt ℂ)} {s : ℋ ℝ}
    (ha : N.g.Dom a s) (hb : N.g.Dom b s) (hc : N.g.Dom c 1) :
    N.g.Dom (cub g (cxj a) (cxj b) c) (s ^ 2) := by
  unfold cub
  apply Dom.sum
  intro i _
  apply Dom.sum
  intro k _
  apply Dom.sum
  intro j _
  have ht := (h.t_sym i k j).val.clm injectMX
  have hs := ((ha.entry i).clm Complex.ofRealCLM).mul ((hb.entry k).clm Complex.ofRealCLM)
  exact ((hs.mul (hc.entry j)).smul ht).trans (by dominance only [])

variable {w : ℋ (Jt ℝ)} {s : ℋ ℝ}
  (hw : N.g.Dom w s)
  (hs : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → Chord (g + t • w))
include hw hs

lemma sharp_accuracy {a : ℋ (Jt ℂ)} (ha : N.g.Dom a 1) :
    N.g.Dom (sharp g w a - lin g (g+w) a) (s ^ 2) := by
  have hd := taylor₂ hw (f := fun y => lin g y a)
    (fun t ht => (hs t ht).lin_sym h ha)
  have hc : N.g.Dom ((3 : ℝ) • cub g (cxj w) (cxj w) a) (s ^ 2) := by
    dominance only [h.cub_small hw hw ha]
  refine (hc.sub hd).congr ?_
  evt [h.valid] with hg
  rw [fderiv_lin hg, sharp]
  abel

lemma mix_accuracy {a b : ℋ (Jt ℂ)} (ha : N.g.Dom a 1) (hb : N.g.Dom b 1) :
    N.g.Dom (mixQ g w a b - quad (g+w) a b) (s ^ 2) := by
  have hd := taylor₂ hw (f := fun y => quad y a b)
    (fun t ht => (hs t ht).quad_sym ha hb)
  refine hd.neg.congr ?_
  evt [h.valid] with hg
  rw [fderiv_quad hg, mixQ]
  abel

lemma watt_accuracy {a : ℋ (Jt ℂ)} (ha : N.g.Dom a 1) :
    N.g.Dom (watt g w a - watt (g+w) 0 a) (s ^ 2) := by
  have hb : N.g.Dom (conj ∘ a) 1 :=
    Dom.pi fun i => (ha.entry i).clm Complex.conjCLE.toContinuousLinearMap
  have hd := (h.mix_accuracy hw hs ha hb).clm down
  unfold watt
  simp only [mixQ_zero, ← smul_sub, ← map_sub]
  exact ((show N.g.Dom (2 : ℋ ℝ) 1 by dominance only []).smul hd).trans (by dominance only [])

end Chord

/-! ### Parity pairing

After removing the phases, principal jet entries alternate real/imaginary
by grade; their first-order-in-ε corrections have the opposite parity. -/

def reverseC (n : ℕ) (z : ℂ) := (-1 : ℂ)^n * conj z

omit [Run] in
lemma reverseC_mul (m n : ℕ) (z w : ℂ) :
    reverseC (m+n) (z*w) = reverseC m z * reverseC n w := by
  simp only [reverseC, pow_add, map_mul]
  ring

/-- Approximation of a grade-`n` scalar by a principal value. Error `≲ ε`, but
after projecting onto the expected parity (real if even, imaginary if odd)
it agrees to `≲ ε²`. Multiplicative: a convenient way to organize the entire
cancellation, giving `ε` itself grade 1 and principal value 0. -/
structure Parity (n : ℕ) (z z₀ : ℋ ℂ) : Prop where
  pure : N.g.Dom z₀ 1
  lead : N.g.Dom (z - z₀) tick
  fine : N.g.Dom (z + reverseC n z - 2 * z₀) (tick ^ 2)

namespace Parity
variable {m n : ℕ} {z z₀ w w₀ : ℋ ℂ}

lemma cong (h : Parity m z z₀) (he : Ev (z = w ∧ z₀ = w₀)) : Parity m w w₀ := by
  refine ⟨h.pure.congr ?_, h.lead.congr ?_, h.fine.congr ?_⟩ <;> evt [he] with he <;> simp [he]

lemma bd (h : Parity m z z₀) : N.g.Dom z 1 := by
  simpa using (h.lead.trans (show N.g.Dom tick 1 by dominance only [tick_mag])).add h.pure

lemma mirror (h : Parity m z z₀) : N.g.Dom (reverseC m z - z₀) tick := by
  refine ((h.fine.trans ?_).sub h.lead).congr (by evt []; ring)
  dominance only [tick_mag]

lemma mul (h : Parity m z z₀) (k : Parity n w w₀) :
    Parity (m+n) (z*w) (z₀*w₀) := by
  constructor
  · dominance only [h.pure, k.pure]
  · refine Dom.congr (x := (z-z₀)*w + z₀*(w-w₀)) ?_ (by evt []; ring)
    dominance only [h.lead, k.bd, h.pure, k.lead]
  · refine Dom.congr (x :=
      (z + reverseC m z - 2*z₀) * w₀ +
      z₀ * (w + reverseC n w - 2*w₀) +
      (z-z₀)*(w-w₀) +
      (reverseC m z-z₀)*(reverseC n w-w₀)) ?_
      (by evt []; rw [reverseC_mul]; ring)
    dominance only [h.fine, k.pure, h.pure, k.fine, h.lead, k.lead, h.mirror, k.mirror]

lemma conjugate (h : Parity m z z₀) : Parity m (conj z) (conj z₀) := by
  let p := Complex.conjCLE.toContinuousLinearMap
  refine ⟨h.pure.clm p, (h.lead.clm p).congr ?_, (h.fine.clm p).congr ?_⟩
  · evt []
    exact map_sub (starRingEnd ℂ) _ _
  · evt []
    change conj _ = _
    simp only [reverseC, map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]

lemma doubled (h : Parity 2 z z₀) :
    N.g.Dom (2 * z.re - 2 * z₀.re) (tick ^ 2) := by
  refine (h.fine.clm Complex.reCLM).congr ?_
  evt []
  simp [reverseC, two_mul]

lemma ofRe {c : ℋ ℝ} (hc : N.g.Dom c 1) (hl : N.g.Dom (z-c) tick)
    (hf : N.g.Dom (z - c).re (tick ^ 2)) : Parity 0 z c := by
  refine ⟨hc.clm Complex.ofRealCLM, hl, ?_⟩
  refine ((hf.add hf).clm Complex.ofRealCLM).congr ?_
  evt []
  simp [reverseC, two_mul, add_sub_add_comm, Complex.add_conj]

lemma phase (n : ℕ) : Parity n (Complex.I ^ n) (Complex.I ^ n) := by
  have he : reverseC n (Complex.I ^ n) = Complex.I ^ n := by
    simp only [reverseC, map_pow, Complex.conj_I, ← mul_pow]
    simp
  constructor
  · dominance only []
  · simp only [sub_self]; dominance only []
  · simp only [he, two_mul, sub_self]; dominance only []

lemma tick_grade : Parity 1 tick 0 := by
  refine ⟨.zero, ?_, ?_⟩
  · simp only [sub_zero]; exact (Dom.refl (a := tick)).clm Complex.ofRealCLM
  · exact Dom.zero.congr (by evt []; simp [reverseC])

lemma power {c : ℋ ℝ} (hc : N.g.Dom c 1) (m : ℕ) :
    Parity m ((tick : ℂ) ^ m * c) (0 ^ m * c) := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ofRe hc ?_ ?_ <;> simp only [sub_self, Complex.zero_re] <;> exact .zero
  | succ m ih =>
    rw [add_comm m]
    simpa only [pow_add, pow_one, mul_assoc] using tick_grade.mul ih

end Parity

lemma Chord.band_grade {g : ℋ (Jt ℝ)} (h : Chord g) (i j : Tay.Slot) (r s : Fin 4) :
    Parity (2 - (deg i + deg j))
      (Tay.q (Tay.scale tick g) i j r s) (Tay.q (Tay.scale 0 g) i j r s) := by
  apply (Parity.power ((h.q_sym i j).val.entry₂ r s) _).cong
  evt [h.valid] with hg
  simp [q_scale hg]

omit [Run] in
lemma watt_nil (g : Jt ℝ) (a : Jt ℂ) (r s : Fin 4) :
    watt g 0 a r s = ∑ i, ∑ j, 2 * (a i * conj (a j) * Tay.q g i j r s).re := by
  simp only [watt_entry, beta, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
    scale_pair]

/-- The stress form has total grade 2 (including coefficient grade:
each derivative not landing on an input slot brings an `ε`).
Thus to second order we only see principal values, i.e.,
principal stress on principal planes. -/
lemma Chord.parity {g : ℋ (Jt ℝ)} (h : Chord g) {a a₀ : ℋ (Jt ℂ)}
    (ha : ∀ i, Parity (deg i) (a i) (a₀ i)) :
    N.g.Dom (watt (Tay.scale tick g) 0 a - watt (Tay.scale 0 g) 0 a₀) (tick ^ 2) := by
  refine Dom.pi fun r => Dom.pi fun s => ?_
  simp only [Pi.sub_apply, watt_nil, ← Finset.sum_sub_distrib]
  refine Dom.sum _ fun i _ => Dom.sum _ fun j _ => ?_
  rcases le_or_gt (deg i + deg j) 2 with he | he
  · have hp := ((ha i).mul (ha j).conjugate).mul (h.band_grade i j r s)
    rw [Nat.add_sub_of_le he] at hp
    exact hp.doubled
  · refine Dom.zero.congr ?_
    evt [h.valid] with hg
    simp [q_scale hg, Tay.q_zero hg he]

/-! ### Low-background jet costs -/

lemma scale_tick_bd {g : ℋ (Jt ℝ)} {s : ℋ ℝ} (h : N.g.Dom g s) :
    N.g.Dom (Tay.scale tick g) s :=
  Dom.pi fun i => by
    change N.g.Dom (tick ^ deg i * g i) s
    dominance only [h.entry i, tick_mag]

lemma Chord.zoom {g : ℋ (Jt ℝ)} (h : Chord g) : Chord (Tay.scale tick g) :=
  ⟨scale_tick_bd h.bd, by simpa only [met_scale] using h.det⟩

lemma cost_atx {x : ℋ (X 4)} {g : ℋ Met} {s : ℋ ℝ}
    (h : N.g.Sym ⊤ g x (fun _ => (len x)⁻¹) s) :
    N.g.Dom (atx g x) s := by
  refine Dom.pi fun i => ?_
  have hw := (h.bound i.1.word le_top).entry₂ i.2.1 i.2.2
  simp only [List.map_const', List.prod_replicate] at hw
  change N.g.Dom (len x ^ i.1.word.length * _) s
  exact (hw.mul_left _).trans (by dominance only [])

lemma climate_thick {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
    {v : ℋ (Jt ℝ)} (hv : N.Bd (-1) v) : Chord (atx g x + v) := by
  have hm := hg.metric x hx
  simp only [one_div] at hm
  refine ⟨(cost_atx hm).add (by dominance only [hv]), ?_⟩
  have hc := hg.banked hx
  apply InBank.det
  apply hc.perturb (Ev.all (met_symm _)) (show (-1 : ℝ) < 0 by norm_num)
  let L := (met_linear.mk' _).toContinuousLinearMap
  refine (Scale.bd_iff_dom.mpr (hv.dom.clm L)).congr ?_
  evt [hc.temporal] with h
  rw [met_linear.map_add, atx, met_jet h.lorentz.symm, add_sub_cancel_left]
  rfl

lemma climate_chord {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    Chord (atx g x) := by
  simpa using climate_thick hg hx (v := 0) (by dominance only [])

lemma panel_chord {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    Chord (panel g x) := (climate_chord hg hx).zoom

namespace Setting
variable {e : ℝ} {b j : ℋ Cell} {x : ℋ (X 4)} (h : Setting e b j x)
include h

lemma cost_j : N.g.Dom (atx j.g x) (freq ^ e) := by
  apply cost_atx
  simpa only [one_div] using Inputs.metric h.var x h.ne

lemma panel_var : N.g.Dom (panel j.g x) (freq ^ e) := scale_tick_bd h.cost_j

lemma panel_chord : Chord (panel b.g x) := Cov.panel_chord h.bg.climate h.ne

lemma total_chord : Chord (atx b.g x + atx j.g x) :=
  climate_thick h.bg.climate h.ne (by dominance only [h.cost_j, h.le, nfreq])

lemma segment (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) :
    Chord (panel b.g x + t • panel j.g x) := by
  have hc : N.g.Dom t 1 :=
    Dom.of_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)
  have hv : N.Bd (-1) (t • atx j.g x) := by dominance only [hc, h.cost_j, h.le, nfreq]
  have hh := (climate_thick h.bg.climate h.ne hv).zoom
  simpa only [panel, (scale_linear _).map_add, (scale_linear _).map_smul] using hh

lemma tap_panel : Ev (tap x j.g = panel j.g x) := by
  evt [h.ne, (Inputs.metric h.var _ h.ne).uc 2 le_top] with hx hg
  exact tap_eq hx hg

lemma total_atx : Ev (atx (b.g+j.g) x = atx b.g x + atx j.g x) := by
  evt [(h.bg.inputs.metric _ h.ne).uc 2 le_top, (Inputs.metric h.var _ h.ne).uc 2 le_top] with hb hj
  exact atx_add (fun _ => hb) (fun _ => hj)

end Setting

/-! ## Applying the beam estimates -/

/-- Beam spools for low-only metric/launch insertion. -/
def preload [Trial] (s : Stage) (L : ℝ) (j : Cell) (i : ℤ) : Spool :=
  dye s i + wash s L i j

omit [Run] in
lemma preload_zero [Trial] (s : Stage) (L : ℝ) : preload s L 0 = dye s := by
  ext1 i
  rw [preload, LinearMap.map_zero, add_zero]

/-- Smooth test. Woven spool family close (negligible in all fixed derivatives)
to the Half beam data with insertion. Thus Half beam accuracy applies. -/
structure Dry (e : ℝ) (s : ℋ Stage) (j : ℋ Cell) (D : ℋ (ℤ → Spool)) : Prop where
  le : e ≤ -1
  ready : Ready s
  var : Variation j 1 (freq ^ e)
  woven (i : ℋ ℤ) : Ev (Woven (D i))
  tiny (i : ℋ ℤ) (p : ℋ Phase) : TinyAt (D i - (dye s i + tint s i j)) p

lemma Ready.preload {s : ℋ Stage} (h : Ready s)
    {e : ℝ} {j : ℋ Cell} (hv : Variation j 1 (freq ^ e)) (he : e ≤ -1)
    {L : ℋ ℝ} {t : ℝ} (ht : N.Lo t L) (ht' : 0 < t) :
    Dry e s j (preload s L j) where
  le := he
  ready := h
  var := hv
  woven i := by
    evt [wound_woven (h.dye i), wash_woven] with hd hw
    exact hd.add (hw _ _ _ _)
  tiny i p := by
    simpa only [Cov.preload, add_sub_add_left_eq_sub] using h.wash_tiny hv ht ht' i p

lemma Ready.dry {s : ℋ Stage} (h : Ready s) : Dry (-2) s 0 (Cov.dye s) := by
  simpa only [preload_zero] using h.preload (e := -2) (L := N.val) (variation_zero _ _)
    (by norm_num) (t := 1) (by dominance only []) zero_lt_one

/-- Demodulated weak jet (stamp jet without dust). -/
def faint [Trial] (D : ℤ → Spool) (x : X 4) (i : Wire) (w : List (Fin 4)) : MX ℂ :=
  demod (D (pick x i.1)) w i.2 (spot x x i.1)

def weakJet [Trial] (D : ℤ → Spool) (x : X 4) (i : Wire) : Jt ℂ :=
  fun a => faint D x i a.1.word a.2.1 a.2.2

omit [Run] in
lemma report_eq [Trial] (D : ℤ → Spool) (x : X 4) (i : Wire) :
    report D x i = dust • weakJet D x i := rfl

namespace Dry

variable {e : ℝ} {s : ℋ Stage} {j : ℋ Cell} {D : ℋ (ℤ → Spool)}
  (h : Dry e s j D)
include h

lemma setting {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) : Setting e s.b j x :=
  ⟨h.le, h.ready.bg, h.var, hx⟩

lemma exact_drive (i : ℋ ℤ) : Ev (drive (D i) = (D i).gen tick) := by
  refine (Clear.of_woven (h.woven i) ?_).exact_drive
  intro p
  have hd := h.tiny i p 0
  have hg := (h.ready.dye i).2 p
  have ht := (h.ready.tint i h.var).2 p
  simp only [Real.rpow_zero] at hd hg
  refine (hd.add (hg.add (ht.mono (by dominance only [h.le, nfreq])))).congr ?_
  evt []
  exact Eventually.of_forall fun y => by simp

lemma supp (i : ℋ ℤ) : Ev (∀ p ∈ tsupport (D i), Large p.1) := by
  evt [h.woven i, frame_ok] with h hs
  exact fun p hp => hs.inner _ (h p hp).1

/-- Beam accuracy in patch units: plane jet approximation, parity improvement
on the real part after peeling the power of i. -/
lemma raw_plane (k : ℋ ℤ) (i : ℋ Port) (z : ℋ (X 4)) (w : List (Fin 4)) :
    N.g.Dom
      (planeErr tick (DSS.patch k (s.b.g + j.g)) (patchAmp s.b j k) (D k) w i z) tick ∧
    N.g.Dom
      (re (planeErr tick (DSS.patch k (s.b.g + j.g)) (patchAmp s.b j k) (D k) w i z))
      (tick ^ 2) := by
  have h₀ := ((h.ready.reel k).accuracy (variation_focus h.var k) h.le (h.tiny k)
    (h.supp k) auditorium.bd seats_cover i z).1 w
  exact ⟨h₀.1.val, h₀.2.val⟩

lemma raw_defect (k : ℋ ℤ) (i : ℋ Port) (z : ℋ (X 4)) :
    N.g.Dom
      (defect tick (DSS.patch k s.b.g) (DSS.patch k (s.b.g + j.g)) (D k) i z +
        tick ^ 2 • toCX (source s k (z, η tick i)) i.2) (freq ^ max (-3) (2 * e)) := by
  have h₀ := ((h.ready.reel k).accuracy (variation_focus h.var k) h.le (h.tiny k)
    (h.supp k) auditorium.bd seats_cover i z).2
  exact h₀.val

end Dry

section
omit [Run]
variable [Trial]

/-! ### Translating to the global wavelength jets -/

lemma patch_spot (g : Met) (x : X 4) (c : ClassId) :
    DSS.patch (pick x c) g (pun (spot x x c)) = g x :=
  congrArg g (lab_patch _ _)

lemma tuneJet_patch (b j : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) (w : List (Fin 4)) :
    tuneJet b j x i w = u (spot x x i.1) ^ w.length •
      frontJet (DSS.patch (pick x i.1) (b.g + j.g))
        (patchAmp b j (pick x i.1)) w (spot x x i.1, η tick i.2) i.2.2 := by
  have he (k : X 4) (a : ℝ) : (w.map (a • k)).prod = a ^ w.length * (w.map k).prod := by
    change (w.map (fun i => a * k i)).prod = _
    simp
  have hp := (spot_u_pos (x := x) hx i.1).le
  simp only [tuneJet, pitch, chip, Ray.cov_dil_null _ hp, he, frontJet, rootP, front, patch_spot,
    Pi.add_apply, Pi.smul_apply, mul_smul]
  rfl

def frontGap (D : ℤ → Spool) (b j : Cell) (x : X 4) (i : Wire) (w : List (Fin 4)) : MX ℂ :=
  (-Complex.I)^w.length • faint D x i w - injectMX (tuneJet b j x i w)

lemma frontGap_eq (D : ℤ → Spool) (b j : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire)
    (hd : drive (D (pick x i.1)) = (D (pick x i.1)).gen tick) (w : List (Fin 4)) :
    frontGap D b j x i w = u (spot x x i.1) ^ w.length •
      planeErr tick (DSS.patch (pick x i.1) (b.g+j.g)) (patchAmp b j (pick x i.1))
        (D (pick x i.1)) w i.2 (spot x x i.1) := by
  rw [frontGap, tuneJet_patch b j hx, map_smul, planeErr, smul_sub,
    faint, demod, scan, hd, mul_smul]
  rw [smul_comm (conj _), smul_comm ((-Complex.I)^_)]
  rfl

lemma patch_spot_atx (g : Met) (x : X 4) (c : ClassId) :
    atx (DSS.patch (pick x c) g) (pun (spot x x c)) = atx g x := by
  change atx (fun y => g ((2 : ℝ)^_ • y)) _ = _
  rw [atx_dilate' (by positivity)]
  exact congrArg (atx g) (lab_patch _ _)

lemma weakJet_defect (D : ℤ → Spool) (bg g : Met) (x : X 4) (i : Wire)
    (hd : drive (D (pick x i.1)) = (D (pick x i.1)).gen tick)
    (hg : (met (atx g x)).det ≠ 0) (ht : tick ≠ 0) :
    defect tick (DSS.patch (pick x i.1) bg) (DSS.patch (pick x i.1) g)
      (D (pick x i.1)) i.2 (spot x x i.1) = lin (panel bg x) (panel g x) (weakJet D x i) := by
  unfold defect panel
  dsimp only
  rw [patch_spot_atx, patch_spot_atx, ← lin_scale hg, ← (lin_linear _ _).map_smul]
  congr 1
  ext1 a
  simp only [weakJet, faint, demod, scan, hd, Spool.stamp, Pi.smul_apply, Tay.scale]
  rw [smul_smul (tick ^ deg a), ← mul_pow]
  have hh (v : ℝ) : tick * (v / tick) = v := by field_simp
  rw [hh]
  rfl

end

namespace Dry
variable {e : ℝ} {s : ℋ Stage} {j : ℋ Cell} {D : ℋ (ℤ → Spool)}
  (h : Dry e s j D) {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
include h hx

/-- Plane approximation at each wire. The translation from patch units
costs a power of u, controlled on contributing patches. -/
lemma front_gap (i : ℋ Wire) (w : List (Fin 4)) :
    N.g.Dom (frontGap D s.b j x i w) tick ∧
    N.g.Dom (down (frontGap D s.b j x i w)) (tick ^ 2) := by
  by_cases hz : Ev (Large (spot x x i.1))
  · have hu : N.g.Dom (u (spot x x i.1) ^ w.length) 1 := by dominance only [u_mag hz]
    obtain ⟨hp, hq⟩ := h.raw_plane (pick x i.1) i.2 (spot x x i.1) w
    constructor
    · refine ((hu.smul hp).trans (by dominance only [])).congr ?_
      evt [hx, h.exact_drive (pick x i.1)] with hx hd
      rw [frontGap_eq D s.b j hx i hd]
    · refine ((hu.smul hq).trans (by dominance only [])).congr ?_
      evt [hx, h.exact_drive (pick x i.1)] with hx hd
      rw [frontGap_eq D s.b j hx i hd, map_smul]
      rfl
  · have ha : Ev (spark s.b j x (chip i) = 0) := by
      by_contra hs
      exact hz ((h.setting hx).spark_air _ (Ev.not_iff.mpr hs)).large
    have he : Ev (frontGap D s.b j x i w = 0) := by
      evt [Ev.not_iff.mpr hz, h.woven (pick x i.1), frame_ok, ha] with hz hw hf ha
      rw [frontGap, faint, hw.demodulated _ _ (fun hh => hz (hf.inner _ hh))]
      simp [tuneJet, ha]
    exact ⟨by dominance only [he], (show N.g.Dom (frontGap D s.b j x i w) (tick ^ 2)
      by dominance only [he]).clm down⟩

lemma parity_entry (i : ℋ Wire) (w : List (Fin 4)) (k l : Fin 4) :
    Parity w.length (faint D x i w k l)
      (Complex.I ^ w.length * tuneJet s.b j x i w k l) := by
  obtain ⟨hl, hf⟩ := h.front_gap hx i w
  have hd := (h.setting hx).tune_jet i w
  have h₀ : Parity 0 ((-Complex.I)^w.length * faint D x i w k l)
      (tuneJet s.b j x i w k l) :=
    Parity.ofRe (hd.entry₂ k l) (hl.entry₂ k l) (hf.entry₂ k l)
  apply ((Parity.phase w.length).mul h₀).cong
  evt []
  rw [← mul_assoc, ← mul_pow]
  simp

lemma parity_jet (i : ℋ Wire) (a : Tay.Slot) :
    Parity (deg a) (weakJet D x i a) (tunePlane s.b j x i a) :=
  h.parity_entry hx i a.1.word a.2.1 a.2.2

lemma weak_bd (i : ℋ Wire) : N.g.Dom (weakJet D x i) 1 :=
  Dom.pi fun a => (h.parity_jet hx i a).bd

lemma watt_error (i : ℋ Wire) :
    N.g.Dom (watt (panel s.b.g x) (tap x j.g) (weakJet D x i) -
        watt (Tay.base (s.b.g x + j.g x)) 0 (tunePlane s.b j x i)) (tick ^ 2) := by
  have hs := h.setting hx
  have hp := hs.total_chord.parity (h.parity_jet hx i)
  have ht := hs.panel_chord.watt_accuracy hs.panel_var hs.segment (h.weak_bd hx i)
  refine ((ht.trans (by dominance only [nfreq, h.le, tick_mag])).add hp).congr ?_
  evt [hs.tap_panel] with ha
  rw [ha, panel, panel, (scale_linear tick).map_add, sub_add_sub_cancel, scale_zero,
    (mat_linear _).map_add, atx, atx, mat_jet_val, mat_jet_val]

/-- Defect including mass source prediction. After Taylor this is
the Half beam accuracy. -/
lemma glitch_wire (i : ℋ Wire) :
    N.g.Dom (glitch s j.g D x i) (dust * freq ^ max (-3) (2 * e)) := by
  have hs := h.setting hx
  have hd := h.raw_defect (pick x i.1) i.2 (spot x x i.1)
  have ht := hs.panel_chord.sharp_accuracy hs.panel_var hs.segment (h.weak_bd hx i)
  refine ((Dom.refl (a := dust)).smul ((ht.trans ?_).add hd)).congr ?_
  · dominance only [nfreq]
  · have hn : Ev (tick ≠ 0) := by dominance only [tick_mag]
    evt [hs.total_atx, hs.total_chord.valid, hs.tap_panel, h.exact_drive (pick x i.1), hn]
      with he hm ha hh hn
    rw [← he] at hm
    have hp : panel (s.b.g+j.g) x = panel s.b.g x + panel j.g x := by
      simp only [panel, he, (scale_linear tick).map_add]
    rw [weakJet_defect D s.b.g _ x i hh hm hn, hp, ← add_assoc, sub_add_cancel,
      glitch, alarm, ha, sendWeight, report_eq]
    rw [smul_add, smul_comm dust (tick ^ 2)]
    exact congrArg (· + _) (((sharp_linear _ _).mk' _).restrictScalars ℝ |>.map_smul dust _).symm

/-! ### Budgeting the mesh -/

/-- Detector defect criterion at dry test precision. -/
lemma glitch_row : Row (glitch s j.g D x) (freq ^ max (-3) (2 * e)) :=
  dust_row wire_card (h.glitch_wire hx)

lemma meter_error :
    N.g.Dom (meter s.b.g j.g D x - frozenWatt s.b j x) (tick ^ 2) := by
  simp only [meter, report_eq, frozenWatt, watt_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  exact dust_sum wire_card fun i => Dom.refl.smul (h.watt_error hx i)

/-- Stress cancellation at dry test precision. -/
theorem cancellation {a : ℋ Red.Anchor} (ha : Red.Banked a s.b) :
    N.g.Dom (meter s.b.g j.g D x + (Red.G s.b x + Red.dG s.b j x)) (tick ^ 2) := by
  have hf := ((h.setting hx).frozen ha).dom
  refine ((h.meter_error hx).add (hf.trans ?_)).congr ?_
  · dominance only [tick_mag, h.le]
  · evt []; abel

end Dry

/-! ## Saturation

Two uses:
* sample test (constant-component stencil insertions) extends from
  positive-power clip bandwidth to suitable subpower;
* low insertion test and clipping budget extend from subpower split to
  some positive-power split.
-/

def greenExp : ℝ := -2 - 1.5e-12

/-- Numerical detector tests (internal). -/
structure Green [Trial] (s : Stage) (j : Cell) (D : ℤ → Spool) : Prop where
  glitch (x : X 4) : x ≠ 0 → rss (glitch s j.g D x) ≤ freq ^ greenExp
  mean (x : X 4) : x ≠ 0 → ‖meter s.b.g j.g D x + (Red.G s.b x + Red.dG s.b j x)‖ ≤
    freq ^ (-1.9 : ℝ)

def stepSize [Trial] := freq ^ radExp

/-- Constant-component test insertion. -/
def sampleCell [Trial] (k : Mass.Index) := stepSize • dab k

lemma sample_variation (k : Mass.Index) :
    Variation (sampleCell k) 1 (freq ^ radExp) :=
  dab_variation k _

lemma Dry.green {s : ℋ Stage} {j : ℋ Cell} {D : ℋ (ℤ → Spool)}
    (h : Dry radExp s j D) {a : ℋ Red.Anchor} (ha : Red.Banked a s.b) :
    Ev (Green s j D) := by
  have hg : Ev (∀ x : X 4, x ≠ 0 → rss (glitch s j.g D x) ≤ freq ^ greenExp) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have he : max (-3) (2 * radExp) < greenExp := by norm_num [radExp, greenExp]
    have hg := h.glitch_row hx
    unfold Row at hg
    dominance only [hg, he, nfreq]
  have hm : Ev (∀ x : X 4, x ≠ 0 →
      ‖meter s.b.g j.g D x + (Red.G s.b x + Red.dG s.b j x)‖ ≤ freq ^ (-1.9 : ℝ)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    dominance only [h.cancellation hx ha, tick_mag, nfreq]
  evt [hg, hm]
  exact ⟨hg, hm⟩

section
omit [Run]
variable {τ : ℝ}

def basicDeck [Trial] (s : Studio τ) := dye s.toStage
def lowDeck [Trial] (s : Studio τ) (p : Inlet) := preload s.toStage lowWidth (lowCell τ p)
def sampleDeck [Trial] (s : Studio τ) (k : Mass.Index) :=
  preload s.toStage s.H (sampleCell k)

def SampleTest [Trial] (d : X 4 → Stage) (L : ℝ) : Prop :=
  ∀ v ∈ cube, ∀ k, Green (d v) (sampleCell k) (preload (d v) L (sampleCell k))

def ShadeOK [Trial] (s : Stage) (j : Cell) : Prop :=
  ∀ i (m : Clip.Mode lowWidth), ‖shade s i m j‖ ≤ freq ^ (radExp + lip)

def LowTest [Trial] (d : X 4 → Stage) (q : X 4 → Set Inlet) (t : ℝ) : Prop :=
  ∀ v ∈ cube, ∀ p ∈ q v, ShadeOK (d v) (lowCell t p) ∧
    Green (d v) (lowCell t p) (preload (d v) lowWidth (lowCell t p))

end

variable [Cut]

/-- Ticket along with the retained green tests (low and sample). -/
structure LiveShow {τ : ℝ} (s : ℋ (Studio τ)) (x : ℋ Input) : Prop extends Ticket s x where
  banked : ∃ a : ℋ Red.Anchor, Red.Banked a s.b
  low : Ev (Green s.toStage (lowCell τ x.1) (lowDeck s x.1))
  test (k : Mass.Index) : Ev (Green s.toStage (sampleCell k) (sampleDeck s k))

section
omit [Cut]

/-- Splitting below every positive exponent. -/
private structure SmallCut (t : ℋ ℝ) : Prop where
  le : Ev (cut t ≤ cut Iexp)
  soft (k : ℋ ℕ) : Ev (k ≤ cut t) → N.Mag 0 (DSS.level k)

/-- Internal test that works at every small-positive splitting exponent also
works at a suitably chosen split below all such exponents. -/
private lemma small_cut (P : ℋ (ℝ → Prop)) (h : ∀ τ, Splits τ → Ev (P τ)) :
    ∃ t : ℋ ℝ, SmallCut t ∧ Ev (P t) := by
  obtain ⟨s, hs, hm, ht⟩ := exists_seq_strictAnti_tendsto' (show 0 < Iexp by unfold Iexp; price)
  obtain ⟨t, hp⟩ := Sat.compact_ev_nat
    (fun n [Cur] (t : ℝ) => cut t ≤ cut (s n) ∧ P t) fun n =>
      ⟨s n, fun m hmn => Ev.and_iff.mpr
        ⟨cut_mono (hs.antitone hmn), h _ ⟨(hm n).1, (hm n).2.le⟩⟩⟩
  refine ⟨t, ⟨?_, fun k hk => ?_⟩, (hp 0).mono And.right⟩
  · evt [hp 0, cut_mono (hm 0).2.le] with a b
    exact a.1.trans b
  · have dy n := cut_dy (hm n).1.le (j := k) (by evt [hp n, hk] with a b; exact b.trans a.1)
    constructor
    · intro e he
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
      obtain ⟨i, -, hi, hg⟩ := dy n
      exact hg.bd _ (hi.trans_lt hn)
    · obtain ⟨i, hi, -, hg⟩ := dy 0
      dominance only [hi, hg]

end

namespace Promoter

variable {d : ℋ (X 4 → Stage)} {q : ℋ (X 4 → Set Inlet)} (h : Promoter d q)
include h

lemma high_test {L : ℋ ℝ} {a : ℝ} (ha : N.Lo a L) (ha' : 0 < a) :
    Ev (SampleTest d L) := by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv =>
    Ev.forall_finite.mpr fun k => ?_
  obtain ⟨b, hb⟩ := h.banked v hv
  exact ((h.ready hv).preload (sample_variation k) (by norm_num [radExp]) ha ha').green hb

/-- Choose the required subpower clip bandwidth, saturating from
small positive exponent bandwidths. -/
lemma high_width : ∃ H : ℋ ℝ, Clip.Bandwidth H 0 ∧ Ev (SampleTest d H) := by
  obtain ⟨t, ht, hP⟩ := small_cut (fun t => SampleTest d (DSS.level (cut t)))
    (fun _ hτ => h.high_test (cut_mag hτ.pos.le).lo hτ.pos)
  exact ⟨_, ⟨le_rfl, (ht.soft _ (.all le_rfl)).bd⟩, hP⟩

omit h in
/-- At a subpower split the low variation can be treated as smooth. -/
private lemma tiny_split {g : ℋ Met} {p : ℋ Inlet} (hp : Feeds g p)
    {t : ℋ ℝ} (ht : SmallCut t) :
    Variation (lowCell t p) 1 (freq ^ radExp) := by
  have hc : N.Bd 0 (Nat.cast (R := ℝ) (Finset.range (cut t + 1)).card) := by
    apply (cut_range Iexp).mono_left
    evt [ht.le] with hs
    simpa only [Real.norm_natCast, Nat.cast_le, Finset.card_range] using Nat.succ_le_succ hs
  have hk : Ev (cut t ≤ Ktop) := by
    evt [ht.le, cut_top I_top] with a b
    exact a.trans b
  suffices hs : Cost 0 0 .sup radExp (baseAt t p) by
    simpa only [Real.rpow_zero] using varies hp le_rfl hk hs
  refine Cost.sum hc fun k hkm => ?_
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hkm
  have hpiece := hp.size (by evt [hkm, hk]; exact hkm.trans hk) (ht.soft k hkm)
  simpa using hpiece.bern le_rfl

attribute [local instance] Clip.populated

private lemma low_test {t : ℋ ℝ} (ht : SmallCut t) :
    Ev (LowTest d q t) := by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv =>
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  obtain ⟨a, ha⟩ := h.banked v hv
  have hl : 0 < lip := by norm_num [lip]
  have hj := tiny_split (h.admits.feeds hv hp) ht
  have hg := ((h.ready hv).preload hj (by norm_num [radExp])
    low_power.lo hl).green ha
  refine Ev.and_iff.mpr ⟨?_, hg⟩
  refine Ev.forall_iff.mpr fun i => Ev.forall_dep.mpr fun m => ?_
  dominance only [(h.ready hv).shade_bound hj i m, hl, nfreq]

/-- Low test at some positive split exponent: else we could saturate
failure to a subpower split. Includes clipping budget (used in Ticket). -/
lemma low_split : ∃ τ : ℝ, Splits τ ∧ Ev (LowTest d q τ) := by
  by_contra! hb
  obtain ⟨t, ht, hn⟩ := small_cut (fun t => ¬ LowTest d q t)
    (fun _ hτ => Ev.not_iff.mpr (hb _ hτ))
  exact Ev.not_iff.mp hn (h.low_test ht)

/-- Choose parameters giving live shows over the whole disk. -/
theorem run :
    ∃ (τ : ℝ) (H : ℋ ℝ), ∀ v : ℋ (X 4), Ev (v ∈ cube) →
      ∀ x : ℋ Input, Ev (x.1 ∈ q v) → Extra x.2 → LiveShow (tune τ H (d v)) x := by
  obtain ⟨τ, hs, hl⟩ := h.low_split
  obtain ⟨H, hw, ht⟩ := h.high_width
  refine ⟨τ, H, fun v hv x hp he =>
    { ready := h.ready hv
      split := hs
      width := hw
      feeds := h.admits.feeds hv hp
      reserve := ?_
      extra := he
      banked := h.banked v hv
      low := ?_
      test := fun k => ?_ }⟩
  · intro i m
    change N.Bd _ (shade (d v) i m (lowCell τ x.1))
    have he : Ev (‖shade (d v) i m (lowCell τ x.1)‖ ≤ freq ^ (radExp + lip)) := by
      evt [hv, hp, hl]
      exact (hl _ hv _ hp).1 _ _
    dominance only [nfreq, he]
  · evt [hv, hp, hl]
    exact (hl _ hv _ hp).2
  · evt [hv, ht]
    exact ht _ hv _

end Promoter

end First.Cov

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
