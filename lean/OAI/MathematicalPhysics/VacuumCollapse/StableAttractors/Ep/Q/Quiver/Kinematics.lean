module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Flare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

/-!
# Unit-frequency Hamiltonian

For estimates in both the real phase construction and the phase-space
edge transport, normalize momentum by the *initial* pulse frequency.
The relevant patched Hamiltonian then satisfies isotropic symbol bounds.

Shared by `GeometryAPI` and `EdgeAPI`.

* `inflate` / `unitless` and `asym_iff`: coordinates and bounds.
* `field_patch`: transfer to the normalized Hamiltonian `rad` and
  Hamiltonian vector field `wind`. `Field`: bounds, at running
  frequency `ℓ`, plus the exact local identities we need.
* `wind_taylor`, `rad_taylor`: Taylor formulas.
* `shear_low`: better Jacobian bound, using ordinary-scale regularity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver

set_option autoImplicit false

open scoped BdRewrite Dominance Est EvRW Price

open Filter Topology PS Packet Fifth
open scoped EstAuto SymbolEst.Linear Accelerate FastAdditive

variable [Epoch]

/-- Phase space at launch frequencies, and with time. -/
abbrev Y := Ray.Phase 3
abbrev W := ℝ × Y

section
variable [Cur]

@[price_unfold] def charge := K.val ^ q

theorem charge_pos : 0 < charge := Real.rpow_pos_of_pos K.pos _

theorem charge_ne : charge ≠ 0 := charge_pos.ne'

theorem charge_inv : charge⁻¹ = K.val ^ (-q) := by
  rw [Real.rpow_neg K.pos.le]; rfl

def inflate (w : W) : Z4 := (X.cons w.1 w.2.1, charge • w.2.2)

def unitless (Z : Z4) : W := (Z.1 0, X.tail Z.1, charge⁻¹ • Z.2)

@[simp] theorem unitless_inflate (w : W) : unitless (inflate w) = w := by
  simp [unitless, inflate, inv_smul_smul₀ charge_ne]

@[simp] theorem inflate_unitless (Z : Z4) : inflate (unitless Z) = Z := by
  simp [unitless, inflate, smul_inv_smul₀ charge_ne]

def inflateL : W →L[ℝ] Z4 := LinearMap.toContinuousLinearMap
  { toFun := inflate
    map_add' := by simp [inflate, X.cons_add, Prod.mk_add_mk, smul_add]
    map_smul' := by simp [inflate, X.cons_smul, Prod.smul_mk, smul_comm charge] }

def unitlessL : Z4 →L[ℝ] W := LinearMap.toContinuousLinearMap
  { toFun := unitless
    map_add' := by simp [unitless, Prod.mk_add_mk, smul_add]
    map_smul' := by simp [unitless, Prod.smul_mk, smul_comm charge⁻¹] }

theorem inflateL_apply (w : W) : inflateL w = inflate w := rfl

theorem unitlessL_apply (Z : Z4) : unitlessL Z = unitless Z := rfl

end

@[est] theorem charge_bd : K.Bd q charge := by dominance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cap corresponding to isotropic slope after normalization. -/
def cap (d : ℝ) : Fin 4 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => d) (fun _ => -q + d)

theorem inflate_fits (d : ℝ) (w : ℋ W) :
    K.g.Fits ⊤ inflate w (fun _ => K.val ^ d) (fun i => K.val ^ cap d i) := by
  apply Gauge.Fits.of_linear inflateL
  intro i j
  simp only [inflateL_apply]
  rcases j with j | j <;>
    simp only [cap, Sum.elim_inl, Sum.elim_inr, inflate, Axes.coord_inl, Axes.coord_inr,
      Axes.coord_pi, map_smul, smul_eq_mul] <;> dominance

theorem unitless_fits (d : ℝ) (Z : ℋ Z4) :
    K.g.Fits ⊤ unitless Z (fun i => K.val ^ cap d i) (fun _ => K.val ^ d) := by
  apply Gauge.Fits.of_linear unitlessL
  intro i j
  simp only [unitlessL_apply]
  rcases i with i | i <;> rcases j with (_|j|j) <;>
    simp only [unitless, axis_inl, axis_inr, Pi.zero_apply, X.tail_zero, smul_zero,
      Axes.coord_inl, Axes.coord_inr, Axes.coord_real, Axes.coord_pi, map_smul, smul_eq_mul,
      mul_zero, cap, Sum.elim_inl, Sum.elim_inr] <;> dominance

theorem asym_iff {d m : ℝ} {f : ℋ (Z4 → E)} {w : ℋ W} :
    K.ASym (cap d) m f (inflate w) ↔ K.Sym d m (fun u => f (inflate u)) w := by
  constructor
  · exact fun h => h.comp (inflate_fits d w)
  · intro h
    have h' : K.Sym d m (fun u => f (inflate u)) (unitless (inflate w)) := by
      simpa using h
    simpa only [Function.comp_def, inflate_unitless] using
      h'.comp (unitless_fits d (inflate w))

omit [Epoch] in
theorem cons_axis (i : Fin 3) : X.cons 0 (axis (X 3) i) = axis (X 4) i.succ := by
  ext k; cases k using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]

section
variable [Cur] {w : W} {f : Z4 → E} (hf : DifferentiableAt ℝ f (inflate w))
include hf

theorem dinflate (v : W) :
    fderiv ℝ (fun u => f (inflate u)) w v =
      fderiv ℝ f (inflate w) (inflate v) :=
  DFunLike.congr_fun ((hf.hasFDerivAt.comp w inflateL.hasFDerivAt).fderiv) v

theorem tinflate :
    pd (.inl ()) (fun u => f (inflate u)) w = pd (.inl 0) f (inflate w) := by
  unfold pd
  rw [dinflate hf]
  congr 1
  simp [inflate, X.cons_one_zero]

theorem xinflate (i : Fin 3) :
    pd (.inr (.inl i)) (fun u => f (inflate u)) w = pd (.inl i.succ) f (inflate w) := by
  unfold pd
  rw [dinflate hf]
  congr 1
  simp [inflate, cons_axis]

theorem pinflate (i : Fin 3) :
    pd (.inr (.inr i)) (fun u => f (inflate u)) w = charge • pd (.inr i) f (inflate w) := by
  unfold pd
  rw [dinflate hf, ← map_smul]
  congr 1
  simp [inflate, Prod.smul_mk]

end

section
variable [Cur]

/-- Hamiltonian and velocity at unit scale. -/
def rad (w : W) := Ray.H (print0 false) 0 w.1 w.2

def wind (w : W) := Ray.rhs (print0 false) 0 w.1 w.2

def shear (w : W) : W →L[ℝ] Y := fderiv ℝ wind w

theorem scale_eq (h : FilmExact) :
    rad = fun w => charge⁻¹ * nominal.ham (inflate w) := by
  funext w
  rw [inflate, nominal.ham_dil (X.cons w.1 w.2.1, w.2.2) charge_pos, inv_mul_cancel_left₀ charge_ne]
  unfold Glass.ham nominal
  rw [h.tensor]
  rfl

def radWind (w : W) : Y :=
  (fun i => pd (.inr (.inr i)) rad w,
   fun i => -pd (.inr (.inl i)) rad w)

theorem radWind_eq {w : W} (hw : DifferentiableAt ℝ rad w) :
    radWind w = wind w := by
  simp only [radWind, pd_inr _ (show DifferentiableAt ℝ rad (w.1, w.2) from hw)]
  rfl

/-- Needed for exact moving Hamilton identities. -/
structure Law (w : W) : Prop where
  smooth : CAt 2 nominal.ham (inflate w)
  data : FilmExact
  rad_reg : CAt 2 rad w
  wind_reg : CAt 1 wind w

namespace Law

variable {w : W} (h : Law w)
include h

theorem near : ∀ᶠ v in 𝓝 w, Law v := by
  have hc : ContinuousAt inflate w := inflateL.continuous.continuousAt
  filter_upwards [hc.eventually (CAt.ev_nat (n := 2) h.smooth),
    CAt.ev_nat (n := 2) h.rad_reg, CAt.ev_nat (n := 1) h.wind_reg] with v hs hr hw
  exact ⟨hs, h.data, hr, hw⟩

theorem diff : DifferentiableAt ℝ wind w := h.wind_reg.diff1

theorem hdiff : DifferentiableAt ℝ nominal.ham (inflate w) :=
  h.smooth.diff (by decide)

theorem rdiff : DifferentiableAt ℝ rad w := h.rad_reg.diff (by decide)

theorem pd_rad (i) :
    pd i rad w = charge⁻¹ * pd i (fun v => nominal.ham (inflate v)) w := by
  have hc : DifferentiableAt ℝ inflate w := inflateL.differentiableAt
  rw [scale_eq h.data, pd_mul, pd_const, zero_mul, zero_add]
  · fun_prop
  · exact h.hdiff.comp w hc

theorem fst (i : Fin 3) :
    (wind w).1 i = pd (.inr i) nominal.ham (inflate w) := by
  rw [← radWind_eq h.rdiff]
  dsimp only [radWind]
  rw [h.pd_rad, pinflate h.hdiff, smul_eq_mul, inv_mul_cancel_left₀ charge_ne]

theorem snd (i : Fin 3) :
    (wind w).2 i = -(charge⁻¹ * pd (.inl i.succ) nominal.ham (inflate w)) := by
  rw [← radWind_eq h.rdiff]
  dsimp only [radWind]
  rw [h.pd_rad, xinflate h.hdiff]

theorem shear_col (i : Fin 3) (a : X 3) :
    (shear w (0, axis (X 3) i, charge⁻¹ • a)).1 i =
    pd (.inl i.succ) (pd (.inr i) nominal.ham) (inflate w) +
      ∑ j, pd (.inr j) (pd (.inr i) nominal.ham) (inflate w) * a j := by
  let v : W := (0, axis (X 3) i, charge⁻¹ • a)
  have hI : inflate v = (axis (X 4) i.succ, a) := by
    simp [v, inflate, cons_axis, smul_inv_smul₀ charge_ne]
  let L : Y →L[ℝ] ℝ := Axes.coord (.inl i)
  have he : L ∘ wind =ᶠ[𝓝 w] fun u => pd (.inr i) nominal.ham (inflate u) := by
    filter_upwards [h.near] with u hu
    exact hu.fst i
  calc
    _ = fderiv ℝ (L ∘ wind) w v :=
      DFunLike.congr_fun (L.hasFDerivAt.comp w h.diff.hasFDerivAt).fderiv.symm v
    _ = _ := by
      rw [he.fderiv_eq, dinflate (h.smooth.pd _ (by decide)).diff1, hI, fderiv_eq_sum]
      simp [Fintype.sum_sum_type, mul_comm]

end Law
end

/-! ## Transfer from a packet patch -/

/-- Isotropic bounds with local frequency exponent `ℓ`. -/
structure Field (d ℓ : ℝ) (w : ℋ W) : Prop where
  law : Ev (Law w)
  rad_sym : K.Sym d (ℓ-q) rad w
  wind_sym : K.Sym d d wind w
  shear_sym : K.Sym d (2*d) shear w

theorem nominal_fits [FilmKit] {P : Patch qScope} (hp : PrintPatch 55 false P) :
    P.Fits nominal :=
  FilmKit.fits 0 hp View.Band.zero one_pos

theorem asym_of_patch {P : Patch qScope} {d m : ℝ}
    (hd : P.d ≤ d) (hq : q - P.ℓ ≤ d) {f : ℋ (Z4 → E)} (h : P.Sym m f) :
    K.ASym (cap d) m f P.z := by
  apply (h _ P.box_self).cost
  intro i
  change K.g.Dom (K.val ^ P.cap i) (K.val ^ cap d i)
  rcases i with i | i <;> simp only [cap, Patch.cap, Sum.elim_inl, Sum.elim_inr] <;> dominance

theorem field_patch [FilmKit] {w : ℋ W} (d : ℝ) (P : Patch qScope)
    (hp : PrintPatch 55 false P) (hZ : @P.z = (fun [_i : Cur] => inflate w))
    (hd : P.d ≤ d) (hq : q - P.ℓ ≤ d) (hle : P.ℓ ≤ q) :
    Field d P.ℓ w := by
  have hh : K.ASym (cap d) P.ℓ nominal.ham (inflate w) := by
    rw [← hZ]
    exact asym_of_patch hd hq (nominal_fits hp).sym_ham
  have hr : K.Sym d (P.ℓ-q) rad w := by
    have he : Ev (rad = fun v => charge⁻¹ * nominal.ham (inflate v)) :=
      FilmKit.data.mono scale_eq
    evrw [he]
    est [asym_iff.mp hh]
  have hr2 := hr.uc 2 le_top
  have hw : K.Sym d d wind w := by
    have hw' : K.Sym d d radWind w := by
      unfold radWind
      est
    apply hw'.congr
    evt [hr2]
    filter_upwards [hr2.ev_nat] with v hv
    exact (radWind_eq (hv.diff (by decide))).symm
  refine ⟨?_, hr, hw, ?_⟩
  · evt [hr2, hh.uc 2 le_top, hw.uc 1 le_top, FilmKit.data]
    exact ⟨by assumption, by assumption, hr2, by assumption⟩
  · exact (hw.drift.fderiv_iso le_top).mono (by dominance)

theorem patch_slopes [Ladder] :
    0 < q ∧ 0.96*q ≤ q-j ∧ q ≤ 1.04*q ∧ 0 ≤ z ∧ z ≤ 0.005*q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> price

/-- Fixed choice of patch widths, with running frequency. -/
def patchAt [Ladder] (Z : ℋ Z4) (ℓ : ℝ)
    (h : K.Mag ℓ Z.2) (h₁ : q-j ≤ ℓ) (h₂ : ℓ ≤ q) :
    Patch qScope :=
  ⟨Z, ℓ, z, patch_slopes.1, h, patch_slopes.2.1.trans h₁, h₂.trans patch_slopes.2.2.1,
    patch_slopes.2.2.2.1, patch_slopes.2.2.2.2⟩

/-! ## Taylor rules -/

section
omit [Epoch]
variable {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {d m a : ℝ}
variable [Axes E ι] [Fintype ι] {f : ℋ (E → F)} {x v : ℋ E}

theorem drift_fd (h : K.Wander d m f x) :
    K.Sym d (m+d) (fderiv ℝ f) x :=
  (h.fderiv_iso le_top).mono (by dominance)

private theorem drift_taylor (n : ℕ) (hn : n ≠ 0) (hv : K.Bd a v)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → K.Wander d m f (x + s • v)) :
    K.Bd (m+n*d+n*a) (f (x + v) - radPoly n f x v) := by
  apply Scale.Bd.of_dom
  have e [Cur] : K.val ^ (m+n*d+n*a) = K.val^m * (K.val^(d+a))^n := by
    rw [show m + (n : ℝ)*d + n*a = m + (d+a)*n by ring,
      Real.rpow_add K.pos, Real.rpow_mul_natCast K.pos.le]
  simp only [e]
  refine Gauge.TopBound.taylor (c := fun _ => K.val ^ d) ?_
    ((Gauge.Box.iso (Ev.all (Real.rpow_pos_of_pos K.pos d).ne')).mpr (by dominance))
  intro s hs
  obtain ⟨_, _, hc⟩ := exists_cv_mem isCompact_Icc hs
  have hh := h s (by dominance only [hc.dom])
  refine ⟨hh.uc n le_top, fun w hw => hh.bound w ?_ le_top⟩
  rintro rfl
  exact hn hw.symm

theorem drift_step (hv : K.Bd a v)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → K.Wander d m f (x + s • v)) :
    K.Bd (m+d+a) (f (x + v) - f x) := by
  simpa [radPoly] using drift_taylor 1 (by decide) hv h

theorem second (hv : K.Bd a v)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → K.Wander d m f (x + s • v)) :
    K.Bd (m+2*d+2*a) (f (x + v) - f x - fderiv ℝ f x v) := by
  simpa [radPoly, Finset.sum_range_succ, iteratedFDeriv_one_apply, ← sub_sub] using
    drift_taylor 2 (by decide) hv h

end

section
open StableAttractors.Extensions
open Ray
variable {d ℓ a : ℝ} {w : ℋ W} {u : ℋ W}
  (hu : K.Bd a u) (h : ∀ s : ℋ ℝ, K.Bd 0 s → Field d ℓ (w + s • u))

include hu h in
theorem wind_taylor :
    K.Bd (d+2*d+2*a) (wind (w+u) - wind w - shear w u) :=
  second hu fun s hs => (h s hs).wind_sym.drift

include hu h in
theorem shear_step :
    K.Bd (2*d+d+a) (shear (w+u) - shear w) :=
  drift_step hu fun s hs => (h s hs).shear_sym.drift

theorem slope_rad [Cur] (w : W) (v : Y) (s : ℝ)
    (h : Law (w + s • (0, v))) :
    HasDerivAt (fun s => rad (w + s • (0, v))) (omega v (wind (w + s • (0, v)))) s := by
  have hd : DifferentiableAt ℝ (Ray.H (print0 false) 0 w.1) (w.2 + s • v) := by
    change DifferentiableAt ℝ (rad ∘ fun y => (w.1, y)) _
    have h' : DifferentiableAt ℝ rad (w.1, w.2 + s • v) := by
      rcases w with ⟨_, _⟩
      simpa [Prod.smul_mk, Prod.mk_add_mk] using h.rdiff
    exact h'.comp _ (by fun_prop)
  simp only [rad, wind, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, add_zero,
    Ray.rhs, Ray.omega_hamil]
  exact hd.along_path (hasDerivAt_affine _ _ _) rfl

/-- Integrate `wind_taylor` to recover the Hamiltonian Taylor formula with
cubic remainder. Writing the lower terms in terms of ω makes it easy
to match them to the quadratic phase calculation. -/
theorem rad_taylor {v : ℋ Y} (hv : K.Bd a v)
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → Field d ℓ (w + s • (0, v))) :
    K.Bd (3*d+3*a) (rad (w+(0, v)) - rad w -
      omega v (wind w) - omega v (shear w (0, v)) / 2) := by
  let f : ℋ (ℝ → ℝ) := fun s =>
    rad (w + s • (0, v)) - rad w - s * omega v (wind w) -
      s^2 * omega v (shear w (0, v)) / 2
  suffices K.Bd (3*d+3*a) (f 1 - f 0) by simpa [f, -Prod.smul_mk]
  refine Scale.Bd.mvt_unit (by dominance) ?_
  intro s hs
  have hf := (h s hs).law
  let r : ℋ Y := wind (w + s • (0, v)) - wind w - shear w (s • (0, v))
  refine ⟨omega v r, ?_, ?_⟩
  · evt [hf]
    convert! ((((slope_rad w v s hf).sub_const (rad w)).sub
      ((hasDerivAt_id' s).mul_const (omega v (wind w)))).sub
      ((((hasDerivAt_id' s).pow 2).mul_const (omega v (shear w (0, v)))).div_const 2)) using 1
    simp [r, omega, taut, -Prod.smul_mk, dotProduct_sub, sub_dotProduct]
    ring
  · have hr : K.Bd (d+2*d+2*a) r :=
      wind_taylor (by est [show K.Bd a (0 : ℋ ℝ) from .zero]) (fun r hr => by
        simp only [smul_smul]; exact h _ (by dominance))
    unfold omega taut
    est

end

/-! ## More on shear -/

/-- Low pixel derivatives are small at the *ordinary* scale. -/
theorem pixel_size {G : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}
    (hp : ClearPixel G x) : ordinary.Dom (Ray.size G x) 1 := by
  have hs : ordinary.Sym 16 G x (fun _ => 1) 1 := by
    refine ⟨fun n _ => hp.cap.uc n le_top, fun w hw _ => ?_⟩
    have hw' : w.length ≤ 16 := by exact_mod_cast hw
    simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
    change ordinary.Dom (tape 16 G x ⟨w, hw'⟩) 1
    est [hp.low]
  unfold Ray.size
  dominance! only [hp.size, hs.drift.d1_one (by decide), hs.drift.d2 (by decide)]

theorem shear_low (w : ℋ W)
    (hp : ClearPixel (print0 false) (Ray.event w.1 w.2))
    (h : ordinary.Dom w.2.2 1) (hl : ordinary.Dom (1 : ℋ ℝ) ‖w.2.2‖) :
    ordinary.Dom (shear w) 1 := by
  have ht : Ev (TemporalAt 2 (print0 false) (Ray.event w.1 w.2)) := by
    exact hp.temporal.mono fun h => ⟨h.smooth.lower (by decide), h.eventually_temporal⟩
  have hw : ordinary.Sym 1 wind w (fun _ => 1) 1 :=
    Ray.sym_one_rhs ht (pixel_size hp) h hl
  exact hw.drift.d1_one le_rfl

/-- Jacobian of wind, excluding the time column. -/
def linear [Cur] (w : W) : Y →L[ℝ] Y :=
  (shear w).comp (ContinuousLinearMap.inr ℝ ℝ Y)

theorem linear_eq [Cur] (w : W) (h : Law w) :
    linear w = fderiv ℝ (Ray.rhs (print0 false) 0 w.1) w.2 := by
  have hd := HasFDerivAt.comp (f := fun y => (w.1, y)) w.2 h.diff.hasFDerivAt
    ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2))
  exact hd.fderiv.symm

theorem Field.linear_sym {w : ℋ W} {d ℓ : ℝ} (h : Field d ℓ w) :
    K.Sym d (2*d) linear w :=
  h.shear_sym.clm ((ContinuousLinearMap.compL ℝ Y W Y).flip
    (ContinuousLinearMap.inr ℝ ℝ Y))

/-! ## Other helpers for both applications -/

omit [Epoch] in
theorem exp_ord {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    ordinary.Dom (Real.exp t) 1 := by
  obtain ⟨a, ha⟩ := ht.exists_cv
  exact (ha.post Real.continuous_exp.continuousAt).dom

omit [Epoch] in
theorem exp_zero {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    K.Mag 0 (Real.exp t) := by
  have hn := exp_ord (show ordinary.Dom (-t) 1 by dominance)
  simp only [Real.exp_neg] at hn
  dominance [exp_ord ht]

omit [Epoch] in
theorem dir_cv {m b : ℝ} {x y : ℋ (X 3)}
    (hy : K.Mag m y) (h : K.Bd b (x-y)) (hb : b < m) :
    Cv (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) 0 := by
  have hx : K.Mag m x := by dominance
  apply cv_zero_iff.mpr
  have hb' : K.Bd (b-m) (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) := by
    bdrew [h]
    simp only [sub_self]
    exact .zero
  dominance only [hb', hb]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver
