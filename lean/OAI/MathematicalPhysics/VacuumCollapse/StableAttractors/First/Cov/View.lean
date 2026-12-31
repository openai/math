module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Console
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBoxRead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Flight
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment

/-!
# Plane test at the detector

We pin down a plane list (`playlist`) at each event from the **base**
frozen spectrum and leading plane amplitudes. We verify the short-offset
test for the **comparator**, on any Ticket as in `Modulator`. This uses
only the coarsest part of the local stamp accuracy.

* `play_quad`: playlist quadrature by flux weighting.
* `sight`: leading cloud of moving-frame wavelength jets; estimate it
  and check it's a good approximation along the flight (`sighting`).
* `bearing`: desired frequencies, smoothly extended to all slots.
* `sight_eq`: identify sight with the playlist at center.
* `Ticket.picture`: fly to verify the plane test.
* `Ticket.short`: consequently get the mass estimate via `Mass.read`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance
open Torus Beam Gauge Stat Roll
open scoped ComplexConjugate Accelerate
attribute [local instance] Run.curr slot_nonempty
attribute [local instance] Root.matAxes

/-! ## The list -/

section
variable [Trial]

/-- Mesh pitch on active chips. Use an arbitrary nonzero frequency on inactive ones. -/
def address (b : Cell) (x : X 4) (i : Chip) : X 3 :=
  if spark b 0 x i = 0 then 1 else pitch x i

/-- Assignment of spectral plane and amplitude to each wire. -/
def playlist (b : Cell) (x : X 4) : PlaneList Wire where
  xi i := address b x (chip i)
  pol i := i.2.2
  amp i := dust * volty b 0 x (chip i)

lemma dark {b : Cell} {x : X 4} {i : Chip} (hi : spark b 0 x i = 0) : volty b 0 x i = 0 := by
  rw [volty, hi, zero_mul]

lemma dark_amp {b : Cell} {x : X 4} {i : Wire} (hi : spark b 0 x (chip i) = 0) :
    (playlist b x).amp i = 0 := by
  simp [playlist, dark hi]

lemma clear {b : Cell} {x : X 4} (h : Gleam b 0 x) : Temporal (b.g x) := by
  simpa using h.temporal

/-- Adapt a test function: from integrating against d (spectral density) to
integrating against the gas density on frequency. -/
def divideFlux (b : Cell) (x : X 4) (f : X 3 → ℂ) (ξ : X 3) : ℂ :=
  (fluxwt (b.g x) ξ)⁻¹ • f ξ

lemma divide_quad {b : Cell} {x : X 4} (h : Gleam b 0 x) (i : Chip) (f : X 3 → ℂ) :
    dust ^ 2 • amount b 0 x i • divideFlux b x f (pitch x i) =
    (((dust * volty b 0 x i : ℝ) : ℂ)^2 * f (address b x i)) := by
  rw [h.amount_eq]
  by_cases hi : spark b 0 x i = 0
  · simp [dark hi]
  have hf := Path.Venue.fw ⟨clear h, h.hard i hi⟩
  rw [address, ite_eq_right hi, divideFlux, show (0 : Cell).g x = 0 from rfl, add_zero,
    mul_smul, smul_inv_smul₀ hf.ne', smul_smul, ← Complex.ofReal_pow, mul_pow]
  rfl

lemma divide_spec (b : Cell) (x : X 4) (f : X 3 → ℂ) (ξ : X 3) :
    density b 0 x ξ • divideFlux b x f ξ = ((spectrum b).d x ξ : ℂ) * f ξ := by
  rw [divideFlux, smul_smul, ← Complex.real_smul, ← div_eq_mul_inv]
  rfl

end

namespace Setting

variable [Run] {b : ℋ Cell} {x : ℋ (X 4)} (h : Setting (-2) b 0 x)
include h

lemma play_hard (i : ℋ Wire) : N.Mag 0 ((playlist b x).xi i) := by
  by_cases hs : Ev (spark b 0 x (chip i) = 0)
  · have hn : Ev (‖(playlist b x).xi i‖ = 1) := by
      evt [hs] with hs
      simp [playlist, address, hs]
    dominance only [hn]
  have hs' := Ev.not_iff.mpr hs
  refine (h.pitch_mag _ hs').congr ?_
  evt [hs'] with hs'
  simp [playlist, address, hs']

lemma play_active : Ev (∀ i, (playlist b x).amp i ≠ 0 →
    (spectrum b).d x ((playlist b x).xi i) ≠ 0) := by
  evt [h.gleam, h.density_sum] with hg hd
  intro i hi
  have hs : spark b 0 x (chip i) ≠ 0 := fun he => hi (dark_amp he)
  simp only [playlist, address, ite_eq_right hs]
  apply div_ne_zero _ (Path.Venue.fw ⟨clear hg, hg.hard _ hs⟩).ne'
  rw [hd]
  apply ne_of_gt
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i.1, Finset.mem_univ _, ?_⟩
  have hu := spot_u_pos (x := x) hg.ne i.1
  change (_ / u (spot x x i.1))^2 > 0
  apply sq_pos_of_ne_zero
  apply div_ne_zero _ hu.ne'
  rw [pitch]
  erw [inv_smul_smul₀ hu.ne']
  exact hs

/-- Playlist quadrature: squared amplitudes give integration against spectrum
up to negligible even with a slow modulation. -/
lemma play_quad (f : ℋ (Polar → X 3 → ℂ)) (c e : ℝ) (hc : c < 1)
    (hf : ∀ j (ξ : ℋ (X 3)), N.Mag 0 ξ →
      N.g.Sym ⊤ (f j) ξ (fun _ => N.val ^ c) (N.val ^ e)) :
    N.Negl ((∑ i, (((playlist b x).amp i : ℂ)^2 *
        f ((playlist b x).pol i) ((playlist b x).xi i))) -
      ∑ j, ∫ ξ, ((spectrum b).d x ξ : ℂ) * f j ξ) := by
  have ht : InBank (b.g x) := by simpa using h.coast
  have hu (j : Polar) (ξ : ℋ (X 3)) (hξ : N.Mag 0 ξ) :
      N.g.Sym ⊤ (divideFlux b x (f j)) ξ (fun _ => N.val ^ max c 0) (N.val ^ e) := by
    have hs := Path.Spot.mk ht hξ
    have hu : N.g.Sym ⊤ (fluxwt (b.g x)) ξ 1 1 :=
      (thenSym (fits_pair (Fits.const (b.g x)) Fits.id) hs.flux_sym :)
    have hm := hs.flux_mag
    have hi := hu.inv (by dominance only [hm]) (by dominance only [hm])
    have hi' : N.g.Sym ⊤ _ ξ (fun _ => N.val ^ max c 0) _ :=
      hi.cost fun i => by simp only [Pi.one_apply]; dominance only []
    exact (hi'.smul ((hf j ξ hξ).cost fun _ => by dominance only [])).mono (by dominance only [])
  have hq j := (h.quadrature (le_max_right ..) (max_lt hc zero_lt_one) (hu j)).2
  intro p
  apply Scale.bd_iff_dom.mpr
  refine (Dom.sum Finset.univ fun j _ => (hq j p).dom).congr ?_
  evt [h.gleam] with hg
  rw [Finset.sum_sub_distrib, Finset.sum_comm, sum_tapWire]
  simp only [divide_spec, divide_quad hg]
  rfl

end Setting

/-! ## The leading cloud -/

/-- Leading stamp at one slot without dust, after adjustment for relative units (u). -/
def cloud [Trial] (b : Cell) (w : List (Fin 4)) (j : Port) (z : X 4) :=
  u z ^ w.length • groove b w z (η tick j) j.2

section
variable [Run]

lemma cloud_supp {b : ℋ Cell} (hb : Background b) (w : List (Fin 4)) :
    Ev (∀ j, tsupport (cloud b w j) ⊆ tsupport (zone 1)) := by
  evt [bulb_scene hb, zone_spec 1] with ha h
  intro j
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  have hc : Path.scene spanR (z, η tick j) :=
    ha _ (groove_supp _ w (subset_tsupport _ fun he => hz (by
      change groove b w z (η tick j) = 0 at he
      simp [cloud, he])))
  have he : zone 1 z = 1 := (h.2.2.1 z hc.1).eq_of_nhds
  exact subset_tsupport _ (show zone 1 z ≠ 0 from he ▸ one_ne_zero)

lemma cloud_aloft {b : ℋ Cell} (hb : Background b) (w : List (Fin 4)) (j : ℋ Port)
    (i : ℋ ℤ) : Aloft (cloud b w j ∘ atPatch i) := by
  refine aloft_patch ?_ ?_
  · evt [frame_ok, cloud_supp hb w] with h hc
    exact fun _ hz => h.inner _ (hc _ hz)
  · intro y hy
    let z : ℋ (X 4) := atPatch i y
    refine thenSym (g := cloud b w j) (atPatch_sym hy).drift.fits_one ?_
    obtain ⟨a, ha⟩ := Ev.exists_const j.2
    have hc := thenSym (fits_pair Fits.id (Fits.const (η tick j)))
      (groove_sym hb w (z, η tick j))
    have hm : N.g.Sym ⊤ (fun y => groove b w y (η tick j) j.2) z 1 1 :=
      (hc.apply a).congr (ha.mono fun he => by simp [he, Function.uncurry])
    exact (((u_sym hy).pow w.length).smul hm).mono (by dominance only [])

end

/-- Cloud row including dust. -/
def fog [Trial] (b : Cell) (w : List (Fin 4)) (z : X 4) : Stack :=
  fun j => dust • cloud b w j z

lemma gain_plate [Trial] (hs : FrameOK) {b : Cell} {w : List (Fin 4)}
    (hc : ∀ j, tsupport (cloud b w j) ⊆ tsupport (zone 1)) (z : X 4) :
    EQGain w z (plate z (groove b w (torCell z))) = fog b w z := by
  funext j
  unfold EQGain
  split
  · rename_i hz
    change u z ^ w.length • conj (phase j z) • dust • phase j z • (_ : Tay.MX ℂ) = _
    rw [smul_comm _ dust, smul_comm _ dust, smul_smul (conj _) _,
      mul_comm (conj _), phase_mul_conj, one_smul, Large_tile (hs.inner _ hz)]
    rfl
  · rename_i hz
    have he : cloud b w j z = 0 := by
      by_contra h
      exact hz (hc _ (subset_tsupport _ h))
    simp [fog, he]

variable {τ : ℝ}

lemma Ticket.cut_fit [Run] [Cut] {s : ℋ (Studio τ)} {r : ℋ Input} (h : Ticket s r)
    (i : ℋ ℤ) (w : List (Fin 4)) (z : ℋ (X 4)) :
    Row (cutout (whole s r i) w z - plate z (groove (focus i s.b) w (torCell z))) tick := by
  have hi := (h.stamps i w).depart z .full
  have ht : Row (cutout (whole s r i) w z - cutout (dye s.toStage i) w z) tick :=
    hi.up (by dominance only [tick_mag, Tab.small .full])
  simpa only [sub_add_sub_cancel] using ht.add (h.ready.plate_fit i w z)

/-- Pointwise in the cylinder the demodulated row is close to the fog prediction,
to wavelength accuracy, even though fog knows nothing of the metric insertion. -/
lemma Ticket.fogged [Run] [Cut] {s : ℋ (Studio τ)} {r : ℋ Input} (h : Ticket s r)
    (i : ℋ ℤ) (w : List (Fin 4)) (z : ℋ (X 4)) :
    Row ((fun j => dust • demod (whole s r i) w j z) - fog (focus i s.b) w z) tick := by
  refine (gain_row w z (fun _ => h.cut_fit i w z)).cong ?_
  have hw : Ev (Woven (whole s r i)) := h.woven i .full
  evt [frame_ok, hw, cloud_supp (background_focus h.ready.bg i) w] with hs hw hc
  rw [map_sub, gain_cut hs hw, gain_plate hs hc]

def aperture (p : JetProbe) : Tay.MX ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Tay.sym a p.i p.j
      map_add' := by intros; rw [Tay.sym_linear.map_add]; rfl
      map_smul' := by intros; rw [Tay.sym_linear.map_smul]; rfl }

lemma aperture_inject (p : JetProbe) (a : Mat 4) :
    aperture p (injectMX a) = (Tay.sym (R := ℝ) a p.i p.j : ℂ) := by
  change Tay.sym (R := ℂ) (Tay.cx a) p.i p.j = _
  rw [Tay.sym_cx]
  rfl

/-- Fog through probe (symmetrize and take component); on one class. -/
def sight [Trial] (b : Cell) (x : X 4) (c : ClassId) (p : JetProbe) : Port → ℂ :=
  aperture p ∘ fog (focus (pick x c) b) p.w (spot x x c)

lemma sight_uniform [Run] {b : ℋ Cell} (hb : Background b)
    (x : ℋ (X 4)) (c : ℋ ClassId) (p : JetProbe) :
    Row (sight b x c p) 1 := by
  refine Row.clm (dust_row port_card fun j => ?_) ((aperture p).restrictScalars ℝ)
  exact Dom.refl.smul (cloud_aloft (background_focus hb _) p.w j _ _).val

/-- Moving-frame comparison: far end jet row approximated by near end fog,
at the small cost of varying the profile along the hop. -/
lemma Ticket.sighting [Run] [Cut] {s : ℋ (Studio τ)} {r : ℋ Input} (h : Ticket s r)
    {x v : ℋ (X 4)} (hv : Near x v) (c : ℋ ClassId) (p : JetProbe) :
    Row (banked c (midair (whole s r) x (hop x v) p) - sight s.b x c p) (stride v) := by
  have hr := (h.fogged (pick x c) p.w (spot x (hop x v) c)).up
    (show N.g.Dom tick (stride v) by unfold stride; dominance only [])
  have hq : Row (fog (focus (pick x c) s.b) p.w (spot x (hop x v) c) -
      fog (focus (pick x c) s.b) p.w (spot x x c)) (stride v) := by
    refine dust_row port_card fun j => ?_
    simp only [Pi.sub_apply, fog, ← smul_sub]
    exact Dom.refl.smul ((cloud_aloft (background_focus h.ready.bg _) _ _ _).drift hv)
  refine ((hr.add hq).clm ((aperture p).restrictScalars ℝ)).cong ?_
  evt []
  rw [sub_add_sub_cancel]
  funext j
  rw [Function.comp_apply, Pi.sub_apply, map_sub]
  rfl

/-! ## Smooth frequency for the flights -/

def pointer [Trial] (b : Cell) (p : Phase) : X 4 :=
  veil 1 spanR p • tick • massPoint b p

lemma massPoint_pitch [Trial] (b : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) :
    massPoint (focus (pick x i.1) b) (spot x x i.1, η tick i.2) =
      freq • (spectrum b).k x (pitch x (chip i)) := by
  change freq • u (spot x x i.1) • Ray.cov (b.g (lab (pick x i.1) _)) 0 _ =
    freq • Ray.cov _ _ (u (spot x x i.1) • _)
  rw [Ray.cov_dil_null _ (spot_u_pos hx _).le, spot, lab_patch]
  rfl

/-- Smooth frequency multiplier extending the actual frequencies on active slots. -/
def bearing [Trial] (b : Cell) (x : X 4) (c : ClassId) (j : Port) :=
  pointer (focus (pick x c) b) (spot x x c, η tick j)

section
variable [Run]

lemma pointer_sym {b : ℋ Cell} (hb : Background b) (p : ℋ Phase) :
    N.g.Sym ⊤ (pointer b) p 1 1 := by
  refine Sym.of_tsupport fun hx => ?_
  have ha := sail.active 1 (hx.mono fun hx => tsupport_smul_subset_left _ _ hx)
  have hc : N.g.Dom tick tick := .refl
  exact ((sail.veil_sym 1 p).smul ((Sym.const hc).smul (point_sym ha hb))).mono
    (by dominance only [tick_mag, nfreq])

lemma bearing_taut {b : ℋ Cell} (hb : Background b) (x : ℋ (X 4))
    (c : ℋ ClassId) (a : Fin 4) : Taut (whim (bearing b x c) a) := by
  let B : ℋ Cell := focus (pick x c) b
  refine taut (r := fun y => Complex.I * pointer B (spot x x c, y) a) fun ξ => ?_
  have hs := thenSym (fits_pair (Fits.const (spot x x c)) Fits.id)
    (pointer_sym (background_focus hb (pick x c)) (spot x x c, ξ))
  exact mulUnit (Sym.fixed _) ((hs.apply a).clm Complex.ofRealCLM)

lemma bearing_eq {b : ℋ Cell} {x : ℋ (X 4)} (h : Setting (-2) b 0 x) (c : ℋ ClassId) :
    Ev (∀ j, spark b 0 x (chip (c, j)) ≠ 0 →
      bearing b x c j = (spectrum b).k x ((playlist b x).xi (c, j))) := by
  let i : ℋ ℤ := pick x c
  have hs := (h.amp_spec i).2
  evt [hs, zone_spec 1, h.ne] with hs hz hx
  intro j hj
  have hm : Path.scene spanR (spot x x c, η tick j) := hs (subset_tsupport _ hj)
  have he : zone 1 (spot x x c) = 1 := (hz.2.2.1 _ hm.1).eq_of_nhds
  simp only [playlist, address, ite_eq_right hj]
  rw [bearing, pointer, Path.veil_eq 1 span_ge _ hm.2, he, one_smul]
  erw [massPoint_pitch b hx (c, j), smul_smul, tick_mul_freq, one_smul]

end

/-! ## Cloud/list identity -/

section
variable [Trial]

lemma cloud_eq (b : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) (w : List (Fin 4)) :
    cloud (focus (pick x i.1) b) w i.2 (spot x x i.1) =
      Complex.I ^ w.length • injectMX (tuneJet b 0 x i w) := by
  rw [tuneJet_patch b 0 hx, patch_bulb, show (0 : Cell).g = 0 from rfl,
    add_zero, map_smul, smul_comm (Complex.I ^ _)]
  rfl

/-- Identity linking plane-list coefficients with principal jet factors. -/
lemma modal_amp (b : Cell) {x : X 4} (hx : x ≠ 0) (i : Wire) (w : List (Fin 4)) :
    dust • tuneJet b 0 x i w =
      let s := spectrum b
      let q := playlist b x
      q.amp i • (w.map (s.k x (q.xi i))).prod • s.pol x (q.xi i) (q.pol i) := by
  rw [tuneJet_eq b 0 hx i, show (0 : Cell).g x = 0 from rfl, add_zero]
  simp only [playlist, address, spectrum, mul_smul]
  split
  · rename_i hi; simp [dark hi]
  rfl

/-- Thus the probe read of the fog gives exactly the plane-list entries at center. -/
lemma sight_eq {b : Cell} {x : X 4} (h : Gleam b 0 x) (i : Wire) (p : JetProbe) :
    sight b x i.1 p i.2 =
      let s := spectrum b
      let q := playlist b x
      q.amp i * pdsSymbol p.w (s.k x (q.xi i)) * s.pol x (q.xi i) (q.pol i) p.i p.j := by
  let s := spectrum b
  let q := playlist b x
  have hm : q.xi i ≠ 0 := by
    change address _ _ _ ≠ _
    unfold address
    split
    · exact fun he => one_ne_zero (α := ℝ) (congrFun he 0)
    · exact h.hard _ (by assumption)
  have hc := Path.Venue.null ⟨clear h, hm⟩
  have hs : (s.pol x (q.xi i) (q.pol i)).Symm :=
    (hc.constraints (Root.polar_spec.kernel hc _)).1
  simp only [sight, Function.comp_apply, fog, cloud_eq b h.ne, pdsSymbol_eq]
  rw [smul_comm dust, ← map_smul, modal_amp _ h.ne]
  rw [map_smul, aperture_inject, Tay.sym_linear.map_smul, Tay.sym_linear.map_smul, Tay.sym_eq hs]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

end

namespace Setting
variable [Run] {b : ℋ Cell} {x : ℋ (X 4)} (h : Setting (-2) b 0 x)
include h

/-- Advancing the probe multiplies by i times the corresponding frequency
component; true also at inactive slots. -/
lemma sight_step (c : ℋ ClassId) (p : JetProbe) (a : Fin 4) :
    Ev (sight b x c (advance a p) = whim (bearing b x c) a * sight b x c p) := by
  evt [h.gleam, bearing_eq h c] with h he
  funext j
  rw [Pi.mul_apply]
  simp only [whim, show ∀ p, sight b x c p j = _ from sight_eq h (c, j), advance, pdsSymbol_cons]
  by_cases hj : spark b 0 x (chip (c, j)) = 0
  · simp [dark_amp hj]
  rw [he j hj]
  ring

/-- Reading the playlist at offset v uses the same frequencies for the phases. -/
lemma sight_look (c : ℋ ClassId) (p : JetProbe) (v : ℋ (X 4)) :
    Ev (banked c (look (spectrum b) x (playlist b x) p v) =
      vapour (bearing b x c) v * sight b x c p) := by
  evt [h.gleam, bearing_eq h c] with h he
  funext j
  simp only [banked, look, Spectrum.mode, JetProbe.plane, Pi.mul_apply, vapour, pdsSymbol,
    show sight b x c p j = _ from sight_eq h (c, j) p]
  by_cases hj : spark b 0 x (chip (c, j)) = 0
  · simp [dark_amp hj]
  rw [he j hj]
  ring

end Setting

/-! ## Plane test -/

namespace Ticket
variable [Run] [Cut] {s : ℋ (Studio τ)} {r : ℋ Input} (h : Ticket s r)
include h

variable {x : ℋ (X 4)} (hx : Ev (x ≠ 0))
include hx

/-- The smooth multiplier works for the flight plan. -/
lemma schedule (c : ℋ ClassId) :
    Schedule (whole s r) x c (bearing s.b x c) (sight s.b x c) where
  air := h.airplay
  uniform := sight_uniform h.ready.bg x c
  step := (h.ready.dry.setting hx).sight_step c
  localRead p _ hb := h.sighting hb c p
  taut := bearing_taut h.ready.bg x c
  sweeps := h.sweeps _

/-- Plane list test for comparator, in particular the short offset reads. -/
theorem picture :
    PlaneList.Test N (spectrum s.b) x (music (whole s r))
      (decoder (drum (whole s r) x x)) (playlist s.b x) := by
  have hs := h.ready.dry.setting hx
  exact
    { hard := hs.play_hard
      active := hs.play_active
      quadrature := hs.play_quad
      circular := h.airplay.stereo.mono fun hd => (hd x x).circular
      read p b hb := h.airplay.plane_read p ⟨hx, hb⟩ fun c =>
        ⟨_, _, h.schedule hx c, hs.sight_look c p b⟩ }

end Ticket

/-! ## Reading the mass source -/

section
variable [Trial]

/-- Central plane-list value (without conjugate slot). -/
def template (s : Stage) (x : X 4) (i : Wire) : Mat 4 :=
  let q := playlist s.b x
  q.amp i • (spectrum s.b).pol x (q.xi i) (q.pol i)

/-- Mass symbol action there. -/
def traceBox (s : Stage) (x : X 4) (i : Wire) (k : Mass.Index) : ℝ :=
  ∑ j, s.box k j (x, freq • (spectrum s.b).k x ((playlist s.b x).xi i)) *
    template s x i j.1 j.2

lemma mass_row (s : Stage) (x : X 4) (k : Mass.Index) (i : Channel) :
    Mass.row s.box (spectrum s.b) x (playlist s.b x) k i = traceBox s x i.1 k := by
  simp [Mass.row, PlaneList.row, Spectrum.mode, JetProbe.plane, wave, traceBox, template]

lemma template_face (s : Stage) {x : X 4} (hx : x ≠ 0) (i : Wire) :
    dust • face (focus (pick x i.1) s.b) (spot x x i.1, η tick i.2) i.2.2 = template s x i := by
  have h := modal_amp s.b hx i []
  rw [tuneJet_patch s.b 0 hx, patch_bulb, show (0 : Cell).g = 0 from rfl] at h
  simp only [frontJet, add_zero, List.length_nil, pow_zero, List.map_nil, List.prod_nil,
    one_smul] at h
  exact h

/-- This matches our source prescription, so on decoding, the prediction
gives exactly the mass row. -/
lemma sendWeight_eq (s : Stage) {x : X 4} (hx : x ≠ 0) (i : Wire) (a b : Fin 4) :
    sendWeight s x i a b = traceBox s x i (a, b) := by
  rw [sendWeight, Pi.smul_apply, Pi.smul_apply]
  change dust • (source _ _ _ _ _ _ : ℝ) = (_ : ℂ)
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  apply congrArg
  simp only [source, massInk, massPoint_pitch s.b hx, traceBox, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : lab (pick x i.1) (spot x x i.1) = x := lab_patch _ _
  have he : dust * face (focus (pick x i.1) s.b) (spot x x i.1, η tick i.2) i.2.2 j.1 j.2 =
      template s x i j.1 j.2 := by rw [← template_face s hx]; rfl
  rw [hl, mul_left_comm dust, he]
  by_cases hi : spark s.b 0 x (chip i) = 0
  · simp [template, dark_amp hi]
  · simp [playlist, address, hi]

lemma projection_prediction (s : Stage) (hm : ∀ k, s.box k.swap = s.box k)
    (D : ℤ → Spool) {x : X 4} (hx : x ≠ 0) (i : Channel) :
    projection (prediction s D x i) = prediction s D x i := by
  refine Tay.sym_eq (a := prediction s D x i) ?_
  intro a b
  simp only [prediction, sendMat, sendWeight_eq s hx, traceBox,
    show s.box (b, a) = _ from hm (a, b)]

lemma decoded_prediction (s : Stage) (D : ℤ → Spool) {x : X 4} (hx : x ≠ 0)
    (hd : Stereo (drum D x x)) (a b : Fin 4) :
    act (decoder (drum D x x)) (fun i => (prediction s D x i a b : ℂ)) =
      Mass.row s.box (spectrum s.b) x (playlist s.b x) (a, b) := by
  refine (hd.decode (fun i => sendWeight s x i a b)).trans ?_
  funext i
  simp [doublet, mass_row, sendWeight_eq s hx]

lemma crackle_rss (s : Stage) (hm : ∀ k, s.box k.swap = s.box k)
    (D : ℤ → Spool) {x : X 4} (hx : x ≠ 0) (hd : Stereo (drum D x x)) (a b : Fin 4) :
    rss (act (decoder (drum D x x)) (fun i => (s.op (music D i) x a b : ℂ)) -
      Mass.row s.box (spectrum s.b) x (playlist s.b x) (a, b)) =
    rss (fun i => crackle s D x i a b) := by
  rw [← decoded_prediction s D hx hd, ← actC_apply, ← actC_apply, ← map_sub,
    actC_apply, hd.fidelity.iso]
  simp [rss, crackle, projection_prediction s hm D hx, ← Complex.ofReal_sub]

end

/-- Apply the mass estimate on decoded mass action; the row error is exactly
that of our (projected) prediction. -/
public lemma Ticket.short [Run] [Cut] {s : ℋ (Studio τ)} {r : ℋ Input} (h : Ticket s r) :
    Short s.toStage (whole s r) where
  picture _ hx := ⟨_, h.picture hx⟩
  crack x hx := Row.pi fun a => Row.pi fun b => by
    have hr := Mass.read h.ready.good h.ready.op hx (spectrum_regular h.ready.bg)
      wire_card.modt h.airplay.loud (h.picture hx) (a, b)
    refine (hr.dom.trans (by dominance only [tick_mag])).congr ?_
    evt [hx, h.ready.good.symm, h.airplay.stereo] with hx hm hd
    rw [← crackle_rss _ hm _ hx (hd x x)]
    simp only [mul_comm (decoder _ _ _)]
    rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
