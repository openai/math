module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Material
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Booking and mirroring

Build a booking (`Scene.lease`, `Scene.Sound.linked`) from resolution-
independent data. Construct a local relabeling matching any sufficiently
fine smooth motion to that booking, with accurate jet transport
(`Reel.mirror`).

## The contract

Choosing the lease for packet bookings. Near each marker we use
the tangent affine map of the prescribed chart. In booked coordinates
the drift over a time step is the pullback, by this affine map, of
the Eulerian velocity integral (or primitive increment), minus a
frame correction due to movement of the affine map itself. To have
this correction exactly solenoidal we remove its isotropic part,
which is second-order in time by volume preservation.

Everything here is independent of the fine smoothing.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale] [p : Params]

section Contract

section Trace
omit p

def isotropic (B : AsymptoticMatrix3) := (B.trace * (3 : 𝓡)⁻¹) • (1 : AsymptoticMatrix3)

lemma norm_trace_sq (B : AsymptoticMatrix3) (hd : (1 + B).det = 1) :
    ‖B.trace‖ ≤ ‖B‖ ^ 2 := by
  rcases le_total 1 ‖B‖ with h | h
  · trop [norm_trace_ultra B, h]
  rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr (det_add_three B).symm), hd, sub_self]
  trop [norm_trace_ultra B.adjugate, norm_adjugate_le B, norm_det_le B, h]

lemma trace_iso (B : AsymptoticMatrix3) : (isotropic B).trace = B.trace := by
  simp [isotropic]

lemma norm_iso (B : AsymptoticMatrix3) : ‖isotropic B‖ ≤ ‖B.trace‖ := by
  unfold isotropic
  trop []

end Trace

lemma Rate.restrict {f : Field} {L S T b} (h : Rate S L f b) (hs : T ⊆ S) :
    Rate T L f b where
  reg t ht := (h.reg t ht).mono hs
  jet t ht x hx := h.jet t ht x (hs hx)
  lip t ht u hu x hx := h.lip t ht u hu x (hs hx)

variable [FarApart] {z x : AsymptoticVector3} {t u : 𝓡} {P : Field}

lemma Rate.time {f : Field} (h : Rate a.domain raysWide f old)
    (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain) :
    ‖f u x - f t x‖ ≤ old * ‖u - t‖ :=
  (h.sub ht hu).norm hx

lemma Rate.time_J {f : Field} (h : Rate a.domain raysWide f old)
    (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain) :
    ‖SensingAperture.jac f u x - SensingAperture.jac f t x‖ ≤ Q 3 * ‖u - t‖ :=
  (((h.jac domain_roomy).sub ht hu).norm hx).trans (by trop [])

lemma norm_domain (hx : x ∈ a.domain) : ‖x‖ ≤ 1 :=
  hx.1.trans (by trop [])

lemma patch_id (hz : z ∈ a.domain) : Skin (patch z) rays id 1 :=
  ⟨.id, fun _ hx => .id (norm_domain (patch_domain hz hx))
    fun _ hv => le_trans hv (by trop [])⟩

lemma patch_radius (hz : z ∈ a.domain) :
    Skin (patch z) rays (fun x => x - z) (Q (-10)) :=
  ((patch_id hz).sub (Skin.const z)).charge (patch_roomy z) (fun _ hx => hx)

lemma Pool.wind_rate (h : Pool P) : Rate zone inner (wind P) old := by
  apply rate zone_roomy fun _ ht => (h.skin ht).wind
  intro t ht u hu y hy
  unfold wind
  rw [← Matrix.mulVec_sub, norm_axes_mulVec]
  exact h.lip t ht u hu _ (inner_room hy)

lemma Pool.div_wind (h : Pool P) (ht : t ∈ times) (hx : x ∈ zone) :
    (jacobianWithin univ (wind P t) x).trace = 0 := by
  have hy := inner_room hx
  rw [jacobianWithin_wind (h.jet _ ht _ hy).reg, Matrix.trace_mul_comm,
    ← mul_assoc, axes_ortho, one_mul, h.div _ ht _ hy]

lemma Pool.div_sub (h : Pool P) (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ zone) :
    (jacobianWithin univ (wind P u - wind P t) x).trace = 0 := by
  have r := h.wind_rate
  rw [jacobianWithin_sub (r.jet _ hu _ hx).reg.diff (r.jet _ ht _ hx).reg.diff, Matrix.trace_sub,
    h.div_wind hu hx, h.div_wind ht hx, sub_self]

variable [Capacity]

namespace Scene

section
variable (c : Scene)

abbrev J (z) (t) := jac c.X t z

def post (z) (t) (x : AsymptoticVector3) := c.X t z + c.J z t *ᵥ (x - z)

def tilt (z) (t u) := (c.J z t)⁻¹ * (c.J z u - c.J z t)

def correction (z) (t u) (x : AsymptoticVector3) :=
  (c.J z t)⁻¹ *ᵥ (c.X u z - c.X t z) +
    (c.tilt z t u - isotropic (c.tilt z t u)) *ᵥ (x - z)

def send (P : Field) (z) (t u) (x : AsymptoticVector3) :=
  (c.J z t)⁻¹ *ᵥ (wind P u - wind P t) (c.post z t x)

def lease : Lease where
  X := c.X
  drift z t u x :=
    (c.send c.U z t u x - c.correction z t u x, c.send c.variation z t u x)
  clock := c.clock

end

variable {c : Scene}

omit [FarApart] in
lemma post_sub : c.post z u x - c.post z t x =
    c.X u z - c.X t z + (c.J z u - c.J z t) *ᵥ (x - z) := by
  rw [post, post, add_sub_add_comm, Matrix.sub_mulVec]

omit [FarApart] in
lemma drift_fst : (c.lease.drift z t u x).1 =
    (c.J z t)⁻¹ *ᵥ ((wind c.U u - wind c.U t) (c.post z t x) -
      (c.post z u x - c.post z t x)) + isotropic (c.tilt z t u) *ᵥ (x - z) := by
  change c.send _ _ _ _ _ - _ = _
  rw [Matrix.mulVec_sub, post_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, send,
    correction, Matrix.sub_mulVec, tilt]
  abel

namespace Sound

variable (h : c.Sound)
include h

lemma booked : WarpOK c.toScript a.domain c.X :=
  h.warp.restrict domain_deck domain_roomy fun _ _ _ _ => rfl

lemma booked_rate : Rate a.domain raysWide c.X old :=
  h.X_rate.restrict domain_deck

lemma norm_J (hz : z ∈ a.domain) (ht : t ∈ times) : ‖c.J z t‖ ≤ Q 2 :=
  (h.booked.jac_skin ht).norm hz

lemma inv_J (hz : z ∈ a.domain) (ht : t ∈ times) : ‖(c.J z t)⁻¹‖ ≤ Q 2 :=
  (h.booked.inv_skin ht).norm hz

lemma offset (hz : z ∈ a.domain) (ht : t ∈ times) :
    Skin (patch z) rays (fun x => c.post z t x - center) (wi 0.009) := by
  simp only [post, add_sub_right_comm (c.X t z)]
  apply ((Skin.const _).add ((Skin.const _).mulVec (patch_radius hz))).mono
  trop [h.norm_J hz ht, (h.booked.offset ht).norm hz]

lemma post_zone (hz : z ∈ a.domain) (ht : t ∈ times) : MapsTo (c.post z t) (patch z) zone :=
  fun _ hx => zone_iff.mpr ((h.offset hz ht).norm hx)

lemma post_skin (hz : z ∈ a.domain) (ht : t ∈ times) :
    Skin (patch z) rays (c.post z t) 1 := by
  have z := (h.offset hz ht).add (Skin.const center)
  simp only [sub_add_cancel] at z
  exact z.mono (by trop [])

lemma time_post (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ patch z) :
    ‖c.post z u x - c.post z t x‖ ≤ Q 1 * ‖u - t‖ := by
  rw [post_sub]
  trop [h.booked_rate.time ht hu hz, h.booked_rate.time_J ht hu hz, (patch_radius hz).norm hx]

lemma tilt_norm (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) :
    ‖c.tilt z t u‖ ≤ Q 5 * ‖u - t‖ := by
  unfold tilt
  trop [h.inv_J hz ht, h.booked_rate.time_J ht hu hz]

lemma iso_norm (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) :
    ‖isotropic (c.tilt z t u)‖ ≤ Q 10 * ‖u - t‖ ^ 2 := by
  have d : (1 + c.tilt z t u).det = 1 := by
    rw [tilt, J, J, mul_sub, Matrix.nonsing_inv_mul _ (h.booked.unit ht hz),
      add_sub_cancel, Matrix.det_mul, Matrix.det_nonsing_inv, h.booked.det ht hz,
      h.booked.det hu hz]
    simp
  exact (norm_iso _).trans ((norm_trace_sq _ d).trans (by trop [h.tilt_norm hz ht hu]))

lemma correction_skin (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) :
    Skin (patch z) rays (c.correction z t u) (Q 20 * ‖u - t‖) := by
  apply ((Skin.const _).add ((Skin.const _).mulVec (patch_radius hz))).mono
  trop [h.inv_J hz ht, h.booked_rate.time ht hu hz, h.tilt_norm hz ht hu, h.iso_norm hz ht hu,
    times_diff hu ht]

omit h [FarApart] in
lemma correction_div : (jacobianWithin univ (c.correction z t u) x).trace = 0 := by
  unfold correction
  rw [jacobianWithin_affine, Matrix.trace_sub, trace_iso, sub_self]

lemma send_skin (hp : Pool P) (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) :
    Skin (patch z) rays (c.send P z t u) (Q 20 * ‖u - t‖) := by
  have map (x) (hx : x ∈ patch z) : PositiveOrderJetBound rays (c.post z t) x inner := by
    simpa only [sub_add_cancel] using! ((h.offset hz ht).jet x hx).map.add_const center
  exact ((Skin.const _).mulVec ((hp.wind_rate.sub ht hu).comp (h.post_skin hz ht).reg
    map (h.post_zone hz ht))).mono (by trop [h.inv_J hz ht])

lemma send_div (hp : Pool P) (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times)
    (hx : x ∈ patch z) :
    (jacobianWithin univ (c.send P z t u) x).trace = 0 := by
  have hy := h.post_zone hz ht hx
  have hz' := ((h.post_skin hz ht).jet _ hx).reg
  have hf := ((hp.wind_rate.sub ht hu).jet _ hy).reg
  change (jacobianWithin univ
    ((fun y => (c.J z t)⁻¹ *ᵥ y) ∘ (wind P u - wind P t) ∘ c.post z t) x).trace = _
  rw [jacobianWithin_comp₂ _ hf hz', jacobianWithin_mulVec_id,
    show jacobianWithin univ (c.post z t) x = c.J z t from jacobianWithin_affine ..,
    Matrix.trace_mul_comm, ← mul_assoc, J,
    Matrix.mul_nonsing_inv _ (h.booked.unit ht hz), one_mul, hp.div_sub ht hu hy]
  exact (RegularAt.const _).mulVec .id

lemma drift_skin (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) :
    Skin (patch z) rays (c.lease.drift z t u) (Q 20 * ‖u - t‖) := by
  have d := (h.send_skin h.pool hz ht hu).sub (h.correction_skin hz ht hu)
  have v := h.send_skin h.pool_variation hz ht hu
  exact ⟨d.reg.prod v.reg, fun x hx =>
    ((d.jet x hx).prod (v.jet x hx)).mono (by simp)⟩

lemma sol (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ patch z) :
    Sol (c.lease.drift z t u) x := by
  refine ⟨?_, h.send_div h.pool_variation hz ht hu hx⟩
  change (jacobianWithin univ (c.send c.U z t u - c.correction z t u) x).trace = 0
  rw [jacobianWithin_sub ((h.send_skin h.pool hz ht hu).jet _ hx).reg.diff
    ((h.correction_skin hz ht hu).jet _ hx).reg.diff, Matrix.trace_sub,
    h.send_div h.pool hz ht hu hx, correction_div, sub_self]

section
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
variable {S : Set T} {z x : T → AsymptoticVector3} {t : T → 𝓡}

lemma post_ni (hz : NearlyInternalOn z S) (ht : NearlyInternalOn t S) (hx : NearlyInternalOn x S)
    (m : ∀ q ∈ S, t q ∈ times ∧ z q ∈ a.domain) :
    NearlyInternalOn (fun q => c.post (z q) (t q) (x q)) S :=
  (h.booked.joint.app ht hz m).add ((h.booked.jac_joint.app ht hz m).mulVec (hx.sub hz))

end

lemma linked : Linked c c.lease where
  ni_X := h.booked.joint
  rate_X := h.booked_rate.mono (by trop [])
  lower _ ht _ hx _ hy := h.booked.lower ht hx hy
  det _ hz _ ht := h.booked.det ht hz
  anchor := h.booked.anchor
  reg_drift _ hz _ ht _ hu := (h.drift_skin hz ht hu).reg
  jet_drift _ hz _ ht _ hu := (h.drift_skin hz ht hu).jet
  sol_drift _ hz _ ht _ hu _ hx := h.sol hz ht hu hx
  ni_clock := (h.reg.gcd _).ni.onSet
  norm_clock t ht := (h.clock t ht).trans (by trop [])
  lip_clock := h.clock_lip
  chart := rfl
  clock := rfl
  drift z hz t ht u hu x hx := by
    have k : (c.lease.drift z t u x).1 =
        (frozen c.lease (wind c.U) (wind c.variation) z t u x).1 +
          isotropic (c.tilt z t u) *ᵥ (x - z) := drift_fst
    rw [Prod.norm_def, Prod.fst_sub, k, add_sub_cancel_left, Prod.snd_sub]
    apply max_le
    · trop [h.iso_norm hz ht hu, (patch_radius hz).norm hx]
    · rw [sub_eq_zero.mpr (by rfl), norm_zero]
      trop []

end Sound
end Scene

end Contract

/-!
## Booking to material map

The smooth motion can be relabeled near each marker so it gives the
same positions as the booking there. Construct that relabeling as a
small shift; it is uniformly near the identity on the patch, but
much closer as one zooms in to the marker.
-/

section Relabel

section General
omit p

lemma Skin.taylor {S} {f : AsymptoticVector3 → AsymptoticVector3} {b r} {x y}
    (h : Skin S (disk r) f b) (hs : Roomy S r) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - jacobianWithin univ f x *ᵥ (y - x)‖ ≤ b / r ^ 2 * ‖y - x‖ ^ 2 := by
  have j := h.jac hs.open hs.pos Subset.rfl
  rcases le_total r ‖y - x‖ with hl | hl
  · trop [hs.pos, hl, j.norm hx, h.norm hy, h.norm hx]
  have mem (t) (ht : t ∈ Icc (0 : 𝓡) 1) : x + t • (y - x) ∈ S :=
    hs.add hx (by trop [hl, col_unit_le ht])
  apply h.reg.approx_sub hs.open mem
  intro t ht
  rw [← jacobianWithin_mulVec, ← Matrix.sub_mulVec]
  have k := j.lip hs (mem t ht) hx
  rw [add_sub_cancel_left] at k
  trop [hs.pos, k, col_unit_le ht, h.norm hx]

lemma slide_map {S} {w : AsymptoticVector3 → AsymptoticVector3}
    {x} {r} (h : Skin S (disk r) w r) (hx : x ∈ S) :
    PositiveOrderJetBound (disk r) (fun y => y + w y) x (disk r) :=
  let hw := h.jet _ hx
  let hz : 0 ∈ disk r := norm_zero.trans_le ((norm_nonneg _).trans hw.norm)
  (PositiveOrderJetBound.id hz Subset.rfl).add hw.map fun _ ha _ hb => um_add ha hb

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
variable {I : Set T} {S : T → Set AsymptoticVector3}
  {b r : ℝ} {e : T → AsymptoticVector3 → AsymptoticVector3}

/-- Invert a family of small shifts on varying sets. -/
lemma Shift.invert (h : Shift I S (fun _ => disk r) b e)
    (hb : 0 ≤ b) (hr : b < r) (hs : ∀ t ∈ I, Roomy (S t) r) :
    ∃ w, Shift I S (fun _ => disk r) b w ∧ ∀ t ∈ I, ∀ x ∈ S t,
      w t x = e t (x + w t x) := by
  have rp := hb.trans_lt hr
  have mem {w} (hw : Shift I S (fun _ => disk r) b w) {t} (ht : t ∈ I) :
      MapsTo (fun x => x + w t x) (S t) (S t) :=
    fun _ hx => (hs t ht).add hx (((hw.skin ht).norm hx).trans hr.le)
  refine shift (fun t ht => (hs t ht).fits) hb (fun w t x => e t (x + w t x)) ?_
    (div_nonneg hb rp.le) ((div_lt_one rp).mpr hr) ?_
  · intro w hw
    refine ⟨h.ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add hw.ni))
      (fun _ hx => ⟨hx.1, mem hw hx.1 hx.2⟩), ?_⟩
    intro t ht
    exact (h.skin ht).comp (RegularOn.id.add (hw.skin ht).reg)
      (fun _ hx => slide_map ((hw.skin ht).mono hr.le) hx) (mem hw ht)
  · intro w z _ hw hz gap t ht x hx
    refine ((h.skin ht).lip (hs t ht) (mem hw ht hx) (mem hz ht hx)).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left (gap t ht x hx) (div_nonneg hb rp.le)

end General

variable [FarApart] [Capacity] {c : Scene} (r : Reel c)
variable {z x : AsymptoticVector3} {t u : 𝓡}

/-- Patchwise map from booked to material labels. -/
structure Lens where
  ψ : AsymptoticVector3 → Field
  ni : NearlyInternalOn (fun p : AsymptoticVector3 × 𝓡 × AsymptoticVector3 => ψ p.1 p.2.1 p.2.2)
    {p | p.1 ∈ a.domain ∧ p.2.1 ∈ times ∧ p.2.2 ∈ patch p.1}
  skin : ∀ {z t}, z ∈ a.domain → t ∈ times →
    Skin (patch z) rays (ψ z t) 1
  maps : ∀ {z t}, z ∈ a.domain → t ∈ times → MapsTo (ψ z t) (patch z) (patch z)
  match_post : ∀ {z t}, z ∈ a.domain → t ∈ times →
    EqOn (r.F t ∘ ψ z t) (c.post z t) (patch z)

namespace Reel

lemma miss (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    ‖c.post z t x - r.F t x‖ ≤ max (V (-0.91)) (Q 4 * ‖x - z‖ ^ 2) := by
  have xd := patch_domain hz hx
  rw [norm_sub_rev, ← sub_add_sub_cancel _ (c.X t x), Scene.post, ← sub_sub]
  rw [Scene.J, jac]
  trop [r.close t ht x xd, (r.sound.booked.wide ht).taylor domain_roomy hz xd]

/-- Error in position if one identifies booked and material labels,
in the affine frame. -/
def flaw (p : 𝓡 × AsymptoticVector3) (x) :=
  (c.J p.2 p.1)⁻¹ *ᵥ (c.post p.2 p.1 x - r.F p.1 x)

lemma flaw_shift :
    Shift (times ×ˢ a.domain) (fun p => patch p.2) (fun _ => rays) (Q (-14)) r.flaw where
  ni :=
    (r.sound.booked.inv_joint.ni.comp NearlyInternalOn.id.fst fun _ h => h.1).mulVec
      ((r.sound.post_ni NearlyInternalOn.id.fst.snd
        NearlyInternalOn.id.fst.fst NearlyInternalOn.id.snd fun _ h => h.1).sub
        (r.ok.joint.app NearlyInternalOn.id.fst.fst NearlyInternalOn.id.snd fun _ h =>
          ⟨h.1.1, patch_domain h.1.2 h.2⟩))
  skin := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have f := ((r.ok.wide ht).dirs rays_sub).restrict (patch_domain hz)
    refine ((Skin.const _).mulVec ((r.sound.post_skin hz ht).sub f)).charge (patch_roomy z) ?_
    intro x hx
    trop [r.miss hz ht hx, (patch_radius hz).norm hx, r.sound.inv_J hz ht]

lemma lens : Nonempty (Lens r) := by
  obtain ⟨w, hw, he⟩ := r.flaw_shift.invert (by trop []) (by trop []) fun _ _ => patch_roomy _
  exact ⟨{
    ψ := fun z t x => x + w (t, z) x
    ni := NearlyInternalOn.id.snd.snd.add (hw.ni.comp
      ((NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩))
    skin := fun {z t} hz ht =>
      ((patch_id hz).add (hw.skin (t := (t, z)) ⟨ht, hz⟩)).mono (by trop [])
    maps := fun {z t} hz ht _ hx => (patch_roomy z).add hx
      (((hw.skin (t := (t, z)) ⟨ht, hz⟩).norm hx).trans (by trop []))
    match_post := by
      intro z t hz ht x hx
      have k := congrArg ((c.J z t) *ᵥ ·) (he (t, z) ⟨ht, hz⟩ x hx)
      dsimp only [flaw, Scene.post] at k
      rw [mulVec_inv _ (r.sound.booked.unit ht hz),
        add_sub_right_comm x, Matrix.mulVec_add, ← add_assoc] at k
      exact add_right_cancel (eq_sub_iff_add_eq'.mp k)
  }⟩

end Reel

namespace Lens
variable {r} (l : Lens r)

lemma domain (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    l.ψ z t x ∈ a.domain :=
  patch_domain hz (l.maps hz ht hx)

lemma place (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    r.F t (l.ψ z t x) = c.post z t x :=
  l.match_post hz ht hx

lemma anchor (hz : z ∈ a.domain) : EqOn (l.ψ z tDwell) id (patch z) := by
  intro x hx
  have k := l.place hz dwell_mem_times hx
  rw [Scene.post, Scene.J, r.sound.booked.jac_anchor hz, Matrix.one_mulVec,
    r.sound.booked.anchor _ hz, add_assoc, add_sub_cancel,
    r.ok.anchor _ (l.domain hz dwell_mem_times hx)] at k
  exact add_left_cancel k

lemma close (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    ‖l.ψ z t x - x‖ ≤ max (V (-0.88)) (Q 6 * ‖x - z‖ ^ 2) := by
  have k := r.ok.lower ht (l.domain hz ht hx) (patch_domain hz hx)
  rw [l.place hz ht hx] at k
  trop [k, r.miss hz ht hx]

lemma lip (hz : z ∈ a.domain) (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ patch z) :
    ‖l.ψ z u x - l.ψ z t x‖ ≤ Q 3 * ‖u - t‖ := by
  have xt := l.domain hz ht hx
  have k := r.ok.lower hu (l.domain hz hu hx) xt
  have b : ‖r.F u (l.ψ z t x) - c.post z t x‖ ≤ old * ‖u - t‖ := by
    rw [← l.place hz ht hx]
    exact r.F_rate.time ht hu xt
  rw [l.place hz hu hx, ← sub_sub_sub_cancel_right (c.post z u x) _ (c.post z t x)] at k
  trop [k, b, r.sound.time_post hz ht hu hx]

lemma rate (hz : z ∈ a.domain) : Rate (patch z) rays (l.ψ z) (Q 3) :=
  SensingAperture.rate (patch_roomy z) (fun _ ht => (l.skin hz ht).mono (by trop []))
    fun _ ht _ hu _ hx => l.lip hz ht hu hx

lemma map (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    PositiveOrderJetBound rays (l.ψ z t) x rays := by
  have s := ((l.skin hz ht).sub (Skin.const z)).charge (patch_roomy z)
    (b := Q (-10)) (fun _ hy => l.maps hz ht hy)
  simpa only [sub_add_cancel] using! (s.jet _ hx).map.add_const z

abbrev D (z) (t) := jac (l.ψ z) t

lemma D_skin (hz : z ∈ a.domain) (ht : t ∈ times) :
    Skin (patch z) rays (l.D z t) (Q 10) :=
  ((l.skin hz ht).jac (isOpen_patch z) (patch_roomy z).pos Subset.rfl).mono (by trop [])

lemma jac_place (hz : z ∈ a.domain) (ht : t ∈ times) (hx : x ∈ patch z) :
    r.A t (l.ψ z t x) * l.D z t x = c.J z t := by
  have f := r.ok.regAt ht (l.domain hz ht hx)
  have g := ((l.skin hz ht).jet _ hx).reg
  rw [D, Reel.A, jac, jac, ← jacobianWithin_comp f.diff g.diff,
    jacobianWithin_congr (Filter.mem_of_superset ((isOpen_patch z).mem_nhds hx) (l.match_post hz ht))]
  exact jacobianWithin_affine ..

end Lens

end Relabel

/-!
## Compatibility of packets and smooth motion

Time increments of the booking-to-material map and of the material
displacement are predicted to first order (up to arbitrary tolerance)
by transporting the contract's drift. We prove this on points,
by freezing the arguments in time integrals; uniform spatial jets
then come from ordinary interpolation.
-/

variable [FarApart]

abbrev slack (h t u : 𝓡) := max ‖h‖ (‖u - t‖ ^ 2)

variable {t u : 𝓡} {x : AsymptoticVector3}

lemma Sprayed.freeze {P v : Field} {h} (d : Sprayed h P v) (ht : t ∈ times) (hu : u ∈ times)
    (hx : x ∈ zone) {g : 𝓡 → AsymptoticVector3} (ng : NearlyInternalOn g times)
    (hg : ∀ s ∈ times, ‖g s - v s x‖ ≤ Q 10 * ‖s - t‖) :
    ‖intervalIntegral t u g - (wind P u - wind P t) x‖ ≤ Q 10 * slack h t u := by
  let f := fun s => v s x
  have sub := times_sub ht hu
  have n : NearlyInternalOn f (uIcc t u) := (regular_time d.reg x).ni.onSet
  have b : ‖intervalIntegral t u g - intervalIntegral t u f‖ ≤ ‖u - t‖ * (Q 10 * ‖u - t‖) := by
    rw [← intervalIntegral_sub (ng.mono sub) n]
    apply norm_intervalIntegral_le ((ng.mono sub).sub n)
    intro s hs
    exact (hg s (sub hs)).trans (mul_le_mul_of_nonneg_left
      (norm_le_norm_of_abs_le_abs
        (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hs))) (Real.exp_nonneg _))
  rw [Pi.sub_apply, ← sub_add_sub_cancel _ (intervalIntegral t u f)]
  trop [b, d.primitive ht hu hx]

variable [Capacity] {c : Scene} (r : Reel c)

namespace Reel

lemma along {P v} (d : Sprayed r.h P v) (ht : t ∈ times) (hu : u ∈ times)
    (hx : x ∈ a.domain) :
    ‖v u (r.F u x) - v u (r.F t x)‖ ≤ Q 10 * ‖u - t‖ := by
  have z := (d.skin hu).lip zone_roomy (r.ok.in_zone hu hx) (r.ok.in_zone ht hx)
  trop [z, r.F_rate.time ht hu hx]

lemma freeze_F (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain) :
    ‖r.F u x - r.F t x - (wind c.U u - wind c.U t) (r.F t x)‖ ≤ Q 10 * slack r.h t u := by
  have n := r.ok.joint.curve hx
  rw [← intervalIntegral_eq_sub_of_derivWithin ordConnected_Icc n (r.traj x hx).deriv ht hu]
  exact r.vel.freeze ht hu (r.ok.in_zone ht hx)
    (r.vel.reg.ni.after (NearlyInternalOn.id.prod n)) fun _ hs => r.along r.vel ht hs hx

lemma freeze_pull (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain) :
    ‖r.A t x *ᵥ (pull r.motion u - pull r.motion t) x -
      (wind c.variation u - wind c.variation t) (r.F t x)‖ ≤ Q 10 * slack r.h t u := by
  have n := r.joint_source.curve hx
  have j := n.mono (times_sub ht hu)
  rw [Pi.sub_apply, r.pull_sub ht hu hx, ← intervalIntegral_const_mulVec j]
  apply r.variation.freeze ht hu (r.ok.in_zone ht hx) ((NearlyInternalOn.const _).mulVec n)
  intro s hs
  have a := r.along r.variation ht hs hx
  rw [← r.A_source hs hx] at a
  rw [← sub_add_sub_cancel _ (r.A s x *ᵥ r.source s x), ← Matrix.sub_mulVec]
  have b := r.F_rate.time_J hs ht hx
  rw [norm_sub_rev t] at b
  trop [a, b, (r.source_skin hs).norm hx]

lemma transport (ht : t ∈ times) (hu : u ∈ times) (hx : x ∈ a.domain)
    {y} (hy : y ∈ a.domain) (hyx : ‖y - x‖ ≤ Q 3 * ‖u - t‖) :
    ‖r.A t x *ᵥ (y - x) + ((wind c.U u - wind c.U t) (r.F t x) -
      (r.F u y - r.F t x))‖ ≤ Q 10 * slack r.h t u := by
  let w := (wind c.U u - wind c.U t) (r.F t x)
  have f : ‖r.F u x - r.F t x - w‖ ≤ Q 10 * slack r.h t u := r.freeze_F ht hu hx
  have s := (r.ok.wide hu).taylor domain_roomy hx hy
  change ‖_ - r.A u x *ᵥ _‖ ≤ _ at s
  rw [show r.A t x *ᵥ (y - x) + (w - (r.F u y - r.F t x)) =
    -(r.F u x - r.F t x - w) -
      (r.F u y - r.F u x - r.A u x *ᵥ (y - x)) - (r.A u x - r.A t x) *ᵥ (y - x) by
        rw [Matrix.sub_mulVec]
        abel]
  trop [f, s, hyx, r.F_rate.time_J ht hu hx]

variable {ε : ℝ}

lemma pay (ht : t ∈ times) (hx : x ∈ a.domain) (hh : ‖r.h‖ ≤ ε / Q 100)
    {z : AsymptoticVector3} (hz : ‖r.A t x *ᵥ z‖ ≤ Q 20 * slack r.h t u) :
    ‖z‖ ≤ err ε t u := by
  have i : ‖(r.A t x)⁻¹‖ ≤ Q 2 := (r.ok.inv_skin ht).norm hx
  unfold err
  rw [← inv_mulVec _ (r.ok.unit ht hx) z]
  trop [hz, i, hh]

end Reel

namespace Lens
variable {r} (l : Lens r) {ε : ℝ} {z : AsymptoticVector3}

lemma jump (hh : ‖r.h‖ ≤ ε / Q 100) (hz : z ∈ a.domain) (ht : t ∈ times)
    (hu : u ∈ times) (hx : x ∈ patch z) :
    ‖l.ψ z u x - l.ψ z t x + l.D z t x *ᵥ (c.lease.drift z t u x).1‖ ≤ err ε t u := by
  have xt := l.domain hz ht hx
  apply r.pay ht xt hh
  have k := r.transport ht hu xt (l.domain hz hu hx) (l.lip hz ht hu hx)
  rw [l.place hz ht hx, l.place hz hu hx] at k
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, l.jac_place hz ht hx, Scene.drift_fst,
    Matrix.mulVec_add, mulVec_inv _ (r.sound.booked.unit ht hz), ← add_assoc]
  trop [k, r.sound.iso_norm hz ht hu, r.sound.norm_J hz ht, (patch_radius hz).norm hx]

lemma jump_pull (hh : ‖r.h‖ ≤ ε / Q 100) (hz : z ∈ a.domain) (ht : t ∈ times)
    (hu : u ∈ times) (hx : x ∈ patch z) :
    ‖(pull r.motion u - pull r.motion t) (l.ψ z t x) -
      l.D z t x *ᵥ (c.lease.drift z t u x).2‖ ≤ err ε t u := by
  have xt := l.domain hz ht hx
  apply r.pay ht xt hh
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, l.jac_place hz ht hx,
    show (c.lease.drift z t u x).2 = c.send c.variation z t u x from rfl,
    Scene.send, mulVec_inv _ (r.sound.booked.unit ht hz), ← l.place hz ht hx]
  exact (r.freeze_pull ht hu xt).trans (by trop [])

lemma mirrors (hh : ‖r.h‖ ≤ ε / Q 100) :
    Mirrors ε r.motion c.lease l.ψ where
  start := rfl
  finish := rfl
  star := rfl
  clock _ _ := rfl
  rate_F := r.F_rate.mono (by trop [])
  rate_pull := r.pull_rate.mono (by trop [])
  sol_pull _ ht _ hx := r.sol_pull ht hx
  pull_anchor _ hx := r.pull_anchor hx
  ni := l.ni
  rate _ hz := (l.rate hz).mono (by trop [])
  close _ hz _ ht _ hx := l.close hz ht hx
  anchor _ hz := l.anchor hz
  place _ hz _ ht := l.match_post hz ht
  incr z hz t ht u hu := by
    have d := r.sound.drift_skin hz ht hu
    have s := (l.D_skin hz ht).mulVec ⟨d.reg.fst, fun _ hx => (d.jet _ hx).fst⟩
    exact ((((l.rate hz).sub ht hu).add s).charge (patch_roomy z)
      (fun _ hx => l.jump hh hz ht hu hx)).jet
  incr_pull z hz t ht u hu := by
    have d := r.sound.drift_skin hz ht hu
    have s := (l.D_skin hz ht).mulVec ⟨d.reg.snd, fun _ hx => (d.jet _ hx).snd⟩
    have f := (r.pull_rate.sub ht hu).comp (l.skin hz ht).reg
      (fun _ hx => (l.map hz ht hx).mono rays_sub) (fun _ hx => l.domain hz ht hx)
    exact ((f.sub s).charge (patch_roomy z) (fun _ hx => l.jump_pull hh hz ht hu hx)).jet

end Lens

lemma Reel.mirror {ε} (hh : ‖r.h‖ ≤ ε / Q 100) : ∃ ψ, Mirrors ε r.motion c.lease ψ :=
  let ⟨l⟩ := r.lens
  ⟨l.ψ, l.mirrors hh⟩

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
