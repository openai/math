module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Light.ShieldLightingCriterion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Seat
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Closing
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.Analysis.AsymptoticField GaugeSpace
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set PortEnvironment MovingDomain Cadence NonlinearStack FinalInsertion
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-! ## Trace arc and clock -/

public section Trace
wvariable Lights HarmonicTransfer.FarApart
variable {j : Port} {x : AsymptoticVector3} {q : Address} {t h : 𝓡}

lemma trace_wander (hx : x ∈ U j) (hq : q.Ordinary) (n)
    (ht : t ∈ stage) (hh : h ∈ (arena (island j)).width t) :
    Wander (traceAt j x q n t).1 (fun z => (traceAt j x q n (t + z * h)).1) (spn (-0.02)) :=
  have r := Lights.ready (island j)
  r.wander ((r.long_ok hx).film _ q n) (r.arc hx hq n) ht hh

lemma trace_arcing (hx : x ∈ U j) (hq : q.Ordinary)
    (ht : t ∈ stage) (hh : h ∈ (arena (island j)).width t) :
    Arcing (shapeAt j x q) t h :=
  have r := Lights.ready (island j)
  let m := trace_wander hx hq 14 ht hh
  have v := flag_valid r.unit
  have hf := (r.long_ok hx).film (e j) q 14
  ⟨(m.D v).fare, (m.Q v).fare, (m.r v).fare, m.eta v,
    MovingDomain.turn_intervalIntegral (hf.ni_Q r.unit) hf.ord hf.mem ht
      (r.ray t ht h hh).2 (m.Q v).bound⟩

/-- At the final normal of a full stamp, late focus and whole clock bound. -/
lemma trace_full (j x) (hx : x ∈ U j) (q : Address) (hq : q.Ordinary)
    (s : Stamp) (hg : s.Good (arena (island j))) (hp : s.Plate 14 x q) :
    Focused (s.lens.focus x) (shapeAt j x q) late ∧
      ∀ t ∈ stage, ‖(shapeAt j x q t).T‖ ≤ ShearAmplifier.cap 731 * bp ^ 2 :=
  have r := Lights.ready (island j)
  have f : (arena (island j)).Full x s q := ⟨hx, hg, hq, hp⟩
  ⟨f.focused r, fun _ ht => (f.long_runs r ht).scale⟩

end Trace

/-!
## Ledger reach

Pet at through-era widths, and vertical shifts at wind width for
the sun test. We cover wind shifts by `Close` with no time
parameter, even though `Pet` itself requires time-dependent
vertical smallness.
-/

section Reach

section
wvariable Lights HarmonicTransfer.FarApart

lemma Close.stay {z y j} (h : Close z y) (hz : z.1 ∈ U j) : y.1 ∈ U j :=
  (Lights.ready (island j)).hop_patch hz h.hop

end

wvariable Settled FinalInsertion.Room
variable {dark : Bool} {t : 𝓡} {v : Stop}

lemma board :
    (pantry dark).ledger.clock.width t = Launch.K.dial.width t := by
  change (desk dark).clock.width t = _
  rw [station_eq]; rfl

lemma fee (h : v ∈ (Ledger.pet (pantry dark).ledger) t) :
    ‖StressInverse.cap width (Era.cap t) v.1‖ < 1 ∧ ‖Room.world.da * v.2‖ < 1 := by
  rw [← desk_cap dark]
  exact max_lt_iff.mp h

wvariable Location HarmonicTransfer.FarApart GridOK Stage Gates

lemma lease (h : v ∈ (Ledger.pet (pantry dark).ledger) t) (z : Stop) :
    Apt.Lease z (z + v) := by
  rw [Apt.Lease, add_sub_cancel_left]
  change max ‖Room.dxStatic * v.1‖ ‖Room.world.da * v.2‖ < 1
  rw [Location.dxStatic]
  have e := StressInverse.Tier.K.H_payZ.trans Era.low_wind
  exact max_lt
    ((StressInverse.cap_mono StressInverse.Tier.K.H_pos e (Era.wind_cap t) _).trans_lt (fee h).1)
    (fee h).2

section
wvariable Opened
open Light

lemma wind_close (z : Stop) {h : 𝓡} (hh : ‖h‖ < Era.wind⁻¹) : Close z (wind z h) := by
  have hv := (Opened.pantry_ok false).epoch.width
    (show star ∈ (pantry false).stars by rw [stars_sun]; rfl) h
    (by rwa [sunlight.width])
  rw [show wind z h = z + h • star.axis by simp [star_axis, wind, Prod.ext_iff]]
  exact Loom.lease_close (lease hv z)

end

wvariable WindingPlacement.Interlude Screen

lemma pet (h : v ∈ (Ledger.pet (pantry dark).ledger) t) (z j) : (hall j).Pet t z (z + v) := by
  have c := Loom.lease_close (lease h z)
  refine ⟨⟨c.1, ?_⟩, c⟩
  rw [Prod.fst_add, add_sub_cancel_left]
  exact ((StressInverse.cap_lt StressInverse.Tier.K.H_pos (Launch.K.H_le t)).mp (fee h).1).2

end Reach

/-!
## Shield guards at the appointment

Entering through a port, with an aligned deformation pair and
tuned normal. Spatial and temporal through the pitch ledger.
Raw-root proxy on the short color prefix; axial slope fixed at
licensed masks and through their shift rooms. Constant norm through
local time excursions in the dwell-color window.
-/

section Shield
open Light Matrix DifferentialLayer

wvariable Lights
variable {j : Port} {z y : Stop} {t : 𝓡}

lemma moon_stage (h : t ∈ moon) : t ∈ stage := by
  have r := Lights.ready (island 0)
  rcases r.moon t t ⟨h, h, by simp [Era.low, (Real.exp_pos _).le]⟩ with d | d
  · exact r.toTimes.deep d.1
  · exact r.ok.sub d.1

lemma sun_stage (h : t ∈ sun) : t ∈ stage :=
  have r := Lights.ready (island 0)
  r.toTimes.deep (r.sun t h).1

wvariable Cheque

/-- Last-dose-zero trace. -/
abbrev tape (j) (z : Stop) := (hall j).F (roll 0) z

wvariable HarmonicTransfer.FarApart

lemma solar (hz : z.1 ∈ U j) (h : t ∈ sun) (n) :
    Firm (rootPath z.1 t) (tape j z n t) (kp (-0.5)) :=
  have r := Lights.ready (island j)
  r.deep_firm hz (Cheque.ordinary budget _ _ hz) n t (r.sun t h).1

namespace Safety
wvariable Haul.Shipper StationLaw
variable {i : I} {F k} (f : Align 0 i.castSucc F) (f' : Normal i k)
include f f'

local notation "val" => Shield.atPt (projectee F k)

lemma get (hz : z.1 ∈ U j) (ht : t ∈ stage) :
    val (t, z) = (tape j z i.castSucc t)⁻¹ᵀ *ᵥ normal j z i := by
  rw [Shield.atPt, projectee, SymbolAlgebra.A.vec_mulVec,
    SymbolAlgebra.A.mat_transpose, SymbolAlgebra.A.mat_adjugate]
  have stamp : Room.world.pathM z F.1 t = (hall j).F (roll 0) z i.castSucc t :=
    congrArg Prod.fst (f j z hz t ht)
  have d : ((hall j).F (roll 0) z i.castSucc t).det = 1 :=
    ((budget.trace hz).path _).det t ht
  rw [← f' j z hz t ht, inv_of_det_one d, ← stamp]

lemma nz (hz : z.1 ∈ U j) (ht : t ∈ stage) : val (t, z) ≠ 0 := by
  rw [get f f' hz ht]
  have tr := budget.trace hz
  exact co_nonzero ((tr.path _).det t ht) (tr.normal i)

section

lemma ray (hz : z.1 ∈ U j) (ht : t ∈ stage) {h}
    (hh : h ∈ (hall j).width t) : Shield.RayBound (fun s => val (t + s * h, z)) 1 := by
  have a := trace_wander hz (Cheque.ordinary budget j z hz) i.castSucc ht hh
  have r := Lights.ready (island j)
  have g : Steady (spn (-0.02)) (val (t, z)) (fun s => val (t + s * h, z)) := by
    conv => arg 2; rw [get f f' hz ht]
    exact (a.co _).congr fun _ hs => get f f' hz ((r.ray t ht h hh).2 _ hs)
  have n := nz f f' hz ht
  refine ⟨_, _, g.bound, (g.inv_dot n).bound, ?_⟩
  rw [norm_inv, ← sq_clen, norm_pow, norm_clen, mul_inv_cancel₀
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr n))]

end

wvariable Location Apt.Keeper

section
wvariable Zoned

lemma ready : Prepared i F k := by
  intro p hp a s hs
  rw [hours] at hs
  obtain ⟨j, hj⟩ := mask_port hp a
  have eq := f j p hj s hs
  have d := congrArg Prod.fst eq
  rw [World.path_beta, f' j p hj s hs, eq]
  have tr := budget.trace hj
  exact ⟨(congrArg det d).trans ((tr.path _).det s hs), tr.flat i s hs⟩

end

wvariable Audience Tuned

lemma move (hz : z.1 ∈ U j) (a : Apt.Recipe.lit i z ≠ 0)
    (ht : t ∈ stage) (h : (hall j).Pet t z y) : ‖val (t, y)‖ = ‖val (t, z)‖ := by
  obtain ⟨_, l, _⟩ := Cheque.check 0 hz a
  have e : normal j y i = normal j z i := l.slope y h.2
  rw [get f f' hz ht, get f f' (h.2.stay hz) ht, e]
  exact ((budget.program j).moves hz ht h i).co _

wvariable Zoned Settled GridOK Opened

lemma ifLit : IfLit (fun z => Apt.Recipe.lit i z ≠ 0) (fun z t => val (t, z)) where
  nz _ hm a _ h := by
    obtain ⟨_, hz⟩ := mask_port hm a
    exact nz f f' hz (moon_stage h)
  low z hm a s hs u hu h := by
    obtain ⟨j, hz⟩ := mask_port hm a
    rw [get f f' hz (moon_stage hs), get f f' hz (moon_stage hu)]
    obtain ⟨_, l, _⟩ := Cheque.check 0 hz a
    exact (budget.program j).moon hz l ⟨hs, hu, h⟩
  proxy z hm a := by
    obtain ⟨j, hz⟩ := mask_port hm a
    obtain ⟨_, l, _⟩ := Cheque.check 0 hz a
    refine ⟨normal j z i, kp (-0.5), by tfast, ?_⟩
    intro h hh x _ _ t ht
    have c : Close z x := wind_close z hh
    have e : normal j x i = normal j z i := l.slope x c
    have r := solar (c.stay hz) ht i.castSucc
    rw [get f f' (c.stay hz) (sun_stage ht), e, basis, ← inv_of_det_one r.f]
    exact (r.wander.co _).fare.bound MovingDomain.zero_mem_slit

lemma guard [AwakeAPI] [PantryAPI] {dark χ ψ}
    (hc : HasMask (Apt.Recipe.lit i) χ)
    (hb : HasMask (Apt.Recipe.buffer i) ψ)
    (mask : ((stock dark).test 0 0).B χ 0) (start : SymbolAlgebra.A.start χ = χ)
    (r : DifferentialLayer.VPred (pantry dark).Ready (projectee F k)) :
    Shield.Guards χ (projectee F k) (pantry dark) 0 := by
  have test := (Opened.pantry_ok dark).kit.test.mp mask
  exact {
    nn := le_rfl
    mask := mask
    fixed := start
    ready := r
    buffer := by
      refine ⟨ψ, ?_, ?_⟩
      · intro p hp
        rw [hc _ hp, hb _ hp]
        exact Apt.Keeper.nested i p.2 hp.2
      · rintro ⟨t, z⟩ hp e
        rw [hb _ hp] at e
        obtain ⟨_, hz⟩ := buffer_port hp.2 (e.trans_ne one_ne_zero)
        exact nz f f' hz (hours ▸ hp.1)
    space := by
      rintro ⟨t, z⟩ hp h x hx
      rw [hc _ hp] at h
      obtain ⟨j, hz⟩ := mask_port hp.2 h
      exact (move f f' hz h (hours ▸ hp.1) (pet hx z j)).le
    time := by
      rintro ⟨t, z⟩ hp h x hx
      rw [hc _ hp] at h
      obtain ⟨_, hz⟩ := mask_port hp.2 h
      rw [board] at hx
      rw [Real.exp_zero]
      exact ray f f' hz (hours ▸ hp.1) hx
    lit := Light.shield dark test.toReady r
      (fun p hp h => (hc p hp).symm.trans_ne h) (ifLit f f')
  }

end Safety
end Shield

/-!
## Appointed slots engage

Upon entry with a pair agreeing on port islands with the trace,
and matching normal and drive, tangent charge vanishes there, so the
tread has to be the instantaneous one on the whole islands (including
dormant positions). Thus an exact
advancing identity for the pair, and indeed stroke agreement.
-/

section Engage
open DifferentialLayer

section
variable {D : Set 𝓡} {a : 𝓡} {r s : Stroke} {μ ν : Path}

/-- Compare to the instantaneous solution with flat tangent restriction. -/
lemma beats (ha : a ∈ D) (good : s.Good D) (flat : s.Flat D ν)
    {f g} (tg : r.Tangent D a μ f r.n)
    (F : EqOn r.F s.F D) (k : r.k = s.k) (rate : EqOn μ ν D)
    (e : EqOn f (fun _ => g) D) (gs : s.Flash D g) : EqOn r.n s.n D := by
  have q := transport_test tg k.symm F.symm rate.symm e.symm
  exact fun t h => (flat.instant_eq good ha q h).trans (gs t h).symm

end

wvariable Location StationLaw Marker Apt.Recipe Tuned Lights

theorem engage (i : I) {σ} {u : SingleAngleGeometry Room.world} {m}
    (f : Align σ i.castSucc u.F)
    (g : u.Good (score true) (slot i))
    (l : SingleAngleGeometry.Launch (score true) (slot i) m) (small : u.small = 0)
    (k : Normal i u.k) (d : Drive σ i (u.d ∘ m)) :
    Align σ i.succ (u.F + u.offset m) ∧ Placement σ i u m := by
  have start : Room.world.start = onset := Location.start
  have ok := Tuned.ok true
  have ha : Room.world.start ∈ stage := hours ▸ ok.world.start
  have tread (j) (z : Stop) (hz : z.1 ∈ U j) :=
    SingleAngleGeometry.tread_ref ok g small l (z := z) (space j hz)
  have rr (j) (z : Stop) (hz : z.1 ∈ U j) : EqOn (Room.world.pathM z u.F.2)
      (fun t => (traceAt j z.1 (roll σ z) i.castSucc t).2) stage :=
    fun t ht => congrArg Prod.snd (f j z hz t ht)
  have p : Placement σ i u m := by
    intro j z hz r s
    have F : EqOn r.F s.F stage := fun t ht => congrArg Prod.fst (f j z hz t ht)
    have K : r.k = s.k := k j z hz _ ha
    have rd := Lights.ready (island j)
    have base := rd.long_ok hz
    have tg := (tread j z hz).tangent
    rw [hours] at tg
    exact ⟨F, K, beats ha (base.stroke _ _ _) ((roll σ z).flat rd.unit base i) tg F K (rr j z hz)
      (fun t ht => d j z hz t ht) (fun _ _ => rfl)⟩
  refine ⟨?_, p⟩
  intro j z hz t ht
  have w := tread j z hz
  have h := hours.symm ▸ ht
  rw [World.pathF, w.child h, w.rate h, start, traceAt, Address.film_succ, Address.rate_succ]
  exact (p j z hz).pose (hours ▸ ok.world.ord) (start ▸ ha) (rr j z hz) ht

wvariable HarmonicTransfer.FarApart GridOK Settled
  Opened Zoned Cheque Haul.Shipper Audience Apt.Keeper

theorem aligned_proof [AwakeAPI] [PantryAPI] : Aligned where
  ready _ := fun f k => Safety.ready f k
  guards _ := fun f k => Safety.guard f k
  step := engage

end Engage

/-!
## Adding reciprocal lengths

For a filed vector of bounded inverse length, two tests to file the
inverse length on the very same ledger. The temporal test is on
full arcs. Spatially no analytic test: costs only a *value* comparison
on real positions, thanks to the spatial petite apertures.

Also, transfer illumination of an inverse length through a small
relative error.
-/

section Length
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {f g : 𝓡 × X → AsymptoticVector3}

lemma lit_proxy {s} (hg : Lit s g) (hs : s.Stable)
    (hi : Lit s (fun p => (clen (f p))⁻¹)) {ρ : ℝ} (hρ : ρ < 1)
    (err : ∀ p ∈ s.box, ‖g p - f p‖ ≤ ρ * ‖f p‖) :
    Lit s (fun p => (clen (g p))⁻¹) :=
  fun _ hx _ hd => (hg hx hd).length_perturb (hi hx hd) hρ fun _ hp => err _ (hs.maps hx hd hp)

variable {X₀} [Model X X₀] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {L : MovingDomain.Ledger X}

lemma file_length (hf : MovingDomain.HasLineExtensionBound L f) (h : L.OK) {A} (hA : 0 ≤ A)
    (size : ∀ p ∈ L.dom, f p ≠ 0 ∧ ‖f p‖⁻¹ ≤ A)
    (time : ∀ p ∈ L.dom, ∀ v ∈ L.clock.width p.1, MovingDomain.Keel (fun u => f (p.1 + u * v, p.2)))
    (space : ∀ p ∈ L.dom, ∀ v ∈ (Ledger.pet L) p.1, ‖f (p.1, p.2 + v)‖ ≤ ‖f p‖) :
    MovingDomain.HasLineExtensionBound L.sheet (fun p => (clen (f p))⁻¹) := by
  have n (p) (hp : p ∈ L.dom) := (clen_pos.mpr (size p hp).1).ne'
  refine ⟨A, .of_slice h hA (hf.ni.clen.inv n) ?_ ?_⟩
  · intro t ht
    have r := (hf.slice h ht).reg (h.slice ht)
    refine ⟨_, .slice_of_cjet h ht hA
      ((r.clen fun _ hx => (size _ hx).1).inv fun _ hx => n _ hx) ?_⟩
    intro x hx
    have c := hf.local_jetNorm h hx (norm_nonneg (f (t, x))) fun v hv => by
      simpa using space _ hx v hv
    exact ((c.clen (size _ hx).1 le_rfl).inv (n _ hx) (norm_clen _).ge).mono (size _ hx).2
  · exact fun p hp v hv => (time p hp v hv).clen_inv.mono (by simpa using (size p hp).2)

end Length

/-!
## Register the ellipse

On the final-entry window. Reciprocal lengths of both vectors and
covectors through the incoming frame; then polynomial expressions
using these reciprocal lengths suffice to recover the ellipse;
clock by primitive. `pay_good` takes care of filing these lengths:
arc and petite comparisons (as in `Safety`, but unmasked on the
cabin); for sun illumination, proxy by raw-root-frame columns,
which are already controlled.
-/

open Matrix

section Algebra
open scoped Estimates Rules

/-- Read column or (true) dual column. -/
def readout : Bool → AsymptoticVector3 → AsymptoticMatrix3 → AsymptoticVector3
  | false, k, F => F *ᵥ k
  | true, k, F => F.adjugateᵀ *ᵥ k

lemma Wander.read {F G δ} (h : Wander F G δ) (b k) :
    Steady δ (readout b k F) (fun t => readout b k (G t)) := by
  cases b
  · exact h.column k
  · rw [readout, ← inv_of_det_one h.f]
    exact (h.co k).congr fun t ht => by rw [readout, ← inv_of_det_one (h.g t ht)]

lemma size_read {F : AsymptoticMatrix3} {k : AsymptoticVector3} {c : ℝ} (b) (hk : k ≠ 0)
    (d : F.det = 1) (hf : ‖F‖ ≤ c) (hc : 1 ≤ c) :
    readout b k F ≠ 0 ∧ ‖readout b k F‖⁻¹ ≤ c ^ 2 / ‖k‖ := by
  have l : ‖k‖ ≤ c ^ 2 * ‖readout b k F‖ := by
    cases b
    · have : k = F⁻¹ *ᵥ readout false k F := by
        rw [readout, mulVec_mulVec, im d, one_mulVec]
      trop [unimod d, congrArg norm this, hf]
    · have : k = Fᵀ *ᵥ readout true k F := by
        rw [readout, mulVec_mulVec, ← transpose_mul, adj_mul_cancel d, transpose_one, one_mulVec]
      trop [congrArg norm this, hf, hc]
  rw [← norm_pos_iff]
  constructor <;> trop [norm_pos_iff.mpr hk, l, hc]

/-- Polynomial reconstruction. Input axial column, dual kx and ky,
and reciprocal lengths of the axial column and ky. -/
def register (d x y : AsymptoticVector3) (a b : 𝓡) : PlaneKinematics.Shape × 𝓡 × 𝓡 :=
  ((((d ⬝ᵥ d) * b ^ 2, -(y ⬝ᵥ x) * b ^ 2), (d ⬝ᵥ d) * a), (y ⬝ᵥ y) * a ^ 2, a)

abbrev record (s : PlaneKinematics.Shape) := (s, s.Q⁻¹, s.D⁻¹)

lemma register_tri {R : GramTriple} (h : R.Valid) :
    record R.shape = register R.d R.kx R.ky (clen R.d)⁻¹ (clen R.ky)⁻¹ := by
  have y : (clen R.ky)⁻¹ ^ 2 = (gramY R)⁻¹ := by rw [inv_pow, sq_clen, gramY]
  have d : R.d ⬝ᵥ R.d = R.shape.D ^ 2 := (sq_clen _).symm
  rw [register, d, y]
  refine Prod.ext (Prod.ext (Prod.ext (Ellipse.Q h) ?_) ?_) (Prod.ext ?_ rfl)
  · simpa [side, PlaneKinematics.Shape.η] using Ellipse.eta h 0
  · change R.shape.D = R.shape.D ^ 2 * R.shape.D⁻¹
    have := h.shape_pos.2
    field_simp
  · change R.shape.Q⁻¹ = gramY R * R.shape.D⁻¹ ^ 2
    rw [Ellipse.Q h, _root_.mul_inv_rev, inv_inv, inv_pow]

abbrev pay (b) (k) (F : AsymptoticMatrix3) := (clen (readout b k F))⁻¹

lemma register_push {F : AsymptoticMatrix3} (d : F.det = 1) {R : GramTriple} (h : R.Valid) :
    record (figure R F) =
      register (readout false R.d F) (readout true R.kx F) (readout true R.ky F)
        (pay false R.d F) (pay true R.ky F) := by
  rw [figure, register_tri (h.push d), GramTriple.push_d, h.push_kx d, h.push_ky d, inv_of_det_one d]
  rfl

end Algebra

wvariable Room InsertionBounds HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  Act Encore HarmonicTransfer.Material.Farm LaunchLabels.Address
variable {j : Port} {z : Stop} {t w : 𝓡}

/-! ### Polynomial operations -/

lemma register_good {d x y a b} (hd : FiledLit j d) (hx : FiledLit j x) (hy : FiledLit j y)
    (ha : FiledLit j a) (hb : FiledLit j b) :
    FiledLit j (fun z t => register (d z t) (x z t) (y z t) (a z t) (b z t)) := by
  constructor
  · apply LineExtensionBound.filed
    unfold register
    jets [hd.1.loan, hx.1.loan, hy.1.loan, ha.1.loan, hb.1.loan]
  · intro s hs
    unfold register
    jets [hd.2 s hs, hx.2 s hs, hy.2 s hs, ha.2 s hs, hb.2 s hs]

section
wvariable Marker Apt.Recipe

lemma read_good (f : FiledLit j (pre j)) (b k) :
    FiledLit j (fun z t => readout b k (pre j z t)) := by
  have h := f.1.loan
  cases b
  · exact ⟨(h.mulVec (.const _ k)).filed, fun s hs => (f.2 s hs).mulVec (.const k)⟩
  · exact ⟨(h.adjugate.transpose.mulVec (.const _ k)).filed,
      fun s hs => (f.2 s hs).adjugate.transpose.mulVec (.const k)⟩

end

/-! ### Cabin ledger -/

abbrev sky (j) := Light.star.over (cabin j)

omit [HarmonicTransfer.BufferedCylinder.Hall] [Encore] in
lemma stars_eq (j) : stars j = {sky j} := by
  rw [stars, Light.stars_sun, image_singleton]

section
wvariable Location Opened

lemma dom : (pantry false).ledger.clock.dom = stage :=
  (Opened.patch false).theater.dom.trans hours

end

section
wvariable StationLaw Location Stage Gates

open Light

lemma lit_over {Y : Type} [AddCommGroup Y] [Module 𝓡 Y] {f}
    (h : Lit Light.star (Y := Y) f) : Lit (sky j) f :=
  fun _ hx _ hd => h (site hx.1) hd

abbrev receive (p : 𝓡 × Stop) := rootPath p.2.1 p.1

wvariable Opened
variable [AwakeAPI]

lemma raw_lit (b k) : Lit (sky j) (fun p => pay b k (receive p)) := by
  cases b
  · exact lit_over (inverse_lit k).1
  · exact lit_over (inverse_lit k).2

end

wvariable Settled Screen WindingPlacement.Interlude

lemma width (h : w ∈ (window j).clock.width t) : w ∈ (hall j).width t := by
  have : w ∈ (pantry false).ledger.clock.width t := h
  rwa [board] at this

wvariable Location Opened Stage Gates Lights GridOK HarmonicTransfer.FarApart

lemma epoch (j) : Epoch (window j) onset (pantry false).stop (stars j) := by
  have h := (Opened.pantry_ok false).epoch.resize (cabin j)
    fun z hz v hv => ⟨(pet hv z j).2.stay hz.1, trivial⟩
  rwa [dom, Location.start] at h

wvariable Cheque StationLaw Tuned Audience Apt.Keeper

/-! ### Shift comparisons -/

omit [Opened] in
lemma sparkle (hz : z ∈ cabin j) (a : Apt.Recipe.lit 14 z ≠ 0) : Sparkle j z := by
  have u := budget.program j
  have n := u.ordinary (z := z) hz.1
  obtain ⟨s, l, e⟩ := Cheque.check 0 hz.1 a
  have f := trace_full _ _ hz.1 _ n _ l.good l.here
  refine ⟨e.symm ▸ f.1, f.2, fun _ ht _ hw => trace_arcing hz.1 n ht (width hw), ?_⟩
  intro t ht v hv
  have p := pet (dark := false) hv z j
  exact ⟨(u.moves hz.1 ht p 14).likes_state u.ready.unit, u.pair_last hz.1 l ht p.2⟩

/-! ### Filing -/

wvariable Haul.Shipper
variable [AwakeAPI]
open Light

section
variable (f : FiledLit j (pre j))
include f

lemma pay_good (b) {k} (hk : k ≠ 0) : FiledLit j (fun z t => pay b k (pre j z t)) := by
  have m := epoch j
  have h := read_good f b k
  constructor
  · refine file_length h.1 m.ok ?_
      (fun p hp =>
        have tr := budget.trace (z := p.2) hp.2.1
        size_read b hk ((tr.path 14).det _ hp.1) (tr.cost 14 _ hp.1) (by tfast)) ?_ ?_
    · positivity
    · intro p hp v hv
      have g := trace_wander hp.2.1 (Cheque.ordinary budget _ p.2 hp.2.1) 14 hp.1 (width hv)
      exact (g.read b k).keel
    · intro p hp v hv
      have g := (budget.program j).moves hp.2.1 hp.1 (pet (dark := false) hv p.2 j) 14
      exact ((g.wander.read b k).norm 0 MovingDomain.zero_mem_slit).le
  · intro s hs
    have hs' := hs
    rw [stars_eq, mem_singleton_iff] at hs'
    subst s
    refine lit_proxy (h.2 _ hs) (m.stable hs) (raw_lit b k)
      (by tfast : kp (-0.5) < 1) ?_
    intro p hp
    have ht : p.1 ∈ Light.star.color.period := hp.1
    have g := solar (z := p.2) hp.2.1 (period ▸ ht) 14
    exact (g.wander.read b k).fare.bound MovingDomain.zero_mem_slit

lemma record_good : FiledLit j (fun z t => record (stateOf j z t).1) := by
  let R := mount2 (e j)
  have v : R.Valid := flag_valid (Lights.ready (island j)).unit
  have g := register_good (read_good f false R.d) (read_good f true R.kx)
    (read_good f true R.ky) (pay_good f false v.d_ne) (pay_good f true v.ky_ne)
  have eq p (hp : p ∈ (window j).dom) :=
    register_push (((budget.trace (z := p.2) hp.2.1).path 14).det _ hp.1) v
  exact ⟨g.1.congr (fun p hp => eq p hp), fun s hs => (g.2 s hs).congr
    ((epoch j).stable hs) (fun p hp => eq p ((epoch j).fit hs |>.sub hp))⟩

lemma regular [EpochAPI] : FiledLit j (fun z t => Packed (stateOf j z t)) := by
  have g := record_good f
  have h := g.1.loan
  have c := (epoch j).prim_start h.fst.fst.fst.filed (fun s hs => (g.2 s hs).fst.fst.fst)
  exact ⟨((h.fst.prod c.1.loan).prod h.snd).filed,
    fun s hs => ((g.2 s hs).fst.prod (c.2 s hs)).prod (g.2 s hs).snd⟩

end

theorem capsular [EpochAPI] : Capsular where
  epoch := epoch
  dom _ := dom
  width j t ht w hw := ((Lights.ready (island j)).ray t ht w (width hw)).1
  period j := by rw [stars_eq]; rintro s (e : s = _); subst s; exact period
  sunk j z hz t ht :=
    (Lights.ready (island j)).sunk hz.1 (Cheque.ordinary budget _ z hz.1) ht
  lit _ _ := sparkle
  regular _ f := regular f

end

public theorem aligned [AwakeAPI] [EpochAPI] [PantryAPI] :
    WStep (HarmonicTransfer.FarApart GridOK Location Settled Opened
      Zoned StationLaw Tuned Lights Audience Haul.Shipper Cheque Apt.Keeper)
      (Aligned : Capsular) := by
  filter_upwards
  intros
  exact ⟨aligned_proof, capsular⟩

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
