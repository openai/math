module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Foundation

/-!
# Environment for the relay

`Province.Trust`: the criteria on persistent parameters (cf.
`Stagecast.Event`) guarantee the conditions here for using
the round geodesic calculation and working with nominations.
Applicable on the main lane. See e.g. ADS rgeo.

This includes conditions from preparation of the annuli, and
low-order derivative bounds from venue and nomination. Allows
different crops and simulations in the same environment.

We want this also in late years, when fixed scales can have
price zero. Uniform estimates in core units matter here; we
don't just compare modulo price. We use a small ceiling for
the scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo
open Ultra ZoomCalc.Cart
open scoped Matrix

section
variable [Zoom]

/-- Axial rotation and time translation. -/
def tick (φ T : K) (x : K4) : K4 :=
  AxK.shiftT T (AxK.rot φ x)

/-- Pullback under tick. -/
def tuck (φ T : K) (g : Cloth K) (x : K4) : KMat 4 4 :=
  (AxK.rotM φ)ᵀ * g (tick φ T x) * AxK.rotM φ

end

section
variable [Geod.RoundTheory]

def roundC : ℝ := Geod.Round.offer.choose

theorem roundC_lower : 1 ≤ roundC :=
  Geod.Round.offer.choose_spec.choose_spec.one_le

end

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom] [Desk] [Calendar]

def season : T.Magnitude :=
  ⟨fun r => K.of (Calendar.visit d ^ r)⟩

/-- Smaller power in `Round` claims. -/
def season_mh : K := season.pow (T.hVal / 1000)

namespace season

theorem read (a : ℝ) : Reads (season.pow a) (Calendar.visit d ^ a) :=
  (Calendar.read_power a).1

theorem pos (a : ℝ) : 0 < season.pow a :=
  (Calendar.read_power a).2.pos

theorem zero : season.pow 0 = 1 :=
  (read _).eq .one (.of_forall (Real.rpow_zero _))

theorem one : season.pow 1 = Calendar.scale :=
  (read _).eq Calendar.scale_read (.of_forall (Real.rpow_one _))

theorem add (a b : ℝ) : season.pow (a + b) = season.pow a * season.pow b :=
  (read _).eq ((read a).mul (read b))
    (.of_forall (Real.rpow_add Calendar.visit_d_pos a b))

theorem anti : Antitone season.pow := fun _ _ h =>
  (read _).le (read _) (.of_forall
    (Real.rpow_le_rpow_of_exponent_ge Calendar.visit_d_pos Calendar.visit_d_lt.le h))

theorem pow_nat (a : ℝ) (n : ℕ) : season.pow a ^ n = season.pow (a * n) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, add]

theorem nat (n : ℕ) : season.pow n = Calendar.scale ^ n := by
  rw [← one, pow_nat, one_mul]

theorem absorb {a b : ℝ} {c : K}
    (h : c * Calendar.scale ≤ 1) (h' : b + 1 ≤ a) :
    c * season.pow a ≤ season.pow b := by
  rw [show a = 1 + (a - 1) by abel, add, one, ← mul_assoc]
  exact (mul_le_of_le_one_left (pos _).le h).trans (anti (le_sub_iff_add_le.mpr h'))

theorem strictAnti (hd : Calendar.scale < 1) : StrictAnti season.pow := by
  intro a b h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b - a))
  suffices season.pow b ^ n < season.pow a ^ n from
    lt_of_not_ge fun g => this.not_ge (pow_le_pow_left₀ (pos _).le g n)
  calc
    season.pow b ^ n = season.pow (b * n) := pow_nat ..
    _ ≤ season.pow (1 + a * n) := anti (by nlinarith [(div_lt_iff₀ (by linarith)).mp hn])
    _ < season.pow a ^ n := by
      rw [pow_nat, add, one]
      exact mul_lt_of_lt_one_left (pos _) hd

theorem valid (hd : Calendar.scale < 1) : season.Valid Calendar.dw :=
  ⟨Calendar.dw_nonneg, fun a => (Calendar.read_power a).2.exactPrice,
    pos, zero, add, strictAnti hd⟩

theorem mh_pow : season_mh ^ 1000 = season.h := by
  rw [season_mh, pow_nat, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]

end season

end

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

namespace Province

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Guarantees from preparation. -/
structure Pantry (p : Province) : Prop where
  d_eq : p.hall.d = Calendar.scale
  s_eq : p.hall.s = season.s
  h_eq : p.hall.h = season.h
  m_eq : p.hall.m = Calendar.mass
  eta_eq : p.hall.eta = K.real Aperture.eta
  lane : p.hall.lane = .main
  mz : p.hall.mz = 1

  view : ∃ r, T.Bridge.View season Calendar.dw T.Bridge.Outlook.C .main 1 p.venue r
  exclusion : ∃ r, T.Bridge.Exclusion (Calendar.dw * s 476) p.hall.off r
  sector : ∃ r, T.Bridge.Sector season p.hall.ann p.hall.off r ∧
    (Room.Station.Ground.shadow r).venue = p.venue
  echo : ∃ r, T.Glide.Echoed ⟨season, .main⟩ p.hall.ann r
    (Calendar.dw * T.Glide.annWidth .main)
  budget : ∃ r, Warden.Foundation (Calendar.slip 0) p.hall p.venue r
  bow : p.hall.ann.toSpine.Bow season.h

/-- Environment with quantitative estimates. -/
structure Depot (p : Province) : Prop extends Pantry p where
  d_small : p.hall.d ≤ 1e-100
  quiet : p.hall.d ^ s 603 * 1000 ≤ p.hall.ann.a * p.hall.ann.quiet
  small : K.real roundC * p.hall.d ≤ 1

  taut : Taut (Calendar.dw * s 579.75) p.hall p.venue (fun _ => p.venue)
  tuck (φ T) : Relay.tuck φ T p.venue = p.venue

  offR :
    season.pow (0.951 * T.hVal) ≤ p.hall.ann.offR ∧ p.hall.ann.offR ≤ season.pow (0.949 * T.hVal)
  len :
    season.pow (1.0001 * T.hVal) ≤ p.hall.ann.len ∧ p.hall.ann.len ≤ season.pow (0.9999 * T.hVal)
  short : p.hall.ann.len ≤ p.hall.h
  off_near {x y} : Cart.size (x-y) ≤ p.hall.d ^ s 760 →
    |p.hall.off x - p.hall.off y| ≤ 0.01
  cap : K.real T.Glide.Cap.C * p.hall.d ≤ 1
  main_tiny' {x} : p.hall.level x ≤ 2 * p.hall.d ^ s 603 →
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1
  quiet_tiny {x} : p.hall.ann.Quiet (p.hall.ann.pitch x) →
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1
  satellite_tiny {x} : -1 ≤ p.hall.off x →
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1

  round {w g} (h : Taut w p.hall p.venue g) (v) :
    Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) (g v)
  round_pull {w g} (h : Taut w p.hall p.venue g) (v φ T) :
    Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) (Relay.tuck φ T (g v))
  service {g} (h : Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) g) :
    Geod.Round.Service (K.real roundC) season_mh p.hall.s (p.hall.d ^ s 295) g

  jet {w g w' g'} (h : Taut w p.hall p.venue g) (h' : Taut w' p.hall p.venue g') (v v') :
    Geod.Round.jetClose (g v) (g' v') (p.hall.d ^ s 649)
  jet_pull {w g w' g'} (h : Taut w p.hall p.venue g) (h' : Taut w' p.hall p.venue g')
      (v v' φ T) :
    Geod.Round.jetClose (g v) (Relay.tuck φ T (g' v')) (p.hall.d ^ s 649)
  jet_roll {w g} (h : Taut w p.hall p.venue g)
      {v v' φ T δ} (hv : |v'-v| ≤ δ) (hp : |φ| ≤ δ) (ht : |T| ≤ δ) (hle : δ ≤ 1) :
    Geod.Round.jetClose (g v) (Relay.tuck φ T (g v')) (p.hall.d ^ s 649 * δ)
  jet_sway {w g} (h : Taut w p.hall p.venue g) {v v' δ} (hv : |v'-v| ≤ δ) (hle : δ ≤ 1) :
    Geod.Round.jetClose (g v) (g v') (p.hall.d ^ s 649 * δ)
  jet_change {y z w u} (a : Event p 0 y w) (b : Event p 1 z u) (h : Change y z) (v) :
    Geod.Round.jetClose (y.nom v) (z.nom v) (mon (y.slip.x * y.slip.page.v 220))

  coarse {w g} (h : Taut w p.hall p.venue g) (v x)
      (n : ℕ) (hn : n ≤ 6) (hs : Fin n → K4) (hs' : size hs ≤ 1) :
    size (iterZ n (g v) x hs) ≤ (p.hall.d ^ s 650)⁻¹

  near {w g} (h : Taut w p.hall p.venue g) (vx : K × K4)
      (hx : |p.hall.level vx.2| ≤ p.hall.d ^ s 603)
      (n : ℕ) (hn : n ≤ 6) (hs : Fin n → K × K4) (hs' : ∀ i, size (hs i) ≤ 1) :
    size (iterZ n (fun z : K × K4 => g z.1 z.2 - p.hall.ann.gCart z.2) vx hs) ≤ p.hall.d ^ s 649

theorem Depot.mag {p : Province} (h : p.Depot) : season.Valid Calendar.dw :=
  season.valid (h.d_eq ▸ h.d_small.trans_lt (by norm_num))

namespace Pantry
omit [Geod.RoundTheory]
variable {p : Province} (h : p.Pantry)
include h

theorem pow_d (n : ℕ) : season.pow n = p.hall.d ^ n :=
  h.d_eq.symm ▸ season.nat n

theorem rd : season_mh ^ 1000 = p.hall.h :=
  season.mh_pow.trans h.h_eq.symm

theorem d_pos : 0 < p.hall.d :=
  h.d_eq.symm ▸ Calendar.stamp_scale.pos

theorem toric (x) : AxK.ToricAt p.venue x := by
  obtain ⟨_, hv⟩ := h.view
  exact hv.firm.toric rfl _

theorem rev (x) : AxK.ReversibleAt p.venue x := by
  obtain ⟨_, hv⟩ := h.view
  exact hv.firm.rev rfl _

end Pantry

theorem Depot.main_tiny {p : Province} (h : p.Depot) {x}
    (hx : p.hall.level x ≤ 2 * p.hall.d ^ s 630) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1 := by
  apply h.main_tiny'
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← h.pow_d, ← h.pow_d]
  apply season.anti
  apply Nat.cast_le.mpr
  exact (Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide))

end

variable [Margin] [Rider]

class Trust : Prop where
  trusted [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → p.Depot ∧ p.hall.d ≤ K.real Margin.ceiling

variable [Trust] [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem OK.depot {p : Province} (h : p.OK) : p.Depot :=
  (Trust.trusted h).1

theorem OK.margin {p : Province} (h : p.OK) : p.hall.d ≤ K.real Margin.ceiling :=
  (Trust.trusted h).2

end Province

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
