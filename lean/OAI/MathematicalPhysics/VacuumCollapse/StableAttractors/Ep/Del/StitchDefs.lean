module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Long
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseQMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic

-- internal

/-!
# Stitching the outgoing packet; summation and tiling

Combined here for use by both P and Q.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false

open Fifth ER

variable [Epoch]

/-- Field at one launch epoch. -/
structure Flight (r : ℝ) (A : ℋ Album) (v : ℋ Low) (i : ℋ ℤ)
    (wave mail : ℋ TenF) : Prop where
  light : Light (workV 30) r wave
  by_epoch : ByEpoch (workV 30) i wave
  eqn (x : ℋ (X 4)) (hx : (workV 30).has x) :
    K.Negl ((frozen v.lf).linF (metric v.lf) wave x + mail x -
      rasterAt A v i x)

/-- The feedback wave, outgoing displacement driven by emissions and slot
acceleration. -/
structure Shipment (r : ℝ) (A : ℋ Album) (v : ℋ Low)
    (wave mail : ℋ TenF) : Prop where
  light : Light (workV 30) r wave
  eqn (x : ℋ (X 4)) (hx : (workV 30).has x) :
    K.Negl ((frozen v.lf).linF (metric v.lf) wave x + mail x -
      raster A v x)

/-- Wave construction rules:

* Splice an outgoing wave and continuation into a `Flight`.
  On the smaller domain, agrees with the short wave in powers before
  the slice, and equals the continuation after.
  Also, splicing preserves plots and synchronization.
* Add flights at one epoch (album superposition) and tile them
  over epochs.
* If the tiled mail has a cap too, upgrade equation accuracy to jets.
* Clearance tools: detect shot support and derive local vanishing,
  in particular for the common payload contract.

See `stitch` in `Fifth.Delivery.Stitch`. -/
class Stitch : Prop where
  flight {a : ℋ Aim} {c : Tint} {p : ℋ Song} {v : ℋ Low} {i : ℋ ℤ}
      (ha : Aim.Valid a c) (hp : Song.Valid p a c) (hv : Low.Good v)
      {long mail : ℋ TenF} {r : ℝ} (hr : 1e5 ≤ r)
      (h : Long r a c p v i long mail) :
    Flight r (a.album p) v i (shot a c p v i long) mail

  past {a : ℋ Aim} {c : Tint} {p : ℋ Song} {v : ℋ Low} {i : ℋ ℤ}
      (ha : Aim.Valid a c) (hp : Song.Valid p a c) (hv : Low.Good v)
      {long mail : ℋ TenF} {r : ℝ} (h : Long r a c p v i long mail)
      {x : ℋ (X 4)} (hx : (workV 30).has x) (ht : Ev (x 0 ≤ atSlice c i)) :
    K.Negl (shot a c p v i long x - short a c p v i x)

  future (a : ℋ Aim) (c : Tint) (p : ℋ Song) (v : ℋ Low) (i : ℋ ℤ)
      (long : ℋ TenF) {x : ℋ (X 4)} (ht : Ev (atSlice c i ≤ x 0)) :
    Ev (shot a c p v i long x = long x)

  plot {a : ℋ Aim} {c : Tint} {p : ℋ Song}
      (ha : Aim.Valid a c) (hp : Song.Valid p a c)
      {v : ℋ (ℝ → Low)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
      (hpv : Low.Plots .arc v)
      {i : ℋ ℤ} {long : ℋ (ℝ → TenF)} (h : (after c i).Plot .arc long) :
    (workV 30).Plot .arc (fun t => shot a c p (v t) i (long t))

  sync {a : ℋ Aim} {c : Tint} {p : ℋ Song}
      (ha : Aim.Valid a c) (hp : Song.Valid p a c)
      {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (hs : Low.Sync τ v v')
      {i : ℋ ℤ} {long long' : ℋ TenF} (h : τ.Agrees (after c i) long long') :
    τ.Agrees (workV 30) (shot a c p v i long)
      (shot a c p v' (i + τ.epochs) long')

  sum {ι : Type} [Fintype ι] {r : ℝ}
      {A : ℋ (ι → Album)} {v : ℋ Low} {i : ℋ ℤ}
      {wave mail : ℋ (ι → TenF)}
      (hv : Low.Good v)
      (h : ∀ j : ι, Flight r (A j) v i (wave j) (mail j)) :
    Flight r (∑ j, A j) v i (∑ j, wave j) (∑ j, mail j)

  tile {A : ℋ Album} {v : ℋ Low} {r : ℝ}
      {wave mail : ℋ (ℤ → TenF)}
      (hv : Low.Good v)
      (h : ∀ i : ℋ ℤ, Flight r A v i (wave i) (mail i)) :
    Shipment r A v (tile wave) (tile mail)

  residual {A : ℋ Album} {v : ℋ Low} {r : ℝ} {wave mail : ℋ TenF}
      (ha : Album.Valid A)
      (hv : Low.Good v)
      (hs : Shipment r A v wave mail)
      {d : ℝ} (hm : (workV 20).Cap d mail) :
    (workV 20).Null
      ((frozen v.lf).linF (metric v.lf) wave - raster A v + mail)

  detect {a : ℋ Aim} {c : Tint} {p : ℋ Song} {v : ℋ Low} {i : ℋ ℤ}
      (ha : Aim.Valid a c) (hp : Song.Valid p a c) (hv : Low.Good v)
      {long mail : ℋ TenF} {r : ℝ} (h : Long r a c p v i long mail)
      {x : ℋ (X 4)} (hx : (workV 30).has x)
      (hn : ¬ K.Negl (shot a c p v i long x)) :
    K.Bd (-0.8*l) (toPrint c.sender i x) ∨ (after c i).has x ∧ ¬ K.Negl (long x)

  print_diff (c : Tint) (i : ℋ ℤ) {x y : ℋ (X 4)} (h : K.Bd (-1) (x-y)) :
    K.Bd (-1) (toPrint c.sender i x - toPrint c.sender i y)

  regular : (workV 30).Reg eps0
  patch : Ev (readPatch ⊆ work 30)

/-! ## Clearance and payload -/

theorem has_after {c : Tint} {i : ℋ ℤ} {x : ℋ (X 4)} (hx : (workV 35).has x)
    (ht : Ev (atSlice c i ≤ x 0)) : (after c i).has x := /-impl-/
  ⟨hx, by evt [ht]; exact (sub_le_self _ (Real.rpow_nonneg K.pos.le _)).trans ht⟩

namespace Stitch
open scoped Price
variable [Stitch]

local notation "D" => workV 30

theorem vanish {V : ℋ TenF} (d : View K (X 4)) (hv : (D).Cap eps0 V)
    (hs : ∀ y : ℋ (X 4), d.has y → (D).has y)
    (h : ∀ y : ℋ (X 4), d.has y →
      ∀ x : ℋ (X 4), (D).has x → K.Bd (-1) (x-y) → K.Negl (V x)) :
    d.bare.Null V := /-impl-/ by
  intro n b y hy
  exact regular.local_null 1 hv y (h y hy) n b y ⟨hs _ hy, by simpa using Scale.Bd.zero⟩

variable [Ladder]

theorem clear (c : Tint) (i : ℋ ℤ) {x y : ℋ (X 4)}
    (hy : K.Lo 0 (X.tail (toPrint c.sender i y))) (h : K.Bd (-1) (x-y)) :
    ¬ K.Bd (-0.8*l) (X.tail (toPrint c.sender i x)) := /-impl-/ by
  intro hx
  have hb : K.Bd (-0.8*l) (X.tail (toPrint c.sender i y)) :=
    (hx.sub ((print_diff c i h).tail.mono (by price only))).congr (Ev.all (sub_sub_cancel ..))
  exact not_le.mpr (by price only) (hy.le hb)

/-- Common payload criterion. One only needs *value* estimates on a
power neighborhood for the vanishing. -/
theorem payload {wave : ℋ TenF} {r : ℝ} (hr : r ≤ 0.1*b) (hf : Light (D) r wave)
    (hv : ∀ {y x : ℋ (X 4)}, strongView.has y ∨ Ev (y ∈ readPatch) →
      (D).has x → K.Bd (-1) (x-y) → K.Negl (wave x)) :
    Payload wave := /-impl-/ by
  exact {
    sup := hf.sup.bd.mono (by price only [hr])
    band := hf.band.grow hr
    strong := vanish (waveLocus strongView) hf.band.cap (fun _ hy => hy.1)
      (fun _ hy _ => hv (.inl hy.2))
    sensor := vanish (View.of K readPatch) hf.band.cap
      (fun _ hy => (patch.and hy).mono fun h => h.1 h.2)
      (fun _ hy _ => hv (.inr hy))
  }

end Stitch

/-! ## Summation helpers -/

variable {ι : Type} {d : View K (X 4)}

theorem agrees_sum₀ {τ : RefTime} [Fintype ι] {u v : ℋ (ι → TenF)}
    (h : ∀ j : ι, τ.Agrees d (u j) (v j)) :
    τ.Agrees d (∑ j, u j) (∑ j, v j) := /-impl-/ by
  intro x hx ht b
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Scale.Bd.sum _ fun j _ => h j x hx ht b

omit [Epoch] in
theorem plot_sum₀ [Fintype ι] {u : ℋ (ι → ℝ → TenF)}
    (h : ∀ j : ι, d.Plot .arc (u j)) :
    d.Plot .arc (fun t => ∑ j, u j t) := /-impl-/ by
  intro x hx
  simp only [Finset.sum_apply]
  exact Scale.Plot.sum _ fun j _ => h j x hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del
