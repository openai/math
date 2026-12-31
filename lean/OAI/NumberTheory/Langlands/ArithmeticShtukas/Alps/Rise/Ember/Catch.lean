module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Tinder
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout.Corona

/-!
# Ignition at literal level

The EP image of the D upper cut matches the actual upper cut (absolute
error, i.e. normalized by the base width). Requires a fee-scaled
vanishing literal excess at base width at Actual only, and a
fee-scaled matching of signed ranks.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard
open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

/- PARAMETERS -/
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)

variable (P : Tug m) (o : x.Orbit)

variable {Y : I → Tokens} {μ : I → Marker}

abbrev pine (d : Deck U) (Y : I → Tokens) (i : I) := (d.tray i).cell (Y i)

abbrev valD (s : g.Shop) (r : x.Forms t) (Y : I → Tokens) (i : I) :=
  (t.issuer (x.host i)).value s (r i) ((r.tray i).cell (Y i))

abbrev valA (n : x.Pages m) (Y : I → Tokens) (v : x.Rows) :=
  (m.issuer R.mood.polished).value s (n v) ((n.tray v).cell (Y v.1))

abbrev pineAsh (n : x.Pages m) (Y : I → Tokens)
    (q : I → Height) (v : x.Rows) :=
  (m.issuer R.mood.polished).ash s (n v) (q v.1) ((n.tray v).cell (Y v.1))

abbrev baseFee (x : Rise l y I) (i : I) : Height :=
  ⟨x.W i,x.base.width_pos i⟩

variable (good : ∀ᶠ i in U.f, Tagged f r Y μ i)

structure Heat (U : UFrame I) (r : x.Forms t) (n : x.Pages m)
    (w : I → ℝ) (Y : I → Tokens) (μ : I → Marker) : Prop where
  rank : Tendsto (fun v =>
    (valA R n Y v - valD s r Y v.1) * w v.1 / denom r μ v.1) (x.burst U).f (𝓝 0)
  ash : Tendsto (fun v =>
    pineAsh R n Y (baseFee x) v * w v.1 / denom r μ v.1) (x.burst U).f (𝓝 0)

variable (heat : Heat R U r n w Y μ)
include h k good heat W

lemma taller :
    Tendsto (fun v => pineAsh R n Y W.height v * w v.1 / denom r μ v.1)
      (x.burst U).f (𝓝 0) := by
  refine squeeze_zero' ?_ (.of_forall fun v => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((m.issuer R.mood.polished).ash_antitone s (n v) _
      (show baseFee x v.1 ≤ W.height v.1 from W.ge v.1)) (W.pos _).le)
    (denom_pos ..).le) heat.ash
  filter_upwards [(x.cabin.fstBurst U).tendsto.eventually good] with v gv
  obtain ⟨_,gv⟩ := gv
  apply div_nonneg _ (denom_pos ..).le
  apply mul_nonneg _ (W.pos _).le
  have fit : ((n.tray v).cell (Y v.1)).Fits (n.tray v).badges := by
    rw [h.tray_ep k v,h.tray]
    rw [h.tray] at gv
    exact (h.valid.tray_names v.1).fits gv.valid
  unfold pineAsh
  rw [← ((m.issuer R.mood.polished).burn (W.height v.1) R.mood.charter
    (k.sound v) rfl fit).2.2.2]
  exact gap_nonneg ..

include P in
theorem ignite [SprintKit] :
    Tendsto (fun i => dist (negativeTop R W h e o i (pine d Y i))
          (positiveTop R W h k i (pine d Y i)) * w i / denom r μ i) U.f (𝓝 0) := by
  let v := fun i => positiveTop R W h k i (pine d Y i)
  let l := fun i => positive R W h k P.packs i
  let a := fun i => gap ((l i).pit (pine d Y i)) (v i)
  let b := fun i => gap (v i) ((l i).col (pine d Y i)) - valD s r Y i
  have fit : ∀ᶠ i in U.f, (pine d Y i).Fits (d.tray i).badges := by
    filter_upwards [good] with i gi
    obtain ⟨_,gi⟩ := gi
    rw [h.tray] at gi
    exact (h.valid.tray_names i).fits gi.valid
  have ta : Tendsto (fun i => a i * w i / denom r μ i) U.f (𝓝 0) := by
    refine (tendsto_rows ?_).mpr (taller R W h k good heat)
    filter_upwards [fit] with i fi
    exact (((positive_cost R W h k P i fi).2.2.congr (fun j => by
      unfold pineAsh; rw [h.tray_ep k,h.tray])).mul_const _).div_const _
  have tb : Tendsto (fun i => b i * w i / denom r μ i) U.f (𝓝 0) := by
    refine (tendsto_rows ?_).mpr heat.rank
    filter_upwards [fit] with i fi
    exact ((((positive_cost R W h k P i fi).2.1.congr (fun j => by
      unfold valA; rw [h.tray_ep k,h.tray])).sub_const _).mul_const _).div_const _
  have tlim := (((overlap R W h k P.packs o good).const_mul 2).add
    (ta.const_mul 2)).add tb
  rw [mul_zero,zero_add,zero_add] at tlim
  refine squeeze_zero' (.of_forall fun i =>
    div_nonneg (mul_nonneg dist_nonneg (W.pos i).le) (denom_pos ..).le) ?_ tlim
  filter_upwards [fit] with i fi
  obtain ⟨u,pa,eq⟩ := negative_cost R W h (e := e) o i fi
  have bound := Layout.overlap _ (l i) _ _ (v i) u (positive_cost R W h k P i fi).1 pa
  erw [eq] at bound
  rw [← mul_div_assoc,← mul_div_assoc, ← add_div, ← add_div,
    ← mul_assoc,← mul_assoc 2 (a i),← add_mul,← add_mul]
  unfold b valD
  rw [h.tray]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (W.pos i).le)
    (denom_pos ..).le

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
