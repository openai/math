module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintPool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rubbing

/-!
# Energy for glint clip
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint
variable (rs : List (SensorRow D S V)) (t : ℝ)

open Epoch
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N)

def clip (v : ℕ → Gr) : r.Clip (fun _ => D) := fun s =>
  stamp rs t (r.c s) r.ap (v s)

local notation "g" => physical (p:ℕ) D

variable [PeriodAPI] [PPower p D]

omit [VerticalSystem] in
lemma lat (z) : (pool rs t z).lattice = rescale t (signal rs z) := Stone.lattice ..

omit [VerticalSystem] in
lemma window : ∃ B, ∀ z, (g).Window 0 B (pool rs t z).lattice := by
  obtain ⟨b,h⟩ := signal_bounded rs
  refine ⟨exp t * b, fun z => ?_⟩
  rw [lat]
  have hd := (h z).rescale t
  rw [mul_zero] at hd
  exact hd.window ((signal_positive rs z).1.rescale t)

variable [PacketAPI]

lemma paid {c : LocalScene p N} (a : Apt N) (z) :
    Cuts.Paid c (stamp rs t c a z) (exp t * (g).cost (signal rs z)) := by
  rw [← cost_rescale (signal_positive rs _).1, ← lat]
  exact Cuts.packet_paid _ _ (valid rs t _) ((window rs t).choose_spec z)


lemma curve (rs' : List (SensorRow D S V)) {d}
    (h : ∀ z, (g).dSq (signal rs z) (signal rs' z) = d) (v) :
    r.Curve (fun _ => 1) (clip rs t r v) (clip rs' t r v) (exp t ^ 2 * d) := by
  obtain ⟨A,hx⟩ := window rs t
  obtain ⟨B,hy⟩ := window rs' t
  let x s := (pool rs t (v s)).lattice
  let y s := (pool rs' t (v s)).lattice
  refine r.curve_of_slips («g»:=fun s => (g).rank (x s) (y s))
    (a:=fun s => (g).cost (x s)) (b:=fun s => (g).cost (y s))
    (e:=fun s => (g).dSq (x s) (y s))
    (fun _ => Cuts.packet_paid _ _ (valid rs _ _) (hx _))
    (fun _ => Cuts.packet_paid _ _ (valid rs' _ _) (hy _))
    (fun _ => Cuts.packet_slip _ _ (valid rs _ _) (valid rs' _ _)
      ((hx _).mono le_rfl (le_max_left _ B)) ((hy _).mono le_rfl (le_max_right ..))) ?_
  refine tendsto_const_nhds.congr fun s => ?_
  unfold x y
  rw [lat,lat,dSq_rescale (signal_positive rs _).1 (signal_positive rs' _).1,h]

lemma gleam {d} (h : ∀ z, (g).dSq (signal rs z) (g).std = d) (v) :
    r.Curve (fun _ => 1) (clip rs t r v) r.blank (exp t ^ 2 * d) ∧
    r.Curve (fun _ => 1) r.blank (clip rs t r v) (exp t ^ 2 * d) ∧
    r.Tame (fun _ => 1) (clip rs t r v) := by

  let e : List (SensorRow D S V) := []
  have hx := curve rs t r e (d := d) (fun z => by
    rw [show signal e z = (g).std from Digit.rows_nil,h]) v
  have hy := curve e t r rs (d := d) (fun z => by
    rw [(g).dSq_comm,show signal e z = (g).std from Digit.rows_nil,h]) v
  have k : clip e t r v = r.blank := funext fun _ => nil ..
  rw [k] at hx hy
  refine ⟨hx,hy, { origin := ⟨_,hy,hx⟩, self := ?_, mosaic := ?_ }⟩
  · exact ((braced rs t).filter_mono haze_free).mono fun s hs => r.mosaic_sketch s (valid rs t (v s)) (hs _)
  · rw [← mul_zero (exp t ^ 2)]
    exact curve rs t r rs (fun z => (g).dSq_self (signal_positive rs z).1) v

lemma etch (z) :
    r.Etch (clip rs t r (fun _ => z)) (rescale t (signal rs z)) :=
  (r.rubbed_const t ((clear rs).choose_spec z)).etch

omit [PeriodAPI] [PPower p D] in
lemma clip_still (h : V ⊆ S.region) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, clip rs t r (fun _ => y) = clip rs t r (fun _ => z) :=
  (still rs t h hz).mono fun _ k => funext fun _ => k _ _

end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
