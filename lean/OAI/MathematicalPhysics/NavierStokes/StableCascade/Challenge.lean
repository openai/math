module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# CA parameters and additive tuners

The CA experiment on the three-color marker arrays.
`toColumn` sends the computational color layout to the column layout.

Given the actual late console tuner tables at a visible stationary play,
make a `Trial`. For independent tuning picks it couples the readouts

* at fixed picks: raw hearing plus three knob positions,
* in the CA `Trial` form: reset reading plus three increments.

The knob variations may be arbitrary across menu entries.
Only the CA slope (from one anchor choice) needs a sharp bound.

IV CA.3–4, GC.e.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Gain used by the observation challenge (IV §CA)

Cell length `markPitch` in slot coords. Aperture unit `TwoRegionControl.rSide`. Vorticity
at unit visibility has scale `colorUnit` at departure for marker packets.
We define the prescribed gain, visibility times the scale `Λ` converting
the normalized column signal. It is that scale at which the deterministic
resolution certificate reads the marker.
-/

@[expose] public noncomputable section

namespace StableCascade.Deletion

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale] [p : Params]
open HarmonicTransfer

abbrev markPitch : 𝓡 := cpowN (-(2 / 3) * Expo.visc + (Expo.memOrd - 2 * Ex.N))

abbrev H : 𝓡 := markPitch / TwoRegionControl.rSide

abbrev colorUnit : 𝓡 := cpowN (-(3.05) * (Expo.memOrd - 2 * Ex.N)) * markPitch

def Λ : 𝓡 := colorUnit * H ^ 3 / fixed (4 * Real.pi)

def gain : 𝓡 := (cpowN (Expo.visc * p.B 936))⁻¹ * Λ

theorem gain_lower [FarApart] :
    Real.exp (-(Expo.visc * p.B 936) - 3 * Expo.visc) ≤ ‖gain‖ := by
  unfold gain Λ
  trop [norm_fixed (show 4 * Real.pi ≠ 0 by positivity)]

end StableCascade.Deletion

end

/-! ## Challenge and tuners -/

noncomputable section

namespace StableCascade

open Analysis.AsymptoticField HarmonicTransfer
open scoped FastCol

variable [Scale] [p : Params] [Width] [Width.Poly] [Width.Sized] [FarApart]

namespace RegularStages

omit [FarApart] [Width.Poly] in
public lemma norm_cols_le (i) :
    ‖((3 * (Width.table i).j : ℕ) : ℝ)‖ ≤ ‖((Width.table i).y : ℝ)‖ := by
  rw [Width.Sized.y, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by decide))

/-- Parameters for the receiver challenge. -/
public abbrev ca : SimultaneousObservation.Params where
  rows i := (Width.table i).y
  cols i := 3 * (Width.table i).j
  bits i := (Width.panel i).bits
  rows_pos _ := inferInstance
  cols_pos _ := inferInstance
  bits_pos _ := inferInstance
  rows_pg := Width.Poly.y
  cols_pg := Width.Poly.y.mono (holds_of_all norm_cols_le)
  p := Expo.visc
  q := Expo.visc * p.S 981
  t := Expo.visc * p.B 936
  p_pos := p.B_pos _
  q_pos := mul_pos (p.B_pos _) (p.S_pos _)
  gain := Deletion.gain
  gain_lower := Deletion.gain_lower

/-- Column address map. -/
@[expose] public def toColumn (i : ℕ) : (Fin 3 × (Width.panel i).J) ≃ ca.ColIx i :=
  finProdFinEquiv

end RegularStages

namespace DeletionComparison.Tuner

open RegularStages

public abbrev Bank := ResponseSwitch.Table .late Width.panel

def table (t : Bank) (k : Fin 3) : ca.Table :=
  cpull (fun _ => .tune k) t

/-- Read tuner `k` at the indicated picks. -/
public def dial (c : ca.Picks) (k : Fin 3) (t : Bank) : ca.Y :=
  ca.select (table t k) c k

/-- Anchor dial. -/
def pick (x : ℝ) : ca.Picks :=
  Ultra.mk fun i _ _ => (Width.panel i).anchor x

def reset : ca.Picks := pick (-1 / 24)
def anchor : ca.Picks := pick (5 / 24)

/-- Reset contribution of the tuners, to charge under deletion. -/
public def offset (t : Bank) : ca.Y :=
  ∑ k, dial reset k t

public def width (t : Bank) : ca.Y :=
  dial anchor 0 t - dial reset 0 t

/-- Variation of the anchor width divided by width, row by row. -/
public def slope (t u : Bank) : ca.Y :=
  chad (laneInv (width t)) (width u)

variable {Z : Type}

/-- CA experiment. `y` is raw hearing and `t` the late console tables;
`dy`, `dt` are their variations along the indicated test. -/
public def trial (y : ca.Y) (t : Bank) (dy : Z → ca.Y) (dt : Z → Bank) :
    ca.Trial Z where
  base := y + offset t
  dotBase z := dy z + offset (dt z)
  table := table t
  dotTable z := table (dt z)
  reset := reset
  anchor := anchor
  slope z := slope t (dt z)

/-! ## Readout equations -/

public theorem dial_represents {c : ca.Picks} {t : Bank} {c₀ t₀}
    (hc : Represents c₀ c) (ht : Represents t₀ t) (k : Fin 3) :
    Represents (fun i j => t₀ i (.tune k j) (c₀ i j k)) (dial c k t) :=
  ca.represents_select (ht.cpull _) hc k

lemma dial_ni (c : ca.Picks) (k : Fin 3) : NearlyInternal (dial c k) :=
  ⟨fun i t j => t (.tune k j) (reprSeq c i j k),
    fun _ _ _ ht => dial_represents (represents_reprSeq _) ht k⟩

lemma readout (y : ca.Y) (t : Bank) (c : ca.Picks) :
    y + offset t + (∑ k, ca.adjust (table t k) reset c k) =
    y + ∑ k, dial c k t := by
  change _ + ∑ k, (dial c k t - dial reset k t) = _
  rw [Finset.sum_sub_distrib, add_assoc, offset, add_sub_cancel]

variable (y : ca.Y) (t : Bank) (dy : Z → ca.Y) (dt : Z → Bank)

public theorem trial_base : (trial y t dy dt).base = y + offset t := Eq.refl _

public theorem trial_dotBase (z) : (trial y t dy dt).dotBase z = dy z + offset (dt z) := Eq.refl _

public theorem trial_slope (z) : (trial y t dy dt).slope z = slope t (dt z) := Eq.refl _

public theorem trial_read (c) :
    (trial y t dy dt).read c = y + ∑ k, dial c k t :=
  readout ..

public theorem trial_dotRead (c z) :
    (trial y t dy dt).dotRead c z = dy z + ∑ k, dial c k (dt z) :=
  readout ..

/-! ## Deletion costs -/

public theorem offset_ni : NearlyInternal offset :=
  NearlyInternalOn.sum fun _ _ => dial_ni ..

theorem width_ni : NearlyInternal width := (dial_ni ..).sub (dial_ni ..)

theorem table_ni : NearlyInternal table :=
  NearlyInternalOn.pi fun _ => (cpull_desc _).ni

theorem inverse_ni :
    NearlyInternalOn laneInv {y : ca.Y | LaneUnit y} := by
  refine ⟨fun _ y j => (y j)⁻¹, fun _ y hy h => ColArray.represents_iff.mpr fun j => ?_⟩
  change LaneUnit y at hy
  rw [hy.inv_get]
  exact (h.cget (Ultra.represents_mk _)).inv (hy.ne _)

public theorem slope_ni :
    NearlyInternalOn (fun x : Bank × Bank => slope x.1 x.2) {x | LaneUnit (width x.1)} :=
  ni_chad.after ((inverse_ni.comp (width_ni.after NearlyInternalOn.id.fst) (fun _ h => h)).prod
    (width_ni.after NearlyInternalOn.id.snd))

theorem dial_le (c : ca.Picks) (k : Fin 3) : ‖dial c k t‖ ≤ ‖t‖ := by
  exact (ResponseSwitch.along_norm ..).trans ((cpull_desc _).bound _)

public theorem slope_le (h : LaneUnit (width t)) (u : Bank) :
    ‖slope t u‖ ≤ ‖u‖ := by
  unfold slope
  refine (chad_desc.bound ..).trans ?_
  rw [h.inv.norm, one_mul, width]
  exact um_sub (dial_le ..) (dial_le ..)

/-! ## Tuning range -/

def entry (k : Fin 3) (j : Ultra ca.Row) :=
  Ultra.map (fun i => (.tune k : _ → (Width.panel i).Entry .late)) j

theorem dial_pick (x : ℝ) (k : Fin 3) (j : Ultra ca.Row) :
    cget (dial (pick x) k t) j = cget (cget t (entry k j)) (ResponseSwitch.anchor _ x) := by
  have hj := represents_reprSeq j
  have ht := represents_reprSeq t
  exact ((dial_represents (Ultra.represents_mk _) ht k (c := pick x)).cget hj).eq
    ((ht.cget (Ultra.represents_map _ hj)).cget (Ultra.represents_mk _))

/-- This pointwise condition on tables is valid on the played domains.
Nothing here needs programmable critical points or installation. -/
@[expose] public def Rich : Prop := ∃ g l k, ResponseSwitch.Valid t g l k

theorem near (h : Rich t) (k) (j) {x : ℝ} (hx : |x| ≤ 1) :
    |cget (dial (pick x) k t) j - fixed x| ≤ 1 / 1000 := by
  obtain ⟨_, _, _, h⟩ := h
  rw [dial_pick]
  exact h.near hx _

theorem reset_near (h : Rich t) (k) (j) :
    |cget (dial reset k t) j - (-1 / 24)| ≤ 1 / 1000 := by
  simpa only [reset, fixed_div, fixed_neg, fixed_one, fixed_ofNat] using
    near t h k j (x := -1 / 24) (by norm_num)

theorem bracket (h : Rich t) (j) :
    cget (width t) j ∈ Set.Icc (6 / 25) (13 / 50) := by
  rw [width, cget_sub, anchor]
  have a := abs_le.mp (near t h 0 j (x := 5 / 24) (by norm_num))
  rw [fixed_div, fixed_ofNat, fixed_ofNat] at a
  have b := abs_le.mp (reset_near t h 0 j)
  rw [le_sub_iff_add_le, sub_le_iff_le_add] at a b
  exact ⟨le_trans (by norm_num) (sub_le_sub a.1 b.2),
    (sub_le_sub a.2 b.1).trans (by norm_num)⟩

public theorem unit (h : Rich t) : LaneUnit (width t) := by
  intro j
  obtain ⟨lo, hi⟩ := bracket t h j
  refine le_antisymm ((norm_mono ((by norm_num : (0 : 𝓡) ≤ 6 / 25).trans lo) hi).trans ?_)
    (le_trans ?_ (norm_mono (by norm_num) lo)) <;>
    rw [norm_div, norm_ofNat_col, norm_ofNat_col, div_one]

lemma margin (h : Rich t) (j) (hy : |cget y j| ≤ 1 / 10) :
    -cget (y + offset t) j ∈ Set.Ioo 0 (cget (width t) j) := by
  rw [offset, Fin.sum_univ_three, cget_add, cget_add, cget_add]
  have n k := abs_le.mp (reset_near t h k j)
  simp only [le_sub_iff_add_le, sub_le_iff_le_add] at n
  rw [abs_le] at hy
  constructor
  · refine lt_of_lt_of_le ?_ (neg_le_neg (add_le_add hy.2
      (add_le_add (add_le_add (n _).2 (n _).2) (n _).2)))
    norm_num
  · refine lt_of_lt_of_le ?_ (bracket t h j).1
    exact lt_of_le_of_lt (neg_le_neg (add_le_add hy.1
      (add_le_add (add_le_add (n _).1 (n _).1) (n _).1))) (by norm_num)

lemma span (h : Rich t) (tail : Rapid fun i => (Width.panel i).tail)
    (k) (j) (x : 𝓡) (hx : |x| ≤ 2 * cget (width t) j) :
    ∃ b, cget (cget (table t k) j) b - cget (dial reset k t) j = x := by
  have ord : |x + cget (dial reset k t) j| ≤ 1 := by
    rw [← sub_add_cancel (cget _ j) (-1 / 24)]
    refine (abs_add_le ..).trans (le_trans (add_le_add
      (hx.trans (mul_le_mul_of_nonneg_left (bracket t h j).2 (by norm_num)))
      ((abs_add_le ..).trans (add_le_add (reset_near t h k j) le_rfl))) ?_)
    norm_num
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨b, hb⟩ := h.reach_one tail ord (entry k j)
  refine ⟨b, ?_⟩
  rw [sub_eq_iff_eq_add, table, cget_cpull]
  exact hb

public theorem regular {Z₀ : ℕ → Type} [Model Z Z₀] {S : Set Z}
    (tail : Rapid fun i => (Width.panel i).tail)
    (h : Rich t) (hy : ∀ j, |cget y j| ≤ 1 / 10)
    (ny : NearlyInternalOn dy S) (nt : NearlyInternalOn dt S) :
    (trial y t dy dt).Regular S where
  niBase := ny.add (offset_ni.after nt)
  niTable := table_ni.after nt
  margin j := margin _ t h _ (hy j)
  dotAnchor z _ := by
    change width (dt z) = chad (slope t (dt z)) (width t)
    rw [chad_comm, slope, (unit t h).cancel_inv]
  span j k x hx := span t h tail _ _ _ hx

end DeletionComparison.Tuner
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
