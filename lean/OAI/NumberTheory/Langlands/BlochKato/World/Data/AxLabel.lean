module

public import OAI.NumberTheory.Langlands.GlowShadow
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Tinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.AxisCopyRank
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.CutWindow
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Glow

/-!
# Axial shadow labels

Keep labels valid in horizontally enlarged scenes; we can later
read overlaps even in high horizontal width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Data

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  {T : Surface (C.G k)}

variable (b : W.Data T)
variable (p : Nat.Primes) (P : Pack) (H : ℝ)

local notation "M" => W.mega
local notation "X" => Cut W.mega.space
local notation "w" => W.mega.window (W.spec p) 0 H

abbrev vault (p : Nat.Primes) (P : Pack) (H : ℝ) (A : X) :=
  Spines.Shadow W.stage P A (W.mega.window (W.spec p) 0 H)
    (fun h => b.ambient.solid p h P.chart)
    (fun h => W.mega.floor (W.spec p) 0 H h A)

structure AxLabel (V : X) (y : (W.locality p).Lat W.mega.hub) : Prop where
  range : y.Between 0 H
  view (D : Finset Key) (d : DirectKeys P.keys D) (a : Apart (Cut.axis D : X) P.wire) :
    b.vault p P H (.axis D) (V ⊗ᵤ Cut.axis D) (W.mega.lamp _ 0 H y ⊗ᵤ Cut.axis D)

namespace AxLabel

variable {b p P H} {V V' : Cut W.mega.space} {y y' : (W.locality p).Lat W.mega.hub}

open Cut

private theorem within {S : PP Mat} {x : Cut S} (h : x ≤ unit) : x.In {0} := by
  rw [← Finset.coe_singleton, ← le_axis, axis_singleton_zero]
  exact h

theorem reads (h : b.AxLabel p P H V y) : b.ReadsLamp p P H V y := by
  refine ⟨h.range, ?_⟩
  have d : DirectKeys (P.keys : Set Key) ({0} : Finset Key) := by
    simp [DirectKeys.singleton_right]
  have a : Apart (Cut.unit : X) P.wire :=
    Apart.symm ((supported_wire _).apart (by intro g _; simp))
  simpa only [axis_singleton_zero, tensor_unit] using h.view _ d (axis_singleton_zero.symm ▸ a)

theorem inf (h : b.AxLabel p P H V y) (h' : b.AxLabel p P H V' y')
    (v : V.In P.keys) (v' : V'.In P.keys) : b.AxLabel p P H (V ⊓ V') (y ⊓ y') := by
  refine ⟨h.range.inf h'.range, fun D d a => ?_⟩
  rw [inf_tensor_axis v v' d, W.mega.lamp_inf h.range h'.range,
      inf_tensor_axis (within W.mega.lamp_le_unit) (within W.mega.lamp_le_unit)
        (DirectKeys.singleton_right _ _).symm]
  exact (h.view D d a).inf (h'.view D d a)

theorem sup (h : b.AxLabel p P H V y) (h' : b.AxLabel p P H V' y') :
    b.AxLabel p P H (V ⊔ V') (y ⊔ y') := by
  refine ⟨h.range.sup h'.range, fun D d a => ?_⟩
  rw [sup_tensor_axis, W.mega.lamp_sup h.range h'.range, sup_tensor_axis]
  exact (h.view D d a).sup (h'.view D d a)
def Scans (b : W.Data T) (p : Nat.Primes) (P : Pack) (H : ℝ)
    (V Z : X) : Prop :=
  ∀ (D : Finset Key) (_d : DirectKeys P.keys D) (_a : Apart (Cut.axis D : X) P.wire),
    b.vault p P H (axis D) (V ⊗ᵤ axis D)
      ((W.mega.window (W.spec p) 0 H).cut (Z ⊗ᵤ axis D))

theorem strip {t} (ht : 0 ≤ t) (lt : t ≤ H) (v : V.In P.keys)
    (s : (b.ambient.solid p t P.chart).In P.keys)
    (z : W.mega.space.pred Mat.one)
    (see : Scans b p P H V (.place (.single 0) z)) :
    b.AxLabel p P H (V ⊓ b.ambient.solid p t P.chart)
      ((W.spec p).strip 0 t _ (W.mega.repCut z)) := by
  refine ⟨(W.mega.strip_between (W.spec p) z ht).widen le_rfl lt, fun D d a => ?_⟩
  rw [inf_tensor_axis v s d, ← W.mega.window_low _ z ht lt,
    Mega.floor, Mega.glow, Obs.cut_unit, unit_tensor,
    Obs.cut_place,
    inf_tensor_axis (in_place_single ..) (within W.mega.lamp_le_unit)
      (DirectKeys.singleton_right _ _).symm]
  apply Spines.Shadow.inf
  · simpa only [tensor_axis_place, Obs.cut_copies] using see D d a
  · have depth : b.vault p P H (axis D) _ _ := Spines.Shadow.depth ht (by
      rw [W.mega.window_scale, Arith.width, sub_zero]
      exact le_max_of_le_left lt)
    simp only [Mega.floor, Mega.glow, Obs.cut_axis] at depth
    rwa [tensor_comm, tensor_comm (W.mega.lamp ..)]
private theorem rk_j {D : Finset Key} (h : b.AxLabel p P H V y)
    {Z : X} (z : Z ≤ axis D) :
    W.mega.J (W.spec p) y Z =
      (W.mega.lamp _ 0 H y ⊗ᵤ axis D ⊓ (w).cut Z).rk := by
  rw [W.mega.J_glow _ h.range, zero_mul, add_zero, Mega.glow,
    tensor_comm (W.mega.lamp ..)]
  have le := (w).cut_mono z
  rw [Obs.cut_axis] at le
  congr 1
  ext x
  simp only [mem_inf, mem_tensor_of_le_unit W.mega.lamp_le_unit]
  exact ⟨fun ⟨v, f⟩ => ⟨⟨le v, f⟩, v⟩, fun ⟨⟨_, f⟩, v⟩ => ⟨v,f⟩⟩

theorem overlap {D : Finset Key} (h : b.AxLabel p P H V y)
    (d : DirectKeys P.keys D) (a : Apart (axis D : X) P.wire)
    (l : b.ShadowLaw) (hp : H < P.size) (e : rk y = V.rk) (v : V.In P.keys)
    (cap : V ≤ b.ambient.solid p H P.chart)
    {Z Z' : X} (z : Z ≤ axis D)
    (see : b.vault p P H (axis D) Z' ((w).cut Z)) :
    (V ⊗ᵤ axis D ⊓ Z').rk - W.mega.J (W.spec p) y Z ∈
      Set.Icc 0 ((Z' ⊓ (axis D ⊗ᵤ b.ambient.solid p H P.chart)).rk - H * Z.rk) := by
  have vol : (w).scale = H := by
    rw [W.mega.window_scale, Arith.width, sub_zero, max_eq_left h.range.le]
  have law := l p P h.range.le hp (axis D) (by simp) a
  have see' := law.clip (by rw [vol, W.mega.floor_upper]) see
  rw [vol] at see'
  have small := law.rank ((h.view D d a).inf see')
  have big := law.rank ((h.view D d a).sup see')
  have meet : V ⊗ᵤ axis D ⊓ Z' ≤ axis D ⊗ᵤ b.ambient.solid p H P.chart := by
    rw [tensor_comm]
    exact inf_le_left.trans (tensor_mono le_rfl cap)
  rw [Cut.rk_sup, Cut.rk_sup, Obs.rk_cut, vol, rk_tensor_axis v d,
      rk_tensor_axis (within W.mega.lamp_le_unit) (DirectKeys.singleton_right _ _).symm,
      W.mega.rk_lamp h.range, sub_zero, e] at big
  rw [← h.rk_j z, ← inf_assoc, inf_of_le_left meet] at small big
  exact ⟨sub_nonneg.mpr small, by linarith only [big]⟩

theorem scans {Z : X} (h : Descent.Tinder W.stage.slots 0 P V Z)
    (f : (W.stage.gauge 0).Flat V) (z : Z ≤ unit) : Scans b p P H V Z := by
  intro D d a
  have t := h.axis z d a
  exact Spines.Shadow.approx (f.tensor (by simp))
    ((tensor_mono z le_rfl).trans (unit_tensor _).le) t.apart t.approx

end AxLabel
end World.Data
end OAI.NumberTheory.Langlands.BlochKato
