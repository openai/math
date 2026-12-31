module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Casting
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain

/-!
# Pulse-sector interpolation and detection

Use formulas for slots and eventual stability of the base kernel under
widening. Although the wall formula cannot in general be applied jointly
at the spare-width endpoint, use detection slightly below depth one
and farther out; that suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Filter Shape
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {ι : Type} [Fintype ι] [Nonempty ι]
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Port

variable (P : Port B ι) (G : Type) [AddCommGroup G]

/-- Pulse slot length formulas on the ray from d in direction a,
at slot scale q. -/
def Yield (d a : U) (q : ℝ) : Prop :=
  ∃ V : ℝ, 0 ≤ V ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
  ∀ᶠ t : ℝ in atTop,
    let D := d + t • a
    Casting E (B.pulse G D) (P.slot G D q)
      (fun i => (P.wall i).pulse G D h) V 1 h

/-- Pullback towards any sufficiently widened box. -/
def Stays (d a : U) (q : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ᶠ u : ℝ in atTop,
    (P.row E G d a q t).W ⊓ (P.row E G d a q u).L ≤ (P.row E G d a q t).L

variable {E P G} [Finite G]

omit [Fintype ι] [Nonempty ι] in
theorem Sound.ok (g : P.Sound E) (hc : B.Closed)
    (ht : ∀ d, E.Tidy (B.pulse G d)) (d : U) (q h : ℝ) :
    (P.booth E G d q h).OK := by
  let b := P.booth E G d q h
  have tw : E.Tidy b.W.toAddSubgroup :=
    by
    change E.Tidy (B.slot E G d).toAddSubgroup
    rw [Budget.slot_add hc]
    exact ht d
  have cl : E.Compact (P.slot G d q : Set (Pulse B G)) :=
    tw.stone.compact_sup_add (g.first.pulse_compact _ _) (g.second.pulse_compact _ _)
  refine ⟨tw.stone,?_,tw.compact,?_,?_,fun _ => le_sup_left,fun i => ?_⟩
  · rw [E.length_submodule]
    exact tw.finite
  · change E.Compact ((P.booth E G d q h).L.toAddSubgroup : Set (Pulse B G))
    rw [g.base_group]
    exact cl
  · intro i
    change E.Compact (((P.booth E G d q h).K i).toAddSubgroup : Set (Pulse B G))
    rw [g.wall_group]
    exact tw.stone.compact_sup_add cl ((g.wall i).pulse_compact _ _)
  · exact sup_le (sup_le (g.first.slot_le_budget _ _) (g.second.slot_le_budget _ _))
      ((g.wall i).slot_le_budget _ _)

theorem Yield.ripe {d a : U} {q : ℝ} (y : P.Yield E G d a q)
    (hc : B.Closed) (ht : ∀ d, E.Tidy (B.pulse G d))
    (g : P.Sound E) (ha : 0 ≤ a)
    (stay : P.Stays E G d a q) :
    Ripe (P.row E G d a q) := by
  obtain ⟨V,hV,forms⟩ := y
  have claim (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
      ∀ᶠ t : ℝ in atTop, (P.booth E G (d+t • a) q s).Count V 1 s := by
    filter_upwards [forms s hs hs1] with t h
    exact h _ (g.ok hc ht _ _ _) (Budget.slot_add hc _) g.base_group g.wall_group
  refine ⟨?_,g.row_mono ha⟩
  filter_upwards [claim 1 one_pos le_rfl, stay] with t h st
  refine h.full hV fun s hs hs1 => ?_
  obtain ⟨u,⟨h,ge⟩,l⟩ := (((claim s hs hs1.le).and (eventually_ge_atTop t)).and st).exists
  exact ⟨_, h, l, g.kernel_mono (by gcongr) le_rfl hs1.le⟩

end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
