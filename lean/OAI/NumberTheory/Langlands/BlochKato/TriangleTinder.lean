module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Embers
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Tinder
public import OAI.NumberTheory.Langlands.BlochKato.Inset
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Triangle Tinder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

namespace Descent.Tinder

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (P : Pack)

variable {A k P} {V : Cut S}

theorem lower {Z : Cut S} (a : Apart Z P.wire)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ Y ≤ Z, Z.rk ≤ Y.rk + ε ∧ Tinder A k P V Y) :
    Tinder A k P V Z := by
  refine ⟨a, fun ε pos => ?_⟩
  obtain ⟨Y,l,r,t⟩ := approx _ (half_pos pos)
  obtain ⟨u,d,h,e,s⟩ := t.approx _ (half_pos pos)
  exact ⟨_, d.trans l, by linarith, e, s⟩

variable [T2Space G] [SecondCountableTopology G] (f : Age G) (c : f.Compact)
include c

private theorem test (m : A.Mobile) (u : Profile G → Cut S)
    (a : ∀ r, Apart (u r) P.wire)
    (lip : ∀ {r s}, r ≤ s → (u s).rk - (u r).rk ≤ s.mass - r.mass)
    (join : ∀ r s, u (r ⊔ s) = u r ⊔ u s)
    (bot : Sparkles A k P V (u 0))
    (e : ∀ s t : Strip G, Test f.toProfile t s →
      u s.profile ⊗ᵤ A.atPack P (.single k t.profile) ≤ V) :
    Tinder A k P V (u f.toProfile) := by
  refine lower (a _) (fun ε pos => ?_)
  obtain ⟨B,l,r,s⟩ := embers c pos
  refine ⟨u B.profile, ?_, by linarith [lip l], ?_⟩
  · rw [← sup_eq_right, ← join, sup_eq_right.mpr l]
  rw [B.profile_eq_sup]
  refine Finset.sup_induction (p := fun g => Tinder A k P V (u g)) (of (a _) bot) ?_ ?_
  · intro r x s y
    simpa only [sup_idem,join] using sup m x y
  · intro i _
    exact of (a _) ((s i).mono fun _ => e _ _)

omit c in
private theorem minLip {r s d : ℝ} (h : r ≤ s) : min d s - min d r ≤ s - r := by
  rcases le_total d r with h'|h'
  · rw [min_eq_left (h'.trans h), min_eq_left h']; linarith
  · rw [min_eq_right h']; gcongr; exact min_le_right ..

theorem triangle (h : A.MDS) (m : A.Mobile)
    (Q : Chart G J) (d : P.wire ≠ Q.wire) :
    Tinder A k P (A.tri P.chart Q f.toProfile) (A.slot Q (.single k f.toProfile)) := by
  apply test f c m (fun r => A.slot Q (.single k r))
  · exact fun _ => (m.apart_slot (Chart.apart_right.mpr (apart_wire_wire.mpr d)) _).symm
  · intro r s l
    have diff := congrArg₂ (· - ·)
      (h.size_slot Q (.single k s)) (h.size_slot Q (.single k r))
    simp only [Ivl.size, sub_sub_sub_cancel_right, MP.mass_single] at diff
    rw [diff]
    exact minLip (Profile.mass_le_mass l)
  · intro r s
    rw [MP.single_sup, h.slot_sup]
  · rw [Finsupp.single_zero, Slots.slot_zero]
    refine Eventually.of_forall fun t => ?_
    rw [Cut.tensor_comm, ← Slots.slot_chart]
    exact ((Cut.tensor_mono (A.slot_le ..) le_rfl).trans le_sup_right).trans (A.has_tri ..).1
  · intro s t e
    rw [Cut.tensor_comm, ← Slots.slot_chart]
    exact le_trans le_sup_left (A.tile_le_tri _ _ k e)

end Descent.Tinder

namespace Inset

open Langlands

open Langlands.ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (P : Pack)

variable (Q : Pack)

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
theorem unit_eq (x) : unit A Q x = A.unitSlot Q.chart x := by
  change Cut.place _ (A.core Q x) = Cut.place _ (A.core Q (0+x))
  rw [zero_add]

variable {A}

theorem supports_unit (m : A.Mobile) (x) : Supports {Q.wire} (unit A Q x) := by
  rw [unit_eq]
  exact m.supports_unitSlot Q.chart _

end

variable {A}

theorem rk_unit (h : A.MDS) (x) :
    Q.size * (unit A Q x).rk = min Q.size x.mass := by
  rw [unit_eq]
  simpa [h.unitObj_chart, Ivl.size, max_eq_left Q.size_pos.le] using h.size_unitSlot Q.chart x

theorem tile_le_tri (P : Chart G J) (h : A.MDS) (j) {f s t} (e : Test f s t) :
    tile A P Q j s t ≤ tri A P Q f := by
  unfold tri
  apply le_sup_of_le_right

  refine Cut.le_span (f := fun w : Idx J f => tile A P Q w.1 w.2.val.1 w.2.val.2)
    ?_ (⟨j,trivial⟩,⟨(s,t),e⟩)
  exact ⟨_, Set.forall_mem_range.mpr fun _ => (has_tile P Q h ..).2⟩

open Descent

theorem tinder_tri [T2Space G] [SecondCountableTopology G]
    (h : A.MDS) (m : A.Mobile) (d : P.wire ≠ Q.wire)
    {f : Age G} (c : f.Compact) :
    Tinder A k P (tri A P.chart Q f.toProfile) (unit A Q (.single k f.toProfile)) := by
  apply Tinder.test f c m (fun r => unit A Q (.single k r))
  · exact fun _ => ((apart_singleton.mpr (apart_wire_wire.mpr d)).of_support
      (Local.singleton _) (supports_unit Q m _)).symm
  · intro r s l
    apply le_of_mul_le_mul_left _ Q.size_pos
    rw [mul_sub, rk_unit _ h, rk_unit _ h, MP.mass_single, MP.mass_single]
    have ge : 1 ≤ Q.size := by unfold Pack.size; exact_mod_cast Q.width_pos
    exact (Tinder.minLip (Profile.mass_le_mass l)).trans
      (le_mul_of_one_le_left (sub_nonneg.mpr (Profile.mass_le_mass l)) ge)
  · intro r s
    simp only [MP.single_sup, unit_eq, (h.unitSlot_interp Q.chart).sup]
  · rw [Finsupp.single_zero, unit_eq, h.unitSlot_chart_zero]
    simp [Sparkles]
  · intro s t e
    rw [Cut.tensor_comm, ← Slots.slot_chart]
    exact le_trans le_sup_left (tile_le_tri Q _ h k e)

end Inset
end OAI.NumberTheory.Langlands.BlochKato
