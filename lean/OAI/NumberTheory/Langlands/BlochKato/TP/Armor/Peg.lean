module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Listen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Oars
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChordMerit

/-!
# Nailing and waiver at anchored places

Transfer across an ordinary seam; then off-place tariffs float.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Armor

open Studio Local Fabric ENV

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {F : Fabric R (Paint K)} {x y : ℕ} {L : Set (Paint K)} {q : FinPlace ℚ}

theorem nailed_base {a : ℝ} (g : F.Guard L (tack K x (a • Pin.base q.toPlace))) :
    Nailed F L x q := by
  refine ⟨_,fun w h => ?_,g⟩
  by_contra e
  simp [e] at h

namespace Nailed

variable (n : Nailed F L x q)

include n

theorem bound : ∃ a : ℝ, 0 ≤ a ∧ F.Guard L (tack K x (a • Pin.base q.toPlace)) := by
  obtain ⟨g,j,h⟩ := n
  obtain ⟨a,b⟩ := g.bdd
  have k : tack K x g ≤ tack K x (max 0 a • Pin.base q.toPlace) := by
    apply tack_mono
    intro w
    by_cases e : w.rational = q.toPlace
    · simpa [e] using ((le_abs_self _).trans (b w)).trans (le_max_right 0 a)
    · simp [e,not_ne_iff.mp (mt (j w) e)]
  exact ⟨_,le_max_left 0 a,h.nonneg.trans k,
    fun d => (h.le d).trans (F.den_mono L (add_le_add_right k d))⟩

theorem move (c : F.Chord) {E : Seam K} (ne : x ≠ y) (e : Neat E)
    (i : F.Covers {seam x y E} L) :
    Nailed F L y q := by
  obtain ⟨a,ha,h⟩ := n.bound
  obtain ⟨_,_,g⟩ := c.tuned ne e.nonneg e.compact q.toPlace ha
  apply nailed_base
  refine Covers.guard ?_ g
  apply Covers.ofGuards
  rintro _ (rfl|rfl) _
  · exact h
  · exact i.guard (guard_mem _ (Set.mem_singleton _) (seam_nonneg e.nonneg))

theorem move' (c : F.Chord) {E : Seam K} (ne : y ≠ x) (e : Neat E)
    (i : F.Covers {seam y x E} L) :
    Nailed F L y q :=
  n.move c ne.symm e.flip (by rwa [Seam.seam_flip])

theorem waive (c : F.Covered) (v : Place ℚ) (ne : v ≠ q.toPlace)
    {a : ℝ} (ha : 0 ≤ a) :
    F.Waive L (tack K x (a • Pin.base v)) := by
  obtain ⟨g,j,h⟩ := n
  have e : a • Pin.base v ⊓ g = 0 := by
    refine le_antisymm ?_ (le_inf (smul_nonneg ha (Pin.base_nonneg v)) ((tack_nonneg ..).mp h.nonneg))
    intro w
    by_cases hw : g w = 0
    · exact inf_le_of_right_le hw.le
    · exact inf_le_of_left_le (by simp [j w hw,Ne.symm ne])
  exact ((c x (p := Pole.pin K _) (q := Pole.pin K g)
    (by rw [← Pole.pin_inf,e,map_zero])).waive.restrict (.singleton h))

variable {D : Finset (Place ℚ)} {p : ℕ} [Fact p.Prime]

theorem waive_tariff (c : F.Covered) (off : q.toPlace ∉ D)
    {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    F.Waive L (tariff K D s x b) := by
  classical
  unfold tariff
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero]
    exact .zero ..
  | @insert v D hv ih =>
    rw [Finset.mem_insert,not_or] at off
    rw [Finset.sum_insert hv,map_add]
    exact (n.waive c v (Ne.symm off.1) (mul_nonneg hs hb)).add (ih off.2)

theorem waive_timer (c : F.Covered) (sf : Safe p D) (off : q.toPlace ∉ D)
    {a : ℝ} (ha : 0 ≤ a) : F.Waive L (timer p (tack K x) a) := by
  rw [timer_apply,Spot.tick_apply, Spot.pin_top]
  exact n.waive c _ (ne_of_mem_of_not_mem
    (sf.prime _ (by erw [rat,FinPlace.p_ratEquiv_symm])) off)
    (mul_nonneg ha Ray.logFact.out.le)

end Nailed
end Armor
end OAI.NumberTheory.Langlands.BlochKato.TP
