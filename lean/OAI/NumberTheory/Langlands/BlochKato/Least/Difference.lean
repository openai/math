module

public import OAI.NumberTheory.Langlands.BlochKato.Least.RepMask
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.BlochKato.InkAPI

/-!
# Symmetry of a duplicated mask under the difference coordinates

On catalyst product grading the quotient owns the pairwise meet;
on the script side the same duplicated pair persists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab

namespace Least
open scoped Classical

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {L : Type} [Fintype L]
  {B : Surface G} {E : Engine B} {S : Stencil G L}
  {Y Z : ALab finiteKit} {p : Pulse G L Y Z}

abbrev wash (Y Z : ALab finiteKit) := (Flag.diff (Y.prod Z)).coord

omit [Fintype L] in
theorem wash_single (l) :
    Tone.pull (wash Y Z).symm ((p.mask.tone l).product (p.mask.tone l)) =
      (p.mask.tone l).product (p.mask.tone l) := by
  rw [Pulse.tone,double_single _ zero_le_one]
  funext x y
  simp [Tone.pull,Tone.single,wash,map_add]
  have h {a b c d : Z} : (b = d ∧ a+b = c+d) ↔ (a=c ∧ b=d) := by
    rw [@and_comm (a=c)]
    by_cases e : b = d <;> simp [e]
  simp only [h]

theorem wash_script (B : Surface G) (hp : S.Slot p.age) :
    Script.pull (wash Y Z).symm ((S.ink B p.mask).product (S.ink B p.mask)) =
      ((S.ink B p.mask).product (S.ink B p.mask)) := by
  have h := S.good_relInk B hp.nonneg hp.narrow fun l => (p.mask.tone_chime l).good
  simp only [Stencil.ink, Stencil.relInk, Pulse.age_mask, Script.product_chart h h,
    Script.pull_chart,wash_single]

theorem wash_price (rel : Relabel E) (hp : S.Slot p.age) (r) :
    twinPrice E S p (E.remote.push (wash Y Z) r) = twinPrice E S p r := by
  have h := rel (wash Y Z) (m := ⟨(S.ink B p.mask).product (S.ink B p.mask),r⟩) (valid_twin B hp)
  simpa only [twinPrice,wash_script B hp] using h

end

variable {G : Geo finiteKit} {A B : ALab finiteKit}

section

open Em
variable [EmCore G]

-- Also used internally in ReplicationSign; proof as there.
private theorem lattice_pair (x y : Em G A) (u v : Em G B) :
    x.pair u ⊔ y.pair v = (x ⊔ y).pair (u ⊔ v) ∧
    x.pair u ⊓ y.pair v = (x ⊓ y).pair (u ⊓ v) := by
  have hs : x.pair u ⊔ y.pair v = (x ⊔ y).pair (u ⊔ v) := by
    apply eq_of_forall_ge_iff
    intro z
    rw [le_def, le_def]
    unfold Emits
    simp only [emit_sup, emit_pair_iff]
    exact and_and_and_comm
  refine ⟨hs, Eq.symm ?_⟩
  apply eq_of_le_of_rk_ge
  · exact le_inf (pair_mono inf_le_left inf_le_left) (pair_mono inf_le_right inf_le_right)
  · have h := rk_sup_add_rk_inf (x.pair u) (y.pair v)
    rw [hs, rk_pair, rk_pair, rk_pair] at h
    rw [rk_pair]
    linarith only [h, rk_sup_add_rk_inf x y, rk_sup_add_rk_inf u v]


end

variable [Control G] [Split G] [EmHeatTheorem]

theorem heat_diff {x y : Em G A} {u t : ℝ}
    (hx : Caps A x.state 0 u) (hy : Caps A y.state 0 u)
    (ht : u ≤ t) :
    push (wash A B) (heat (Flag.diff (A.prod B)).piece ((x.state ⊗ₑ 0) ⊗ₑ (y.state ⊗ₑ 0)) t) =
      warm ((x ⊓ y).state ⊗ₑ 0) t ⊗ₑ ((x ⊔ y).state ⊗ₑ 0) := by
  have k : Caps B (0 : State G B.lab) 0 u := by
    change Caps B (0 : Em G B).state 0 u
    rw [Em.caps_iff, ← Em.c_zero]
    exact ⟨hx.le, le_rfl, Em.c_le_c _ _ hx.le⟩
  have h := Em.heat_split (Flag.diff (A.prod B))
    (x := (x.pair 0).pair (y.pair 0)) ((hx.prod k).prod (hy.prod k)) (by simpa using ht)
  rw [Em.ker_diff, Em.quot_diff,(lattice_pair ..).1,(lattice_pair ..).2,inf_idem,sup_idem] at h
  exact h

end Least

end OAI.NumberTheory.Langlands.BlochKato
