module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Order
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.StackMap
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
`fill` adapts Nonstandard.Lin.Vec.asVec_interpolate.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter

class StackEnv (M : World) [Arith M] [BandRules M] : Prop extends StackData M where
  fill {a : ★ Arena} {t : Temp} {i : Ix} [Finite i.E] (f : i.E → Roll a t .unit) :
    ∃ x : Files a t i, ∀ j, x j = f j
  length {a : ★ Arena} (ha : Fit a) {t : Temp} (I : Type) [FrameIx I] [Fintype I]
      (x : Files a t (ixOf I)) (hx : ∀ j, (x j).Viable) :
    x.stack.length = ∑ j, (x (toIx I j)).length
  pins (K : Band) {I : Type} [FrameIx I] [Finite I] (j : I) :
    K.send j = K.mapZ (pinZ (ixOf I) (toIx I j)) ∧ K.read j = K.mapZ (eyeZ (ixOf I) (toIx I j))

open StateSpace Function Band

theorem StackEnv.event : ∀ᵂ M, ∀ [BandRules M], StackEnv M := by
  eventually M =>
  intro _
  refine' { toStackData := ‡StackData.event, .. }
  · intro a t i _ f
    suffices ∀ s : Set i.E, s.Finite → ∃ x : Files a t i, Set.EqOn x f s by
      obtain ⟨x,h⟩ := this _ Set.finite_univ
      exact ⟨x,fun j => h (Set.mem_univ j)⟩
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      refine ⟨Classical.choice ?_,Set.eqOn_empty ..⟩
      transfer
      infer_instance
    | @insert j s _ _ ih =>
      obtain ⟨x,h⟩ := ih
      obtain ⟨y,yj,yk⟩ : ∃ y : Files a t i, y j = f j ∧ ∀ k, k ≠ j → y k = x k := by
        generalize f j = z
        transfer
        exact ⟨update x j z,update_self ..,fun k h => update_of_ne h ..⟩
      refine ⟨y,fun k hk => ?_⟩
      rcases eq_or_ne k j with rfl|n
      · exact yj
      · exact (yk k n).trans (h (hk.resolve_left n))
  · intro a ha t I _ _ x hx
    obtain ⟨f,h⟩ : ∃ f : iVec ℝ I, ☆(∀ j, f j = (x j).length) := by
      transfer
      exact ⟨_,fun j => rfl⟩
    refine Eq.trans ?_ (Finset.sum_congr rfl (f := asVec ℝ I f) (fun j _ => ?_))
    · lin_transfer [ha,hx,h]
      rintro ⟨_,⟨_⟩⟩ hx h
      rw [cfamily,creindex,cpile,length_reindex,length_reindex,length_pile (fun j => (hx j).1)]
      exact Finset.sum_congr rfl fun j _ => (h j).symm
    · lin_transfer [h]
      exact fun h => h _
  · intro K I _ _ j
    classical
    constructor
    · rw [send,← zMap_asMat K (I := Unit) (J := I)]
      congr 1
      ext i u
      rw [pin_apply]
      split
      · subst i; lin_transfer; simp [pin_apply]
      · rename_i h
        lin_transfer [(toIx I).injective.ne h]
        simp [pin_apply]
    · rw [Band.read,← zMap_asMat K (I := I) (J := Unit)]
      congr 1
      ext u i
      rw [eye_apply]
      split
      · subst i; lin_transfer; simp [eye_apply]
      · rename_i h
        lin_transfer [(toIx I).injective.ne h]
        simp [eye_apply]

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}

variable [StackEnv M]
variable {I : Type} [FrameIx I]
variable (X : I → Orb b .unit)

omit [BandLaw M] in
private theorem compile [Finite I] :
    ∃ x : Files a t (ixOf I), ∀ j, Sounds (x (toIx I j)) (X j) := by
  have := ixOf_finite I
  obtain ⟨x,h⟩ := StackEnv.fill (fun v => (X ((toIx I).symm v)).raw)
  exact ⟨x,fun j => by rw [h,Equiv.symm_apply_apply]; exact (X j).sounds⟩

omit [BandLaw M] [StackEnv M] in
theorem file_viable (x : Files a t (ixOf I)) (hx : ∀ j, Sounds (x (toIx I j)) (X j)) :
    ∀ r, (x r).Viable := by
  intro r
  obtain ⟨j,rfl⟩ := (toIx I).surjective r
  exact (hx j).viable

theorem stack_spec [Finite I] :
    ∃ Y : Orb b (ixOf I), ∃ x : Files a t (ixOf I),
      (∀ j, Sounds (x (toIx I j)) (X j)) ∧ Sounds x.stack Y := by
  have := ixOf_finite I
  obtain ⟨x,hx⟩ := compile X
  exact ⟨_,x,hx,sound b (stack_viable b.fit x (file_viable X x hx))⟩

def stack [Finite I] : Orb b (ixOf I) := (stack_spec X).choose

theorem height_stack [Fintype I] : height (stack X) = ∑ j, height (X j) := by
  obtain ⟨x,hx,h⟩ := (stack_spec X).choose_spec
  rw [stack,h.height_eq, StackEnv.length b.fit I x (file_viable X x hx),map_sum]
  exact Finset.sum_congr rfl fun j _ => (hx j).height_eq.symm

private theorem rep_file [Fintype I] (x : Files a t (ixOf I)) (hx : ∀ j, Sounds (x (toIx I j)) (X j))
    (K : Band) : b.Rep (x.stack.band K) (rack fun j => (X j).band K) := by
  have := ixOf_finite I
  have r := live b (stack_viable b.fit x (file_viable X x hx)) K
  have p := b.rep_obj r
  refine ⟨r, le_antisymm ((le_rack ..).mpr fun j => ?_) ((rack_le ..).mpr fun j => ?_)⟩
  · rw [p.arr ((hx j).band K), (StackEnv.pins K j).2]
    exact .of_le (stack_fee b.fit ..).2.le ((hx j).band K).live.free
  · rw [((hx j).band K).arr p, (StackEnv.pins K j).1]
    exact .of_le (stack_fee b.fit ..).1.le ((hx j).band K).live.free

theorem band_stack [Fintype I] (K : Band) : (stack X).band K = rack (fun j => (X j).band K) := by
  obtain ⟨x,hx,h⟩ := (stack_spec X).choose_spec
  exact (h.band K).uniq (rep_file X x hx K)

theorem sound_stack [Finite I] (x : Files a t (ixOf I)) (hx : ∀ j, Sounds (x (toIx I j)) (X j)) :
    Sounds x.stack (stack X) := by
  let := Fintype.ofFinite I
  exact ⟨stack_viable b.fit x (file_viable X x hx),fun K => by rw [band_stack]; exact rep_file X x hx K⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
