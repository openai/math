module

public import OAI.NumberTheory.BSD.Cat.Seed
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Strictness and completeness from generators

If the cut lattices of a generating set are strict (resp. complete)
then all are. We use the fact that every cut lattice is a retract, with
nonexpanding embedding and projection, of one of those of the generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Generates

open HeckeWeil.AR Function Filter
open ShaFiniteness.Stage.Obj

variable {S : AddSeed} {C : Stage} {M : S.Model C}

variable {X Y : C.Obj}

private theorem map_d1 (f : X ⟶ₒ Y) (U V) : d1 (f.map U) (f.map V) ≤ d1 U V :=
  add_le_add (f.gap_map_le_map ..) (f.gap_map_le_map ..)

private theorem comap_d1 (f : X ⟶ₒ Y) (U V) : d1 (f.comap U) (f.comap V) ≤ d1 U V :=
  add_le_add (f.gap_comap_le_comap ..) (f.gap_comap_le_comap ..)

/-- Any cut lattice occurs as a metric retract of that of a generator. -/
theorem retract (h : M.Generates) (Y : C.Obj) :
    ∃ (x : S.Obj) (i : Y.Cut → (M.obj x).Cut) (p : (M.obj x).Cut → Y.Cut),
      LeftInverse p i ∧
      (∀ U V, d1 (i U) (i V) ≤ d1 U V) ∧ (∀ U V, d1 (p U) (p V) ≤ d1 U V) := by
  obtain ⟨x,D,N,_,⟨e⟩⟩ := h Y
  let f := e.hom.comp (D.cls N)
  have hf : Surjective f := e.surjective.comp (D.cls_surjective N)
  refine ⟨x,fun U => N.incl.map (f.comap U), fun V => f.map (N.incl.comap V), ?_,
    fun _ _ => (map_d1 ..).trans (comap_d1 ..), fun _ _ => (map_d1 ..).trans (comap_d1 ..)⟩
  intro U
  dsimp only
  rw [Hom.comap_map_of_injective N.incl_injective, Hom.map_comap_of_surjective hf]

theorem strict (h : M.Generates) (hs : ∀ x, Strict (M.obj x).Cut) : C.Strict := by
  refine ⟨fun Y => ⟨?_⟩⟩
  obtain ⟨x,i,p,e,hi,_⟩ := h.retract Y
  intro U V huv
  rw [← sub_pos, ← d1_of_le huv.le]
  refine lt_of_lt_of_le (lt_of_le_of_ne (d1_nonneg ..) ?_) (hi U V)
  intro eqn
  exact huv.ne (e.injective (d1_eq_zero.mp eqn.symm))

private theorem lipschitz [C.Strict] {f : X.Cut → Y.Cut}
    (h : ∀ U V, d1 (f U) (f V) ≤ d1 U V) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [NNReal.coe_one,one_mul]
  exact h U V

theorem full (h : M.Generates) [C.Strict] (hc : ∀ x, CompleteSpace (M.obj x).Cut) : C.Full := by
  refine ⟨fun Y => ⟨?_⟩⟩
  obtain ⟨x,i,p,e,hi,hp⟩ := h.retract Y
  intro l hl
  obtain ⟨U,hu⟩ := CompleteSpace.complete (hl.map (lipschitz hi).uniformContinuous)
  refine ⟨p U, ?_⟩
  have h' := (map_mono hu).trans ((lipschitz hp).continuous.tendsto U)
  rwa [map_map,e.id,Filter.map_id] at h'

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model.Generates
