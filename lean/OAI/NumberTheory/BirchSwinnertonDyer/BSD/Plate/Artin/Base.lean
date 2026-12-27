module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Helpers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.Trivial

/-!
# Erasing spaces

The key topological condition for us is finite-cover effaceability of
cohomology (including on all finite covers). No surjectivity requirement
on covers: we work pointedly.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Sing TopologicalSpace

structure Nice (X : Type) [TopologicalSpace X] : Prop where
  lc : OpenLC X
  sc : SecondCountableTopology X
  mt : MetrizableSpace X

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma Nice.pull (h : Nice X) {p : Y → X} (hp : IsFiniteCover p) : Nice Y := by
  obtain ⟨_,_,_⟩ := h
  exact ⟨hp.openLC,hp.secondCountableTopology,hp.metrizableSpace⟩

variable {M : Type} [AddCommGroup M]

def Killed (x : X) (a : Betti X M) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X) (hp : IsFiniteCover p),
    x ∈ Set.range p ∧ bPull hp.continuous M a = 0

structure Erases (X : Type) [TopologicalSpace X] : Prop where
  nice : Nice X
  kill_cover {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsFiniteCover p)
    {M : Type} [AddCommGroup M] [Finite M]
    (y : Y) (a : Betti Y M) : bAtPt y a = 0 → Killed y a

lemma Killed.pull [OpenLC X] {p : Y → X} (hp : IsFiniteCover p) (y : Y) (a : Betti X M)
    (h : Killed y (bPull hp.continuous M a)) : Killed (p y) a := by
  obtain ⟨T,_,q,hq,⟨t,rfl⟩,h⟩ := h
  rw [bPull_bPull] at h
  exact ⟨T,_,_,hp.comp hq,⟨t,rfl⟩,h⟩

lemma Erases.pull (h : Erases X) {p : Y → X} (hp : IsFiniteCover p) : Erases Y := by
  have := h.nice.lc
  refine ⟨h.nice.pull hp,?_⟩
  intro T _ q hq
  exact @h.kill_cover T _ _ (hp.comp hq)

lemma idCover (X : Type) [TopologicalSpace X] : IsFiniteCover (id : X → X) :=
  (Homeomorph.refl X).isHomeomorph.isFiniteCover

lemma Erases.kill (h : Erases X) [Finite M] (x : X) (a : Betti X M)
    (ha : bAtPt x a = 0) : Killed x a :=
  h.kill_cover (idCover X) x a ha

lemma Erases.kill_pos (h : Erases X) [Finite M] (x : X) (a : Betti X M)
    {n : ℤ} (hn : 0 < n) (ha : (Betti X M).Deg n a) : Killed x a := by
  apply h.kill
  rw [← ha.eq,bAtPt_part,_root_.ite_eq_right hn.ne']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
