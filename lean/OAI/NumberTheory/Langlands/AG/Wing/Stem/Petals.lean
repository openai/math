module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# The two wings and their divisor at infinity

`D` maps to `S` as the exceptional divisor (in clean geometry), to
`Q` as the hyperplane at infinity. This file covers ordinary models.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}

namespace Stem

variable (p : Stem X ι)

/-- Divisor at infinity. -/
abbrev D := ProjSpace p.C ι

abbrev d : p.D ⟶ p.C := ProjSpace.π _ _

/-- Potential bubble wing. -/
abbrev Q := ProjSpace p.C (Option ι)

abbrev q : p.Q ⟶ p.C := ProjSpace.π _ _

/-- Inclusion of the divisor at infinity in the strict wing. -/
def ds : p.D ⟶ p.S := (Rose.locus _).lift (Grass.pullback p.c (free X ι) 1) fun y =>
  (Rose.mem ..).mpr fun m _ => by
    have : (freeLift p.x).app (p.c.app y.base) m ∈ p.ideal.val (p.c.app y.base) := ⟨m,rfl⟩
    rwa [show p.ideal.val (p.c.app y.base) = ⊥ from y.base.2] at this

@[reassoc (attr := simp)]
lemma ds_s : p.ds ≫ p.s = p.d ≫ p.c := rfl

lemma ds_v : p.v.pull p.ds = Coords.univ _ _ := rfl

lemma ds_isPullback : IsPullback p.ds p.d p.s p.c := by
  refine .mk' rfl ?_ ?_
  · intro T f g h h'
    apply Coords.ext h'
    change (p.v.pull (f ≫ p.ds)).Same (p.v.pull (g ≫ p.ds))
    rw [h]
  · intro T f g h
    exact ⟨(p.v.pull f).map g, p.extS h.symm ((p.v.pull f).univ_map g), rfl⟩

instance : Mono p.ds := p.ds_isPullback.mono_fst_of_mono

/-- Inclusion of the divisor at infinity in the bubble wing. -/
def dq : p.D ⟶ p.Q := (Coords.univ _ _).pad.map p.d

@[reassoc (attr := simp)]
lemma dq_q : p.dq ≫ p.q = p.d := rfl

lemma dq_univ :
    ((Coords.univ _ _).pull p.dq).Same (Coords.univ _ _).pad :=
  (Coords.univ p.C ι).pad.univ_map p.d

lemma dq_pull (f : Y ⟶ p.D) :
    ((Coords.univ _ _).pull (f ≫ p.dq)).Same ((Coords.univ _ _).pull f).pad :=
  (p.dq_univ.pull f).trans ((Coords.univ _ _).pad_pull f)

instance : Mono p.dq := by
  constructor
  intro Y f g h
  refine Coords.ext ?_ ?_
  · exact congrArg (· ≫ p.q) h
  exact ((p.dq_pull f).symm.trans (h ▸ p.dq_pull g)).of_pad

lemma factors_dq (f : Y ⟶ p.Q) :
    (∃ g, g ≫ p.dq = f) ↔ (ProjSpace.coord _ none).pull f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (p.dq_pull g).symm.eq_zero (i := none) rfl
  · intro h
    let a := (Coords.univ _ _).pull f
    refine ⟨(a.drop h).map (f ≫ p.q), Coords.ext rfl ?_⟩
    exact (p.dq_pull _).trans ((((a.drop h).univ_map _).pad).trans (a.drop_pad h))

end Stem
end OAI.NumberTheory.Langlands.AG.Wing
