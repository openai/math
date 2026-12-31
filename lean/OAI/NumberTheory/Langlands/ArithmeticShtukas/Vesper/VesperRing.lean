module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
public import OAI.NumberTheory.Langlands.Cyc.Polynomial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Root.Uniform

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable (v : Vesper l y)
open Cyc

abbrev pool (z : v.b.End) : K p := z.val.val

lemma good (z : v.b.End) : Good (v.pool z) := z.val.property

lemma root : Gauss.Root (roots v.pool) :=
  roots_spec (fun z => (v.good z).disk)

lemma radius_lt : (scale p).rad v.b.c < 1 := by
  simpa [BLine.Scale.rad] using (scale p).rad_anti v.b.pos

lemma bound (z : v.b.End) : ‖v.pool z‖ ≤ (scale p).rad v.b.c := by
  rw [← (v.good z).rad]
  exact ((scale p).rad_anti z.property.1).le

lemma regular_cyclo :
    (fun z => algebraMap _ (FrameC p) (B (v.pool z))) ∈ v.root.ring :=
  v.root.mem_ring.mpr (regular_B v.radius_lt v.bound)

abbrev tags (s : ℕ) (z : v.b.End) := (v.point z.val).tag s

lemma regularTags {s} (hs : v.Tunes s) (o) :
    RegularTags v.root.ring (v.tags s) o (fun _ => 1) := by
  have h (z : v.b.End) : B (v.pool z) - p.val ∈ ideal p v.b.c :=
    ideal_anti z.property.1.le (v.good z).tall
  have hh (z) : B (v.pool o) - B (v.pool z) ∈ ideal p v.b.c := by
    simpa using sub_mem (h o) (h z)
  simpa [one_div, inv_mul_cancel₀ v.b.pos.ne'] using!
    Cyc.Motif.regularTags v.root.uniformRing (fun z => (v.good z).disk) v.regular_cyclo
      hs.supports (one_div_pos.mpr v.b.pos)
      (q := fun _ => v.b.c) (o := o) ⟨_,v.b.pos,fun _ => le_rfl⟩ hh

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
