module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Late
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Barometer

/-!
# Weather at every lag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Hover

open LatticeModifications FieldSetup Filter Config.Artificial

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} {l : g.setup.Scope p} {I : Type} {v : Hover l I} {i : I}
  {m : g.setup.Maple Unit} {f : Supply.Face} {u : Supply.Col → g.clock.Color}

lemma Floats.contact (h : v.Floats i) (r : v.rig.Reads m i) (k : ℤ) (s) (side) :
    v.rig.Contact m i side (fun _ => Cyc.base p k) ((v.lift i k).venue.tag s) := by
  rw [h.tag]
  apply Dawnfold.contact (n := fun _ => k)
  intro a
  change v.rig.k i a + (if v.rig.nest.active a then k else 0) = _
  rw [r.active,Maple.active]
  cases m.packet a <;> rfl


lemma Floats.weather [HaveKinematics] (h : v.Floats i)
    (b : m.Barometer v.rig i f u (v.base i))
    {K : Type} (q : Filter K) (k : K → ℤ) :
    m.Weather f (fun c => g.setup.dial (u c)) v.rig i q
      (fun j => v.lift i (k j)) (fun j _ => Cyc.base p (k j)) :=
  b.weather (fun _ _ => Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    (fun _ _ => Eventually.of_forall fun _ => h.contact b.reads _ _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Hover
