module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Represented
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi

/-!
# The product of sensor categories

For a family of blocks B indexed by α with budget b:

* `Seen R b B`: the category of visible objects.
* `saw R b B`: exact functor from `Obj (House R b B)`.
* `reps _ ⋙ saw R b B`: faithful.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open P2 Log

variable {α I : Type} (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I)

/-- The sensor target, indexed by plot index, prime, exponent. -/
abbrev Seen := ∀ s : Sonde R b B, Obj s.sense.P

/-- Combined sensing. -/
@[instance_reducible]
def saw : Obj (House R b B) ⥤ Seen R b B :=
  Functor.pi' fun s => Obj.change s.change

instance : (saw R b B).Additive := by unfold saw; infer_instance

instance : PreservesFiniteLimits (saw R b B) := by unfold saw; infer_instance
instance : PreservesFiniteColimits (saw R b B) := by unfold saw; infer_instance
instance (J : Type) [SmallCategory J] : PreservesColimitsOfShape J (saw R b B) := by
  unfold saw; infer_instance

variable {R b B} {X Y : Obj (House R b B)}

lemma saw_obj (s : Sonde R b B) :
    (saw R b B).obj X s = (Obj.change s.change).obj X := rfl

lemma saw_map (f : X ⟶ Y) (s : Sonde R b B) :
    (saw R b B).map f s = (Obj.change s.change).map f := rfl

instance : (reps _ ⋙ saw R b B).Faithful where
  map_injective h := by
    apply Sonde.jointly
    intro s
    exact (reps s.sense.P).map_injective (congrFun h s)

lemma saw_injective (hx : (reps _).essImage X) (hy : (reps _).essImage Y) :
    Function.Injective ((saw R b B).map (X := X) (Y := Y)) :=
  injective_map_represented hx hy

lemma Rig.Represented.sense {x : Seen R b B} {u : Rig (saw R b B) x}
    (h : u.Represented) (s : Sonde R b B) : (reps _).essImage (x s) := by
  obtain ⟨X, ⟨e⟩⟩ := h
  exact ⟨s.change.obj X, ⟨(Pi.eval _ s).mapIso ((saw R b B).mapIso e ≪≫ u.iso)⟩⟩

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
