module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient

/-!
# Induced filtration on a layer of sheaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {x : X} {y : Y} {i j k : ℤ}

namespace Sub

variable (s t u : A.Sub)

@[instance_reducible]
def layerSub : (s.layer t).Sub := (u.comap s.ι).map (s.π t)

theorem layerSub_apply (x) :
    s.layerSub t u x = (s x).layerSub (t x) (u x) := rfl

instance {R : Type} [CommRing R] [∀ x, Module R (A.stalk x)]
    [s.Linear R] [t.Linear R] [u.Linear R] :
    (s.layerSub t u).Linear R :=
  ⟨fun x => inferInstanceAs (((s x).layerSub (t x) (u x)).Linear R)⟩

theorem layerSub_mono : Monotone (s.layerSub t) :=
  fun _ _ le x => DG.Sub.layerSub_mono (le x)

theorem layerSub_bot : s.layerSub t ⊥ = ⊥ :=
  ext fun x => (s x).layerSub_bot (t x)

theorem layerSub_top : s.layerSub t ⊤ = ⊤ :=
  ext fun x => (s x).layerSub_top (t x)

end Sub

theorem Map.Maps.layerSub {s t u : A.Sub} {s' t' u' : B.Sub}
    {m : A.Map f B k} (h : m.Maps u u') (H H') :
    (m.layer s t s' t' H H').Maps (s.layerSub t u) (s'.layerSub t' u') :=
  fun y => (m y).layerSub (H y) (fun _ a b => H' y _ ⟨a,b⟩) (fun _ _ hx => h y _ hx)

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
