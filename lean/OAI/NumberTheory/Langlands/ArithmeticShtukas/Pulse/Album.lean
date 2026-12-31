module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Film
public import OAI.NumberTheory.Langlands.Fr.Twin

/-!
# Simultaneous reachability by scene cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}


variable {j : Post E} {I : Type} {J : I → Post E}

namespace Track

abbrev top (_ : Track Λ j) := Λ.fin j.1

abbrev Inside (x : Track Λ j) := Fr.Inside x.top x.path

abbrev Empty (x : Track Λ j) := Fr.rate x.top x.path = 0

abbrev Under (x y : Track Λ j) := ∀ t : ℝ, Fr.SubTo t x.path y.path

abbrev pace (x : Track Λ j) := Fr.rate x.top x.path

abbrev Splice (x y z : Track Λ j) := Fr.Splice x.top x.path y.path z.path

abbrev scene (P : PlaceTower) (j : Post E) (L : Lines ι E) (Λ : Period ι)
    (S : Sheet ι κ) : Track Λ j :=
  ⟨(Scene.mk L Λ S).path P j.2⟩

end Track

abbrev Album (Λ : Period ι) (J : I → Post E) := ∀ i, Track Λ (J i)

namespace Album

/-- Albums built by cutting together scenes. -/
inductive Pieced (P : PlaceTower) : Album Λ J → Prop where
  | scene {κ : Type} [Fintype κ] (L : Lines ι E) (S : Sheet ι κ)
      (h : ∀ i, (Scene.mk L Λ S).Good (J i).2) :
      Pieced P (fun i => Track.scene P (J i) L Λ S)
  | nil {z} (inside : ∀ i, Track.Inside (z i)) (empty : ∀ i, Track.Empty (z i)) :
      Pieced P z
  | lift {x z} (hx : Pieced P x) (inside : ∀ i, Track.Inside (z i))
      (under : ∀ i, (x i).Under (z i))
      (rate : ∀ i, (x i).pace = (z i).pace) :
      Pieced P z
  | splice {x y z} (hx : Pieced P x) (hy : Pieced P y)
      (inside : ∀ i, Track.Inside (z i)) (s : ∀ i, (x i).Splice (y i) (z i)) :
      Pieced P z

end Album
namespace FilmStrip

variable (F : FilmStrip ι E)

structure Eye (P : PlaceTower) where
  j : Post E
  l : P.Lens E j.2
  good : F.Good j.2

abbrev album (P : PlaceTower) : Album F.Λ (Eye.j (F := F) (P := P)) :=
  fun i => ⟨F.path i.l⟩

end FilmStrip

/-- Film geometry API. -/
class FilmAlbum : Prop where
  pieced {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
      (P : PlaceTower) (F : FilmStrip ι E) (h : F.Valid) :
    Album.Pieced P (F.album P)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
