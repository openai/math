module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock.Title
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Drop

/-!
# Using permanent pencils at a slot

Specialization and activation API for `Podium.Arch`.
A seated panel admits an arch; this activates actual openings
in either room (also with lading on the smaller layout),
and a crew can be chosen among awake carriers, for example on
the layout of either opening.

Also on the joint face we obtain openings and wakes on all
four layouts, even where the pencil of this slot serves as
only a *partial* grid. There (`Beside`) the `Paso` still gives
spanning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission Galley

variable {K : Ac.{0}} [Tensor K] {S : Store} {r : S.Routes}
    [Serre.Available.{0}]
    {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}

/-- All four layouts serve as pencil layouts. -/
structure PencilLayout (r : S.Routes) (L : Layout S) : Prop extends Allowed r L where
  roles : Layout.R₀ ⊆ L.rolesTest

namespace PencilLayout
omit [Serre.Available]

lemma big : PencilLayout r (big r) := ⟨allow_big, subset_rfl⟩
lemma small : PencilLayout r (small r) := ⟨allow_small, Set.subset_union_right⟩
lemma cache : PencilLayout r (cache r) := ⟨allow_cache, subset_rfl⟩
lemma joint : PencilLayout r (joint r) := ⟨allow_joint, Set.subset_union_right⟩

end PencilLayout

/-- Results also for faces such as the joint face. -/
structure Room.Warmed (a : Room K r) (s : ℕ → ℕ) (F : Face) : Prop where
  opened {L} : PencilLayout r L → (a.dock F L).Open
  titled {L} : PencilLayout r L → (a.dock F L).Titled
  souvenir {L} : PencilLayout r L → (a.dock F L).Souvenir s

/-- Service at an arch. -/
structure Room.PencilReady (a : Room K r) (s : ℕ → ℕ) (d : ℕ) (x : Panel)
    (t : Looper a.port a.recd (x.day s d)) : Prop extends Room.Warmed a s x.F where
  good {L} : PencilLayout r L → (t.cup x.F).Good L
  opens {L} : PencilLayout r L → (t.cup x.F).aperture.Opens (a.dock x.F L)
  shift_good (v : a.bow.Lad x.F Layout.R₂) : ((t.cup x.F).shift v).Good (small r)
  shift_opens (v : a.bow.Lad x.F Layout.R₂) :
    ((t.cup x.F).aperture.shift v).Opens (a.dock x.F (small r))


/-- Service of all the permanent pencils. -/
structure Arc.ArchWorks (u : Arc e g) : Prop where
  awake {s F} : e.Held s F → ∀ {L}, PencilLayout r L → Nonempty (u.Awake F L)
  left_warm {s F} : e.Held s F → a.Warmed s F
  right_warm {s F} : e.Held s F → o.Warmed s F
  issue {s d x} : e.Seat s d x → ∃ ax : u.Arch s d x, ax.Paso
  left_ready {s d x} {ax : u.Arch s d x} : ax.Paso → a.PencilReady s d x ax.left
  right_ready {s d x} {ax : u.Arch s d x} : ax.Paso → o.PencilReady s d x ax.right

class ArchLaw : Prop where
  works {K : Ac.{0}} [Tensor K] {S : Store} {r : S.Routes}
    [Serre.Available.{0}]
    {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
    (u : Arc e g) : u.ArchWorks

variable [ArchLaw] {u : Arc e g} {s : ℕ → ℕ} {d : ℕ} {x : Panel}
    {F : Face} {L : Layout S}

theorem Link.Held.awake (h : e.Held s F) (u : Arc e g)
    (l : PencilLayout r L) : Nonempty (u.Awake F L) :=
  (ArchLaw.works u).awake h l

theorem Link.Held.crew (h : e.Held s F) (u : Arc e g) :
    Nonempty (u.Crew F) :=
  ⟨⟨(h.awake u .big).some, (h.awake u .small).some, (h.awake u .cache).some⟩⟩

theorem Link.Held.left_warm (h : e.Held s F) (u : Arc e g) :
    a.Warmed s F :=
  (ArchLaw.works u).left_warm h

theorem Link.Held.right_warm (h : e.Held s F) (u : Arc e g) :
    o.Warmed s F :=
  (ArchLaw.works u).right_warm h

theorem Link.Seat.arch (h : e.Seat s d x) (u : Arc e g) :
    ∃ ax : u.Arch s d x, ax.Paso :=
  (ArchLaw.works u).issue h

namespace Arc.Arch.Paso

theorem left_ready {ax : u.Arch s d x} (h : ax.Paso) :
    a.PencilReady s d x ax.left :=
  (ArchLaw.works u).left_ready h

theorem right_ready {ax : u.Arch s d x} (h : ax.Paso) :
    o.PencilReady s d x ax.right :=
  (ArchLaw.works u).right_ready h

end Arc.Arch.Paso
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
