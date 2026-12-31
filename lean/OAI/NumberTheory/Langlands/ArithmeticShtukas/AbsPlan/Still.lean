module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day

/-!
# Still palettes at salaried stations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K}

namespace AbsPlan

variable {p : AbsPlan g K} {x : Ramp g.clock I} {i : R.Pad U}
    {X : Col → g.clock.Color}


/-- Absolute colors on the palette names. Nothing asked outside. -/
def Still (x : Ramp g.clock I) (U : UFrame I) (X : Col → g.clock.Color) : Prop :=
  ∀ a ∈ x.shape, ∀ᶠ i in U.f, x.col a i = X a

abbrev mural (c : Face) (X : Col → g.clock.Color) (I : Type) : Ramp g.clock I :=
  ⟨c,fun _ => X⟩

lemma Still.below {y : Ramp g.clock I} (s : Still y U X) (e : Ramp.LE U.f x y) : Still x U X :=
  fun a ha => ((e.col ha).and (s a (e.sub ha))).mono fun _ h => h.1.trans h.2

lemma Still.same (s : Still x U X) :
    Ramp.LE U.f x (mural x.shape X I) :=
  ⟨le_rfl, by rw [eventually_all_finset]; exact s⟩

/-- Constant colors are valid at any frame. -/
structure Wax (p : AbsPlan g K) (c : Face) (X : Col → g.clock.Color) : Prop where
  ok : p.OK
  ne : c.Nonempty
  fits : ∀ a ∈ c, p.Fits (X a)

variable {c : Face}

/-- Absolute district. -/
abbrev land (p : AbsPlan g K) : County g K I := .absolute p

lemma Wax.eligible (w : p.Wax c X) (U : UFrame I) : p.land.Eligible U (mural c X I) where
  ok := w.ok
  nonempty := w.ne
  all := fun a ha => ⟨X a,w.fits a ha,.of_forall fun _ => rfl⟩

open scoped Classical in
/-- A plan-blind syntactic choice. -/
noncomputable def colors (x : Ramp g.clock I) (U : UFrame I) (a : Col) :=
  Classical.epsilon (fun z => ∀ᶠ i in U.f, x.col a i = z)

lemma still (e : p.land.Eligible U x) : Still x U (colors x U) := by
  intro a ha
  obtain ⟨z,_,h⟩ := e.all a ha
  exact Classical.epsilon_spec (show ∃ z, ∀ᶠ i in U.f, x.col a i = z from ⟨z,h⟩)

lemma Still.wax (s : Still x U X) (e : p.land.Eligible U x) : p.Wax x.shape X where
  ok := e.ok
  ne := e.nonempty
  fits a ha := by
    obtain ⟨z,f,h⟩ := e.all a ha
    obtain ⟨_,u,v⟩ := ((s a ha).and h).exists
    exact (u.symm.trans v).symm ▸ f

abbrev plate (p : AbsPlan g K) (R : RGov g K L) (x : Ramp g.clock I) :=
  R.rPatch p.land x

structure Stand (p : AbsPlan g K) (R : RGov g K L)
    (x : Ramp g.clock I) (i : R.Pad U) : Prop where
  eligible : p.land.Eligible U x
  apt : (p.plate R x).Apt x.shape x.shape i

lemma noon {q} (up : RUp R q) (hp : p.OK) (U : UFrame I) :
    R.Noon U q p.land.district :=
  up.noon hp

lemma Stand.wall {q} (h : p.Stand R x i) (up : RUp R q) (s : Still x U X) :
    p.Stand R (mural x.shape X I) i :=
  let e := (s.wax h.eligible).eligible U
  ⟨e, (p.noon up h.eligible.ok U).expand (x := x)
     h.eligible.toVariegated e.toVariegated s.same h.apt⟩

end AbsPlan
end OAI.NumberTheory.Langlands.ArithmeticShtukas
