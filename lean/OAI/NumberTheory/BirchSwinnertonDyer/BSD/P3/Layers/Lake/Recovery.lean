module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Rapids
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Reservoir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Replay Opposite Wrap Cascade Common Raw

/-! ### Wired arithmetic -/

section

variable {D : Type 1} [LargeCategory D] [Abelian D]
  (W : ModuleCat ℤ ⥤ D) [W.Additive]

variable {V : Type} {J : Type 1} [LargeCategory J]

def transport [Finite V] (X : Pool (ModuleCat ℤ) V J) :
    lake X ⋙ complexes W ≅ lake (wired W X) :=
  Functor.isoWhiskerLeft X.wing.flip
    (Functor.isoWhiskerRight (turnComm V W) ((evaluation _ _).obj .star))

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]
variable {E : Type 1} [LargeCategory E] {p : J ⥤ E}
  {F : V → Type 1} [∀ v, LargeCategory (F v)]
  {res : ∀ v, E ⥤ F v} {Y : Side res (ModuleCat ℤ)} (u : Springs p Y)

def travel : Springs p (wired W Y) where
  water v := u.water v ⋙ complexes W
  send v := Functor.whiskerRight (u.send v) (complexes W)
  spray v j := (u.spray v j).wire W

lemma travel_pool : (travel W u).pool = wired W u.pool :=
  congrArg (Side.mk (res := fun _ : V ↦ 𝟭 J)
    ((p ⋙ Y.center) ⋙ complexes W) (fun v ↦ u.water v ⋙ complexes W))
    (funext fun v ↦ (Functor.whiskerRight_comp
      (u.send v) (Functor.whiskerLeft p (Y.hook v)) (complexes W)).symm)

def commute [Finite V] :
    lake u.pool ⋙ complexes W ≅ lake (travel W u).pool :=
  transport W u.pool ≪≫ eqToIso (congrArg lake (travel_pool W u).symm)

end

/-! ### The Selmer complex -/

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K}

variable (S r)

abbrev Tickets := Ticket r (EFin.raw K S)
abbrev base : Tickets S r ⥤ EFin K S ℤ := Ticket.forget r (EFin.raw K S)

/-- A choice of condition subcomplexes as in the Selmer-complex
definition, shifted as in the cone construction. -/
structure Basis where
  u : Springs (base S r) (ambient S r)
  crop (v) (j : Tickets S r) : IsCrop 2 (j.bin v) ((u.send v).app j)

theorem basis : Nonempty (Basis S r) := by
  choose Z i hi using fun v ↦
    pruner (base S r ⋙ eRes S r v ⋙ (ambient S r).zone v) (fun j ↦ j.bin v)
      (fun f ↦ Ticket.map_bin v f)
  exact ⟨⟨⟨Z,i,fun v j ↦ .of_crop (hi v j)⟩,hi⟩⟩

variable {S r}

namespace Basis
variable (b : Basis S r)

/-- Selmer complex diagram. -/
def complex : Tickets S r ⥤ Cpx (ModuleCat ℤ) :=
  lake b.u.pool

abbrev star := b.u.pool.wing.flip

/-- Setup of the quotient calculation for this choice of subcomplexes. -/
def store (j : Tickets S r) : Reservoir j where
  atPlace v := (b.u.water v).obj j
  inc v := (b.u.send v).app j
  sum := bundle (b.star.obj j)
  parts := parts (b.star.obj j)
  leg := total (b.star.obj j)
  leg_eq v := ι_total (b.star.obj j) v
  sub v := (b.crop v j).mono
  full v := by
    have := (b.u.spray v j).low 1 (by decide)
    exact (inferInstance : Epi (homologyMap ((b.u.send v).app j) 1))
  inj v := (b.u.spray v j).mono
  top v := (b.crop v j).image
  tail v := (b.u.spray v j).tail 3 (by decide)

/-- Cone as in the quotient calculation; thus in particular `(b.store j).recover`
is the canonical isomorphism to the Selmer group. If tracking maps,
see `Reservoir.recover_comm` applied with the map of sums
`bundleMap (b.star.map f)` and square `bundleMap_total (b.star.map f)`
(the corresponding `Reservoir.take` is definitionally the cone map
`b.complex.map f`). -/
lemma complex_obj (j : Tickets S r) : b.complex.obj j = (b.store j).complex := by rfl

/-! ### Section construction -/

variable {D : Type 1} [LargeCategory D] [Abelian D]
  (W : ModuleCat ℤ ⥤ D) [W.Additive]
variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

variable {t : Tableau S (fun v : SPlace K S ↦ GalS.loc S r v.val)}
  {pg : Side (eRes S r) D}
  {e : Route (art S r W) pg} {d : ℤ}
  (s : Stage t (eRack S r) e d)

lemma art_test (v : SPlace K S) (j : Tickets S r) (c : j.cond.Codes) :
    imageSubobject (homologyMap (((travel W b.u).send v).app j) 2) =
      (art S r W).zoneTrial 2 v (c v).inc :=
  wire_test W _ ((b.crop v j).image.trans (j.encode v c))

variable {W}

include s in
lemma goal_eq (hd : 2 ≤ d) (v : SPlace K S) (j : Tickets S r) (c : j.cond.Codes) :
    goal (travel W b.u) e v j = pg.zoneTrial 2 v (c v).inc :=
  section_test s hd _ (c v).injective (b.art_test W v j c)

/-- The Selmer-complex recovery on an entire Layer stage.

See `Course.model` and `Course.complex` for the recovered diagram:
take the cones using the section compact model, the local-condition
complexes in the pages, and the incoming arrows from the course. -/
theorem recovery (hd : 2 ≤ d) :
    ∃ c : Course s (travel W b.u),
      (∀ v (j : Tickets S r) (code : j.cond.Codes),
        IsCrop 2 (pg.zoneTrial 2 v (code v).inc) ((c.pages.send v).app j)) ∧
      Nonempty (Rapids (fun z ↦ Adequate t (eRack S r) d ((base S r).obj z.2) z.1.unop)
        ((repeatOn _ _ _).obj (b.complex ⋙ complexes W)) c.complex) := by
  obtain ⟨c⟩ := course s hd (travel W b.u)
  exact ⟨c,
    fun v j code ↦ b.goal_eq s hd v j code ▸ c.crop v j,
    ⟨c.zigzag.prepend ((repeatOn _ _ _).mapIso (commute W b.u))⟩⟩

end Basis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
