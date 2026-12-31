module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Bell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Peg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna

/-!
# Movement and ignition at ports

Year-leg bridges and criterion for a pinning palette argument.
A `Runway` has a fixed Scope. At a pair of ports an era air peg,
given era permits, shoots its `drift`. This keeps the Wake at
the *given* Carry choice; no commutation needed between payments
with unrelated peg choices.
Alignment on bell (`Socket`) is important. At a palette slot the
pending transaction is `Flint`. `WardAPI` gives PP equality test
for the bell display rates, allowing us to combine a Flint with
a Spark to obtain indicator discrepancy (`ward_burst`).
Users can track the exact socket hom.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open DG _root_.CategoryTheory LatticeModifications Emission PIT Supply Filter Galley Brine SSP Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
  {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}

/-- Engine to fly, at a *fixed* Op Scope between Bow Era dockets. -/
structure Runway (z : Bow x) (w : Bow y) (g : Gate x.W y.W)
    (p : Scope z.rod b w.rod) where
  whole : p.Whole
  closed : ∀ᶠ i in U.f, ∀ good, (p.foot i good).lens.Closed
  issues (r t : S.Region) : r ≤ t → S.Bank t →
    ∀ᶠ i in U.f, ∀ good, (p.foot i good).lens.Issues₂ r (fun _ => t)
  k : Castor g b.base
  latch : k.Compatible (z := z) (w := w) p
  carries : g.Carries b.base

variable {p : Scope z.rod b w.rod}

@[expose, instance_reducible] def Runway.flight (R : Runway z w g p) : Flight z w b g where
  helm := ⟨p,R.whole,R.closed⟩
  free t := R.issues ⊥ t bot_le
  k := R.k
  latch := R.latch
  carries := R.carries

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open DG _root_.CategoryTheory LatticeModifications Emission PIT Supply Filter Galley Brine SSP Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
  {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
  {H : Flight z w b g} {F : Face} {L : Layout S}
  {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

/-- Alignment at unit bell. -/
@[expose] def Socket (e : η.h.obj (bell A) ≅ bell B) : Prop :=
  e.hom = W.start ∅ (Cover.unit g)

variable {Λ : Type} [Finite Λ] {base : J → I} {core : S.Region} {m : S.Move}

/-- A sensing transaction aboard a Wake. -/
@[expose] def Flint (p : Prize Λ g base core) (hm : Snug L m) (t : F → ℂ)
    (q : B.D.Obj → ℂ) : Prop :=
  ∃ e, Socket W e ∧ ∃ (a : Bell Λ A) (o : Bell Λ B),
    a.Chimes o η e ∧ o.Flicker p hm (B.price t) q

section
variable {T : Theme I} {T' : Theme J} (p : Port x T) (p' : Port y T')

/-- Display dock at a port. -/
abbrev vessel (L : Layout S) (c : Seal.Mode) (F : Face)
    (m : T.Records) : Dock (p.bow m) F L :=
  ⟨(p.years L).screen U F m,c⟩

variable (a : Shift (p.years L) b (p'.years L)) (c : Seal.Mode)
  (F : Face) (m : T.Records) (n : T'.Records)

abbrev wing :
    Enh (vessel p L c F m).D (vessel p' L c F n).D :=
  DMap.rep ((bareDepot K c).emit a F m n)

structure Permit : Prop where
  left : (vessel p L c F m).Open
  right : (vessel p' L c F n).Open
  runs : ∃ r, (vessel p L c F m).scene.Runs c (vessel p' L c F n).price r
    (DMap.mk (wing p p' a c F m n))
  coast : S.Bank L.regionSeed

variable {a c F m n}

/-- At ports. A choice of airway for one shift leg gives a Wake.
With uniform rank-dress ports, socket holds by `socket_drift`. -/
@[expose] def drift (R : Runway (p.bow m) (p'.bow n) g (a.calendar.scope m n))
    (perm : Permit p p' a c F m n) (peg : AirPeg a c F m n) :
    Wake R.flight (vessel p L c F m) (vessel p' L c F n) (wing p p' a c F m n) where
  left := perm.left
  right := perm.right
  le := le_rfl
  runs := perm.runs
  coast := R.issues _ _ le_rfl perm.coast
  admits := peg.admits
  carry := peg.carry

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open DG _root_.CategoryTheory LatticeModifications Emission PIT Supply Filter Galley Brine SSP Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
  {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
  {H : Flight z w b g} {F : Face} {L : Layout S}
  {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

variable [S.Pulls] [U.CI] [V.CI]
  {m : S.Move} {σ : Type} [Fintype σ] {d : σ → ℕ}
  {a : Aperture z F d} {o : Aperture w F d}

/-- Gate PP-test engine. -/
@[expose] def Locks : Prop :=
  ∀ {Λ : Type} [Finite Λ] {e} {a : Bell Λ A} {o : Bell Λ B} {t},
    Socket W e → a.Chimes o η e → t ∈ (Lab.orthant F).tube →
      ∀ {m} (hm : Snug L m) core q, g.Equalizes core (o.panel hm (B.price t) q)

class WardAPI : Prop where
  lock {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
    [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
    {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g} {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    [S.Pulls] [U.CI] [V.CI] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {o : Aperture w F d}
    (W : Wake H A B η) (r : Antenna H a o) :
    a.Opens A → o.Opens B → Locks W

theorem ward_burst [WardAPI] {Λ : Type} [Finite Λ] {base : J → I} {core : S.Region}
    {p : Prize Λ g base core} {hm : Snug L m} {t} {q : B.D.Obj → ℂ}
    (flint : Flint W p hm t q)
    (r : Antenna H a o) (ha : a.Opens A) (ho : o.Opens B)
    (ht : t ∈ (Lab.orthant F).tube)
    {C P : DGCat.{0}} [Stable C] [Stable P]
    {e} (he : Socket W e)
    {j : Enh A.D C} {D : Enh B.D P} {u : Equiv.Perm ℕ → Enh C P} {bond}
    (spark : Spark η e p hm j D u bond)
    {pc : Price C.triCat} {pp : Price P.triCat}
    (hd : (B.price t).Display pp D.h) (hu : ∀ σ, pc.Display pp (u σ).h) :
    Burst B q D u := by
  obtain ⟨e',he',aa,oo,ch,f⟩ := flint
  obtain rfl : e = e' := Iso.ext (he.trans he'.symm)
  exact spark.burst ch hd hu (f (WardAPI.lock W r ha ho he ch ht hm core q))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
