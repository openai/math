module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Network
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Anthem
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
# Award on a bare-era campaign

Coordination interface. The response clause on a pair of wages is
called twice in planning: to set a uniform signal level before
sensor selection, then to book stations honoring that selection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum
open PIT Cuisine Tide Anchor
open UV Origin

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {f : Starlight}
variable {q p : Pole g K} {b : Spark g}

universe u

/-- Scheduling on a bare era. -/
structure BoothEra (g : Config F) (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Evaluators K] (f : Starlight) where
  c : Seal.Mode
  bureau : Bureau g (Acre g K) f.S
  buttons : f.y.Buttons

namespace BoothEra

abbrev R (v : BoothEra g K f) : RGov g K f.K :=
  ⟨_,v.bureau,f.y,v.buttons⟩

abbrev D (v : BoothEra g K f) :=
  bareDepot f.K v.c

abbrev Seat (v : BoothEra g K f) := v.R.Pad mainU

abbrev O (v : BoothEra g K f) (b : Spark g) (i : v.Seat) :=
  f.bare mainU b.face i.data v.c

end BoothEra

variable {v : BoothEra g K f} {l : g.setup.Scope q.d.p} {k : g.setup.QuakeShape}

/-- Raw speakers and microphones on the bare seed. -/
structure Mic (v : BoothEra g K f) (b : Spark g) (i : v.Seat) (P : Type) where
  voice : Type u
  sp : voice → Mor (v.O b i).seed (v.O b i).seed
  J : P → (v.O b i).C.ac
  rx : ∀ j, Mor (v.O b i).seed (J j)

def Mic.rig {i : v.Seat} {P} (u : Mic v b i P) :
    Rig (v.R.hub v.D b.face i).C.triCat P :=
  ⟨(v.O b i).seed, u.voice, u.sp, u.J, u.rx⟩

def uvBand (o : Origin l k) (u : Flash q → ∀ i, Mic v b i (Pose l)) :
    Band v.D v.R q b :=
  ⟨Pose l, o.Valid, fun r i => (u r i).rig⟩

abbrev pairOf (b : Spark g) : Stereo.Twin :=
  ⟨b.slot,b.twin.slot,b.face,b.twin.face⟩

variable [DG.Db.Law] {d : ℕ} {blade : Plate d 0}

abbrev venueFare (i : v.Seat) (b : Spark g) (h : ℚ) (n : ℕ) :
    Price (v.O b i).C :=
  (v.R.hub v.D b.face i).P.price (fare b.face h n)

/-- Successful reception at one pad, one charge, through a requested depth. -/
def Cued (o : Origin l k) (σ : Strait (pairOf b)) (B : Blueprint l)
    (m : Odometer g.setup) (s : Spectrum blade)
    (Ω : Plaque g.setup) (h : ℚ) (n : ℕ) (L c : ℝ) (depth : ℕ)
    {i : v.Seat} (u : Mic v b i (Pose l))
    (χ : (v.O b i).C → ℂ) : Prop :=
  IsCharge χ ∧
  ∃ (e : Spool f mainU)
    (x : Mast e i.data b.face v.c blade)
    (y : Mast e i.data b.twin.face v.c blade),
    Spoken x.setup u.sp ∧ x.α.price = venueFare i b h n ∧
    Full (t := pairOf b) x y s ∧
    ∃ P r, Airs (f := f) (U := mainU) (z := i.data) o σ B m depth P r ∧
      x.Clear s.x o P.x u.rx ∧
      ∃ D, Synced (t := pairOf b) x y s m D r ∧
        ∃ bank ψ, Tune bank D x.α y.α χ ψ Ω L c

/-- At any station requested by the wage mandate, tune and honor
the arithmetic depths up to the deadline. -/
def Broadcasts (o : Origin l k) (σ : Strait (pairOf b)) (B : Blueprint l)
    (u : Flash q → ∀ i, Mic v b i (Pose l))
    (m : Odometer g.setup) (s : Spectrum blade)
    (Ω : Plaque g.setup)
    (Y X : Wage v.D v.R) (t : Dial) (h : ℚ) (n : ℕ) : Prop :=
  ∀ M, 0 < M → ∃ L c, 0 < L ∧ 0 < c ∧
    ∀ depth, ∃ deadline, ∀ (p : Pole g K) (a : Pilot q p) (r : Flash q),
      Listens r a b deadline → ∀ i, a.Pad b v.R i →
        ∀ χ, Wage.Mandate Y X b t h n M a i χ →
          Cued o σ B m s Ω h n L c depth (u r i) χ

theorem Broadcasts.licence [AllLengths (f.A mainU)]
    [TransmitterAPI.{1,1}] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {o : Origin l k} {σ : Strait (pairOf b)} {B : Blueprint l}
    {u : Flash q → ∀ i, Mic v b i (Pose l)}
    {m : Odometer g.setup} {s : Spectrum blade}
    {Ω : Plaque g.setup} {Y X : Wage v.D v.R} {t : Dial} {h : ℚ} {n : ℕ}
    (broad : Broadcasts o σ B u m s Ω Y X t h n)
    (good : B.Good o σ) (wide : s.Wide σ) :
    Licence (uvBand o u) Y X t h n := by
  intro M δ hM hd
  obtain ⟨_,_,hL,hc,buy⟩ := broad M hM
  obtain ⟨R,valid,z,t,ht,won⟩ := tuneList.{0} good m wide Ω hL hc hd
  obtain ⟨N,key⟩ := buy z
  refine ⟨R.Seat,inferInstance,R.left,valid,t,ht,N,?_⟩
  intro p a r listens i pad χ mand
  obtain ⟨charge,_,x,y,speaks,price,full,_,_,air,clear,_,syn,_,_,tune⟩ :=
    key p a r listens i pad χ mand
  have win := won.earns wide air full clear syn tune charge speaks
  rw [price] at win
  exact win

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
