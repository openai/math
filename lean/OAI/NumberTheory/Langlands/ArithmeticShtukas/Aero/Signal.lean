module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Request
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint

/-!
# Locking the sensor list and assay

At this stage the whole configuration of width points has been chosen.
The arithmetic allowance promises that for tiny cells we can get a good
selection of sensors which, at sufficiently deep stations, will test
almost all of each cell.

We pick a budget for the experiment (from a bound on the expected
signal and a desired gap), then the allowance pieces on some
partition, then an award from the resulting list size and partition
size. Together with this resolution, we get a deadline: any station
deep enough and honoring the allowance can give us the award.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair
open PIT Cuisine Tide Supply Anchor
open UV Origin

variable {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
variable {l : S.Scope q} {a : S.QuakeShape} {o : Origin l a} {B : Blueprint l}
variable {t : Stereo.Twin} {σ : Strait t} {Ω : Plaque S}

/-- Width square; two lists of widths parameterized by the same
finite stencil of points. -/
structure Spectrum (p : Plate d 0) where
  x : p.Point → Qty
  y : p.Point → Qty

variable {p : Plate d 0}

structure Spectrum.Wide (s : Spectrum p) (σ : Strait t) : Prop where
  x : ∀ i, σ.left.Wide (s.x i)
  y : ∀ j, σ.right.Wide (s.y j)

/-- Nominal calibration: length reference for individual wires
and mass at combined width. -/
structure Odometer (S : FieldSetup F) where
  len : Qty → ℝ
  fee : Qty → Plaque S → ℝ

abbrev Odometer.cost (m : Odometer S) (s : Spectrum p) (i j : p.Point) :=
  m.fee (s.x i + s.y j)

structure ReadyList (o : Origin l a) (B : Blueprint l)
    (m : Odometer S) (s : Spectrum p) (ε : ℝ)
    (r : Request p Ω (Pose l)) (n : ℕ) : Prop where
  good (z : r.Seat) : o.Offer (r.cell z) (r.left z) (r.right z)
  lets (i j) (c : r.part.parts) : ∃ h : ℝ, h ≤ n ∧ B.approves (s.x i) (s.y j)
    (Request.tol ε (m.cost s i j Ω)) c.val (r.pairs i j c) h

open _root_.Filter in
theorem readyList (good : B.Good o σ) (m : Odometer S) {s : Spectrum p}
    (wide : s.Wide σ) (Ω : Plaque S) {ε} (he : 0 < ε) :
    ∃ (r : Request p Ω (Pose l)) (n : ℕ), ReadyList o B m s ε r n := by
  let ok (i j : p.Point) (e : ℝ) (c : Plaque S)
      (D : Finset (Pose l × Pose l)) (n : ℕ) :=
    (∀ z ∈ D, o.Offer c z.1 z.2) ∧
      ∃ h : ℝ, h ≤ n ∧ B.approves (s.x i) (s.y j) e c D h
  obtain ⟨r,n,key⟩ := Request.reserve (ok := ok) (by
    intro i j e pos
    filter_upwards [good (wide.x i) (wide.y j) pos] with c hc
    obtain ⟨D,hoff,h,-,ap⟩ := hc
    refine ⟨D,?_⟩
    filter_upwards [eventually_ge_atTop ⌈h⌉₊] with n hn
    exact ⟨hoff, h, Nat.ceil_le.mp hn, ap⟩) Ω (fun i j => m.cost s i j Ω) he
  exact ⟨r,n,fun ⟨i,j,c,z⟩ => (key i j c).1 z.val z.property,fun i j c => (key i j c).2⟩

universe v

/-- A list and an award that will work if we can tune to the signal. -/
def PicksUp (o : Origin l a) (B : Blueprint l) (m : Odometer S)
    (s : Spectrum p) (K c δ : ℝ)
    (r : Request p Ω (Pose l)) (n : ℕ) (award : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ReadyList o B m s ε r n ∧
    Loud.{v} p K c δ ε (volumeBound p (m.len ∘ s.y) r.Seat r.part) award

theorem tuneList [TransmitterAPI.{max v 1,max v 1}]
    [ValueAPI.{max v 1,max v 1}] [PlotAPI.{max v 1,max v 1,max v 1}]
    (good : B.Good o σ) (m : Odometer S) {s : Spectrum p} (wide : s.Wide σ)
    (Ω : Plaque S) {K c δ} (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (r : Request p Ω (Pose l)), (∀ z, o.Valid (r.left z)) ∧
      ∃ n award, 0 < award ∧ PicksUp.{v} o B m s K c δ r n award := by
  obtain ⟨ε,pos,buy⟩ := loud.{v} p hK hc hδ
  obtain ⟨r,n,on⟩ := readyList good m wide Ω pos
  obtain ⟨award,ha,loud⟩ := buy (volumeBound p (m.len ∘ s.y) r.Seat r.part)
  exact ⟨r,fun z => (on.good z).left,n,award,ha,ε,pos,on,loud⟩

variable {s : Spectrum p} {m : Odometer S} {r : Request p Ω (Pose l)} {n : ℕ}
variable {K c δ award : ℝ}

open scoped Ac

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] {x y : Hall.{v} H}

/-- Nominal mass and length controls. -/
structure Calibrated (m : Odometer S) (s : Spectrum p)
    (D : Deal x y (Plaque S)) (α : Caliper p x) (β : Caliper p y) : Prop where
  mass (i j) : D.mass (α.tile i) (β.tile j) = m.cost s i j
  add (i j) : Mask.Add (m.cost s i j)
  len (j) : Langlands.len H (y.wire (β.tile j)) ≤ m.len (s.y j)

/-- Passive rectangle tests promised by the arithmetic. -/
structure Tests (o : Origin l a) (B : Blueprint l) (m : Odometer S)
    (s : Spectrum p) (n : ℕ)
    (D : Deal x y (Plaque S)) (α : Caliper p x) (β : Caliper p y)
    (X : ∀ i, Pose l → Sb (x.wire (α.tile i)))
    (Y : ∀ j, Pose l → Sb (y.wire (β.tile j))) : Prop where
  safe (i j c f g) (h : o.Offer c f g) :
    D.ker (α.tile i) (β.tile j) c ≤ rectKer (X i f) (Y j g)
  numeric (i j ε c d h) :
    B.approves (s.x i) (s.y j) ε c d h → h ≤ n →
    (1 - ε) * m.cost s i j c ≤
      len H (d.inf (fun z => rectKer (X i z.1) (Y j z.2))).quot

/-- At a station tuned to the signal, if the arithmetic tests are honored
and the sensors see the left test masks, we get the award. -/
theorem PicksUp.hit [TensorMeasured H] [AllLengths H]
    (won : PicksUp.{v} o B m s K c δ r n award)
    {D : Deal x y (Plaque S)} {α : Caliper p x} {β : Caliper p y}
    {bank χ ψ} {X Y}
    (tune : Tune bank D α β χ ψ Ω K c)
    (cal : Calibrated m s D α β)
    (test : Tests o B m s n D α β X Y)
    (u : r.Seat → Sensor x.toBase)
    (see : ∀ i z, (x.atom (α.tile i)).Sees (u z) (X i (r.left z))) :
    Transmits u α.price χ award (δ * award) := by
  obtain ⟨ε,pos,on,loud⟩ := won
  apply loud tune (volume cal.len)
  refine r.net (cap := fun i j => m.cost s i j Ω) pos ?_ ?_ X Y see ?_ ?_
  · intro i j
    rw [cal.mass]
    exact cal.add i j
  · intro i j
    rw [cal.mass]
  · exact fun i j z => test.safe i j _ _ _ (on.good z)
  · intro i j c
    obtain ⟨h,lt,ap⟩ := on.lets i j c
    rw [cal.mass]
    exact test.numeric i j _ _ _ h ap lt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
