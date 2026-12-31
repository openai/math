module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.MusterCaps

/-!
# Clearing batch placements

For F D7, D9, D10. Split a batch by its legs. Expand the effect on
the response inscribed at a seat (or in the optics), then regroup
by chip using the exact coherence rule for terms in the expansion.

`Cashed` records such a result: *at the chosen readout*, the value
is the total of the values on the chips, restricted only by date.
Typically for full transactions; importantly also for some responses
on **proper** sets of legs. The individual chips and their regularity
count: e.g., one can run a hollow-tag cancellation at chip level.

`Muster` provides these calculations for stars, and a version for cuts:
there one first focuses the placements on a common target and slope,
so that the liftability and rearrangements can all take place at a
single grade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

variable {a : Atlas b}

/-- Batch is split into pieces like this, one placement per leg.
No coherence assumed here. -/
def Batch.chooseAt (F : Batch a) (k : Part → Stem a) : Batch a :=
  fun i => Pi.single (k i) (F i (k i))

/-- A tuple of placements compatible with a chip (on the active legs). -/
def InTune {ι : Type} (I : Finset Part) (P : ι → Ask b.page) (k : Part → Stem a) : Prop :=
  ∃ t c x, (P t).node.Dated x ∧ ∀ i ∈ I, k i = leg c (P t) x i

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] {ι : Type}
variable (F : Batch a) (I : Finset Part) (P : ι → Ask b.page) (G : Batch a → A)

def chipValue (t : ι) (c : a.Cell) (x : Chit b.page K) : A :=
  if (P t).node.Dated x then G (F.focus c (P t) x) else 0

/-- Leg-by-leg vanishing tests and regularity on chips. -/
structure Values : Prop where
  play {k} : G (F.chooseAt k) ≠ 0 → ∀ i ∈ I, F i (k i) ≠ 0
  cap {t c x} : (P t).node.Dated x → G (F.focus c (P t) x) ≠ 0 →
    CartInt x ∧ Price (-b.i 3) x
  lift (h) : LiftsOn (fun z : a.Cell × Chit b.page K => G (F.focus z.1 h z.2)) {z | CartInt z.2}
  masked (t) : LiftsOn (Function.uncurry (chipValue F P G t)) {z | CartInt z.2}
  inner (t c) : IntegrableZ (chipValue F P G t c) gridZ
  outer (t) : Lifts fun c => ∫ᶻ x, chipValue F P G t c x ∂gridZ

variable [Fintype ι]

/-- The transaction total law. -/
structure Cashed : Prop extends Values F I P G where
  small : I.card + 1 < Fintype.card Part → G F = 0
  total : G F = ∑ t, ∫ᶻ c, (∫ᶻ x, chipValue F P G t c x ∂gridZ) ∂tabZ _

end

variable (o : Office b) (F : Batch o.a) (e : Age) (d : Date b.page)
    (u : Packet b.page) (j : ℕ)

/-- Star fee at any Walk test. Only after `feeZ` do we ask for the total
law; we also want joint regularity of the chip responses before it. -/
structure MoonQuote : Prop where
  fee {p} : Walk b p → ∀ v i,
    Cashed F Finset.univ (moon d) (fun H => feeZ b (H.bid o u e.j) v p i)
  raw {p} : Walk b p → ∀ v i,
    Values F Finset.univ (moon d) (fun H => H.bid o u e.j v p i)
  lifts (h) : LiftsOn
    (fun z : (o.a.Cell × Chit b.page K) × K × KV 4 =>
      (F.focus z.1.1 h z.1.2).bid o u e.j z.2.1 z.2.2)
    {z | CartInt z.1.2 ∧ Walk b z.2.2}

def dewY (I : Finset Part) (z : PixelSite) (l : Label b.page) (H : Batch o.a) : KM :=
  Packet.seats ((H.moonPack o j).grit o.rig I).y z l

def dewF (I : Finset Part) (z : PixelSite) (l : Label b.page) (H : Batch o.a) : KM :=
  Packet.seats ((H.moonPack o j).grit o.rig I).F z l

/-- Certain seat fees on the cutting stage at pilot. -/
structure ZeroQuote : Prop extends MoonQuote o F e d 0 where
  y {I : Finset Part} : 2 ≤ I.card → ∀ z {l : Label b.page}, CartInt l →
    (l.1 = 0 ∨ (I ≠ Finset.univ ∧ l.1.Single)) →
    Cashed F I (moon d) (dewY o e.j I z l)
  density {I : Finset Part} : 2 ≤ I.card → ∀ z {l : Label b.page}, CartInt l →
    (l.1 = 0 ∨ (I ≠ Finset.univ ∧ l.1.Single)) →
    Cashed F I (moon d) (dewF o e.j I z l)

def dueQuote (I : Finset Part) (k : Kin b.page) (z : PixelSite) (l : Label b.page)
    (H : Batch o.a) : KM :=
  (due o k (jet o.rig u (H.HP o u j) I)).seats z l

/-- Stress fees when lighting reserve stars.
Also give the primary split itself. -/
structure WageQuote : Prop extends MoonQuote o F (.wage j true) d u where
  fresh (h z) {l} : CartInt l → Cashed F (Finset.univ.erase h) (moon d)
    (dueQuote o u j (Finset.univ.erase h) (.fresh j) z l)
  host (z) {l} : CartInt l → Cashed F Finset.univ (moon d)
    (dueQuote o u j Finset.univ (.host j) z l)
  split (i) : ∃ (t : Tablet) (w : t → Packet b.page), LiftsPacket w ∧ (∃ r, Price r w) ∧
    packetSum w = F.HP o u j i ∧
    ∀ z, w z ≠ 0 → ∃ k, F i k ≠ 0 ∧
      w z = primary o.rig j u (o.seed (Pi.single k (F i k)))

def sunQuote (v : Air) (w : Spool b.page) (X : K4) (H : Batch o.a) : KM :=
  Clock.mode ((H.fac o).F v) w X

/-- Batch cashing rules.
For cuts, assume placements ready to run at one spa (after isolating a
target and slope). The leg coherence test in that case appears explicitly. -/
structure Muster (V : Show o.toJar → Prop) : Prop where
  pilot {e : Age} {d : Date b.page} {F : Batch o.a} :
    e.Valid b → e.stage ≠ .idle → e.j ≤ d.val → F.Good o.toJar e → F.Night d →
    (∃ p, Price p F) → MoonQuote o F e d 0
  dew {e : Age} {d : Date b.page} {F : Batch o.a} :
    e.Valid b → e.stage = .cut → F.Good o.toJar e → F.Night d →
    (∃ p, Price p F) → ZeroQuote o F e d
  wage {j : ℕ} {d : Date b.page} {F : Batch o.a} {u : Packet b.page} :
    0 < j → j ≤ d.val → Captain o (.wage j true) u →
    F.Good o.toJar (.wage j true) → F.Night d → (∃ p, Price p F) →
    WageQuote o F d u j
  sun {e : Age} {t σ} {F : Batch o.a} :
    e.Valid b → e.stage = .cut →
    V (spa o.toJar e t σ) →
    (∀ i, (spa o.toJar e t σ).Contract (F i)) → (∃ p, Price p F) →
    ∀ v w X,
    (∀ k, (∀ i, F i (k i) ≠ 0) → sunQuote o v w X (F.chooseAt k) ≠ 0 →
      InTune Finset.univ (Kiln.sun t) k) →
    Cashed F Finset.univ (Kiln.sun t) (sunQuote o v w X)

omit [E.Size] [Place.Socket] in
section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] {ι : Type}
variable {F : Batch a} {I : Finset Part} {P : ι → Ask b.page} {G : Batch a → A}

theorem Values.play_focus (r : Values F I P G) {c h x} (hne : G (F.focus c h x) ≠ 0) :
    ∀ i ∈ I, F.strike c h x i ≠ 0 :=
  r.play (k := leg c h x) hne

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

omit [Prices A] [Arcs A] [Cart A] [Reps A R] [Prices B] [Arcs B] [Cart B] in
theorem chipValue_map (L : A →ₗ[K] B) :
    chipValue F P (L ∘ G) = fun t c x => L (chipValue F P G t c x) := by
  funext t c x
  unfold chipValue
  split
  · rfl
  · exact (map_zero L).symm

variable [Reps B S] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem Values.map (r : Values F I P G) (L : A →ₗ[K] B) : Values F I P (L ∘ G) where
  play hne := r.play (fun h => hne (by rw [Function.comp_apply, h, map_zero]))
  cap hx hne := r.cap hx (fun h => hne (by rw [Function.comp_apply, h, map_zero]))
  lift h := (r.lift h).linear L
  masked t := by
    rw [chipValue_map]
    exact (r.masked t).linear L
  inner t c := by
    rw [chipValue_map]
    exact (r.inner t c).comp (g := L) (LiftsOn.id.linear L) (map_zero L)
  outer t := by
    simp only [chipValue_map, ← map_integralZ]
    exact (r.outer t).linear L

variable [Fintype ι]

/-- The total law passes to any linear readout. -/
theorem Cashed.map (r : Cashed F I P G) (L : A →ₗ[K] B) : Cashed F I P (L ∘ G) where
  toValues := r.toValues.map L
  small h := by rw [Function.comp_apply, r.small h, map_zero]
  total := by simp only [chipValue_map, ← map_integralZ, Function.comp_apply, r.total, map_sum]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
