module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.JetTable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Played
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Turn

/-!
# Uniform simultaneous jet comparison

Use the routing computation on a uniform table at a fixed maximum
seam, transporting the formula to all smaller seams. Even the fee
at the smaller seam need not cover this table: we only need the
`Writes` presentation of the transport, not an affordable payment
on that table. Tile subdivision is done also at the maximum seam.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

variable {j : Job p ι}

open Filter

namespace Sense.Walk
open Bay

variable (w : S.Walk x y E ps j P)
variable {s : Set (PhasePair p)} (m : MeasurableSet s)
variable {f : ℝ}

lemma played_skew (g : Table j w.compact s f)
    {u v : ι → Mist p} {ux uy : ι → AInf p}
    (hx : ∀ i z, z ∈ s → u i z.1 = ux i)
    (hy : ∀ i z, z ∈ s → v i z.2 = uy i) (i : ι) :
    w.bay.Played w.toWade m g.r (g.drift ux uy i) (w.skew u v i) := by
  refine ⟨w.bay.drift j P (Mist.red p S.n ∘ u) (Mist.red p S.n ∘ v) i, ?_,
    fun t => (w.bay.ready w t).writes_drift m g
      (fun i z hz => congrArg _ (hx i z hz))
      (fun i z hz => congrArg _ (hy i z hz)) i⟩
  have e := (w.executes w.bay).drift (Mist.red p S.n ∘ u) (Mist.red p S.n ∘ v) i
  unfold skew
  obtain ⟨_,o,_,_⟩ := j
  cases o <;> exact e

/-- Skew discrepancy splits through the legs after projection to the event. -/
def Spray (u v : ι → Mist p) (X Y : Leg) (M : ℕ) (s : Set (PhasePair p)) : Prop :=
  ∀ i, ∃ L N : Stroke S ps P,
    ((p ^ M : ℕ) • w.skew u v i).append (S.pondPair w.ne w.live s) =
      L.append (S.pondAct x w.left (Leg.xiA p S.n X)) +
      N.append (S.pondAct y w.right (Leg.xiA p S.n Y))

variable {u v : ι → Mist p} {X Y : Leg} {M : ℕ}

lemma spray_empty : w.Spray u v X Y M ∅ := fun _ =>
  ⟨0,0,by rw [Events.empty,app_zero,zero_app,zero_app,add_zero]⟩

lemma spray_union (m : MeasurableSet s) {t} (n : MeasurableSet t) (d : Disjoint s t)
    (hs : w.Spray u v X Y M s) (ht : w.Spray u v X Y M t) : w.Spray u v X Y M (s ∪ t) := by
  intro i
  obtain ⟨a,b,e⟩ := hs i
  obtain ⟨c,f,g⟩ := ht i
  exact ⟨a+c,b+f,by rw [Events.union_of_disjoint _ m n d,app_add,e,g,
    add_app,add_app,add_add_add_comm]⟩

lemma spray_of_routed (m : MeasurableSet s) (g : Table j w.compact s f)
    {ux uy : ι → AInf p} {lx ly : AInf p}
    (hx : ∀ i z, z ∈ s → u i z.1 = ux i)
    (hy : ∀ i z, z ∈ s → v i z.2 = uy i)
    (px : ∀ z, z ∈ s → Leg.xi p X z.1 = lx)
    (py : ∀ z, z ∈ s → Leg.xi p Y z.2 = ly)
    (h : ∀ i, Routed p M ((w.bay.lid s).x lx) ((w.bay.lid s).y ly)
      g.factor (g.drift ux uy i)) :
    w.Spray u v X Y M s := by
  intro i
  obtain ⟨a,b,c,e⟩ := h i
  have hs := w.played_skew m g hx hy i
  obtain ⟨A,hA⟩ := hs.scale a
  obtain ⟨B,hB⟩ := w.bay.played_scale w.toWade m P g.r b
  obtain ⟨C,hC⟩ := w.bay.played_scale w.toWade m P g.r c
  refine ⟨(A+B).append (S.pondPair w.ne w.live s), C.append (S.pondPair w.ne w.live s), ?_⟩
  rw [← swap_app _ (w.bay.pond_comm w.toWade _ w.left _),
    ← swap_app _ (w.bay.pond_comm w.toWade _ w.right _), ← add_app]
  exact (hs.nsmul _).compare
    (((hA.add hB).append (w.bay.ink_x _ m (fun z hz => congrArg (WInt.map p S.n) (px z hz)))).add
      (hC.append (w.bay.ink_y _ m (fun z hz => congrArg (WInt.map p S.n) (py z hz))))) e

end Sense.Walk

lemma Surf.Job.couples_impl (h : j.Valid E) (hc : E.val.Compact)
    {a b c d : ℝ} {k l : ℕ} {z} {u v}
    (x : j.X.Sprays j.cx a b k z u) (y : j.X.Sprays j.cy c d l z v) :
    ∀ᶠ M in Filter.atTop, Couples j E u v (k • Leg.band a b) (l • Leg.band c d) M := by
  let X := k • Leg.band a b
  let Y := l • Leg.band c d
  let D (s : Set (PhasePair p)) :=
    ∀ᶠ M : ℕ in atTop, ∀ (R : Realization) [R.World] (I : Type) [Finite I] [LinearOrder I]
      (S : Sense R p I) (x y : I) F ps P (_ : F ≤ E)
      (w : S.Walk x y F ps j P), w.Spray u v X Y M s
  suffices hw : D Set.univ by
    filter_upwards [hw] with M hM
    intro R _ I _ _ S x y F ps P le w i
    obtain ⟨A,B,e⟩ := hM R I S x y F ps P le w i
    rw [Events.univ,Sense.Bay.app_one] at e
    exact ⟨A,B,e⟩
  refine tile_glue .univ ?_ ?_ ?_
  · apply Eventually.of_forall
    intros _ _ _ _ _ _ _ _ _ _ _ _ _ w
    exact w.spray_empty
  · intro s t m n d hs ht
    filter_upwards [hs,ht] with M hM kM
    intro _ _ _ _ _ _ _ _ _ _ _ le w
    exact w.spray_union m n d (hM _ _ _ _ _ _ _ _ le w) (kM _ _ _ _ _ _ _ _ le w)
  obtain ⟨_,paid⟩ := Job.exists_paid j.X hc
  filter_upwards [tiles_basic Set.univ,
    tiles_table hc h (paid j.o j.cx j.cy) Set.univ,
    eventually_all.mpr (fun i => tiles_simple_fst Set.univ (u i)),
    eventually_all.mpr (fun i => tiles_simple_snd Set.univ (v i)),
    tiles_simple_fst Set.univ (Leg.xi p X),tiles_simple_snd Set.univ (Leg.xi p Y)]
  rintro s ⟨m,⟨q,hq⟩,-⟩ ⟨g⟩ hx hy px py
  filter_upwards [eventually_all.mpr (g.routed_jet h x y hq)] with M hM
  intro _ _ _ _ _ _ _ _ _ _ _ le w
  exact w.spray_of_routed m (g.restrict w.compact le Set.Subset.rfl)
    (fun i _ hz => hx i hz hq) (fun i _ hz => hy i hz hq)
    (fun _ hz => px hz hq) (fun _ hz => py hz hq)
    (fun i => g.routed_restrict (hM i) w.compact le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
