module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Post
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Rows

/-!
# Workspace dispatch syntax

On unary kit lanes. Years use the resized layout and mode direct.
We write the arrows for the bare depot under these choices,
and show transfer of various licenses from the mother lane.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V}
variable [Serre.Available.{0}] {σ : Shift c.years b d.years}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

namespace Kit

abbrev shift (k : Kit) (σ : Shift c.years b d.years) :
    Shift (k.years c) b (k.years d) :=
  σ.resize (k.layouts c) (k.layouts d)

abbrev venue (k : Kit) (c : Crew K S) (U : UFrame I) :=
  (bareDepot K .direct).Venue U (k.years c)

abbrev crowd (k : Kit) (d : Crew K T) (π : (W.bind R).Reindex V) :=
  (bareDepot K .direct).crowd (k.years d) π

abbrev incl (k : Kit) (c : Crew K S) (U : UFrame I) (F) (m n) :
    (k.venue c U F m).C ⟶ (k.venue c U F n).C :=
  (bareDepot K .direct).incl U (k.years c) F m n

abbrev back (k : Kit) (c : Crew K S) (U : UFrame I) (F) (m n) :
    (k.venue c U F n).C ⟶ (k.venue c U F m).C :=
  ((bareDepot K .direct).fleet U (k.years c)).tram.back F m n

abbrev emit (k : Kit) (σ : Shift c.years b d.years) (F) (m n) :
    (k.venue c U F m).C ⟶ (k.venue d V F n).C :=
  (bareDepot K .direct).emit (k.shift σ) F m n

abbrev scan (k : Kit) (d : Crew K T) (π : (W.bind R).Reindex V) (F) (n) :
    (k.venue d V F n).C ⟶ (k.crowd d π F n).book.C :=
  (bareDepot K .direct).scan (k.years d) π F n

abbrev grow (k j : Kit) (c : Crew K S) (U : UFrame I) (F) (m) :
    (k.venue c U F m).C ⟶ (j.venue c U F m).C :=
  c.years.enlarge U (k.layouts c) (j.layouts c) .direct F m

abbrev growBook (k j : Kit) (d : Crew K T) (π : (W.bind R).Reindex V) (F) (n) :
    (k.crowd d π F n).book.C ⟶ (j.crowd d π F n).book.C :=
  (k.crowd d π F n).bup.send (j.crowd d π F n).bup id
    (fun i => k.grow j (d.pull (π.piece i)) (R i) F (n.pull (π.piece i)))

variable {G : Face} {z : Ridge T V}

abbrev mail (k : Kit) (d : Crew K T) (π : (W.bind R).Reindex V) (r : Route G z)
    (F) (i) : (k.venue d V F (r.m i)).C ⟶ (k.crowd d π F z.data).book.C :=
  r.mail (bareDepot K .direct) (k.years d) π F i

abbrev parcel (k : Kit) (σ : Shift c.years b d.years) (π : (W.bind R).Reindex V)
    (r : Route G z) (F) (m) : (k.venue c U F m).C ⟶ (k.crowd d π F z.data).book.C :=
  r.parcel (bareDepot K .direct) (k.shift σ) π F m

abbrev sendOff (k : Kit) (σ : Shift c.years b d.years)
    (Q : T.Patch) (π : (W.bind R).Reindex V) (F G : Face) (p : Ridge S U) (z : Ridge T V) :
    (k.venue c U F p.data).C ⟶ (k.crowd d π F z.data).book.C :=
  (bareDepot K .direct).sendOff (k.shift σ) Q π F G (p.stop G) (z.stop G)

end Kit

/-- Eligibility to travel backwards on a unit inclusion. -/
structure Fast (c : Crew K S) (U : UFrame I) (s : ℕ → ℕ)
    (F : Face) (m n : S.Records) : Prop extends c.years.Incl U c.p s F m n 1 where
  speed : ∃ d e, c.years.Age U c.p s d F m ∧ c.years.Age U c.p s e F n ∧
    d ⊆ e ∧ ∃ a ∈ d, ∀ i ∈ e, i.tempo ≤ a.tempo

variable {t : Twin} {F : Face} {s : ℕ → ℕ} {m : S.Records} {n : T.Records}
    {k : Kit}
variable {π : (W.bind R).Reindex V}
    {G : Face} {z : Ridge T V} {r : Route G z} {p : Pack S U}
variable {ρ : ℝ} {m' : S.Records} {q : Face → ℝ}
    {β : TempoBand U} {γ : TempoBand V} {P : S.Patch} {Q : T.Patch}

lemma Route.Sent.fastLeg (u : r.Sent σ π c.p d.p s F p ρ) {i j} (l : Camp.Down i j) :
    Fast d V s F (r.m i) (r.m j) :=
  ⟨u.incl l.leg, _, _, u.age _, u.age _, u.deck l.leg, u.fast l⟩

namespace Kit
namespace Fits

variable (h : k.Fits)
include h

section
omit [Serre.Available]

lemma layouts : ∀ᶠ i in U.f, (k.layouts c i).Valid :=
  Eventually.of_forall fun _ => h.valid _

lemma age {e} (a : c.years.Age U c.p s e F m) :
    (k.years c).Age U c.p s e F m := a.resize _ h.layouts

lemma grown (a : c.years.Grown U c.p s F m) :
    (k.years c).Grown U c.p s F m := a.resize _ h.layouts

lemma incl (a : c.years.Incl U c.p s F m m' ρ) :
    (k.years c).Incl U c.p s F m m' ρ := a.resize _ h.layouts

lemma choir (a : d.years.Choir π d.p s F n) :
    (k.years d).Choir π d.p s F n := a.resize _ h.layouts

end

lemma iso (law : (bareDepot K .direct).BasicLaw) (a : Fast c U s F m m') :
    IsIso (k.incl c U F m m') :=
  let ⟨_, _, i, j, u, v⟩ := a.speed
  law.base.incl_iso (h.incl a.toIncl) (h.age i) (h.age j) u v

variable (l : σ.Adjusts c.streets d.streets)
include l

lemma connects : σ.Connects (k.layouts c) (k.layouts d) :=
  l.connects h.seed (fun _ => Room.eval_place ..) (fun _ => Room.eval_place ..)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)

lemma air (a : σ.Air c.p d.p s F m n ρ) :
    (k.shift σ).Air c.p d.p s F m n ρ :=
  a.resize (h.connects l) h.layouts h.layouts

lemma crossing (a : σ.Crossing β γ c.p d.p s P Q F G q) :
    (k.shift σ).Crossing β γ c.p d.p s P Q F G q :=
  a.resize (h.connects l) h.layouts h.layouts

lemma sent (a : r.Sent σ π c.p d.p s F p ρ) :
    r.Sent (k.shift σ) π c.p d.p s F p ρ where
  root := h.age a.root
  age i := h.age (a.age i)
  air := h.air l a.air
  incl g := h.incl (a.incl g)
  deck := a.deck
  fast := a.fast
  choir := h.choir a.choir

lemma passport (law : (bareDepot K .direct).Law) (a : r.Sent σ π c.p d.p s F p ρ) :
    (k.venue c U F p.m).Passport (k.crowd d π F z.data).book
      (.id _) ρ (k.parcel σ π r F p.m) :=
  (h.sent l a).passport law

lemma direct [Theme.GrowLaw] [CableKit] (law : (bareDepot K .direct).BasicLaw)
    (a : σ.Crossing β γ c.p d.p s P Q F G q) {y : Ridge S U}
    (e : r.Fits b β γ P Q σ.cable (y.pack G)) :
    k.parcel σ π r F y.data = k.sendOff σ Q π F G y z :=
  Route.Fits.parcel_direct law e (h.crossing l a)

end Fits

lemma back_eq (i : IsIso (k.incl c U F m m')) :
    k.back c U F m m' = inv (k.incl c U F m m') :=
  Travel.Tram.back_eq i

/-- Workspace growth. Test roles need common access, but we
don't make this a preorder on kits. -/
structure Edge (k j : Kit) : Prop where
  src : k.Fits
  tgt : j.Fits
  roles : k.rolesSeed ⊆ j.rolesSeed
  seed : k.seed.lanes ⊆ j.seed.lanes
  common : Galley.Layout.Frequent (k.rolesTest ∩ j.rolesTest)

namespace Edge
variable {j : Kit} (h : k.Edge j)
include h

omit [Serre.Available] in
lemma growth : c.years.Growth U (k.layouts c) (j.layouts c) :=
  ⟨.of_forall fun _ => h.roles, .of_forall fun _ => Room.le _ h.seed,
    8, .of_forall fun _ => h.common⟩

omit [Serre.Available] in
lemma enlarges (a : c.years.Grown U c.p s F m) :
    c.years.Enlarges U (k.layouts c) (j.layouts c) c.p s F m :=
  ⟨h.growth, h.src.grown a, h.tgt.grown a⟩

lemma passport [EnlargeLaw] (a : c.years.Grown U c.p s F m) :
    (k.venue c U F m).Passport (j.venue c U F m) (.id _) 1 (k.grow j c U F m) :=
  ((h.enlarges a).points .direct).toPassport

end Edge

end Kit

omit [Serre.Available] in
lemma Knapsack.Fits.edge {k : Knapsack} (h : k.Fits) : k.X.Edge k.next.X where
  src := h.x
  tgt := h.next.x
  roles := le_rfl
  seed := Set.subset_union_left
  common := by
    change Galley.Layout.Frequent (k.X.rolesTest ∩ k.X.rolesTest)
    simpa only [Set.inter_self] using h.x.rolesTest

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
