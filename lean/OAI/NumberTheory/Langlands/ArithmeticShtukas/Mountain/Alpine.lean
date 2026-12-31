module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Showing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Movement

/-!
# Alpine authority

Semantic criteria for travel and earning. Independent of
low-level activation syntax; here we grant authority iff the
required crossings etc come with the station or road.
A landing leg may require even the full row rights, not just
access, to bring about a crossing.

At this level of abstraction we commit to the downstream
consequences of these criteria. The earning rules do not
themselves assert existence of travel authority.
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

open Cache Sweep Probe
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {m : S.Records} {n : T.Records}
variable {π : (W.bind R).Reindex V}

namespace Thermo

def Access (o : Thermo t) (c : Crew K S) (U : UFrame I) (m)
    (g : Grant Z c.years U m) (τ : Task Z) : Prop :=
  ∀ k : Knapsack, k.Sound → o.Unlocked (k.perch c U t m) g τ

variable [MintLaw] [DG.RoofLaw]

structure Basecamp (o : Thermo t) (k : Knapsack) (c : Crew K S) (U : UFrame I) (m)
    (g : Grant Z c.years U m) (τ : Task Z) : Prop where
  showing : o.Showing (k.perch c U t m) g τ
  plain : (o.carousel (k.perch c U t m) g τ).Plain o.d
  crane : (o.gift (k.perch c U t m) g τ).Crane
    (Z := k.next.X.dial c U o.X m) (k.X.grow k.next.X c U t.fx m)

/-- Standing at one place: the station permits paying missions. -/
structure Alpine (o : Thermo t) (s : ℕ → ℕ) (c : Crew K S) (U : UFrame I) (m)
    (g : Grant Z c.years U m) (τ : Task Z) : Prop
    extends License o c.p s g τ where
  base : o.Access c U m g τ → ∀ k : Knapsack, k.Sound → o.Basecamp k c U m g τ

/-- A matching rail for each pack. -/
def Rails (o : Thermo t) (v : Road c U m d V n)
    (g : Grant Z c.years U m) (h : Grant Z d.years V n)
    (τ : Task Z) : Prop :=
  ∀ k : Knapsack, k.Sound →
    (o.carousel (k.perch c U t m) g τ).Rail (o.carousel (k.perch d V t n) h τ)
      o.d (k.X.grow k.next.X c U t.fx m) (k.X.grow k.next.X d V t.fx n)
      (v.arr t.fx k.X) (v.arr t.fy k.Y) (v.arr t.fx k.next.X)

/-- Part of the crossing independent of depot geometry. -/
structure Enters (o : Thermo t) (v : Road c U m d V n)
    (g : Grant Z c.years U m) (h : Grant Z d.years V n)
    (τ : Task Z) : Prop where
  access : o.Access d V n h τ → o.Access c U m g τ
  rails : o.Access c U m g τ → o.Access d V n h τ → o.Rails v g h τ

end Thermo

structure Road.Runs (v : Road c U m d V n) {F} (x : Beam F) : Prop where
  thick : v.Thick F
  shows (k : Kit) : k.Fits →
    (k.dial c U x m).Shows (k.dial d V x n) (v.arr F k) 1

structure Voyage.Runs (v : Voyage c U m d π n) {F} (x : Beam F) : Prop where
  thick : v.Thick F
  ci : W.CI
  shows (k : Kit) : k.Fits →
    Gift.ScanDial (k.dial c U x m) (k.rowDial d π x n)
      (k.crowd d π F n).bup (v.arr F k)

namespace Thermo
variable [MintLaw] [DG.RoofLaw]

structure Railway (o : Thermo t) (s : ℕ → ℕ) (v : Road c U m d V n)
    (g : Grant Z c.years U m) (h : Grant Z d.years V n)
    (τ : Task Z) : Prop extends Enters o v g h τ where
  src : o.Alpine s c U m g τ
  tgt : o.Alpine s d V n h τ
  rate : g.rate = h.rate
  x : v.Runs o.X
  y : v.Runs o.Y

def Panels (o : Thermo t) (v : Voyage c U m d π n)
    (g : Grant Z c.years U m) (q : RowGrants Z d π n)
    (τ : Task Z) : Prop :=
  ∀ k : Knapsack, k.Sound →
    (o.carousel (k.perch c U t m) g τ).Panels
      (fun i => o.carousel (k.perch (d.pull (π.piece i)) (R i) t (n.pull (π.piece i))) (q i) τ)
      o.d (k.X.crowd d π t.fx n).bup (k.Y.crowd d π t.fy n).bup
      (v.arr t.fx k.X) (v.arr t.fy k.Y)

variable [PricingAPI]

def RowRight (o : Thermo t) (d : Crew K T) (π : (W.bind R).Reindex V) (n : T.Records)
    (q : RowGrants Z d π n) (τ : Task Z) (r : Meter) : Prop :=
  ∀ᶠ i in W.f, o.Right (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i) τ r

def Clinics (o : Thermo t) (v : Voyage c U m d π n)
    (g : Grant Z c.years U m) (q : RowGrants Z d π n)
    (τ : Task Z) : Prop :=
  ∀ r : Meter, r.OK → o.RowRight d π n q τ r →
    o.Access c U m g τ ∧ o.Panels v g q τ

open Topology

/-- Along the final leg. At the landing sites themselves only
license, not base camp, is required here. -/
structure Landing (o : Thermo t) (s : ℕ → ℕ) (v : Voyage c U m d π n)
    (g : Grant Z c.years U m) (q : RowGrants Z d π n)
    (τ : Task Z) : Prop where
  src : o.Alpine s c U m g τ
  rows : ∀ᶠ i in W.f, o.License (d.pull (π.piece i)).p s (q i) τ
  rate : Tendsto (fun i => (q i).rate) W.f (𝓝 g.rate)
  x : v.Runs o.X
  y : v.Runs o.Y
  clinics : o.Clinics v g q τ

lemma Right.access {o : Thermo t} {g : Grant Z c.years U m} {τ : Task Z} {r}
    (h : o.Right c U m g τ r) : o.Access c U m g τ :=
  fun k t => (h k t).unlocked

end Thermo

/-- Earning along a single step (or sample). -/
class BearingLaw : Prop where
  road [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m n} {v : Road c U m d V n}
    [MintLaw] [DG.RoofLaw] [PricingAPI]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {τ : Task Z} {r : Meter} {s} {g h} :
    o.Railway s v g h τ →
    o.Right d V n h τ r →
    o.Right c U m g τ r ∧ o.Walk v g h τ
  voyage [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m n}
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V} {v : Voyage c U m d π n}
    [MintLaw] [DG.RoofLaw] [PricingAPI]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {τ : Task Z} {r : Meter} {s} {g q} :
    o.Landing s v g q τ →
    r.OK → o.RowRight d π n q τ r →
    o.Right c U m g τ r ∧ o.Hop v g q τ

alias Thermo.Railway.earns := BearingLaw.road
alias Thermo.Landing.earns := BearingLaw.voyage

namespace Thermo

variable [MintLaw] [DG.RoofLaw] [PricingAPI] {G : Face} {z : Ridge T V}

/-- Paying mission for one task. -/
structure Trek (o : Thermo t) (s : ℕ → ℕ) (σ : Shift c.years b d.years)
    (π : (W.bind R).Reindex V) (r : Route G z)
    (g : Grant Z c.years U m) (u : Stages Z d r)
    (q : RowGrants Z d π z.data) (τ : Task Z) : Prop where
  emit : o.Railway s (.emit σ m (r.m .w)) g (u .w) τ
  up {i j} : Camp.Up i j → o.Railway s (.incl d V (r.m i) (r.m j)) (u i) (u j) τ
  down {i j} : Camp.Down i j → o.Railway s (.back d V (r.m i) (r.m j)) (u j) (u i) τ
  scan : o.Landing s (.scan d π z.data) (u .e) q τ

variable {o : Thermo t} {s : ℕ → ℕ} {r : Route G z}

namespace Trek
variable {τ : Task Z} {g : Grant Z c.years U m} {u : Stages Z d r}
    {q : RowGrants Z d π z.data} (h : o.Trek s σ π r g u q τ)
include h

lemma thick : ∀ i, (Voyage.mail d π r i).Thick t.fx := by
  apply Camp.backward
  · exact h.scan.x.thick
  · intro i j l
    rw [Voyage.mail_up l]
    exact Voyage.thick_via (h.up l).x.thick
  · intro i j l
    rw [Voyage.mail_down l]
    exact Voyage.thick_via (h.down l).x.thick

variable [BearingLaw] {a : Meter}

lemma stages (ok : a.OK) (y : o.RowRight d π z.data q τ a) :
    ∀ i, o.Right d V (r.m i) (u i) τ a := by
  apply Camp.backward
  · exact (h.scan.earns ok y).1
  · exact fun l b => ((h.up l).earns b).1
  · exact fun l b => ((h.down l).earns b).1

lemma right (ok : a.OK) (y : o.RowRight d π z.data q τ a) :
    o.Right c U m g τ a :=
  (h.emit.earns (h.stages ok y .w)).1

lemma trail (ok : a.OK) (y : o.RowRight d π z.data q τ a) :
    o.Trail σ π r g u q τ where
  emit := (h.emit.earns (h.stages ok y .w)).2
  up l := ((h.up l).earns (h.stages ok y _)).2
  down l := ((h.down l).earns (h.stages ok y _)).2
  scan := (h.scan.earns ok y).2

end Trek

/-- Simultaneous returns, given a common trek route.
Even the meter is allowed to be picked one task at a time. -/
theorem arrives_trek [BearingLaw] {D : Set (Task Z)}
    {g : Bids Z c U m} {q : RowBids Z d π z.data}
    (h : ∀ τ ∈ D, ∃ u, o.Trek s σ π r (g τ) u (fun i => q i τ) τ)
    (y : ∀ τ ∈ D, ∃ a : Meter, a.OK ∧ o.RowRight d π z.data (fun i => q i τ) τ a) :
    o.Arrives (.parcel σ π r m) D g q := by
  by_cases ne : D.Nonempty
  · obtain ⟨τ, b⟩ := ne
    obtain ⟨_, j⟩ := h τ b
    apply arrives_parcel j.thick
    intro v hv
    obtain ⟨_, ok, f⟩ := y v hv
    exact (h v hv).imp fun _ k => k.trail ok f
  · exact fun _ _ => .scan fun τ b => (ne ⟨τ, b⟩).elim

end Thermo

/-- The raw depot legs run on a positive beam given mother
qualifications. -/
class PavingLaw : Prop where
  incl [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I} {c : Crew K S}
    {F s m n} {x : Beam F} :
    x.Positive → c.years.Incl U c.p s F m n 1 →
    (Road.incl c U m n).Runs x
  back [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I} {c : Crew K S}
    {F s m n} {x : Beam F} :
    x.Positive → Fast c U s F m n → (Road.back c U m n).Runs x
  emit [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {m n} {b : U.Branch V} {σ : Shift c.years b d.years}
    {F s} {x : Beam F} :
    x.Positive → σ.Adjusts c.streets d.streets →
    σ.Air c.p d.p s F m n 1 → (Road.emit σ m n).Runs x
  scan [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {J : Type} {V : UFrame J} {T : Theme J} {d : Crew K T}
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {π : (W.bind R).Reindex V}
    {F s n} {x : Beam F} :
    x.Positive → d.years.Choir π d.p s F n →
    (Voyage.scan d π n).Runs x

namespace Thermo

variable [MintLaw] [DG.RoofLaw] {o : Thermo t} {s : ℕ → ℕ} {τ : Task Z}
    {g : Grant Z c.years U m} {h : Grant Z d.years V n}

section
variable [PavingLaw] {m' : S.Records} {g' : Grant Z c.years U m'}

lemma Enters.incl
    (e : o.Enters (.incl c U m m') g g' τ)
    (a : o.Alpine s c U m g τ)
    (a' : o.Alpine s c U m' g' τ)
    (r : g.rate = g'.rate)
    (x : c.years.Incl U c.p s t.fx m m' 1)
    (y : c.years.Incl U c.p s t.fy m m' 1) :
    o.Railway s (.incl c U m m') g g' τ :=
  ⟨e, a, a', r, PavingLaw.incl a.ready.x x, PavingLaw.incl a.ready.y y⟩

lemma Railway.back [BareLaw]
    (a : o.Railway s (.incl c U m m') g g' τ)
    (x : Fast c U s t.fx m m')
    (y : Fast c U s t.fy m m')
    (e : o.Access c U m g τ → o.Access c U m' g' τ) :
    o.Railway s (.back c U m m') g' g τ := by
  refine ⟨⟨e, ?_⟩, a.tgt, a.src, a.rate.symm, PavingLaw.back a.src.ready.x x,
    PavingLaw.back a.src.ready.y y⟩
  intro p q k l
  have law := (bareLaw K .direct).toBasicLaw
  have i := l.x.iso law x
  have j := l.y.iso law y
  have z := l.next.x.iso law x
  simp only
  rw [Kit.back_eq i, Kit.back_eq j, Kit.back_eq z]
  exact @Carousel.Rail.symm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a.rails q p k l) i j z

lemma Enters.emit
    (e : o.Enters (.emit σ m n) g h τ)
    (a : o.Alpine s c U m g τ)
    (a' : o.Alpine s d V n h τ)
    (r : g.rate = h.rate)
    (l : σ.Adjusts c.streets d.streets)
    (x : σ.Air c.p d.p s t.fx m n 1)
    (y : σ.Air c.p d.p s t.fy m n 1) :
    o.Railway s (.emit σ m n) g h τ :=
  ⟨e, a, a', r, PavingLaw.emit a.ready.x l x, PavingLaw.emit a.ready.y l y⟩

lemma Clinics.scan [PricingAPI] {q : RowGrants Z d π n}
    (e : o.Clinics (.scan d π n) h q τ)
    (a : o.Alpine s d V n h τ)
    (rows : ∀ᶠ i in W.f, o.License (d.pull (π.piece i)).p s (q i) τ)
    (r : Tendsto (fun i => (q i).rate) W.f (nhds h.rate))
    (x : d.years.Choir π d.p s t.fx n)
    (y : d.years.Choir π d.p s t.fy n) :
    o.Landing s (.scan d π n) h q τ :=
  ⟨a, rows, r, PavingLaw.scan a.ready.x x, PavingLaw.scan a.ready.y y, e⟩

end
end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
