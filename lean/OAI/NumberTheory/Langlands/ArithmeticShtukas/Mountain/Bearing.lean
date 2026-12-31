module

public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.ToneRail
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SquareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hem
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.BUP.SendD
import OAI.NumberTheory.Langlands.UFProject
import OAI.NumberTheory.Langlands.Marquee
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Bearing law from the meter

Already paid flights at one end transfer over rails. Across
a landing use also the pavilion law for dynamic lines.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo _root_.Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V}
variable [Serre.Available.{0}] {σ : Shift c.years b d.years}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

open Cache Sweep Probe
namespace Thermo
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {m : S.Records} {n : T.Records}
variable {π : (W.bind R).Reindex V}

variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
variable {o : Thermo t} {s : ℕ → ℕ} {g : Grant Z c.years U m} {τ : Task Z} {r : Meter}
    {k : Knapsack}

private lemma License.carousel (h : o.License c.p s g τ) (l : k.Sound) :
    (o.carousel (k.perch c U t m) g τ).Ready o.d :=
  (Permit.of_license h l.toFits).carousel

variable [KiteAPI]

private theorem run {v : Road c U m d V n} {h : Grant Z d.years V n}
    (a : o.Railway s v g h τ) (f : o.Right d V n h τ r) :
    o.Right c U m g τ r ∧ o.Walk v g h τ := by
  have p := a.access f.access
  have s := a.rails p f.access
  constructor
  · intro k l
    have y := (s k l).flies (a.src.toLicense.carousel l) (a.tgt.toLicense.carousel l)
      (a.src.base p k l).plain a.rate (a.x.shows _ l.x) (a.y.shows _ l.y)
      (τ := τ) (m := r) (fun {_} t => (f k l).flies t)
    exact ⟨p k l, fun e => y e⟩
  · intro k l
    exact (s k l).step (a.src.toLicense.carousel l) (a.tgt.toLicense.carousel l)
      (a.src.base p k l).plain (a.x.thick _ _ l.toFits.edge).w.symm
      (a.src.base p k l).crane (a.tgt.base f.access k l).crane a.rate
      (a.x.shows _ l.x) (a.y.shows _ l.y)

variable [Pavilion] [BUP.Law]

private theorem land {v : Voyage c U m d π n} {q : RowGrants Z d π n}
    (a : o.Landing s v g q τ) (ok : r.OK) (f : o.RowRight d π n q τ r) :
    o.Right c U m g τ r ∧ o.Hop v g q τ := by
  obtain ⟨p, b⟩ := a.clinics r ok f
  have := a.x.ci
  constructor
  · intro k l
    have y := (b k l).flies (a.src.toLicense.carousel l) (a.rows.mono fun _ y => y.carousel l)
      (a.src.base p k l).plain a.rate (a.x.shows _ l.x) (a.y.shows _ l.y)
      (τ := τ) (m := r) (f.mono fun _ h {_} t => (h k l).flies t)
    exact ⟨p k l, fun e => y e⟩
  · intro k l
    exact (b k l).jump (a.src.toLicense.carousel l) (a.rows.mono fun _ y => y.carousel l)
      (a.src.base p k l).plain (a.src.base p k l).crane a.rate (a.x.shows _ l.x)
      (a.y.shows _ l.y)

end Thermo

omit [Serre.Available] in
theorem bearingLaw [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    [KiteAPI] [Pavilion] [BUP.Law] :
    BearingLaw where
  road := Thermo.run
  voyage := Thermo.land

/-!
## Geometry
-/

variable {t : Twin} {F : Face} {s : ℕ → ℕ} {m : S.Records} {n : T.Records}
    {k : Kit}
variable {m' : S.Records}

section
variable [SealLaw] [Lab.BookLaw] [EnlargeLaw] [DayLaw]

lemma Road.thick_incl (a : c.years.Incl U c.p s F m m' 1) :
    (Road.incl c U m m').Thick F := by
  intro _ _ h
  constructor
  symm
  exact h.growth.incl (h.src.incl a) (h.tgt.incl a) .direct

lemma Road.thick_back [BareLaw] (a : Fast c U s F m m') :
    (Road.back c U m m').Thick F := by
  intro k j h
  have i := h.src.iso (bareLaw K _).toBasicLaw a
  have i' := h.tgt.iso (bareLaw K _).toBasicLaw a
  have q := Road.thick_incl a.toIncl k j h
  change CommSq (k.incl c U F m m') _ _ (j.incl c U F m m') at q
  simp only
  rw [Kit.back_eq i, Kit.back_eq i']
  exact q.horiz_inv (f := asIso (k.incl ..)) (i := asIso (j.incl ..))

end

variable {π : (W.bind R).Reindex V}

lemma Road.thick_emit [EnlargeSquareLaw] (l : σ.Adjusts c.streets d.streets)
    (a : σ.Air c.p d.p s F m n 1) : (Road.emit σ m n).Thick F :=
  fun _ _ h => h.growth.emit h.growth σ (h.src.air l a) (h.tgt.air l a) .direct

lemma Voyage.thick_scan [EnlargeSquareLaw] (a : d.years.Choir π d.p s F n) :
    (Voyage.scan d π n).Thick F :=
  fun _ _ h => ⟨(h.growth.scan (h.src.choir a) (h.tgt.choir a) .direct).eq.symm⟩

omit [Serre.Available] in
theorem pavingLaw [SealLaw] [Lab.BookLaw] [EnlargeLaw] [DayLaw]
    [BareLaw] [EnlargeSquareLaw] [Price.InitialAPI] :
    PavingLaw where
  incl p a := ⟨Road.thick_incl a, fun _ h => h.shows_incl p a⟩
  back p a := ⟨Road.thick_back a, fun _ h => h.shows_back p a⟩
  emit p l a := ⟨Road.thick_emit l a, fun _ h => h.shows_emit p l a⟩
  scan p a := ⟨Voyage.thick_scan a, a.ci, fun _ h => h.scan p a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

end

/-!
## Bulk sampling compatibility for loft measurements

First reduce to fleets of complete prices. The shelter assumption
gives such replacements with display maps, and any comparison in
the bulk relocates along these representatives.

On a fleet of complete prices use pack/probe-panel prices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Sweep DG _root_.CategoryTheory UpperHalfPlane _root_.Filter Topology Probe

variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
    [∀ i, Stable (C i)] [∀ i, Stable (D i)]

variable [PricingAPI] [RoofLaw] [KiteAPI] [BUP.Law] [U.CI]

/-- Measured convergence at all probe lofts. -/
def Resonates {K : BUP U C} {P : BUP.Prices C} (m : K.MatchesNow P) : Prop :=
  ∀ (d : ℕ) (z : ℍ) (v : (axle d K.pre).Obj),
    Tendsto (fun i => loft (P i) d z ((pipe d (K.small i)).obj v)) U.f
      (𝓝 (loft m.fare d z ((pipe d K.promote).obj v)))

omit [PricingAPI] [RoofLaw] [KiteAPI] [BUP.Law] [U.CI] in
lemma sheltered {A : DGCat.{0}} [Stable A] {p : Price A.triCat} (h : p.Complete) :
    Sheltered p :=
  ⟨A, _, ⟨p, h⟩, 𝟙 A, DMap.Shows.refl _⟩

def pipeExchange (d : ℕ) {A B C D : DGCat.{0}}
    {f : A ⟶ B} {g : B ⟶ D} {u : A ⟶ C} {v : C ⟶ D} (e : f ≫ g = u ≫ v)
    (x : (axle d A).Obj) :
    (pipe d g).obj ((pipe d f).obj x) ≅ (pipe d v).obj ((pipe d u).obj x) :=
  (objPipeComp _ _ _ _).symm ≪≫ eqToIso (congrArg (fun h => (pipe d h).obj x) e) ≪≫ objPipeComp ..

lemma Resonates.of_shows {K : BUP U C} {L : BUP U D} {P : BUP.Prices C} {Q : BUP.Prices D}
    {f : ∀ i, C i ⟶ D i}
    (h : ∀ᶠ i in U.f, (f i).Shows (P i) (Q i) 1)
    (s : ∀ i, Sheltered (Q i))
    (m : K.MatchesNow P) {n : L.MatchesNow Q} (r : Resonates n) :
    Resonates m := by
  obtain ⟨g, p, e⟩ := m.via_times n tendsto_id (DSeries.times_of_shows_const h)
  intro d z v
  rw [(sheltered n.complete).eq (m.send_shows n tendsto_id h) (pipeExchange d e.symm v)]
  refine (r d z _).congr' ?_
  filter_upwards [h] with i l
  exact ((s i).eq l (pipeExchange d (p i).symm v) z).symm

structure PavilionSite where
  obj : DGCat.{0}
  [stable : Stable obj]
  drum : Drum obj

attribute [local instance] PavilionSite.stable

lemma Resonates.reduce {K : BUP U C} {P : BUP.Prices C}
    (m : K.MatchesNow P) (s : ∀ᶠ i in U.f, Sheltered (P i))
    (all : ∀ D : I → PavilionSite, ∃ (L : BUP U (fun i => (D i).obj))
      (n : L.MatchesNow (fun i => (D i).drum.P)), Resonates n) :
    Resonates m := by
  have per (i) : ∃ (d : PavilionSite) (f : C i ⟶ d.obj),
      Sheltered (P i) → f.Shows (P i) d.drum.P 1 := by
    by_cases h : Sheltered (P i)
    · obtain ⟨D, _, b, f, u⟩ := h
      exact ⟨⟨D, b⟩, f, fun _ => u⟩
    · obtain ⟨_, D, t, b, -⟩ := s.exists
      obtain ⟨z⟩ := (Stable.zero (C := (C i).bar ⤇ D)).nonempty
      exact ⟨⟨D, b⟩, .mk z, fun g => (h g).elim⟩
  choose D f u using per
  obtain ⟨_, _, r⟩ := all D
  exact .of_shows (f := f) (s.mono u) (fun i => sheltered (D i).drum.full) m r

omit [U.CI] in
lemma pavilion_of
    (all : ∀ {I : Type} {U : UFrame I} [U.CI] (D : I → PavilionSite),
      ∃ (L : BUP U (fun i => (D i).obj))
        (n : L.MatchesNow (fun i => (D i).drum.P)), Resonates n) :
    Pavilion := by
  constructor
  intro _ _ _ _ _ _ _ s _ _ h v u e z
  rw [(sheltered (s.fare _).complete).eq (s.shows _) e]
  exact Resonates.reduce (s.fare _) h all _ _ u

section
omit [PricingAPI] [RoofLaw] [KiteAPI] [BUP.Law] [U.CI]

variable {K : BUP U C} {d : ℕ}
    {L : BUP U (fun i => axle d (C i))}
    {proj : L.cat ⟶ axle d K.cat}

def replay (v : (axle d K.pre).Obj) (i) :=
  (K.look (S := axleK d) i).obj v

def pipeRow (v : (axle d K.pre).Obj) (i) :
    (pipe d (K.small i)).obj v ≅ replay v i :=
  eqToIso (congrArg (fun f => DMap.obj f v) (K.diag_small i (axleK d))) ≪≫ (K.look i).hArr.app v

omit [∀ i, Stable (C i)] in
lemma replay_corner (v : (axle d K.pre).Obj) (s : (axleK d).Obj) :
    K.Bulk (fun i => (replay v i).ob s) :=
  (v.ob s).2

lemma replay_proj (via : L.ViaD K (axleK d) id (fun _ => 𝟙 _) proj)
    (v : (axle d K.pre).Obj) (h : L.Bulk (replay v)) :
    Nonempty (proj.obj (L.ob ⟨_, h⟩) ≅ (pipe d K.promote).obj v) := by
  obtain ⟨e⟩ := via.obj ⟨_, h⟩ v (fun _ => ⟨DMap.objId ..⟩)
  unfold pipe BUP.promote
  rw [DMap.diag_mk]
  exact ⟨e ≪≫ (DMap.objMk (DGCat.Obj.post K.q (axleK d)) v).symm⟩
end

omit [BUP.Law] [U.CI] in
lemma drum_loft {A : DGCat.{0}} [Stable A] (p : Drum A) {d} (z : ℍ)
    {x y : (axle d A).Obj} (e : x ≅ y) :
    loft p.P d z x = (p.sound d z).fare y := by
  rw [KiteAPI.loft p (DMap.Shows.refl _), pipe, DMap.diag_id]
  exact Price.fare_iso _ ((DMap.objId ..) ≪≫ e)

variable {K : BUP U C} {d : ℕ}
    {L : BUP U (fun i => axle d (C i))}
    {proj : L.cat ⟶ axle d K.cat}

omit [BUP.Law] [U.CI] in
lemma resonance (p : ∀ i, Drum (C i)) (q : Drum K.cat) (z : ℍ)
    (via : L.ViaD K (axleK d) id (fun _ => 𝟙 _) proj)
    (v : (axle d K.pre).Obj)
    (b : L.Bulk (replay v))
    (compact : ∀ y : L.pre.Obj,
      Tendsto (fun i => ((p i).sound d z).fare (y.1 i)) U.f
        (𝓝 ((q.sound d z).fare (proj.obj (L.ob y))))) :
    Tendsto (fun i => loft (p i).P d z ((pipe d (K.small i)).obj v)) U.f
      (𝓝 (loft q.P d z ((pipe d K.promote).obj v))) := by
  rw [drum_loft q z (replay_proj via v b).some.symm]
  exact (compact _).congr fun i => (drum_loft _ z (pipeRow v i)).symm

variable [Price.Brody] [FundingAPI] [ComparisonAPI]

lemma resonance_complete (p : ∀ i, Drum (C i))
    (m : K.MatchesNow (fun i => (p i).P)) : Resonates m := by
  intro d z v
  let P : BUP.Firms C := fun i => ⟨_, (p i).full⟩
  let q : Drum K.cat := ⟨_, m.complete⟩
  change K.MatchesNow P.plain at m
  have hz : here z ∈ upper := fun _ => z.im_pos
  have n := m.panel_rational (one d) hz
  have r := m.reports_rational hz n
  refine resonance p q z r.projects v (fun _ => replay_corner v _) ?_
  intro y
  rw [show q.sound d z = Probe.price (one d) m.firm (here z) from rfl]
  exact (r.display.fare _).symm ▸ n.tendsto_fare y

omit [U.CI] in
public theorem pavilion : Pavilion := by
  apply pavilion_of
  intro I U _ D
  exact ⟨_, BUP.matches_now .., resonance_complete (fun i => (D i).drum) _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
