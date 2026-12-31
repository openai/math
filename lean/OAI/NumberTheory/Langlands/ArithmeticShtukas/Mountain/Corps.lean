module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine

/-!
# Itinerary geometry

The itinerary of a paid trek runs (maintains the display
and growth geometry). This is also available separately from
paid treks, just from depot qualifications.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V}
variable [Serre.Available.{0}] {σ : Shift c.years b d.years}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}

variable {t : Twin} {F : Face} {s : ℕ → ℕ} {m : S.Records} {n : T.Records}
    {k : Kit}
variable {π : (W.bind R).Reindex V}
    {G : Face} {z : Ridge T V} {r : Route G z} {p : Pack S U}

namespace Voyage
variable {x : Beam F}

lemma Runs.congr {v w : Voyage c U m d π n} (h : v.Runs x)
    (e : v.Agree w F) : w.Runs x :=
  ⟨h.thick.congr e, h.ci, fun k u => e k u ▸ h.shows k u⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma runs_via {I' : Type} {S' : Theme I'} {U' : UFrame I'} {c' : Crew K S'} {m' : S'.Records}
    {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (ha : a.Runs x) (hv : v.Runs x) :
    (via a v).Runs x := by
  refine ⟨thick_via ha.thick hv.thick, hv.ci, ?_⟩
  intro k u
  refine ⟨(hv.shows k u).fare, fun z => ?_⟩
  simpa only [one_mul] using! (ha.shows k u z).trans ((hv.shows k u).shows z)

lemma runs_mail (last : (scan d π z.data).Runs x)
    (up : ∀ {i j}, Camp.Up i j → (Road.incl d V (r.m i) (r.m j)).Runs x)
    (down : ∀ {i j}, Camp.Down i j → (Road.back d V (r.m i) (r.m j)).Runs x) :
    ∀ i, (mail d π r i).Runs x := by
  apply Camp.backward
  · exact last
  · intro i j l
    rw [mail_up l]
    exact runs_via (up l)
  · intro i j l
    rw [mail_down l]
    exact runs_via (down l)

lemma runs_parcel (first : (Road.emit σ m (r.m .w)).Runs x)
    (stages : ∀ i, (mail d π r i).Runs x) :
    (parcel σ π r m).Runs x :=
  runs_via first (stages .w)

end Voyage

namespace Route.Sent
variable [PavingLaw] {x : Beam F}

lemma runs_mail {ρ}
    (a : r.Sent σ π c.p d.p s F p ρ)
    (pos : x.Positive) :
    ∀ i, (Voyage.mail d π r i).Runs x :=
  Voyage.runs_mail (PavingLaw.scan pos a.choir)
    (fun l => PavingLaw.incl pos (a.incl (.inl l)))
    (fun l => PavingLaw.back pos (a.fastLeg l))

lemma runs (a : r.Sent σ π c.p d.p s F p 1)
    (pos : x.Positive)
    (l : σ.Adjusts c.streets d.streets) :
    (Voyage.parcel σ π r p.m).Runs x :=
  Voyage.runs_parcel (PavingLaw.emit pos l a.air) (a.runs_mail pos)

end Route.Sent

namespace Thermo.Trek

variable {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
    {o : Thermo t} {τ : Task Z} {g : Grant Z c.years U m} {u : Stages Z d r}
    {q : RowGrants Z d π z.data} (h : o.Trek s σ π r g u q τ)
include h

lemma mail_x : ∀ i, (Voyage.mail d π r i).Runs o.X :=
  Voyage.runs_mail h.scan.x (fun l => (h.up l).x) (fun l => (h.down l).x)

lemma x : (Voyage.parcel σ π r m).Runs o.X :=
  Voyage.runs_parcel h.emit.x h.mail_x

lemma mail_y : ∀ i, (Voyage.mail d π r i).Runs o.Y :=
  Voyage.runs_mail h.scan.y (fun l => (h.up l).y) (fun l => (h.down l).y)

lemma y : (Voyage.parcel σ π r m).Runs o.Y :=
  Voyage.runs_parcel h.emit.y h.mail_y

end Thermo.Trek
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
