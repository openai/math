module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Dispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock

/-!
# Beam dials on a workspace and their movement
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
namespace Beam.Positive
open LatticeModifications Supply Sweep Lab _root_.CategoryTheory

variable {F : Face} {x : Beam F} {A B : F.cone.Venue} {d e : ℕ} {ρ : ℝ}

lemma shows (h : x.Positive) {f : A.C ⟶ B.C}
    (a : A.P.Bench d) (b : B.P.Bench e)
    (p : A.Passport B (.id _) ρ f) :
    (x.dial A).Shows (x.dial B) f ρ :=
  fun z => p.shows a b (h.slice z) (.self (h.slice z))

variable [Price.InitialAPI] [BookLaw]
variable {I : Type} {U : UFrame I} {Y : I → F.cone.Venue}

lemma scan (h : x.Positive) {f : A.C ⟶ (Catalog.family U Y).book.C}
    (a : A.P.Bench d) (b : (Catalog.family U Y).Stock e)
    (p : A.Passport (Catalog.family U Y).book (.id _) 1 f) :
    Gift.ScanDial (x.dial A) (fun i => x.dial (Y i)) (Catalog.family U Y).bup f where
  fare z := b.inPrint.family_matches (h.slice z)
  shows z :=
    Eq.mp (congrArg (fun q => f.Shows _ q 1) (b.inPrint.family_price (h.slice z)))
      (h.shows a b.inPrint.bench p z)

end Beam.Positive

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

namespace Kit

abbrev dial (k : Kit) (c : Crew K S) (U : UFrame I) (x : Beam F) (m : S.Records) :=
  x.dial (k.venue c U F m)

abbrev rowDial (k : Kit) (d : Crew K T) (π : (W.bind R).Reindex V)
    (x : Beam F) (n : T.Records) (i : L) :=
  k.dial (d.pull (π.piece i)) (R i) x (n.pull (π.piece i))

variable [BareLaw] {x : Beam F} {m' : S.Records} {ρ : ℝ}

namespace Fits
variable (u : k.Fits) (h : x.Positive)
include u

lemma bench (a : c.years.Grown U c.p s F m) :
    (k.venue c U F m).P.Bench (F.light s) :=
  (bareLaw K _).base.bench (u.grown a)

lemma stock (a : d.years.Choir π d.p s F n) :
    (k.crowd d π F n).Stock (F.light s) :=
  Depot.crowd_stock (bareLaw K _).toBasicLaw a.ci (u.choir a).rows

include h

lemma shows_incl (a : c.years.Incl U c.p s F m m' ρ) :
    (k.dial c U x m).Shows (k.dial c U x m') (k.incl c U F m m') ρ :=
  h.shows (u.bench a.src) (u.bench a.tgt) ((bareLaw K _).base.incl (u.incl a))

lemma shows_emit (l : σ.Adjusts c.streets d.streets)
    (a : σ.Air c.p d.p s F m n ρ) :
    (k.dial c U x m).Shows (k.dial d V x n) (k.emit σ F m n) ρ :=
  h.shows (u.bench a.src) (u.bench a.tgt) ((bareLaw K _).air.passport (u.air l a))

lemma shows_back (a : Fast c U s F m m') :
    (k.dial c U x m').Shows (k.dial c U x m) (k.back c U F m m') 1 := by
  have law := bareLaw K .direct
  have i := u.iso law.toBasicLaw a
  rw [back_eq i]
  refine h.shows (u.bench a.tgt) (u.bench a.src) ?_
  have p : (k.venue c U F m).Passport (k.venue c U F m') (.id _) 1 (k.incl c U F m m') :=
    law.base.incl (u.incl a.toIncl)
  simpa only [inv_one] using p.inv

variable [Price.InitialAPI] [Lab.BookLaw]

lemma scan (a : d.years.Choir π d.p s F n) :
    Gift.ScanDial (k.dial d V x n) (k.rowDial d π x n)
      (k.crowd d π F n).bup (k.scan d π F n) :=
  h.scan (u.bench a.full) (u.stock a) ((bareLaw K _).scanRules.passport (u.choir a))

lemma parcel (l : σ.Adjusts c.streets d.streets)
    (a : r.Sent σ π c.p d.p s F p 1) :
    Gift.ScanDial (k.dial c U x p.m) (k.rowDial d π x z.data)
      (k.crowd d π F z.data).bup (k.parcel σ π r F p.m) :=
  h.scan (u.bench a.root.grown) (u.stock a.choir) (u.passport l (bareLaw K _) a)

end Fits

lemma Edge.shows [EnlargeLaw] {j : Kit} (u : k.Edge j) (h : x.Positive)
    (a : c.years.Grown U c.p s F m) :
    (k.dial c U x m).Shows (j.dial c U x m) (k.grow j c U F m) 1 :=
  h.shows (u.src.bench a) (u.tgt.bench a) (u.passport a)

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
