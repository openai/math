module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Carriage

/-!
# Lift pricing/employment along a leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}

variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

namespace Thermo

/-- Lane available across one road. Not yet paid. -/
def Highway (o : Thermo t) (S : FieldSetup F) (a : Road c U m d V n)
    (g : Bids (Worth.Mask S) c U m) (h : Bids (Worth.Mask S) d V n) : Prop :=
  ∀ r : Sweep.Meter, o.Afloat S d V n h r → o.Afloat S c U m g r ∧ o.Trot S a g h

def Passage (o : Thermo t) (S : FieldSetup F) (v : Voyage c U m d π n)
    (g : Bids (Worth.Mask S) c U m) (q : RowBids (Worth.Mask S) d π n) : Prop :=
  ∀ r : Sweep.Meter, r.OK →
    (∀ᶠ i in W.f, o.Afloat S (d.pull (π.piece i)) (R i) (n.pull (π.piece i)) (q i) r) →
    o.Afloat S c U m g r ∧ o.Ride S v g q

variable {g : Bids (Worth.Mask S) c U m} {q : RowBids (Worth.Mask S) d π n}

lemma Passage.congr {v w : Voyage c U m d π n}
    (h : o.Passage S v g q) (x : v.Agree w t.fx) (y : v.Agree w t.fy) :
    o.Passage S w g q :=
  fun r m e => (h r m e).imp_right (fun f => f.congr x y)

lemma passage_via {I' : Type} {A' : Theme I'} {U' : UFrame I'} {c' : Crew K A'} {m' : A'.Records}
    {g' : Bids (Worth.Mask S) c' U' m'}
    {a : Road c U m c' U' m'} {v : Voyage c' U' m' d π n}
    (h : o.Highway S a g g') (f : o.Passage S v g' q) :
    o.Passage S (.via a v) g q := fun r ok e =>
  let ⟨af',ride⟩ := f r ok e
  let ⟨af,trot⟩ := h r af'
  ⟨af, ride_via trot ride⟩

variable [BearingLaw]

lemma highway {a : Road c U m d V n} {h : Bids (Worth.Mask S) d V n}
    (x : a.Runs o.X) (y : a.Runs o.Y) (lx : a.Lodges o.X) (ly : a.Lodges o.Y)
    (e : ∀ τ : Task (Worth.Mask S), τ.Priced S →
      o.Railway (fun _ => S.clock.totalDim) a (g τ) (h τ) τ) :
    o.Highway S a g h := by
  intro r afloat
  exact ⟨(fun τ t => ⟨(e τ t).src, ((e τ t).earns (afloat τ t).right).1⟩),
    ⟨x,y,lx,ly,fun τ t => ((e τ t).earns (afloat τ t).right).2⟩⟩

lemma passage {v : Voyage c U m d π n}
    (x : v.Runs o.X) (y : v.Runs o.Y) (lx : v.Lodges o.X) (ly : v.Lodges o.Y)
    (e : ∀ τ : Task (Worth.Mask S), τ.Priced S →
      o.Landing (fun _ => S.clock.totalDim) v (g τ) (fun i => q i τ) τ) :
    o.Passage S v g q := by
  intro r ok afloat
  have rows (τ : Task (Worth.Mask S)) (t : τ.Priced S) :
      o.RowRight d π n (fun i => q i τ) τ r := afloat.mono fun _ a => (a τ t).right
  exact ⟨(fun τ t => ⟨(e τ t).src, ((e τ t).earns ok (rows τ t)).1⟩),
    ride x y lx ly (fun τ t => ((e τ t).earns ok (rows τ t)).2)⟩

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
