module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm.Legal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Kick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TransferGauge

/-!
# Strongly priced families
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable {I J : Type}
variable {u : I → ℝ} {X : I → Shore R}

abbrev Fleet (u : I → ℝ) (X : I → Shore R) :=
  XTide.Fleet R.W.tameA Place.sizeR u (fun i => (X i).toXTide)

abbrev FairService (u : I → ℝ) (p : ∀ i, (X i).QPilot) :=
  XTide.Service R.W.tameΛ.strong Place.sizeR u
    (X:=fun i => (X i).deck) (fun i => (p i).chart)

/-- Fair weather. The integral and rational gauges are both bounded. -/
structure Fair (u : I → ℝ) (p : ∀ i, (X i).QPilot) : Prop where
  fleet : Fleet u X
  service : FairService u p

lemma preserves_strong (R : Realization) :
    R.W.tameA.PreservesAll R.W.tameΛ.strong R.W.extend where
  obj := R.W.preserves_extend.obj
  map_all h := (R.W.preserves_extend.map_all h).strong

lemma deck_regular (X : Shore R) : X.deck.Regular :=
  Tide.Regular.iter (Raw.baseChange R.W.aqΛ) X.regular

lemma Tame.deck (t : Tame u X) :
    XTide.Tame R.W.tameΛ.strong Place.sizeR u (fun i => (X i).deck) :=
  XTide.Tame.push (preserves_strong R).toPreserves t

namespace Fleet
variable (t : Fleet u X)
include t

lemma reindex (s : J → I) : Fleet (u ∘ s) (X ∘ s) :=
  ⟨t.tame.reindex s,t.tight.reindex s⟩
lemma mono {w} (l : Poly w u) : Fleet w X :=
  ⟨t.tame.mono l,t.tight.mono l⟩

lemma step (q r : ℝ) :
    R.W.tameA.GoodObj u (fun i => (X i).step q r) :=
  t.tame.here.layer (Raw.pack _) t.tight q r

lemma deck :
    XTide.Fleet R.W.tameΛ.strong Place.sizeR u (fun i => (X i).deck) :=
  ⟨Tame.deck t.tame,t.tight.push _⟩

lemma anchored (p : ∀ i, (X i).QPilot) :
    XTide.Anchored R.W.tameΛ.strong u (X:=fun i => (X i).deck) (fun i => (p i).chart) :=
  XTide.Pilot.anchored (preserves_strong R).toPreserves t.tame.here t.tight
    (fun i => (p i).iter (Raw.baseChange R.W.aqΛ))

end Fleet

abbrev PrudentBand (u : I → ℝ) (X : I → Shore R) :=
  XTide.FixedBand R.W.tameΛ.strong u (X:=fun i => (X i).deck) (fun _ => deck_regular _)

abbrev PrudentStep (u : I → ℝ) (p : ∀ i, (X i).QPilot) :=
  XTide.FixedStep R.W.tameΛ.strong u (X:=fun i => (X i).deck) (fun i => (p i).chart)

namespace Fair
variable {p : ∀ i, (X i).QPilot}

lemma of_prudent (t : Fleet u X) (b : PrudentBand u X) (s : PrudentStep u p) :
    Fair u p where
  fleet := t
  service := ⟨⟨_, t.deck.tame, t.deck.tight, b, t.anchored p⟩, s⟩

variable (h : Fair u p)
include h

lemma reindex (s : J → I) : Fair (u ∘ s) (X:=X ∘ s) (fun j => p (s j)) :=
  ⟨h.fleet.reindex s, h.service.reindex s⟩
lemma mono {w} (l : Poly w u) : Fair w p :=
  ⟨h.fleet.mono l, h.service.mono l⟩

end Fair

end BSD.P4.Shore

namespace BSD.P4.Calm
open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}
variable {I : Type} {u : I → ℝ} {X Y : I → Calm R}
variable {f : ∀ i, X i ⟶ Y i} {a : I → Pole (Place ℚ)}

variable {p : ∀ i, (X i).QPilot} {p' : ∀ i, (Y i).QPilot}

/-- Legal arrow with bounded poles of clearance for fees. -/
theorem Good.dmap (g : Good u f a) (ma : TightPole u a)
    (sp : Shore.Fair u p) (sp' : Shore.Fair u p')
    (l : ∀ i, Legal (p i) (p' i) (f i)) {q r : ℝ} (h : q ≤ r) :
    R.W.tameΛ.strong.GoodMap u (fun i => (l i).dmap h) := by
  obtain ⟨b,mb,bq,br⟩ := sp.service.exists_high q r
  obtain ⟨c,mc,_,cr⟩ := sp'.service.exists_high q r
  have md := mc.sup (mb.add ma)
  have dr := cr.mono (le_sup_left (b := b + a))
  have e (i) : ((f i).app r).Allows (b i) ((c ⊔ (b+a)) i) :=
    (g.flat i r).allows (by rw [Fee.shift_pay]; exact le_sup_right)
  have z := (g.steady.app (.const _ r)).here.onE (mb.small Place.sizeR) (md.small Place.sizeR) br dr e
  refine sp.service.map_at sp'.service h (fun i => (l i).deck h) mb md bq br dr
    (fun i => (e i).push _ _ _) ?_
  exact ((Shore.preserves_strong R).map_all z).congr (fun i =>
    ((f i).tide.push_onE _ _ (br i) (dr i) (e i)).symm)

end BSD.P4.Calm

end OAI.NumberTheory.BirchSwinnertonDyer
