module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# From coastal crossings to all swells

Given the assertion on the scheduled ports, one may sail there at
the wider width, checking that the condition is invariant under every
leg of the trip (including at the narrower width).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Supply PIT Emission Cuisine Cuisine.Tide Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

variable {P : PairYears K S} {r : ℝ} {s : P.Slides}
    (h : P.Regular U r s)
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {wide : Qty → Prop} {α β : Qty → Z → ℝ}
    {c : Recipe U (P.wide.lamp m) Z}
    {d : Recipe U (P.yr.lamp m) Z}

lemma carries_skiff {volw voln : Qty → ℝ}
    (vw : Worthy (m.station U F) (P.wide.lamp m) volw)
    (vn : Worthy (m.station U F) (P.yr.lamp m) voln)
    (hc : c.Good (m.station U F) wide α)
    (hd : d.Good (m.station U F) wide β)
    {q} (w : wide q) (z : Z)
    {n : ℝ} {a b i} (t : Skiff (P.wide.harbor U F m) q n a b i) :
    Carries h c d q z a ↔ Carries h c d q z b := by
  induction t with
  | @edge a b i _ _ e =>
    obtain ⟨⟨_,_,_,_,sa,sb,l⟩, f, e⟩ := e
    exact carries_edge h vw vn hc hd w sa sb l f (e.symm ▸ i.hom_isIso)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem coastal [Coast]
    {p : P.wide.Buttons} {p' : P.yr.Buttons} {s₀ s₁}
    (long : Primed U p s₀ F m)
    (short : Primed U p' s₁ F m)
    (hc : c.Good (m.station U F) wide α)
    (hd : d.Good (m.station U F) wide β)
    (moor : ∀ t : Buoy I K,
      t.Valid (P.yr.harbor U F m) → t.Valid (P.wide.harbor U F m) → wide t.fare →
      ∀ z, Carries h c d t.fare z (t.batch (P.yr.harbor U F m))) :
    Cross h m F wide c d := by
  obtain ⟨_,w,_⟩ := long.calories
  obtain ⟨_,n,_⟩ := short.calories
  intro q b y k a hw sw z
  rcases le_or_gt a 0 with ha|ha
  · exact carries_nonpos h w.worthy sw ha (w.pos sw.white).le
  obtain ⟨t, ok, rfl, _, route⟩ := long.moored sw ha
  refine (carries_skiff h w.worthy n.worthy hc hd hw z route).mp ?_
  obtain ⟨_,_,sa⟩ := route.ends.1
  exact moor t ⟨ok.focal, n.worthy.fits sa⟩ ok hw z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
