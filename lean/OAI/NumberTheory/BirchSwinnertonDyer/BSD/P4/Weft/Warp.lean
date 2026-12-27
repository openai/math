module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Bobbin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Log P3.Paired P5.Delta

variable (s : Setting) (b : Soundings)

abbrev thread := b.yarn (s.B.pair s.Y) s.p

abbrev sums := b.bobbins (s.B.pair s.Y) s.p

abbrev terms : Sums (thread s b) := b.skein (s.B.pair s.Y) s.p

abbrev brisk := b.Brisk (s.B.pair s.Y)

lemma seas : Soundings.Seas (s.B.pair s.Y) s.S :=
  s.B.delta_in s.hs s.hy

abbrev full (h : brisk s b) := (h.runs (seas s) s.hp).wind

abbrev shrunk (a : Soundings) (i) (e : a.β s.p i ≤ b.β s.p i) :
    thread s b i ⟶ thread s a i :=
  ((Shore.finiteBand s.R s.p).obj ((s.B.pair s.Y).R i)).tr le_rfl e

/-- If a perturbation block only reads a yet shorter arithmetic depth
prefix to produce this depth band, preserve this property. -/
def Elastic (D : Blocks (thread s b)) : Prop :=
  ∀ (a : Soundings) (t : Tag) (i) (e : a.β s.p i ≤ b.β s.p i),
    ((Soundings.riff (s.B.pair s.Y)).get t i).Allows s.p
      (a.β s.p i) (b.β s.p (t.dst i)) →
    ∃ g, shrunk s b a i e ≫ g = (D - Blocks.basic _).get t i

/-- The winding deformation on the arithmetic omission band (target of
the `Glide`), and a map from a two-term model (its source). `swatch`
will project onto a selection in the pin coordinate (mod log p). -/
structure Winder (h : brisk s b) {J : Raw s.W.AQ} (φ : J ⟶ J)
    extends Glide (fun i => (terms s b i).pt) (𝟙 J) (-φ) where
  swatch (i : ℤ) (x : s.k.Bin) : (terms s b i).pt ⟶ (terms s b i).pt
  integral_swatch (i x) : ∃ u : (sums s b i).pt ⟶ (sums s b i).pt,
    (Shore.rat s.R).map u = swatch i x
  total (i) : d₀ i + d₁ i = (full s b h).d (terms s b) i
  slice (i) : d₀ i = ∑ x, ∑ y,
    if y ≤ x then swatch i x ≫ (full s b h).d (terms s b) i ≫ swatch (i+1) y else 0
  elastic : Elastic s b (full s b h)
  elastic₀ : Elastic s b (Blocks.ofD (terms s b) d₀)
  mild : ∃ m : ℕ, ∀ i, ((Blocks.ofD (terms s b) d₀).p i - 𝟙 _ :
    End (thread s b i)) ^ m = 0

/-- Winding with calibrated model. -/
structure Bundle (h : brisk s b) where
  J : s.A
  φ : J ⟶ J
  compass : ∃ op, Compass s J φ op
  w : Winder s b h ((Wallet.bill _).map φ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
