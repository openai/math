module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CapsuleFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Detection

/-!
# First cohomology of intervals: API

For a finite coefficient in the cabin and any root pin, we have both
`upper` slot H¹ and `pair` slot H¹. All morphisms here are restrictions
`Folio.hres`. This file covers the fixed-root properties needed for
pocket calculations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4
open Folio

variable {C : Context} {b : Cabin C} {D : Sheet C} (M : FAb)
  {a a' : Spokes} {w w' : Offsets} {f : ℝ} {o : Ceiling}

/-- Narrowing is epic (no depth threshold). -/
lemma Narrow.epi_h1 (e : Narrow a w a' w') (h : b.PairOK D a w) (h' : b.PairOK D a' w')
    {o'} (p : o ≤ o') :
    Epi (hres (b.X M) (e.pair_le h h' p)) := by
  exact e.epi_impl M h h' p

/-- The interval is the simultaneous kernel for dropping each leaf
to the corresponding offset. -/
lemma PairOK.image_h1 (h : b.PairOK D a w) (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    Mono (hres (b.X M) (h.pair_le o)) ∧
    imageSubobject (hres (b.X M) (h.pair_le o)) =
      ⨅ i, ⨅ (_ : a.Leaf i), kernelSubobject (hres (b.X M) (h.drop_le i o)) := by
  exact h.image_impl M hf lo

/-- Price at sufficient depth. -/
lemma PairOK.elen_h1 (h : b.PairOK D a w) (hf : Safe D f a w) (lo : Wide.deg o ≤ -f) :
    elen ((b.pair D a w o).h1 (b.X M)) ≤ ENNReal.ofReal
      (D.volume * Real.log (Nat.card M.obj) * ((f - Wide.deg o) / D.width a.root) *
        ∏ i ∈ blades a, (((a.spoke i).mass - (w i).mass) / D.width i)) := by
  exact h.elen_impl M hf lo

/-- Empty tests. -/
lemma upper_h1_zero {i} (hi : a.Leaf i) (hz : a.spoke i = 0) (o : Ceiling) :
    IsZero ((b.upper D a o).h1 (b.X M)) := by
  exact empty_impl M hi hz o

/-- Activating two distinct critical leaves gives a bicartesian square. -/
lemma critical_h1 {i j : ℝ}
    {l r s : Spokes} {wl wr ws : Offsets}
    (h : b.PairOK D a w) (hl : b.PairOK D l wl) (hr : b.PairOK D r wr)
    (hs : b.PairOK D s ws)
    (e : Attach i a w l wl) (g : Attach j a w r wr)
    (k : Attach j l wl s ws) (p : Attach i r wr s ws)
    (mi : (s.spoke i).mass = D.width i) (mj : (s.spoke j).mass = D.width j)
    (hf : Safe D f s ws) (lo : Wide.deg o ≤ -f) :
    let tl := hres (b.X M) (e.pair_le h hl o)
    let tr := hres (b.X M) (g.pair_le h hr o)
    let bl := hres (b.X M) (k.pair_le hl hs o)
    let br := hres (b.X M) (p.pair_le hr hs o)
    IsPullback tl tr bl br ∧ IsPushout tl tr bl br := by
  exact critical_impl M h hl hr hs e g k p mi mj hf lo

/-- Guarded binary-subdivision detection: if a slot class vanishes
on the two children, it vanishes on the parent at a shallower
depth paying a guard for the two differences. -/
lemma detect_h1 {i : ℝ} {l r j : Spokes}
    (h : b.Covers D a) (hl : b.Covers D l) (hr : b.Covers D r) (hj : b.Covers D j)
    (al : Snip i a l) (ar : Snip i a r) (lj : Snip i l j) (rj : Snip i r j)
    (bal : ∀ g t, a.wind i g t + j.wind i g t = l.wind i g t + r.wind i g t)
    (lo : (D.wide j M).Low o) {o'} (oo : o ≤ o')
    (guard : Guards (.ofSeam ((a.spoke i).profile - (l.spoke i).profile))
      (.ofSeam ((a.spoke i).profile - (r.spoke i).profile)) (Pole.uniform (o'-o))) :
    kernelSubobject (hres (b.X M) (al.upper_le h hl o)) ⊓
      kernelSubobject (hres (b.X M) (ar.upper_le h hr o)) ≤
        kernelSubobject (hres (b.X M) (b.upper_mono D a oo)) := by
  exact detect_impl M h hl hr hj al ar lj rj bal lo oo guard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
