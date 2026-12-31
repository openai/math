module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Showing

/-!
# Pairwise slit criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

variable (z : Reel S K) (p : WinRead S)

/-- On chip alone. -/
abbrev center (c : Cartridge) (A : Light K) := p.sp (z.film c A)

/-- On chip×slot: winding a passive packet. -/
abbrev left (e : z.Color) (s : ℝ) (c : Cartridge) (A : Light K) := p.sp (z.wind e s (z.film c A))

/-- On chip×slot: active packet. -/
abbrev right (e : z.Color) (s : ℝ) (c : Cartridge) (A : Light K) :=
  p.sp (S.ten.cyl (z.W (z.slot e s)) (z.film c A))

/-- On chip×slot: lifting a slot-only cut. -/
abbrev curtain (c : Cartridge) {U : R} (x : S.pred U) :=
  p.sp (S.ten.lcyl (z.W c) x)

variable {p} {t : ℝ}

/-! How the pairwise formulas occur in the activated layout. -/

variable {I C : Type} [Finite I] [Finite C] (j : I) (r : Line z.σ (ExceptOne j) C)
    (g : p.Good t) (i : ExceptOne j) (c : C)

/-- Transfer from chip×slot. -/
def twin (p : WinRead S) (i : ExceptOne j) (c : C) :
    BoundedLatticeHom
      (Tint (p.pred (z.W (r.v.label c) ⊗ₒ z.W (r.size i)))) (z.play j r p).L :=
  let f := revMap (put z.W p.ten (r.both i c))
  f

include g

lemma via_left (A) : (z.play j r p).packet i c A =
    z.twin j r p i c (rev (z.left p (r.shade i) (r.w i) (r.v.label c) A)) :=
  z.play_other j r g i c A

lemma via_right (A) : (z.play j r p).packet j c A =
    z.twin j r p i c (rev (z.right p (r.shade i) (r.w i) (r.v.label c) A)) := by
  rw [z.play_car j r g,← put_sp _ g, ← r.both_left i,put_trans,put_left, put_sp _ g]
  rfl

lemma via_curtain (x) : z.wing j r p i x =
    z.twin j r p i c (rev (z.curtain p (r.v.label c) x)) := by
  rw [wing, ← put_sp _ g, ← r.both_right i c, put_trans,put_right,put_sp _ g]
  rfl

lemma via_rank (h : z.Valid) (ht : 0 < t) (x) :
    rk (z.twin j r p i c x) = rk x :=
  tint_read _ g ht (h.room r) (r.both i c) x

lemma wing_rank (h : z.Valid) (ht : 0 < t) (x) : rk (z.wing j r p i x) = rk (rev x) :=
  (tint_read _ g ht (h.room r) (r.lane i) (p.sp x)).trans (tint_sp g ht _)

omit g

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Input for an eye at a sector: one cut per light on the slot-only wire.
The axioms are in the primal PP order. -/
structure Splice (B : Site K) (p : WinRead S) (e : z.Color) (s t : ℝ) where
  slit : Light K → S.pred (z.W (z.slot e s))
  mono (F G) (hf : B.Covers s t F) (hg : B.Covers s t G) (le : F ≤ G) :
    p.sp (slit G) ≤ p.sp (slit F)
  press (F G Y) (hf : B.Covers s t F) (hg : B.Covers s t G)
      (hy : Y.Away) (k : F.Clears G Y) (hd : t ≤ B.depth Y) :
    p.sp (slit G) ≤ p.sp (slit F)
  pair {d : Cartridge} (hd : 0 < d.width) (A F : Light K) (hf : B.Covers s t F) (ha : A.mass ≤ d.width) :
    rk (rev (z.curtain p d (slit F) ⊔ z.left p e s d A)) =
      rk (rev (z.curtain p d (slit F))) * rk (rev (z.left p e s d A))
  slide {d : Cartridge} (hd : 0 < d.width) (A F Y H : Light K) (ha : A.mass ≤ d.width) (hf : F.mass ≤ d.width)
      (hy : B.Covers s t (H+Y)) (k : A.Clears F Y) :
    z.right p e s d F ⊓ z.curtain p d (slit H) ≤
      z.left p e s d A ⊔ z.curtain p d (slit (H+Y))
  reverse {d : Cartridge} (hd : 0 < d.width) (A F Y : Light K) (ha : A.mass ≤ d.width) (hf : F.mass ≤ d.width)
      (hy : B.Covers s t Y) (k : A.Clears F Y.back) :
    z.left p e s d F ≤ z.right p e s d A ⊔ z.curtain p d (slit Y)

variable {z} {B : Site K} (l : Line z.σ I C)
    (h : z.Valid) (q : z.Showing p (l.w j))
    (b : z.Splice B p (l.shade i) (l.w i) (l.w j))

def Splice.rough (h : z.Valid) (q : z.Showing p (l.w j))
    (b : z.Splice B p (l.shade i) (l.w i) (l.w j)) :
    (z.play j (l.erase j) p).Rough l.w l.v B i j where
  slit F := z.wing j (l.erase j) p i (b.slit F)
  mono F G hf hg le := (OrderHomClass.mono (put z.W p.ten ((l.erase j).lane i)))
    (b.mono F G hf hg le)
  press F G Y hf hg hy k hd := (OrderHomClass.mono (put z.W p.ten ((l.erase j).lane i)))
    (b.press F G Y hf hg hy k hd)
  free _ _ _ hx := Showing.free_wing j l h q i _ (Set.notMem_empty _) hx
  packet F hf k c A ha := by
    by_cases e : i.val = k
    · subst k
      erw [via_curtain _ _ _ q.good i c, via_left _ _ _ q.good i c,← map_inf]
      simp only [via_rank _ _ _ q.good _ _ h (l.w.pos j)]
      exact b.pair (l.v.pos c) A F hf ha
    · exact Showing.free_wing j l h q i _ (s := {k}) (t := Set.univ) e (.lit ⟨rfl,trivial⟩)
  slide c A F Y H ha hf hy k := by
    erw [via_left _ _ _ q.good i c,via_right _ _ _ q.good i c,
      via_curtain _ _ _ q.good i c, via_curtain _ _ _ q.good i c,
      ← map_inf,← map_sup]
    apply OrderHomClass.mono
    exact b.slide (l.v.pos c) A F Y H ha hf hy k
  reverse c A F Y ha hf hy k := by
    erw [via_left _ _ _ q.good i c, via_right _ _ _ q.good i c,
      via_curtain _ _ _ q.good i c, ← map_inf]
    apply OrderHomClass.mono
    exact b.reverse (l.v.pos c) A F Y ha hf hy k

lemma Splice.rough_rank (F) : rk ((b.rough j i l h q).slit F) = rk (rev (b.slit F)) :=
  z.wing_rank _ _ q.good i h (l.w.pos j) _

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
