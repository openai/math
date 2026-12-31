module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Unit-coefficient lift for generation on a pair of rows

P9 square minimality. Want to insert into a pure family a small (but
positive) part of the result of a lattice polynomial calculation *with
external coefficient T*, i.e., sections on Row ⊗ T. Adjoin a thin fresh
factor, fitting T into the unit after this amplification. Then the lift
takes each term of the polynomial to a polynomial in rows and tints only.

Section inclusion is **reverse order on cuts**. `corect` is the
rectangular product of sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open ArithmeticIntersections.Packet

variable {S : RawSpace ℝ}

/-- A quotient of the unit realizing a positive fraction of T. -/
structure Reel (T : Ivl S) where
  G : Ivl S
  f : Cut S
  pos : 0 < G.rk
  epi : f.Epic Ivl.unit (T ⊗ᵥ G)
  apart : Apart G T
  bare : G.Bare
  bareT : T.Bare

namespace Reel

variable {T : Ivl S} (r : Reel T)

/-- Read a section of T as a section of the unit. -/
def tint (Y : Cut S) : Cut S :=
  r.f.rev.image (T.cyl r.G Y)

/-- Lift to unit coefficient, on sections of I ⊗ T. -/
def lift (I : Ivl S) (X : Cut S) : Cut S :=
  (Ivl.unit.wk (T ⊗ᵥ r.G) r.f I).rev.image ((I ⊗ᵥ T).cyl r.G X)

open Cut Ivl

theorem tint_has (Y : Cut S) : Ivl.unit.Has (r.tint Y) :=
  r.epi.rel.rev.has_image _

theorem supports_tint {s} (st : Supports s T) (sg : Supports s r.G) (sf : Supports s r.f)
    {Y} (sy : Supports s Y) :
    Supports s (r.tint Y) :=
  sf.revK.imageK (st.rectK sg sy sg.hiK)

/-- Conditions for a row to use this reel. -/
structure Ready (I : Ivl S) : Prop where
  bare : I.Bare
  t : Apart I T
  g : Apart I r.G
  f : Apart I r.f

variable {r} {I : Ivl S}

namespace Ready

variable (h : r.Ready I)
include h

theorem epi : (Ivl.unit.wk (T ⊗ᵥ r.G) r.f I).Epic I (I ⊗ᵥ T ⊗ᵥ r.G) := by
  have hom := r.epi.hom.wk h.bare h.t.supported_left.unitK.ivlI (h.t.tensorI h.g) h.f
  rw [Ivl.unit_tensor] at hom
  rw [Ivl.tensor_assoc r.bareT r.bare h.t h.g r.apart.symm, Ivl.tensor_comm I]
  refine ⟨hom, ?_⟩
  rw [ran_wk _ _ h.bare h.f, r.epi.ran, cyl_hi]

theorem has (X : Cut S) : I.Has (r.lift I X) :=
  h.epi.rel.rev.has_image _

theorem hi : r.lift I (I ⊗ᵥ T).hi = I.hi := by
  rw [lift, cyl_hi, h.epi.rel.rev.image_hi, ran_rev, h.epi.hom.dom]

section

variable {X X' : Cut S} (hx : (I ⊗ᵥ T).Has X) (hx' : (I ⊗ᵥ T).Has X')
    (dx : Apart r.G X) (dx' : Apart r.G X')

include hx dx dx'

theorem sup :
    r.lift I (X ⊔ X') = r.lift I X ⊔ r.lift I X' := by
  unfold lift
  rw [cyl_sup _ r.bare dx dx', image_sup]
  rw [dom_rev, h.epi.ran]
  exact (hx.cyl _).2

include hx'

theorem inf :
    r.lift I (X ⊓ X') = r.lift I X ⊓ r.lift I X' := by
  unfold lift
  rw [cyl_inf hx hx' r.bare (h.g.symm.tensorI r.apart) dx dx',
    h.epi.hom.rev_image_inf (hx.cyl _)]

theorem gap :
    (r.lift I X).gap (r.lift I X') = X.gap X' * r.G.rk := by
  unfold lift
  rw [← gap_cyl hx hx' r.bare (h.g.symm.tensorI r.apart) dx dx']
  apply le_antisymm (gap_image_right ..)
  exact le_trans (by rw [h.epi.image_rev_image (hx.cyl _),
    h.epi.image_rev_image (hx'.cyl _)]) (gap_image_right ..)

end

/-- In sections, the lift of a rectangle is a meet: row condition and
external tint. This diagonalizes lifts of lattice words. -/
theorem corect {X Y} (hx : I.Has X) (hy : T.Has Y)
    (d : Apart (I, X) (T, Y)) (dx : Apart r.G X) (df : Apart r.f X) (dy : Apart r.G Y) :
    r.lift I (I.corect T X Y) = X ⊔ Ivl.unit.cyl I (r.tint Y) := by
  have ig := (h.g.symm.prod dx).symm
  have tg := (r.apart.prod dy).symm
  rw [lift, ← corect_lo_right (hx.corect hy),
    corect_assoc hx hy r.G.has_lo r.bareT r.bare d (ig.prod ig.loK) (tg.prod tg.loK),
    corect_lo_right hy, corect_comm I,
    r.epi.hom.rev_image_corect (hy.cyl _) hx h.bare d.supported_left.unitK.ivlI
      (d.fst.tensorI ig) (h.f.symm.prod df).symm (d.fst.rectK ig d.snd ig.hiK),
    corect_comm Ivl.unit, corect_eq hx (r.epi.rel.rev.has_image _), cyl_unit hx]
  rfl

end Ready

/-- Effect of enlarging L (section notation) by a lifted term. X is
the goal section. Suppose N approximately contains the targeted passive
part X×Y, up to a small error on the scale of Y. Then if there's still
an amount of X missing larger than that relative error, there will be
strictly less of X missing after this enlargement (Y of positive rank).
Similarly, when N contains little outside the targeted part, then error
doesn't go up much (up to scaling). -/
theorem update {X L Y N}
    (bareI : I.Bare) (hx : I.Has X) (hl : I.Has L) (hy : T.Has Y) (hn : (I ⊗ᵥ T).Has N)
    (d : Apart (I, X, L) ((T, Y), r.G, r.f)) (dy : Apart r.G Y) (dn : Apart r.G N) :
    (L ⊓ r.lift I N).gap X - L.gap X ≤
      (N.gap (I.corect T X Y) - L.gap X * (T.quot Y).rk) * r.G.rk ∧
    X.gap (L ⊓ r.lift I N) - X.gap L ≤ (I.corect T X Y).gap N * r.G.rk := by
  have it := d.fst.symm
  have g := d.snd.fst.symm
  have f := d.snd.snd.symm
  have h : r.Ready I := ⟨bareI, it.fst.symm.fst, g.fst.symm, f.fst.symm⟩
  have ex := h.corect hx hy (it.fst.prod it.snd.fst).symm g.snd.fst f.snd.fst dy
  have el := h.corect hl hy (it.fst.prod it.snd.snd).symm g.snd.snd f.snd.snd dy
  have dx := g.fst.corectK r.apart g.snd.fst dy
  have dl := g.fst.corectK r.apart g.snd.snd dy
  let Xt := r.lift I (I.corect T X Y)
  have m : X ≤ Xt := le_sup_left.trans ex.ge
  constructor
  · have scale : L.gap Xt = L.gap X * (T.quot Y).rk * r.G.rk := by
      let Lt := r.lift I (I.corect T L Y)
      have rise : L.gap Xt = Lt.gap Xt := by
        unfold Lt Xt
        rw [ex, el, Cut.gap_eq, Cut.gap_eq, sup_assoc, sup_eq_right.mpr le_sup_right]
      have q := (d.fst.fst.quotI d.fst.snd).symm
      rw [rise, h.gap (hl.corect hy) (hx.corect hy) dl dx, corect_eq_cyl_quot hl hy,
        corect_eq_cyl_quot hx hy, gap_cyl hl hx (r.bareT.quot _) q.fst q.snd.snd q.snd.fst]
    rw [sub_mul, ← scale, ← h.gap hn (hx.corect hy) dn dx,
      le_sub_iff_add_le', ← add_sub_assoc, sub_le_iff_le_add']
    have b := Cut.gap_sup_add_gap_inf L X (r.lift I N) Xt
    rw [sup_eq_right.mpr m, inf_eq_left.mpr m] at b
    exact (add_le_add_left (Cut.gap_mono_left le_sup_left _) _).trans b
  · rw [← h.gap (hx.corect hy) hn dx dn, sub_le_iff_le_add']
    simpa only [inf_eq_left.mpr m] using Cut.gap_inf X L Xt (r.lift I N)

end Reel

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
