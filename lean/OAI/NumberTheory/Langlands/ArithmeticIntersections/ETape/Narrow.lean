module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Narrow

/-!
## Narrowing the bandwidth of emitter tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

variable {R : Arith} {P : PrimePlaces R} {L M : ℝ}

@[implicit_reducible]
def narrow (t : ETape P M) (h : L ≤ M) : ETape P L where
  toTapeSource := t.toTapeSource
  radT := t.radT
  S B := t.S (B.relax h)
  ev B := t.ev (B.relax h)
  res B C := t.res (B.relax h) (C.relax h)
  radS p B := t.radS p (B.relax h)
  cross p B C := t.cross p (B.relax h) (C.relax h)

variable {t : ETape P M}

theorem Cheap.narrow {c} (hc : t.Cheap c) (h : L ≤ M) : (t.narrow h).Cheap c :=
  fun B => hc (B.relax h)

theorem Laws.narrow (ht : t.Laws) (h : L ≤ M) (hL : 0 < L) : (t.narrow h).Laws where
  toValid := ht.toValid
  pos := hL
  short := h.trans ht.short
  rankS B := ht.rankS (B.relax h)
  res_self B := ht.res_self _
  res_res {B C D} w := ht.res_res (B := B.relax h) (C := C.relax h) (D := D.relax h) w
  res_ev {B C _} := ht.res_ev (B := B.relax h) (C := C.relax h)
  radT_self := ht.radT_self
  radT_trans := ht.radT_trans
  radT_comm := ht.radT_comm
  radS_self p B := ht.radS_self p (B.relax h)
  radS_trans p B := ht.radS_trans p (B.relax h)
  radS_comm p q B := ht.radS_comm p q (B.relax h)
  res_radS p B C := ht.res_radS p (B := B.relax h) (C := C.relax h)
  ev_radT p B := ht.ev_radT p (B.relax h)
  twoPrime := ht.twoPrime
  sharp p B := ht.sharp p (B.relax h)
  lower p B := ht.lower p (B.relax h)
  price := ht.price.imp fun _ hc => hc.narrow h
  period hh _ _ _ ps e e' hab := by
    have k := ht.period hh (ps.relax h) e e' hab
    rw [Finset.sup_map] at k
    exact k
  cross_ev c := ht.cross_ev (c.relax h)
  cross_radS q _ _ _ _ _ _ _ c := ht.cross_radS q (c.relax h)
  res_sat {B C} w := ht.res_sat (B := B.relax h) (C := C.relax h) w
  ev_sat {B} := ht.ev_sat (B := B.relax h)

theorem Valid.narrow (ht : t.Valid) (h : L ≤ M) (hL : 0 < L) : (t.narrow h).Valid :=
  ⟨ht.toLaws.narrow h hL, ht.places⟩

namespace Color

variable {F K : GField}

@[implicit_reducible]
def narrow (c : t.Color F) (h : L ≤ M) : (t.narrow h).Color F where
  cell B := c.cell (B.relax h)

variable {c : t.Color F} {d : t.Color K}

theorem Valid.narrow (hc : c.Valid) (h : L ≤ M) : (c.narrow h).Valid where
  union B := hc.union (B.relax h)
  rank B := hc.rank (B.relax h)
  rational B := hc.rational (B.relax h)
  res {B C} w := hc.res (B := B.relax h) (C := C.relax h) w
  rad p B := hc.rad p (B.relax h)
  price B := hc.price (B.relax h)

theorem Refines.narrow {le} (hr : d.Refines c le) (h : L ≤ M) :
    (d.narrow h).Refines (c.narrow h) le :=
  fun B => hr (B.relax h)

theorem LocalAt.narrow {p g} (hc : c.LocalAt p g) (h : L ≤ M) : (c.narrow h).LocalAt p g where
  spans B := hc.spans (B.relax h)
  cross w _ _ s e a := hc.cross w s e (a.relax h)

theorem Clustered.narrow {A} (hc : c.Clustered A) (h : L ≤ M) :
    (c.narrow h).Clustered A where
  spans v B := hc.spans v (B.relax h)
  sends {_ j B C _ _ _ _} hab a := hc.sends (j := j) (B := B.relax h) (C := C.relax h) hab
    ⟨a.band, a.thinner, a.depth⟩
  unramified p g h1 h2 := (hc.unramified p g h1 h2).narrow h

end Color
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
