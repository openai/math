module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.TensorSq

/-!
# Strict subquotient presentations

`q : SSQ X Y` exhibits Y as the quotient of a subbundle of X.
It gives partial surjections on coherent objects (`q.obj`), on generic fibres
(`q.gen`) and on reductions. An arrow of presentations means a
`Sq.Square` on coherent objects; this is equivalent to a square
after generic fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac

variable {C : Ac} [Abel C]
variable {M X Y : C}
variable {i : Mor M X} {p : Mor M Y}

lemma span_congr {j : Mor M X} {r : Mor M Y} {hi hp hj hr}
    (h : i = j) (k : p = r) :
    span i p hi hp = span j r hj hr := by cases h; cases k; rfl

end OAI.NumberTheory.Langlands.Sq

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Strict subquotient presentation of Y inside X. -/
structure SSQ (X Y : R.Bundle) where
  M : R.Bundle
  i : Mor M.obj X.obj
  p : Mor M.obj Y.obj
  sat : i.SatMono
  epic : p.Epic

namespace SSQ

variable {X Y X' Y' : R.Bundle} (q : SSQ X Y)

def obj : Sq X.obj Y.obj :=
  .span q.i q.p q.sat.monic q.epic

def gen : Sq X.gen Y.gen :=
  .span (q.M.map X q.i) (q.M.map Y q.p)
    ((q.M.monic_map_iff _ _).mpr q.sat.monic) (q.M.epic_map _ q.epic)

lemma gen_pull (u : Y.Cut) :
    q.gen.pull u = (q.M.map X q.i).push ((q.M.map Y q.p).pull u) :=
  Sq.span_pull ..

lemma gen_hi : q.gen.hi = (q.M.map X q.i).range :=
  Sq.span_hi ..

lemma gen_lo : q.gen.lo = (q.M.map X q.i).push (q.M.map Y q.p).ker :=
  Sq.span_lo ..

lemma obj_pull (u : Sb Y.obj) :
    q.obj.pull u = q.i.push (q.p.pull u) :=
  Sq.span_pull ..

lemma obj_hi : q.obj.hi = q.i.range :=
  Sq.span_hi ..

lemma obj_lo : q.obj.lo = q.i.push q.p.ker :=
  Sq.span_lo ..

lemma rat_pull {u} : X.Rational (q.gen.pull u) ↔ Y.Rational u := by
  rw [q.gen_pull, q.M.rational_push_iff X q.sat.monic, q.M.rational_pull_iff Y q.epic]

lemma rat_hi : X.Rational q.gen.hi :=
  q.rat_pull.mpr Y.rational_top

lemma rat_lo : X.Rational q.gen.lo :=
  q.rat_pull.mpr Y.rational_bot

lemma d_pull (u) : X.d (q.gen.pull u) = X.d q.gen.lo + Y.d u := by
  rw [q.gen_pull, q.gen_lo, q.M.d_push X q.sat, q.M.d_push X q.sat, q.M.d_pull Y q.epic]

lemma d_hi : X.d q.gen.hi = q.M.deg := by
  rw [q.gen_hi, q.M.d_range X q.sat]

lemma sat_pull {u} (hu : Y.Rational u) :
    X.sat (q.gen.pull u) = q.obj.pull (Y.sat u) := by
  rw [q.gen_pull, q.obj_pull, q.M.sat_push X q.sat (hu.pull _ _), hu.sat_pull]

lemma sat_hi : X.sat q.gen.hi = q.obj.hi := by
  rw [← Sq.pull_top, q.sat_pull Y.rational_top, Y.sat_top, Sq.pull_top]

lemma sat_lo : X.sat q.gen.lo = q.obj.lo := by
  rw [← Sq.pull_bot, q.sat_pull Y.rational_bot, Y.sat_bot, Sq.pull_bot]

variable {q} {r : SSQ X' Y'} {f : Mor X.obj X'.obj} {g : Mor Y.obj Y'.obj}

lemma _root_.OAI.NumberTheory.Langlands.Sq.Carries.obj (h : q.gen.Carries r.gen (X.map X' f)) :
    q.obj.Carries r.obj f where
  hi := by
    rw [← q.sat_hi, ← r.sat_hi, r.rat_hi.le_sat_iff, X.fiber_push, q.rat_hi.fiber_sat]
    exact h.hi
  lo := by
    rw [← q.sat_lo, ← r.sat_lo, r.rat_lo.le_sat_iff, X.fiber_push, q.rat_lo.fiber_sat]
    exact h.lo

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.middle (h : q.obj.Square r.obj f g) :
    ∃ e : Mor q.M.obj r.M.obj, q.i ≫ₐ f = e ≫ₐ r.i ∧ q.p ≫ₐ g = e ≫ₐ r.p :=
  Sq.Square.span h

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.gen (h : q.obj.Square r.obj f g) :
    q.gen.Square r.gen (X.map X' f) (Y.map Y' g) := by
  obtain ⟨e,he,he'⟩ := h.middle
  refine Sq.square_span (q.M.map r.M e) ?_ ?_
  · rw [Bundle.map_seq_map, Bundle.map_seq_map, he]
  · rw [Bundle.map_seq_map, Bundle.map_seq_map, he']

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.obj (h : q.gen.Square r.gen (X.map X' f) (Y.map Y' g)) :
    q.obj.Square r.obj f g := by
  have k := h.carries.obj.square
  rw [Y.map_injective Y' (h.unique k.gen)]
  exact k

variable (q)

lemma clear_pull (hl : X.Clear q.gen.lo) {u} :
    X.Clear (q.gen.pull u) ↔ Y.Clear u := by
  unfold Bundle.Clear
  rw [q.d_pull, hl, zero_add]

lemma neutral (hx : X.Neutral) (hl : X.Clear q.gen.lo) (hh : X.Clear q.gen.hi) :
    Y.Neutral where
  deg := by
    have h := (q.clear_pull hl).mp hh
    unfold Bundle.Clear at h
    simpa using h
  nonpos u := by
    have h := hx.nonpos (q.gen.pull u)
    rwa [q.d_pull, hl, zero_add] at h

lemma exists_ends {l h : X.Cut} (hl : X.Rational l) (hh : X.Rational h) (e : l ≤ h) :
    ∃ (Y : R.Bundle) (q : SSQ X Y), q.gen.lo = l ∧ q.gen.hi = h := by
  have h' := hl.pull hh.subbundle (X.sat h).incl
  refine ⟨h'.quotBundle,
    ⟨hh.subbundle, _, _, hh.satMono_incl, (hh.subbundle.sat _).proj_epic⟩, ?_, ?_⟩
  · rw [gen_lo]
    simp only [h'.quotBundle_map, Sb.ker_proj, hh.subbundle_map, Mor.push_pull,
      Sb.range_incl, inf_eq_left.mpr e]
  · simp only [gen_hi, hh.subbundle_map, Sb.range_incl]

lemma exists_interval (l h : X.Cut) :
    ∃ z : Σ Y, SSQ X Y, X.Rational l → X.Rational h → l ≤ h →
      z.2.gen.lo = l ∧ z.2.gen.hi = h := by
  by_cases k : X.Rational l ∧ X.Rational h ∧ l ≤ h
  · obtain ⟨Y,q,a,b⟩ := exists_ends k.1 k.2.1 k.2.2
    exact ⟨⟨Y,q⟩, fun _ _ _ => ⟨a,b⟩⟩
  · obtain ⟨Y,q,_⟩ := exists_ends X.rational_bot X.rational_top bot_le
    exact ⟨⟨Y,q⟩, fun a b c => (k ⟨a,b,c⟩).elim⟩

/-- Present the quotient bundle on an interval of rational cuts (totalized). -/
def interval (X : R.Bundle) (l h : X.Cut) : Σ Y, SSQ X Y :=
  (exists_interval l h).choose

lemma ends {l h} (hl : X.Rational l) (hh : X.Rational h) (e : l ≤ h) :
    (interval X l h).2.gen.lo = l ∧ (interval X l h).2.gen.hi = h :=
  (exists_interval l h).choose_spec hl hh e

end SSQ
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
