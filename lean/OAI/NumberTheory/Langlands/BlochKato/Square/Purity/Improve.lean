module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Match
public import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.Express
import OAI.NumberTheory.Langlands.BlochKato.Square.Purity.MakeReel

/-!
# Two-row correction

Given two rows and the conditions supplied by a suitable column,
manufacture a step *strictly improving* a rank objective. This is the
return from the microscope. The improvement itself may be tiny: choice
of fresh column (and amplifier) can be made anew at every application.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Purity

open ArithmeticIntersections.Packet

/-- Missing part of X in row p plus penalized extraneous part in row d. -/
def defect {S : Space} {κ : Type} (p d : κ) (X : κ → Cut S) (c : ℝ) (L : κ → Cut S) : ℝ :=
  (L p).gap (X p) + c * (X d).gap (L d)

open Section

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry]
variable [Zoom]

variable {A : Slots G ι S} {κ : Type}

variable (A) in
private abbrev want (P Q : Post G ι) (F : Packets G ι) (X : Cut S) (j : ZIdx) :=
  (P.box A).corect (Q.box A) X (Q.kernel A (snip F j))

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
private theorem wantRep {P Q : Post G ι} {X : Cut S} (hx : (P.box A).Has X)
    (F : Packets G ι) :
    ((P.box A).ampSub (zTab A Q F) X).ZRep (want A P Q F X) := by
  rw [amp_corect hx]
  exact (zRep_zBox ..).corect (zRep_zBox ..) (.std ..) (zRep_zTab ..).lo

open Set ZRank

variable {P : κ → Post G ι} {Q : Post G ι}
    {F : Packets G ι} {p : κ} {X L : κ → Cut S} {Y : Cut S} {c : ℝ}
variable (h : A.Seams) (k : SeamLaws A (P p) Q)
    (hp : (P p).Pos) (fp : weight F = (P p).w) (fq : weight F = Q.w)
    (hx : ∀ i, ((P i).box A).Has (X i))
    (hy : (Q.box A).Has Y)
    (m : ∀ i, Matches A (P i) Q F (X i) Y)
    (gain : (Q.box A).size Y - ((P p).box A).size (X p) < (L p).gap (X p))

omit [ZoomGeometry] [Zoom] in
private theorem strict {x y x' y' a b t c g : ℝ}
    (u : x' - x ≤ (a - x * t) * g) (v : y' - y ≤ b * g)
    (z : a + c * b < x * t) (hc : 0 ≤ c) (hg : 0 < g) :
    x' + c * y' < x + c * y := by
  linarith [mul_le_mul_of_nonneg_left v hc, mul_lt_mul_of_pos_right z hg]

include h k hp fp fq hx hy m gain

/-- The strict improvement, before lifting: on the intended row p the
column captures X up to an affordable loss; on row d we pay at most a
negligible gap. This holds at lead rank in magnification, so also
(on a large set) at finite scale. -/
private theorem improves_raw (pq : ∀ i, Apart (P i) Q)
    (dx : Apart Q (X p)) (dy : Apart (P p) Y) (d : κ) (c : ℝ) :
    ∃ j, (swatch A (P p) Q F Y j).gap (want A (P p) Q F (X p) j) +
        c * (want A (P d) Q F (X d) j).gap (swatch A (P d) Q F Y j) <
      (L p).gap (X p) * (tab A Q F j).rk := by
  have hq : Q.Pos := fun i => by rw [← fq, fp]; exact hp i

  have w i := wantRep (Q := Q) (hx i) F
  have n i := zRep_swatch h (pq i) F Y
  have b := zRep_zTab A Q F
  have g := (n p).bdd_gap (w p)
  have g' := (w d).bdd_gap (n d)
  refine (eventually_lt (k := 2) (g.add ((bdd_const _).mul g'))
    ((bdd_const _).mul b.bdd_rk) ?_).exists
  rw [cls_add g ((bdd_const _).mul g'), cls_mul (bdd_const _) g',
    cls_mul (bdd_const _) b.bdd_rk, ← b.rk, ← (n p).gap (w p), ← (w d).gap (n d),
    Cut.gap_of_le (m d), mul_zero, add_zero,
    Matches.diagonal h k fq fp hp hq (hx p) hy (pq p) dx dy (m p),
    rk_zTab Q h hq fq, cls_const, std_mul_lead, mul_one]
  exact lead_lt_lead.mpr gain

open scoped Pointwise

/-- Two-row improvement. On a collection of rows P with a common
column Q, suppose:
* row p and column have widths equal to weights of F;
* matching holds on each row (the swatch stays inside X in magnification);
* on row p, current solution L is still missing part of target X, with
  gap bigger than the discrepancy (rank of X minus that of column seed Y);
* pure expressions are allowed using external wires from s and the extra
  wire of b;
* we have required supports and apartness (e.g. column and seed use s,
  away from b and row posts; b and column are additionally apart from X, L).
Then for any row d, nonnegative penalty c, there is a tuple Z made with the allowed
operations that can be joined in (join on sections; meet on cuts) to
strictly reduce the total defect. -/
theorem improve [Infinite ι]
    (hl : ∀ i, ((P i).box A).Has (L i))
    {s : Set Wire} (hs : Local s) (sq : Q.wires ⊆ s) (sy : Supports s Y)
    (b : Pack) (fresh : b.wire ∉ s)
    (sep : ∀ i, Disjoint (P i).wires (insert b.wire s))
    (avoid : ∀ i, Apart (X i, L i) (insert b.wire Q.wires))
    {M} (alpha : Alphabet A P (insert b.wire s) M)
    (d : κ) (hc : 0 ≤ c) :
    ∃ Z, M Z ∧ defect p d X c (L ⊓ Z) < defect p d X c L := by
  obtain ⟨r, sg, sf⟩ := makeReel h Q b (fun hb => fresh (sq hb))
  have desk : Desk A P Q M s b.wire r :=
    ⟨h, hs, sq, sep, fresh, sg, sf.mono (insert_subset_insert sq), alpha⟩

  have dy := (P p).apart_iff.mpr
    ⟨_, hs, sy, (sep p).symm.mono_left (subset_insert ..)⟩
  have small := Q.wires_local.insert b.wire
  have dx i := (avoid i).of_support small (Q.supports.mono (subset_insert ..))
  obtain ⟨j, t⟩ := improves_raw h k hp fp fq hx hy m gain desk.apart
    (dx p).symm.fst dy d c
  have a := desk.read_swatch F hy sy j
  refine ⟨_, a.expr, ?_⟩

  have rx i := (avoid i).of_support small
    ((sg.mono (singleton_subset_iff.mpr (mem_insert ..))).prod sf)
  have cq i := (((desk.apart i).symm.boxP h).prod (dx i).symm).symm
  have cr i := ((((desk.ready i).g).prod (desk.ready i).f).symm.prod (rx i).symm).symm

  have u i := Reel.update ((P i).bare_box A) (hx i) (hl i)
    (Q.has_kernel h (snip F j)) (a.has i)
    ((((cq i).boxP h).prod ((cq i).kernelP h _)).prod (cr i))
    (desk.spool_column.kernelP h _) (a.free i)
  refine strict (u p).1 (u d).2 ?_ hc r.pos
  rw [Q.quot_kernel h]
  exact t

end OAI.NumberTheory.Langlands.BlochKato.Square.Purity
