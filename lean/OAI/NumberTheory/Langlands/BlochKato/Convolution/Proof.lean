module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Theory
public import OAI.NumberTheory.Langlands.BlochKato.Square.Fresh
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Carry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Drop
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Analysis.Langlands

open ArithmeticIntersections.Packet TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Carrying a unary divisor along the seam

Map across by a divisor representative on the R side. Under
every cut the kernel matches the divisor in the cut box. The
matched-kernel estimate on the quotient box thus proves exactly
the preimage test for carrying the divisor.
-/

section

variable {A : Slots G ℝ S} {u : Set Wire} {k : TimeGroup G} {R Q : Chart G ℝ} {s : Sail k Q}
  {x y : Cut S}

namespace Draft

variable (d : Draft A u s R)
include d

private theorem rep (D : A.Divisor) (h : D.deg < (s.P R).width) :
    ∃ V F, Draft A u s V ∧ D.Rep R V F ∧ Apart F Q := by
  rw [s.width_P] at h
  obtain ⟨V, F, p⟩ := D.exists_rep (P := R)
    (h.trans_le (sub_le_self _ (mul_pos (scale_pos k) s.pos).le))
  obtain ⟨g, a, e⟩ := (V.supported.prod F.supported).relocate_fix
    ((d.away.symm.prod d.apart).symm)
  change Apart (g • V, g • F) (u, Q) at a
  have pg : D.Rep R (g • V) (g • F) := e ▸ p.smul_rep d.a.mobile g
  refine ⟨_, _, ⟨⟨d.a, d.loc, ?_, d.right, ?_⟩, ?_⟩, pg, a.snd.symm.snd.symm⟩
  · exact d.loc.apart_wire_iff.mp (Chart.apart_right.mp a.fst.symm.fst)
  · exact Chart.apart_iff.mp a.snd.symm.fst.symm
  · rw [s.width_P, pg.width]
    linarith

private theorem whisk (D : A.Divisor) (h : D.deg < (s.P R).width) :
    ∃ V, ∃ W : Cut S, Draft A u s V ∧ W.Hom (A.box R Q) (A.box V Q) ∧
      ∀ f g, W.rev.image (A.box (V.cut f) (Q.cut g)).lo =
        cyl A (R.cut f) (Q.cut g) (D (R.cut f)) := by
  obtain ⟨V, F, e, p, a⟩ := d.rep D h
  have m := p.good.horizontal.hom
  have b := A.bare_obj Q
  have mo := d.a.mobile
  refine ⟨_, _, e, m.wk b d.separate.symm e.separate.symm (mo.apart_obj a).symm, ?_⟩
  intro f g
  have away {α : Type} [MulAction Sym α] {x : α} (hx : Apart x Q) :
      Apart (A.obj Q, A.slot Q g) x :=
    ((mo.apart_obj hx).prod (mo.apart_slot hx g)).symm
  have pre : F.rev.image (A.slot V f) = D (R.cut f) := by
    rw [← A.ker_proj V f, ← Cut.ker_seq]
    exact p.ker_res d.a.mds f
  have box : (A.box (V.cut f) (Q.cut g)).lo =
      (A.obj V).corect (A.obj Q) (A.slot V f) (A.slot Q g) := rfl
  rw [box, m.rev_image_corect (d.a.mds.has_slot _ _) (d.a.mds.has_slot _ _) b
    (away (mo.apart_obj d.apart.symm).symm) (away (mo.apart_obj e.apart.symm).symm)
    (away a) (away (mo.apart_slot e.apart.symm _).symm), pre, cyl, Ivl.cyl_eq (D.has _)]
  rfl

/-- Divisors meet the test. -/
theorem looks : d.Looks := by
  intro D
  rcases le_or_gt (s.P R).width D.deg with h|h
  · rw [D.full h, cyl, Ivl.cyl_hi]
    exact d.top (.div D)
  obtain ⟨V, W, e, m, pre⟩ := d.whisk D h
  have l (f) : W.rev.image (A.box (V.cut f) Q).lo =
      cyl A (R.cut f) Q (D (R.cut f)) := by
    simpa only [Chart.cut_zero] using pre f 0
  have r (g) : W.rev.image (A.box V (Q.cut g)).lo =
      cyl A R (Q.cut g) (D R) := by
    simpa only [Chart.cut_zero] using pre 0 g
  have wings (j) : d.wing j ≤ W.rev.image (e.wing j) := by
    unfold wing
    rw [← m.image_le_iff (A.has_tri ..) (A.has_tri ..)]
    apply image_tri d.toSpread e.toSpread m
    · intro f
      rw [m.image_le_iff (d.has_left _) (e.has_left _), ← e.lo_left, l, ← d.lo_left]
      exact ((D.has _).cyl _).1
    · intro g
      rw [m.image_le_iff (d.has_right _) (e.has_right _), ← e.lo_right, r, ← d.lo_right]
      exact ((D.has _).cyl _).1
  rw [d.test (.div D) ((D.has _).cyl _).1]
  have c := e.matched.1.image (fun _ => W.rev)
  refine Near.of_le_of ?_ (c.trans_le fun _ => (l s.g).le)
  intro j
  rw [inf_comm (e.dest j).lo, m.rev_image_inf (A.has_tri ..), inf_comm]
  exact inf_le_inf (wings j) (r (s.trim j)).ge

end Draft

end

/-!
## Proof of convolution

Inside valuation for a seam at the merged pitch; assembly with
outside estimates and the penalty argument.
-/

section

variable {A : Slots G ℝ S} {M : Mix G S} {h : S.Gauge}
  {R P Q : Chart G ℝ} {k : TimeGroup G} {s : Sail k Q}

private theorem parcel
    (d : Draft A M.banned s R)
    (d' : Deck A M.banned R Q)
    (b : Peak A M h (s.P R) Q)
    (t : ∀ j, Deck A M.banned R (s.T j))
    {z} (hz : Member A M.banned R z) (size : (A.obj R).size z = M.size k) :
    ∀ᶠ j in thin k, (book A M (s.P R) Q).Parcel M k j (d.wing j) (d.dest j)
      (cyl A R (s.T j) z) := by
  filter_upwards [d.rk_T] with j hj
  let L := book A M (s.P R) Q
  have e : L.tri j.profile = d.wing j ⊔ L.O := d.tri_left ..
  exact {
    tri := e.ge.trans' le_sup_left
    hi := d.hi _
    size := ((d.dst j).cyl_size hz).trans (by rw [hj, size, mul_comm])
    neutral := b.tri d' _
    proj := by
      change Neutral M (L.O ⊔ d.wing j)
      rw [sup_comm, ← e]
      exact b.tri b.deck _
    overlap := b.neutral
      ((b.deck.box.loK.infK (d.tri_away _)).infK (t j).box.loK)
      (((b.flat b.deck).1.inf (b.flat_tri d' _)).inf (b.flat (t j)).1)
    bottom := b.bottom (t j)
    top := b.top (t j)
  }

variable [T2Space G] [SecondCountableTopology G]

private theorem bid
    (b : Peak A M h (s.P R) Q)
    (hr : Good M.i M.banned R) (w : R.width = M.width k)
    (single : s.Single M.i) {v} (hw : M.Wins A k v) :
    (book A M (s.P R) Q).Inside M k (v + M.pay k) := by
  have d' := b.toBench.deck hr b.r.good b.ne
  have d : Draft A M.banned s R := ⟨d'.toSpread, b.l.pos⟩
  have t (j) : Deck A M.banned R (s.T j) := d'.cut (single.trim b.epoch j)
  obtain ⟨z, hz, size, supp, cov, price⟩ :=
    hw (s.P R) Q R b.l.good b.r.good hr b.widthL b.widthR w
  have m : Member A M.banned R z := ⟨hz, supp⟩
  apply b.ready.inside b.price.nonneg (parcel d d' b t m size) d.matched.2
  · have big : M.L.d₀ < R.width := by
      rw [w, Mix.width]
      exact b.left.wide.trans (lt_add_of_pos_right _ (mul_pos (Age.u_pos _) b.r.d_pos))
    have g := (b.left.gen hr b.l.good big b.l.width.1).mono b.left.support
    exact Draft.covered d.looks g b.r.member m cov
  · intro a ha
    obtain ⟨K, hK⟩ := b.lower hr m ((EReal.coe_lt_coe ha).trans_le price)
    refine ⟨K, ?_⟩
    filter_upwards [s.width_T] with j hj
    rw [← hj]
    exact hK (s.T j) (t j) (hj.symm ▸ j.mass_pos)

private theorem inside (b : Peak A M h P Q) {U : Age G} (c : CanDrop A M.banned h U)
    {v} (hw : M.Wins A k v) : (book A M P Q).Inside M k (v + M.pay k) := by
  obtain ⟨R, hr, w, ne⟩ := Good.exists_away (G := G) b.epoch b.local_exclusions (M.width k) Q.wire
  obtain ⟨s, single⟩ := Sail.single k M.i b.r.pos
  have width : (s.P R).width = M.L.d := by
    rw [s.width_P, w, Mix.width, b.widthR]
    exact add_sub_cancel_right ..
  have b' := b.peak (single.good b.epoch hr) b.r.good ne width b.widthR
  exact b.move b' c (bid b' hr w single hw)

/-- Price convolution from square packet geometry. -/
public theorem theory [Square.GeometryTheory] [Square.FreshTheory] : Theory := by
  constructor
  intro G _ _ _ _ _ _ _ _ S T N p hs U hu hn M v f hw hf
  obtain ⟨_, _, b⟩ := Bench.exists_peak ⟨v, p.toSeams, T.period 0⟩
  have drop := make_drop p.geometry (p.fresh hs) M.banned (U := U) hu hn
  apply b.ready.bound hu _ (fun k => inside b drop (hw k)) hf
  exact b.outside fun t => make_drop p.geometry (p.fresh hs) _
    (smul_nonneg t.coe_nonneg hu) (hn.smul _)

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
