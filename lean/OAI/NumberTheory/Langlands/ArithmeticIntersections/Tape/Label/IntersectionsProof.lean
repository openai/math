module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Intersections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ContactPrice

/-! From primal results to dual statements. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

section
variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable (r : Reversal R S)

open Filter

public lemma primalInterpolationProof [HaveTapeRank] (h : l.Phase m) :
    l.PrimalInterpolation where
  rank hw f := h.interpolates hw f
  generic _ _ fit := (h.interpolates.kernel_inf h.label h.tape fit).symm

public lemma interpolationProof [HaveTapeRank] (h : l.Phase m) :
    l.Interpolation where
  rank := (primalInterpolationProof h).rank
  generic r _ f g fit := by
    unfold X
    rw [← (primalInterpolationProof h).generic f g fit, r.cut_sup]

end

open RowGeometry

public lemma primalIntersectionsProof [HaveTapeRank] [EvalRank] [HaveTapeDepth] :
    PrimalIntersections := by
  intro p M
  obtain ⟨C, hC⟩ := exists_gt (max 0 M)
  obtain ⟨C0, MC⟩ := max_lt_iff.mp hC
  obtain ⟨N, hN⟩ := exists_nat_gt ((C - -C) / logPrime p)
  rw [div_lt_iff₀ (logPrime_pos p)] at hN
  let D := max 1 (Track.lag p (-C) C N)
  have pos : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  let W := max 1 (max (Track.mast p (-C) C (2*D) * logPrime p)
    (max (C - -C) 0 * max C 0))
  have pos' : 0 < W := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨W,pos',D,pos,?_⟩
  intro w hw a b ab R _ P L t G _ _ _ _ _ _ _ _ l m h hp f g hf hg
  let cap : Profile G := slab (-C) C C
  have bound {f : Profile G} (hf : InBox M f) : f ≤ cap := by
    apply (le_slab C0.le).mpr
    intro z hz
    obtain ⟨le,time⟩ := hf z hz.ne'
    rw [abs_le] at time
    exact ⟨⟨(neg_lt_neg MC).trans_le time.1,time.2.trans MC.le⟩,le.trans MC.le⟩
  have atp : l.ValidAt p (m.h p) :=
    ⟨h.tape,h.label,h.subset hp, h.localAt hp⟩
  have hw' := (pos'.trans_le hw).le
  have read (e) : l.HasContact p e (m.h p e) w a b f g := by
    obtain ⟨wide,boundmass⟩ := max_le_iff.mp (max_le_iff.mp hw).2
    have res : Reservoir l (m.h p) e cap w D :=
      atp.reservoir_of C0 le_rfl hN pos (le_max_right ..) wide fun _ le =>
        h.interpolates.interp h.tape
          ((mass_le_mass le).trans ((mass_slab ..).trans_le boundmass))
    exact res.contact_result (by linarith) (sup_le (bound hf) (bound hg)) (.inl (by linarith))
  obtain ⟨le,pr⟩ := h.primal_fee hp hw' read
  refine ⟨le,?_⟩
  simp_rw [bill_eq]
  linarith only [pr]

public lemma intersectionsProof [HaveTapeRank] [EvalRank] [HaveTapeDepth] :
    Intersections := by
  intro p M
  obtain ⟨W,pw,D,pd,hp'⟩ := primalIntersectionsProof p M
  refine ⟨W,pw,D,pd,?_⟩
  intro w hw a b ab R S _ P L t G _ _ _ _ _ _ _ _ l m h hp f g hf hg r v ref
  obtain ⟨le,pr⟩ := hp' w hw (-b) (-a) (by linarith) h hp f g hf hg
  have := h.motion.places.spec hp
  let k := ref.windowCut (neg_add_cancel b) (neg_add_cancel a) (t.T w)
  have eq (f) : l.spX r ref w a b f = k (l.spKernel p w (-b) (-a) f) :=
    (ref.windowCut_sp (P.spec p) _ _ (t.T w) (l.kernel w f)).symm
  dsimp only
  simp_rw [eq]
  unfold k
  rw [← ref.windowCut_sup,ref.windowCut_le_windowCut,
    ref.rk_windowCut,ref.rk_windowCut]
  refine ⟨le,?_⟩
  linarith only [pr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
