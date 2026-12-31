module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Average
public import OAI.NumberTheory.Langlands.FundamentalCurve.Project
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofCross
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Full
import OAI.NumberTheory.Langlands.Roof
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LambdaLemmas

/-! # Assembly of level contacts -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open TimeGroup Profile Tower Tower.Level ArithmeticIntersections Arith

class Legwork : Prop extends HaveStabilizers, LieTools, Pull, ContactTheory,
    HaveAtlas, HaveSC, HaveCylRules, RankQuotients.{0}, EvalRank, TangentAPI,
    HavePointCore where
  total (B : Base) [B.Valid] : TotalOnKit B.R
  slope (B : Base) [B.Valid] : SlopeTensor B.R

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

private lemma fills [HaveCylRules] : FillsRoofs (Cyl (K := K)) := by
  intro S h
  obtain ⟨A,a⟩ := fillsRoofs_cyl h
  refine ⟨A,{ a with good := fun n => ?_ }⟩
  have test : CylTest (A n) := ⟨a.good n,(A n).hasCompactSupport⟩
  obtain ⟨q,g,hg,he⟩ := test.eventually.exists
  have hn (z) : 0 ≤ g z := by
    obtain ⟨x,rfl⟩ := map_surjective q.proj_surjective z
    change 0 ≤ (g ∘ map q.proj) x
    rw [← he]
    exact (A n).nonneg x
  refine ⟨q,⟨g,.of_continuous hg.smooth.continuous hg.hasCompactSupport, hn⟩, ?_⟩
  ext z
  exact congrFun he z

variable [Legwork] [ChamberGrade]

theorem levels : HaveLevelContact := by
  apply of_witness
  intro B _ T _
  have := Legwork.slope B
  exact witnessed (fun ν hv hc => exists_measure_lift ν hv (fun h => (hc h).symm))
    fills witnessed_lie

theorem contactDepth : HaveContactDepth := by
  have := levels
  exact { reads := by intro B _ T _; have := Legwork.slope B; exact reads_contact }

theorem waveContact [HaveLevelContact] [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    WaveContact T.K where
  lambda_eq_sum := by
    have := Legwork.total B
    have := Legwork.slope B
    rw [← contactSum_full]
    refine measure_ext_proj (Wave.Laws.basic (K := T.K)).finite.lambda (contactSum_one _) fun q => ?_
    exact ((lie q).push.lambda_eq.trans (intensity_eq q)).trans (contactSum_map (lie q).le_full)

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Contact Set

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L M : T.Level} {r} {t : Tape B.P r} {l : t.Label M.K}
    [LevelSourceAPI] [HaveSpectrum]

theorem tanKernel_pull (p : L ≤ M) (h : M.IsTape l)
    (k : L.IsTape (l.post (projOfLE p))) (x : M.Pt)
    {w} (hw : 0 ≤ w) (A : Profile L.K) :
    M.tanKernel x l w (A.pull (projOfLE p)) =
      L.tanKernel (restrictPt p x) (l.post (projOfLE p)) w A := by
  have := Contact.pull
  rw [tanKernel_eq_wsp (h := h.tape.neutral hw),
      tanKernel_eq_wsp (h := k.tape.neutral hw), Pull.kernel p h _ hw]
  exact (wsp_restrictPt p x (k.mem_kernel hw A)).symm

private theorem split_pull (p : L ≤ M) (h : M.IsTape l)
    (k : L.IsTape (l.post (projOfLE p))) (pk : L.PacketLaws (l.post (projOfLE p)))
    (x : M.Pt) {w} (A E : Profile L.K)
    (hw : (A.pull (projOfLE p)).mass + (E.pull (projOfLE p)).mass < w)
    (hd : Disjoint ((· • x) '' tsupport (A.pull (projOfLE p)))
      ((· • x) '' tsupport (E.pull (projOfLE p)))) :
    M.tanKernel x l w (A.pull (projOfLE p)) ⊔ M.tanKernel x l w (E.pull (projOfLE p)) = ⊤ := by
  have sur := projOfLE_surjective p
  have hs := TimeGroup.map_surjective sur
  rw [A.mass_pull _ sur, E.mass_pull _ sur] at hw
  have hw' := (add_nonneg A.mass_nonneg E.mass_nonneg).trans hw.le
  rw [tanKernel_pull p h k x hw', tanKernel_pull p h k x hw']
  apply pk.split _ hw.le
  refine disjoint_left.mpr ?_
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  obtain ⟨a,rfl⟩ := hs a
  obtain ⟨b,rfl⟩ := hs b
  have heq : restrictPt p (a • x) = restrictPt p (b • x) := by
    rw [restrictPt_smul, restrictPt_smul]; exact he.symm
  obtain ⟨z,hz,he⟩ := restrictPt_fiber heq
  refine disjoint_right.mp hd ⟨b,subset_closure hb,rfl⟩ ⟨z*a, subset_closure ?_, (mul_smul ..).trans he⟩
  rw [Function.mem_support, A.pull_apply, map_mul, hz, one_mul]
  exact ha

theorem lift_packet [HaveCylRules]
    (lie_pk : ∀ (q : LieQuotient T.K) (l : t.Label q.G),
      (lie q).IsTape l → (lie q).PacketLaws l) (h : M.IsTape l) :
    M.PacketLaws l := by
  cases M with
  | lie q => exact lie_pk q _ h
  | full =>
    refine h.contact_partial.complete (Contact.fills (K := T.K)) ?_
    intro x w A E pa pe hw hd
    obtain ⟨q,⟨A,rfl⟩,E,rfl⟩ := (pa.eventually.and pe.eventually).exists
    exact split_pull (le_full (lie q)) h (h.lie q) (lie_pk _ _ (h.lie q)) x A E hw hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
