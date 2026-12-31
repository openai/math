module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RectPeak
public import OAI.NumberTheory.Langlands.SceneSupport
import OAI.NumberTheory.Langlands.Profile.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.RectGeom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Translate

/-! # Transverse displacements and escape -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene

open ArithmeticIntersections Arith Wander Filter Topology Profile Set

variable {B : Base} [Ambient B.R]
    {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} {m : PrimeMotion B.P G}
    (h : BeamScene l m)
    (K : Set m.Pt)
    (hit : ∀ x ∈ K, ∃ (v : B.R.Place) (e : v.Eval), m.D.restrictSpec e.point = x.toPoint)

private lemma small_rect {D : ℕ → Profile G} {q}
    (f : StrictCover q {(1,0)} D) (n : ℕ) :
    ∃ k, FirstRect (D k) (D n) (D k) ∧ D k ≤ D n := by
  have hadj : ShrinksTo (fun k => (D k).adjoint.shadow) atTop {(1, 0)} := by
    simp only [shadow_adjoint]
    simpa [reflect] using f.shrinks.image continuous_reflect
  obtain ⟨k, hr, hc⟩ := (((f.shrinks.grow hadj isCompact_singleton isCompact_singleton).covers
    (f.lsc n) (by simpa [grow,rise] using f.covers n)).and
    (f.shrinks.covers (f.lsc n) (f.covers n))).exists
  refine ⟨k, FirstRect.of_cover hr, fun z => ?_⟩
  by_cases p : 0 < D k z
  · exact (hc _ ((D k).shadow_mem p)).le
  exact (not_lt.mp p).trans ((D n).nonneg _)

private lemma spot_move {D : ℕ → Profile G} {q}
    (f : StrictCover q {(1,0)} D) {U : Set (TimeGroup G)}
    (ho : IsOpen U) (hne : U.Nonempty) (h1 : 1 ∉ U) :
    ∀ᶠ n in atTop, ∃ (z : TimeGroup G) (a : Profile G), a.ContactTest ∧
      a.Covers (upper (D n) ((D n).right z)) ∧ tsupport a ⊆ U := by
  obtain ⟨z,hz⟩ := hne
  have sub : {z} ⊆ U := singleton_subset_iff.mpr hz
  obtain ⟨a,ha,-,hp,hs⟩ := ContactTest.exists_bump isCompact_singleton (fun h => h1 (sub h)) ho sub
  have c : a.Covers {(z,0)} := by simp [Covers, hp z rfl]
  filter_upwards [(f.spot_upper z).covers ha.continuous.lowerSemicontinuous c] with n hn
  exact ⟨z, a, ha, hn, hs⟩

include h hit
variable [SlopeKit B.R] [EvalPointKit B.R]

private lemma split {x} (hx : x ∈ K) {A : Profile G} (ha : IsGroupTest A.toFun)
    {z : TimeGroup G} {a : Profile G} (ht : a.ContactTest)
    (cov : a.Covers (upper A (A.right z)))
    (move : ∀ u ∈ tsupport a, u • x ≠ x)
    {w : ℝ} (hw : A.mass + A.mass < w) (n : (t.T w).Neutral) :
    m.D.wsp x (X := n.inN) (l.kernel w A) ⊔
      m.D.wsp (z • x) (l.kernel w A) = ⊤ := by
  obtain ⟨v,e,he⟩ := hit x hx
  have ok : l.BraidOK w 0 A (A.right z) :=
    ⟨h.prep.zero, h.prep.smooth ha, h.prep.smooth (h.smooth_right ha z),
      cov.upper_inf ht.at_one, by simpa [mass_add]⟩
  have hs := h.contact.depth_zero_of_disjoint e ht (disjoint_left.mpr fun u hu htu =>
    move u htu ((h.depthSupport_iff he).mp hu))
  have g := h.wsp_upper he ok ht cov hs n
  have ma := h.mem n ok.width.2.1
  rw [h.spec.wsp_smul x z ma, h.action n ok.width.2.1, sup_comm]
  rw [gap_eq, h.spec.wsp_rank x ma, h.rank ok.width.2.1.le] at g
  apply eq_of_le_of_rk_ge le_top
  have e' : rk (⊤ : (t.T w).Cut) = (t.T w).rank := Sb.rk_top _
  rw [e']
  linarith

theorem escape [B.Valid] [SingleLevelActionAPI] [RectangleTheory] [HavePointCore]
    (sp : Spark B.R) {ι : Type} [Finite ι] (U : ι → Set (TimeGroup G))
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) (h1 : ∀ i, 1 ∉ U i)
    (move : ∀ x ∈ K, ∃ i, ∀ z ∈ U i, z • x ≠ x)
    (sep : TopologicalSpace.IsSeparable K)
    (seq : ℕ → m.Pt) (mem : ∀ n, seq n ∈ K)
    (esc : Tendsto (fun n => (seq n).toPoint) atTop (𝓝 (Point.generic _))) :
    ∃ x, x ∉ K := by
  obtain ⟨D,f⟩ := h.fill (isRoof_spot 1)
  obtain ⟨i,hi⟩ := (eventually_all.mpr fun j =>
    spot_move f (ho j) (hne j) (h1 j)).exists
  obtain ⟨k,r,s⟩ := small_rect f i
  obtain ⟨w,hwa,hwp⟩ := ((eventually_gt_atTop ((D i).mass + (D i).mass)).and
    (eventually_gt_atTop (D k).mass)).exists
  have a : Good l w (D i) := ⟨h.prep.smooth (f.good i), by linarith [f.mass_pos i]⟩
  have p : Good l w (D k) := ⟨h.prep.smooth (f.good k), hwp⟩
  have n := h.neutral a.hw
  have ma := h.mem n a.lt
  have mp := h.mem n p.lt
  have mono := h.packet.anti (P₀ := .tape) a.hw s
  have inc (x : m.Pt) := h.spec.wsp_mono x ma mp mono
  have cross (x) (hx : x ∈ K) :
      ∃ y, m.D.wsp x (X := n.inN) (l.kernel w (D i)) ⊔ m.D.wsp y (l.kernel w (D i)) = ⊤ := by
    obtain ⟨j,e⟩ := move x hx
    obtain ⟨z,u,ht,hc,hs⟩ := hi j
    exact ⟨_, h.split K hit hx (f.good _) ht hc (fun v hv => e v (hs hv)) hwa n⟩
  have d := mul_pos (f.mass_pos k) (pow_pos (mul_pos h.mult_pos (f.mass_pos k)) 2)
  refine peak_escape h.spec.toWspLaws sp K sep seq mem esc ma (h.rat a) mp (h.rat p) ?_ d ?_
  · rintro x hx
    obtain ⟨y,e⟩ := cross x hx
    exact ⟨y, top_unique (e.ge.trans (sup_le_sup le_rfl (inc y)))⟩
  · rintro x hx
    obtain ⟨_,_,e⟩ := hit x hx
    obtain ⟨y,g⟩ := cross x hx
    exact h.cost_rect p a p r n _ x e ⟨y, top_unique (g.ge.trans (sup_le_sup (inc x) le_rfl))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
