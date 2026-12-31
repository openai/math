module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Bound
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Automatic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber

@[expose] public section
noncomputable section

/-! # Graph order discovery and detection -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display CategoryTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test}

/-- Every order locus admits a joint kernel test on T. -/
def Cuts (M : Marks X D) (T : D.Test) : Prop :=
  ∀ a, ∃ S, ∃ f : S ⟶ T, (⊥ : Ideal _).comap (coeff (baseMap f)) = (M.ord a).on T


theorem Chart.patch_le_iff (c : M.Chart T) {U V : D.Patch} :
    U ≤ V ↔ U.on T ≤ V.on T := by
  refine ⟨fun h => h T, fun h Y => ?_⟩
  obtain ⟨f⟩ := c.reach Y
  rw [← U.map f, ← V.map f]
  exact fun _ hh => h hh

theorem Cuts.test (cu : M.Cuts T) (a) :
    ∃ S, ∃ f : S ⟶ T, (⊥ : Ideal _).comap (coeff (baseMap f)) = (M.ord a).on T ∧
      (M.ord a).on S = ⊥ := by
  obtain ⟨S,f,e⟩ := cu a
  refine ⟨S,f,e,le_bot_iff.mp ?_⟩
  rw [← (M.ord a).map f]
  exact Ideal.map_le_iff_le_comap.mpr e.ge

set_option backward.isDefEq.respectTransparency.types false in
theorem Cuts.detects [T2Space X]
    (cu : M.Cuts T) (c : M.Chart T)
    {p} (hp : M.Read T p) (cl : M.Classifies) :
    M.Detects where
  toClassifies := cl
  via_points {b I} h := c.le_iff.mpr fun f hf => hp.mem.mpr fun x hx => by
    simpa only [Pattern.single_apply] using!
      hp.mem.mp (h x hx T hf) x (Set.mem_singleton x)
  detects {b I} h := by
    obtain ⟨S,f,e,z⟩ := cu.test b
    rw [c.le_iff, ← e]
    exact Ideal.map_le_iff_le_comap.mp ((I.map f).le.trans (h S z).le)
  largest_open {U s} h := c.patch_le_iff.mpr fun P hP => (mem_affD _ _).mpr fun n => by
    obtain ⟨x,hx,px⟩ := (cl.toLaw.native T).exists_singleton P.2 n
    obtain ⟨S,f,e,z⟩ := cu.test (.baseOn {x})
    let r := (coeff (baseMap f)).toRingHom
    have w : P ∈ closure (Set.range (PrimeSpectrum.comap r)) := by
      rw [PrimeSpectrum.closure_range_comap]
      exact e.le.trans px
    obtain ⟨_, q, Q, rfl⟩ := (mem_closure_iff.mp w) _ (U.on T).isOpen hP
    have q' : Q ∈ preimage (baseMap f) (U.on T) := q
    rw [U.map, h x hx S z] at q'
    exact q'

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k}

/-- Any ideal cuts out a test of the stack. -/
theorem has_cut [IsPrest D] (T : D.Test) (I : Ideal T.base.unop) :
    ∃ S, ∃ f : S ⟶ T, (⊥ : Ideal _).comap (coeff (baseMap f)) = I := by
  let R := CommAlgCat.of k (T.base.unop ⧸ I)
  let q : Opposite.op R ⟶ T.base := (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)).op
  obtain ⟨_, f, _, e⟩ := IsPrest.hasLift T q
  refine ⟨_,f,?_⟩
  rw [e]
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

theorem cuts [IsPrest D] {X : Type} [TopologicalSpace X] (M : Marks X D) (T : D.Test) :
    M.Cuts T := fun _ => has_cut _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

/-- In a clustered context every fiber test is allowed. -/
theorem board_cut (res sep) {c : Context G.Z} (hc : ∀ i j, c.part.r i j)
    (I : Ideal (g.Chart c)) :
    ∃ S, ∃ f : S ⟶ g.board res sep c, (⊥ : Ideal _).comap (coeff (baseMap f)) = I := by
  obtain ⟨X,f,e⟩ := has_cut (g.origin c) I
  refine ⟨(g.curve res).home sep X (g.good_close res hc X),
    (g.curve res).homeMap (hb := g.good_chart res c) f,?_⟩
  rw [Frame.baseMap_homeMap]
  exact e

theorem board_cut_plan (res sep) {c d : Context G.Z} (hc : ∀ i j, c.part.r i j)
    {u : c ⟶ d} (r : g.Plan u) (I : Ideal (g.Chart c)) :
    ∃ S, ∃ f : S ⟶ g.board res sep d, (⊥ : Ideal _).comap (coeff (baseMap f)) =
      I.comap (g.map r) := by
  obtain ⟨_,f,e⟩ := g.board_cut res sep hc I
  refine ⟨_,((g.curve res).sub sep u).map f ≫ g.boardSub r,?_⟩
  rw [baseMap_comp, DisplayMap.base_map, ← g.coeff_boardSub (res := res) (sep := sep), ← e]
  rfl

variable {g} {A : Arena G} {s : Scores A g.R}

theorem line_cuts (res sep) :
    (g.line res s sep).Cuts (g.board res sep (free G.Z 1)) :=
  fun _ => g.board_cut res sep (fun i j => show (i : Fin 1) = j from Subsingleton.elim ..) _

theorem CurveRules.plane_cuts [g.GraphRules] [ContinuousConstSMul G.Z G.Pt]
    (z : g.CurveRules s) (res sep) :
    (g.plane res sep).Cuts (g.board res sep (free G.Z 2)) := by
  intro a
  let u : two G.Z ⊤ ⟶ two G.Z ⊥ := loosen _
  have keep := GraphRules.keep (u := u) (fun _ _ => loosen_act _) (g.plan u)
  rw [z.plane_board, ← keep.comap a]
  exact g.board_cut_plan res sep (fun _ _ => trivial) (g.plan u) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites TopologicalSpace Filter Topology
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test}
variable {p : DepthProbe X T.base.unop} (hp : M.Read T p) {I : D.Eqn}
include hp

theorem lower_le_low (I x) : M.lower I x ≤ p.low x (I.on T) := by
  have n := hp.toLaw.low_nonneg x (I.on T)
  rw [← EReal.coe_toENNReal n, EReal.coe_ennreal_le_coe_ennreal_iff, M.lower_le_iff]
  intro a _ i
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal n,
    EReal.coe_ennreal_ofReal, max_eq_left (a.nonneg _), ← hp.tight]
  exact p.antitone x (i T)


variable [LocallyCompactSpace X] [T2Space X]

theorem le_lower_of_eventually (c : M.Chart T) {x} {t : ℝ}
    (e : ∀ᶠ y in 𝓝 x, t ≤ p.low y (I.on T)) :
    (t : EReal) ≤ M.lower I x := by
  by_contra! n
  obtain ⟨r,nr,rt⟩ := EReal.exists_between_coe_real n
  have r0 : 0 ≤ r :=
    EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans nr.le)
  obtain ⟨a,f,g⟩ := (Pattern.single x ⟨r,r0⟩).exists_envelope_under
    (fun y v => v < t ∧ ∀ᶠ z in 𝓝 y, t ≤ p.low z (I.on T))
    (fun _ _ _ _ l h => ⟨l.trans_lt h.1,h.2⟩) (by
      rintro _ rfl
      obtain ⟨u,ru,ut⟩ := exists_between (EReal.coe_lt_coe_iff.mp rt)
      exact ⟨u, by erw [Pattern.single_apply]; exact ru,
        e.eventually_nhds.mono fun _ h => ⟨ut,h⟩⟩)
  have i : I ≤ M.ord a := c.le_iff.mpr fun j hj => hp.mem.mpr fun y hy =>
    ⟨t,(g _ hy).1,(g _ hy).2.mono fun _ h => h.trans (p.low_le _ hj)⟩
  have m := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (M.le_lower f.cutoff.continuous i x)
  rw [EReal.coe_ennreal_ofReal,max_eq_left (a.nonneg _)] at m
  have rx := f.margin x (Set.mem_singleton x)
  erw [Pattern.single_apply] at rx
  exact nr.not_ge ((EReal.coe_lt_coe rx).le.trans m)

/-- Agreement of `lower` with the RHS of `fc:topos:lower`: greatest lsc minorant. -/
theorem le_lower_iff_low (c : M.Chart T) {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) :
    (∀ x, f x ≤ M.lower I x) ↔ ∀ x, f x ≤ p.low x (I.on T) := by
  rw [show (∀ x, f x ≤ M.lower I x) ↔ ∀ x, (f x : EReal) ≤ M.lower I x by simp]
  refine ⟨fun h x => (h x).trans (lower_le_low hp _ _), fun h x => ?_⟩
  by_contra! n
  obtain ⟨r,nr,rx⟩ := EReal.exists_between_coe_real n
  have r0 := (EReal.coe_ennreal_nonneg _).trans nr.le
  refine nr.not_ge (le_lower_of_eventually hp c ?_)
  rw [← EReal.coe_toENNReal r0] at rx ⊢
  exact (hf x _ (EReal.coe_ennreal_lt_coe_ennreal_iff.mp rx)).mono fun y hy =>
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hy.le).trans (h y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

variable {X R S : Type} [CommRing R] [CommRing S]
variable {p : DepthProbe X S}

theorem Law.le_low_map {H : Type*} [FunLike H R S] [RingHomClass H R S]
    (h : p.Law) (f : H) (I : Ideal R) (x t) :
    t ≤ p.low x (I.map f) ↔ ∀ i ∈ I, t ≤ p.ν x (f i) := by
  rw [le_low]
  refine ⟨fun e i hi => e _ (Ideal.mem_map_of_mem _ hi), fun e => ?_⟩
  let J : Ideal S :=
    { carrier := {s | t ≤ p.ν x s}
      add_mem' := fun i j => (le_min i j).trans (h.add ..)
      zero_mem' := (h.zero _).ge.trans' le_top
      smul_mem' := fun s _ i =>
        (i.trans (le_add_of_nonneg_left (h.nonneg ..))).trans (h.mul ..) }
  have j : I.map f ≤ J := Ideal.map_le_iff_le_comap.mpr fun _ hi => e _ hi
  exact fun _ hi => j hi

end OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

open Sites Context Ground Filter Topology
open scoped ENNReal

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}
variable [G.Top] [A.Top] [G.Places] [s.Play g.model] [s.Gates g.model]

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

variable (z : g.CurveRules s) (h : g.OperatorRules s) {res sep : Bool}
variable {I : ((g.curve res).twoStage sep).Eqn}
local notation "T" => g.board res sep C₂
local notation "M" => g.line res s sep
local notation "rd" => Calibration.read M 1

include z h

theorem read_le {i} (hi : i ∈ I.on T) (u v x) :
    rd I u v x ≤ g.depth x (g.read₂ u v i) := by
  let r := g.plan (pairDiag u v)
  rw [Calibration.read_one, ← h.depth_diag r]
  refine (Marks.lower_le_low (z.line_probed h res sep).read _ _).trans
    (DepthProbe.low_le _ _ (f:=g.map r i) ?_)
  rw [Frame.restrictDiag,g.restrict_sub_on I r]
  exact Ideal.mem_map_of_mem _ hi

theorem le_read {f : G.Pt → ℝ≥0∞} (hf : LowerSemicontinuous f) {u v}
    (t : ∀ i ∈ I.on T, ∀ x, f x ≤ g.depth x (g.read₂ u v i)) :
    ∀ x, f x ≤ rd I u v x := by
  let r := g.plan (pairDiag u v)
  have hp := (z.line_probed h res sep).read
  simp only [Calibration.read_one]
  refine (Marks.le_lower_iff_low hp (z.line_chart ..) hf).mpr fun x => ?_
  rw [Frame.restrictDiag,g.restrict_sub_on I r,hp.le_low_map]
  exact fun i hi => (t i hi x).trans (h.depth_diag r i x).ge

variable {b : Pattern G.Z} {β : Ultrafilter Nat.Primes}

theorem tests_of_passes (t : g.HasHorizon) (good : GoodBeta β)
    (cb : Continuous b)
    (p : Calibration.Passes M β 1 I b) {i} (hi : i ∈ I.on T) :
    G.Tests g.depth b (g.op₂ i) := by
  obtain ⟨γ,e,d⟩ := t β good
  have ge : γ.toFilter ≤ comap Far.prime β := by
    rw [← e]
    exact le_comap_map
  have cutoff := Pattern.isCutoff_cutoff _ cb b.nonneg
    (b.isCompact.closure_of_subset b.support_subset)
  refine Tests.mono ((d.criterion i cutoff).mpr ?_) (fun _ => le_rfl)
  intro a
  by_contra! n
  obtain ⟨r,nr,ra⟩ := EReal.exists_between_coe_real n
  refine nr.not_ge (ge_of_tendsto (tendsto_farProbe a i) ?_)
  filter_upwards [(p a r (EReal.coe_lt_coe_iff.mp ra)).filter_mono ge] with f hf
  rw [Far.le_div]
  have q := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hf).trans (z.read_le h hi ..)
  rw [EReal.coe_ennreal_ofReal] at q
  exact (EReal.coe_le_coe (le_max_left ..)).trans q



variable [G.IntersectionRules]

theorem contact (cb : Continuous b)
    (test : ∀ i ∈ I.on T, G.Tests g.depth b (g.op₂ i)) (u v) :
    ∀ x, G.D b u v x ≤ rd I u v x :=
  z.le_read h (IntersectionRules.lower u v cb) fun _ hi => (test _ hi u v).depth

variable [G.CalibrationRules]

theorem passes_of_tests (good : GoodBeta β) (cb : Continuous b)
    (test : ∀ i ∈ I.on T, G.Tests g.depth b (g.op₂ i)) :
    Calibration.Passes M β 1 I b := by
  intro a r ra
  have ct := (Far.tendsto_contact cb a).mono_left (comap_mono good.1)
  filter_upwards [ct.eventually (lt_mem_nhds (EReal.coe_lt_coe ra))] with f hf
  refine le_trans ?_ (z.contact h cb test ..)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
  rcases le_total 0 (f.duration a * r) with w|w
  · rw [max_eq_left w]; exact Far.le_div.mp hf.le
  · rw [max_eq_right w, EReal.coe_zero]; exact EReal.coe_ennreal_nonneg _

/-- `fc:topos:horizon`. -/
theorem passes_iff (t : g.HasHorizon) (good : GoodBeta β) (cb : Continuous b) :
    Calibration.Passes M β 1 I b ↔ ∀ i ∈ I.on T, G.Tests g.depth b (g.op₂ i) :=
  ⟨fun p _ hi => z.tests_of_passes h t good cb p hi, z.passes_of_tests h good cb⟩

theorem probe [g.GraphRules] (t : g.HasHorizon) (good : GoodBeta β) :
    Calibration.ProbeLaw M (g.plane res sep) β where
  pass cb := z.passes_of_tests h good cb (by
    rw [z.plane_board]
    intro i hi
    obtain ⟨a,e,p⟩ := GraphRules.mem_iff.mp hi
    exact p.mono e.le.2)
  contact cb p := z.contact h cb ((z.passes_iff h t good cb).mp p)
  bound e p := (z.plane_chart res sep).le_iff.mpr (by
    rw [z.plane_board]
    exact fun _ hi => g.mem_graphIdeal ⟨_,e,
      z.tests_of_passes h t good e.cutoff.continuous p hi⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites TopologicalSpace

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} [IsSite D]

theorem Regular.auto (r : M.Regular T) : M.Auto T :=
  fun _ _ i => i.generatedAt_frac (r.hasDense _)

theorem detects [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    {p} (hp : M.Probed T p) (cu : M.Cuts T) (law : M.Law) (c : M.Chart T) :
    M.Detects :=
  cu.detects c hp.read ((hp.positive law c).classifies c.regular.auto)

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Ground

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}
variable [s.Play g.model]

section
variable [G.Top] [A.Top] [s.Gates g.model]

theorem OperatorRules.single_detects (h : g.OperatorRules s) :
    (g.single s).Detects :=
  Marks.detects h.single_probed (Sites.cuts _ _) h.singleRules.single.toLaw h.singleRules.single_chart

theorem CurveRules.line_detects (z : g.CurveRules s) (h : g.OperatorRules s) (res sep) :
    (g.line res s sep).Detects :=
  Marks.detects (z.line_probed h ..) (line_cuts _ _) (z.laws ..).unary.toLaw (z.line_chart ..)

end

variable [g.GraphRules] [G.Places] [G.CalibrationRules]
variable {γ : Ultrafilter G.Far}

theorem OperatorRules.double_detects (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Far.escape G) (e : g.Horizon γ)
    (p) : (g.double p).Detects :=
  Marks.detects (h.double_probed esc e p) (Sites.cuts _ _) (g.double_fracs p).toLaw
    (g.double_chart p)

theorem CurveRules.plane_detects [ContinuousConstSMul G.Z G.Pt]
    (z : g.CurveRules s) (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Far.escape G) (e : g.Horizon γ)
    (res sep) : (g.plane res sep).Detects :=
  Marks.detects (z.plane_probed h esc e ..) (z.plane_cuts _ _)
    (z.laws ..).binary.toLaw (z.plane_chart ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
