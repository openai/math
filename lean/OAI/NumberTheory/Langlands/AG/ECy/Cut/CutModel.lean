module

public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Étale-cycle cut: ordinary model rule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.ECy.Cut

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {U : Space k}
section definitions
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

variable [ChowBM k]

/-- Ordinary QP model of section data. -/
structure Model {L : QC U} (s : L.Sec) where
  space : Space k
  qp : QP space
  good : Good space
  proj : U ⟶ space
  pe : PerfectEquiv p proj
  E : QC space
  line : E.HasRank 1
  sec : E.Sec
  iso : (QC.pull proj).obj E ≅ L
  agrees : (sec.pull proj).map iso.hom = s

def Coverage (k : Type) [Field k] [ChowBM k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [PerfectRing k p] : Prop :=
  ∀ {U : Space k}, PerfectQP U → ∀ {L : QC U}, L.HasRank 1 → ∀ s : L.Sec, Nonempty (Model p s)

variable {p} {L : QC U} {s : L.Sec}

attribute [instance] Model.good Model.qp

/-- The zero comparison needed by a receipt. -/
structure Roof (D : Model p s) {V : Space k} (g : V ⟶ U) where
  Z : Space k
  pqp : PerfectQP Z
  i : Z ⟶ V
  q : Z ⟶ D.sec.zeros.space
  closed : ClosedImm i
  range : Set.range (ptMap (i ≫ g)) = s.zeroSet
  square : q ≫ D.sec.zeros.ι = (i ≫ g) ≫ D.proj
  pe : PerfectEquiv p q

variable [Biv (Space k)] [Orientation k]

/-- Cut output `y` on V, computed on the ordinary model D. -/
structure Receipt (D : Model p s) {V : Space k} (g : V ⟶ U) (x : CH U) (y : CH V) : Prop where
  qp : QP D.sec.zeros.space
  closed : ClosedImm D.sec.zeros.ι
  has : Nonempty (Roof D g)
  value (r : Roof D g) :
    Function.Bijective (BM.push r.q) ∧
    ∃ z : CH r.Z, BM.push r.q z = (euler D.sec).eval (BM.push D.proj x) ∧ BM.push r.i z = y

variable [ChartChow k]

/-- Ordinary model formula for a cycle cut, via receipts on chart pullbacks. -/
def Counted (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] {X Y : Space k}
    {L : QC X} (s : L.Sec) (f : Y ⟶ X) {n m : ℤ} (x : ECy X n) (y : ECy Y m) : Prop :=
  ∀ ⦃U V : Space k⦄ ⦃u : U ⟶ X⦄ ⦃v : V ⟶ Y⦄ ⦃g : V ⟶ U⦄,
    PQPChart u → IsPullback v g f u →
      PQPChart v ∧ ClosedImm g ∧
      Nonempty (Model p (s.pull u)) ∧
      ∀ D : Model p (s.pull u), Receipt D g (eval u x) (eval v y)

/-- The ordinary chart formulas characterize the cut cycle. -/
def Correct (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] : Prop :=
  ∀ {X Y : Space k}, Charted X → Charted Y → ∀ {L : QC X}, L.HasRank 1 →
  ∀ (s : L.Sec) (f : Y ⟶ X), ClosedImm f → s.zeroSet ⊆ Set.range (ptMap f) →
  ∀ {n m : ℤ}, n = m + 1 → DimLE Y m → ∀ (x : ECy X n) (y : ECy Y m),
    y = cap (eulerAt s f) m x ↔ Counted p s f x y

end definitions

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

-- also used in ChartBuild.Permanence
omit [PerfectRing k p] in
private lemma perfect_reduced (A : CommAlgCat.{0} k) [PerfectRing A p] : IsReduced A where
  eq_zero x := by
    rintro ⟨n, hn⟩
    have hp := (Fact.out : p.Prime).one_lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n hp
    have h : x ^ p ^ m = 0 := pow_eq_zero_of_le hm.le hn
    clear hm
    induction m with
    | zero => simpa using h
    | succ m ih =>
      apply ih
      apply (pfrobEquiv A p).injective
      rw [map_zero]
      rw [pow_succ, pow_mul] at h
      exact h

variable {p} [ChowBM k] {L : QC U} {s : L.Sec}

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private lemma Model.zero (D : Model p s) :
    s.zeroSet = ptMap D.proj ⁻¹' D.sec.zeroSet :=
  (congrArg _ D.agrees.symm).trans <| by rw [QC.Sec.zeroSet_iso, QC.Sec.zeroSet_pull]

omit [PerfectRing k p] in
private lemma model_roof [ChartedAPI k] (hu : PerfectQP U) (h : L.HasRank 1)
    {V : Space k} {g : V ⟶ U} (hg : ClosedImm g)
    (hs : s.zeroSet ⊆ Set.range (ptMap g)) (D : Model p s)
    (hc : ClosedImm D.sec.zeros.ι) : Nonempty (Roof D g) := by
  have hc' := s.isClosed_zeroSet h.isBundle
  let Z := U.red s.zeroSet
  have hz := reduced_red s.zeroSet
  obtain ⟨i, hi⟩ := hg.exists_lift hz Z.ι ((range_red _).le.trans hs)
  obtain ⟨q, hq⟩ := hc.exists_lift hz (Z.ι ≫ D.proj) (by
    rw [ptMap_comp', Set.range_comp, range_red, D.zero]; exact Set.image_preimage_subset _ _)
  have hi' : ClosedImm (i ≫ g) := hi.symm ▸ hu.charted.red_closed hc'
  refine ⟨⟨_, hu.red hc'.isLocallyClosed, i, q, hi'.of_comp hg.affine.separated,
    hi ▸ range_red _, hi ▸ hq, ?_⟩⟩
  intro A _
  have E (z : Z.space A) : D.sec.zeros.ι.app (q.app z) = D.proj.app (Z.ι.app z) :=
    congrArg (fun f => f.app z) hq
  constructor
  · intro a b hab
    apply app_injective Z.ι
    apply (D.pe A).1
    rw [← E, ← E, hab]
  · intro y
    obtain ⟨x, hx⟩ := (D.pe A).2 (D.sec.zeros.ι.app y)
    have := perfect_reduced p A
    have xz : Z.mem x := by
      apply (mem_red_iff x).mpr
      intro a
      rw [D.zero]
      rw [Set.mem_preimage, ptMap_point]
      rw [hx]
      exact ⟨point y a, ptMap_point ..⟩
    refine ⟨⟨x, xz⟩, app_injective D.sec.zeros.ι ((E _).trans hx)⟩

variable [Biv (Space k)] [Orientation k]
    [CycleAPI k] [CarrierAPI k] [FlatAPI k] [TotalChowAPI k]

private lemma zero_euler (h : L.HasRank 1) (hc : ClosedImm s.zeros.ι) :
    eulerAt s s.zeros.ι = euler s := by
  have K := CarrierAPI.carries hc
  apply K.post_injective
  exact (eulerAt_map h s K Set.Subset.rfl).trans (eulerOn_of _ Set.Subset.rfl)

variable [ChowModelAPI k]

/-- Pushing evaluated Euler cut along a refinement of carriers. -/
private lemma value_larger [Good U] (h : L.HasRank 1)
    {W Z : Space k} {g : W ⟶ U} {i : Z ⟶ U}
    (cg : ClosedImm g) (ci : ClosedImm i) (hz : s.zeroSet ⊆ Set.range (ptMap i))
    (u : Z ⟶ W) (r : u ≫ g = i) (x : CH U) :
    (eulerAt s g).eval x = BM.push u ((eulerAt s i).eval x) := by
  have hz' : s.zeroSet ⊆ Set.range (ptMap g) :=
    hz.trans (by rw [← r, ptMap_comp']; exact Set.range_comp_subset_range _ _)
  have cu : ClosedImm (u ≫ g) := by rwa [r]
  rw [← eulerAt_post h s (CarrierAPI.carries ci) hz (CarrierAPI.carries cg) hz' u r]
  exact Op.post_eval _ (cu.of_comp cg.affine.separated).bproper cg.bproper.rep _

variable [EulerOnAPI k]
private lemma value_model [Good U] (h : L.HasRank 1)
    (D : Model p s) (hc : ClosedImm D.sec.zeros.ι) [QP D.sec.zeros.space]
    {Z : Space k} [Good Z] {i : Z ⟶ U} (ci : ClosedImm i)
    (hz : s.zeroSet ⊆ Set.range (ptMap i)) {q : Z ⟶ D.sec.zeros.space}
    (r : q ≫ D.sec.zeros.ι = i ≫ D.proj)
    {T : Space k} {m : T ⟶ D.sec.zeros.space} {g : T ⟶ U}
    (sq : IsPullback m g D.sec.zeros.ι D.proj)
    (x : CH U) :
    (euler D.sec).eval (BM.push D.proj x) = BM.push q ((eulerAt s i).eval x) := by
  have hp := (bequiv_of_model D.pe).proper
  have cg : ClosedImm g := hc.base sq
  have ct := hp.base sq.flip
  let a : Z ⟶ T := sq.lift q i r
  have ca : ClosedImm (a ≫ g) := by rwa [sq.lift_snd q i r]
  have hh := ca.of_comp cg.affine.separated
  have : Good T := cg.bproper.rep.source
  have ch : (D.sec.pull D.proj).zeroSet ⊆ Set.range (ptMap i) := by
    rwa [QC.Sec.zeroSet_pull, ← D.zero]
  rw [← zero_euler D.line hc]
  refine (Op.natural _ sq (.id_horiz _) hp (Category.comp_id _) (Category.comp_id _) sq.w x).trans ?_
  rw [← Op.base_eval, eulerAt_base D.line D.sec (CarrierAPI.carries hc) Set.Subset.rfl,
    value_larger (D.line.pull _) cg ci ch a (sq.lift_snd ..),
    ← BMLaws.push_comp hh.bproper ct, sq.lift_fst,
    ← eulerAt_iso (D.line.pull _) h _ (CarrierAPI.carries ci) ch D.iso, D.agrees]

variable [ChartChow k] [ECyAPI k] [ChartDimAPI k]

def ZerosOK (k : Type) [Field k] : Prop :=
  ∀ {U : Space k} [QP U] {L : QC U}, L.HasRank 1 → ∀ s : L.Sec,
    QP s.zeros.space ∧ ClosedImm s.zeros.ι

private lemma receipt [Good U] (ok : ZerosOK k) (hu : PerfectQP U) (h : L.HasRank 1)
    (D : Model p s) {V : Space k} {g : V ⟶ U} (hg : ClosedImm g)
    (hz : s.zeroSet ⊆ Set.range (ptMap g)) (x : CH U) :
    Receipt D g x ((eulerAt s g).eval x) := by
  obtain ⟨_, hc⟩ := ok D.line D.sec
  refine ⟨‹_›, hc, model_roof hu h hg hz D hc, fun r => ?_⟩
  have : Good r.Z := r.pqp.chart.good
  refine ⟨(bequiv_of_model r.pe).bijective (.id_horiz _),
    (eulerAt s (r.i ≫ g)).eval x, ?_, ?_⟩
  · exact (value_model h D hc (r.closed.comp hg) r.range.ge r.square
      (pb.isPullback ..) x).symm
  · exact (value_larger h hg (r.closed.comp hg) r.range.ge _ rfl _).symm

lemma correct (ok : ZerosOK k) (cov : Coverage k p) : Correct k p := by
  intro X Y hx hy E h t f hf hz n m e hd x
  have rep := (PQPProper.of_closedImm hy hx hf).rep
  have called : Counted p t f x (cap (eulerAt t f) m x) := by
    intro U V u v g hu sq
    have cg := hf.base sq
    refine ⟨hu.base rep sq, cg, cov hu.domain (h.pull u) _, ?_⟩
    intro D
    have cz := CarrierAPI.carries hf
    have deg : (eulerAt t f).HasDegree (n - m) := by
      rw [show n - m = ((1:ℕ) : ℤ) by omega]
      exact eulerAt_degree h t cz hz
    have := hu.good
    rw [eval_cap hx hy rep hd deg hu sq, ← Op.base_eval,
      eulerAt_base h t cz hz]
    apply receipt ok hu.domain (h.pull u) D cg
    rw [QC.Sec.zeroSet_pull, sq.flip.range_ptMap]
    exact Set.preimage_mono hz
  intro y
  refine ⟨fun he => he.symm ▸ called, fun hy' => ?_⟩
  apply ext_above hx hy rep hd
  intro U V _ u v g hu sq
  obtain ⟨-, -, ⟨D⟩, rc⟩ := called hu sq
  obtain ⟨r⟩ := (rc D).has
  obtain ⟨bij, a, ha, oa⟩ := (rc D).value r
  obtain ⟨-, b, hb, ob⟩ := ((hy' hu sq).2.2.2 D).value r
  rw [← oa, ← ob, bij.1 (hb.trans ha.symm)]

end OAI.NumberTheory.Langlands.AG.ECy.Cut
