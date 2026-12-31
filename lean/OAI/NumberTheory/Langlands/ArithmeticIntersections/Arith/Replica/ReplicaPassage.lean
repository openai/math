module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica.ReplicaUI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica.ReplicaExtract
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.After
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Filling by ultralimit return

Composing passage with varying returns gives a family of passages that
eventually fix any given replica. Thus the family of passage images of
the prepared sequence eventually satisfies each lower/upper comparison.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica

open scoped Ac Topology
open Filter

variable {R : Arith} {U : UFrame ℕ}

private def lands (p : Passage U (fun _ => R) R) (f : ℕ → Replica R)
    (k : Replica R) : Prop :=
  ∃ (X : R.Bundle)
    (s : Bridge p (fun i => (f i).source) X)
    (t : Bridge p (fun i => (f i).target) k.target),
    (s.mor t (fun i => (f i).sub.incl)).range = k.sub
variable {p : Passage U (fun _ => R) R} {f g : ℕ → Replica R} {k l : Replica R}

private lemma lands.below (a : lands p f k) (b : lands p g l)
    (h : ∀ᶠ i in U.f, (f i).Below (g i)) : k.Below l := by
  classical
  rcases a with ⟨X,s,t,e⟩
  rcases b with ⟨Y,u,v,e'⟩
  let F i := (f i).sub.incl
  let G i := (g i).sub.incl
  let H i := if w : (f i).Below (g i) then (cross.mp w).choose else 0
  have q := (v.tensor s).mor_seq (u.tensor t) (v.tensor t) H
    (fun i => G i ⊗ₐ aid (f i).target.obj)
  have eqn : (v.tensor s).mor (v.tensor t) (fun i => H i ≫ₐ G i ⊗ₐ aid _) =
      (v.tensor s).mor (v.tensor t) (fun i => aid _ ⊗ₐ F i) := by
    apply Bridge.mor_congr
    filter_upwards [h] with i w
    simp only [H,dite_eq_left w]
    exact (cross.mp w).choose_spec
  rw [eqn, Bridge.mor_tMap, Bridge.mor_tMap, Bridge.mor_aid, Bridge.mor_aid] at q
  rw [cylinder', Sb.top_tensor, Sb.tensor_top, ← e, ← e',
    (R.exact_left _).sub_range, (R.exact_right _).sub_range]
  exact (congrArg Mor.range q).le.trans (Mor.range_seq_le _ _)
private lemma lands.ok [Compatible R] {m} (a : lands p f k) (h : Ready f m)
    (hu : U.f ≤ atTop) : k.Good ∧ k.mass = m ∧ k.target.Neutral := by
  obtain ⟨X,s,t,e⟩ := a
  have r : k.target.rank = 1 := tendsto_nhds_unique t.tendsto_rank
    (tendsto_const_nhds.congr' ((h.rank.filter_mono hu).mono (fun _ e => e.symm)))
  have z : X.rank = 1 := by
    refine tendsto_nhds_unique s.tendsto_rank (tendsto_const_nhds.congr' ?_)
    filter_upwards [h.good.filter_mono hu,h.rank.filter_mono hu] with i ok q
    exact ((source_rank ok.2).trans q).symm
  let a := s.mor t (fun i => (f i).sub.incl)
  have ha : a.Monic := s.mor_monic t (.of_forall fun _ => Sb.incl_monic _)
  let i : IsoA X.obj k.sub.obj := ha.iso k.sub.incl_monic (e.trans k.sub.range_incl.symm)
  have rk := R.rk_exact k.sub.short
  rw [← k.target.rank_eq_rk, r, ← R.rk_iso i, ← X.rank_eq_rk, z] at rk
  refine ⟨⟨by rw [r]; exact one_pos,R.rk_eq_zero.mp (show R.rk k.sub.quot = 0 by linarith)⟩,
    ?_, k.target.neutral_iff_dAbs.mpr
      (tendsto_nhds_unique (t.tendsto_dAbs tendsto_const_nhds) (h.small.mono_left hu))⟩
  have d : k.target.deg - X.deg = m := by
    refine tendsto_nhds_unique (t.tendsto_deg.sub s.tendsto_deg)
      ((h.mass.mono_left hu).congr' ?_)
    filter_upwards [h.rank.filter_mono hu] with j w
    rw [mass,w,div_one]
    exact (eq_sub_iff_add_eq'.mpr (R.deg_exact (f j).sub.short).symm)
  rw [mass,r,div_one,← d, Bundle.deg, Bundle.deg, R.deg_iso i]
  exact eq_sub_iff_add_eq'.mpr (R.deg_exact k.sub.short).symm

private lemma Ready.lands [Compatible R] [DeviationAPI]
    {m} (h : Ready f m) (p : Passage U (fun _ => R) R)
    (hu : U.f ≤ atTop) : ∃ k, lands p f k := by
  let s := p.bridge (h.ui hu).2
  let t := p.bridge (h.ui hu).1
  exact ⟨⟨_,(s.mor t fun n => (f n).sub.incl).range⟩,_,s,t,rfl⟩
/-- Eventually, the return fixes any given bound. -/
private lemma fixed {S : Arith} {p : Passage U (fun _ => R) S} {m : Map R S} {θ}
    (d : Diagonal p m) (b : ReturnFilter m θ) (reg : R.Reg) (g : Replica R) :
    ∀ᶠ r in b.l, lands (p.after r.toMap r.strong reg) (fun _ => g) g := by
  filter_upwards [b.isoC g.source.obj,b.isoC g.target.obj,b.naturalC g.sub.incl] with r e f k
  let s := (d.bridge g.source).after _ r.strong reg
  let t := (d.bridge g.target).after _ r.strong reg
  refine ⟨g.source,s.via e.iso,t.via f.iso,?_⟩
  rw [Bridge.via_mor]
  erw [Bridge.after_mor,d.mor]
  change (e.iso.inv ≫ₐ r.c.map (m.c.map g.sub.incl) ≫ₐ r.backC _).range = _
  rw [k, ← Mor.seq_assoc]
  change ((e.iso.inv ≫ₐ e.iso.hom) ≫ₐ _).range = _
  rw [IsoA.inv_hom, Mor.aid_seq, Sb.range_incl]
theorem fill [LimitsAPI] [DiagonalAPI] [DeviationAPI] [DescentAPI]
    (scope : R.DescentScope) : R.FillsReplicas := by
  obtain ⟨_,ec⟩ := scope.1
  obtain ⟨v,_⟩ := scope.2.1
  let := ec.full
  let := DescentAPI.scales scope
  intro f c m good mass tight sharp
  obtain ⟨k,hk,_,lo⟩ := sharp 1 one_pos
  obtain ⟨g,hg,hfg⟩ := normalize (v 0) scope.2.2 f c m good mass tight k hk lo
  obtain ⟨_,_,_,a,_,d,b,_,_,_,_,h⟩ := ec.exists_loop UFrame.omega
  have reg := a.pass.reg_src 0
  have hu := UFrame.omega_le_atTop
  choose l hl using fun r => hg.lands (a.pass.after (Return.toMap r) r.strong reg) hu
  refine filling (DescentAPI.forms scope) b.l l f m
    (Eventually.of_forall fun r => (hl r).ok hg hu) ?_ ?_ sharp
  · intro j e
    filter_upwards [fixed d b reg j] with r hr
    refine hr.below (hl r) ?_
    filter_upwards [hfg.filter_mono hu,e.filter_mono hu] with i w z
    exact w.above z
  · intro j e
    filter_upwards [fixed d b reg j] with r hr
    refine (hl r).below hr ?_
    filter_upwards [hfg.filter_mono hu,e.filter_mono hu] with i w z
    exact w.below z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
