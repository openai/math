module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
public import OAI.NumberTheory.Langlands.BraidChart
import OAI.NumberTheory.Langlands.Profile.ContactGeom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth

/-!
# Braid size

Direction of local comparison over continuous profiles:
upper ideal containment bounds any size from above.
Knowing the global degree formula upgrades to equality.
Direction to extend to lsc profiles: approximation by continuous
minorants with separated supports; the smaller braid cost is a
quotient. This avoids extending local inequalities to touching
supports.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Profile Arith _root_.MeasureTheory Filter Set
open scoped NNReal Topology

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape P L}
  {A B C : Profile G}

namespace Tape.Label

structure Toll (l : t.Label G) (m : PrimeMotion P G) : Prop where
  cone {w H A B} : l.BraidOK w H A B → InCone m.intensity (A.interaction B)
  cost {w H A B} : l.BraidOK w H A B →
    R.deg (l.BraidCost w H A B) = t.mult * ∫ z, A.interaction B z ∂m.intensity

structure Weighs (l : t.Label G) (m : PrimeMotion P G) : Prop
    extends l.Mechanic, l.Toll m where
  finite : FiniteOffOne m.intensity
  law : m.IsContactIdeal m.contactIdeal
  speaks : l.Speaks m
  charts : Pleat l.IsChart

namespace Weighs

theorem cover (hs : Disjoint (tsupport A) (tsupport B)) :
    ∃ C : Profile G, C.ContactTest ∧ C.Covers (upper A B) ∧
      ∀ p ∈ upper A B, 1 ≤ C p.1 := by
  have hs' : (1 : TimeGroup G) ∉ Prod.fst '' upper A B := by
    rintro ⟨p,hp,e⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_upper _ _).mp hp
    have k : x.1 = y.1 := inv_mul_eq_one.mp e
    exact disjoint_left.mp hs (A.fst_shadow hx) (k ▸ B.fst_shadow hy)
  have hc := (A.isRoof_upper B).compact
  obtain ⟨b,hb,_,one,_⟩ := ContactTest.exists_bump (hc.image continuous_fst) hs'
    isOpen_univ (subset_univ _)
  obtain ⟨d,hd⟩ := (hc.image continuous_snd).bddAbove
  let c : ℝ≥0 := ⟨max 1 (d+1),zero_le_one.trans (le_max_left ..)⟩
  refine ⟨_,hb.smul c,fun p hp => ?_,fun p hp => ?_⟩
  · rw [Profile.smul_apply,one _ ⟨_,hp,rfl⟩,mul_one]
    have k : p.2 ≤ d := hd ⟨_,hp,rfl⟩
    exact (k.trans_lt (lt_add_one _)).trans_le (le_max_right ..)
  · rw [Profile.smul_apply,one _ ⟨_,hp,rfl⟩,mul_one]
    exact le_max_left ..

theorem contactInteraction (hs : Disjoint (tsupport A) (tsupport B)) :
    ConeTest (A.interaction B) :=
  ⟨A.interaction_nonneg B,A.continuous_interaction₀ B,A.hasCompactSupport_interaction B,
   A.one_notMem_tsupport_interaction B hs⟩

variable {l : t.Label G} {m : PrimeMotion P G} (g : l.Weighs m)
  {w : ℝ} {H : Profile G} {r : R.C → ℝ}
include g

theorem bound (hr : IsTorsionSize r) (ok : l.BraidOK w H A B)
    (hc : C.ContactTest) (cov : C.Covers (upper A B)) :
    r (l.BraidCost w H A B) ≤ t.mult * A.mass * r (m.contactIdeal C).quot := by
  rw [← g.rank ok, ← hr.ideal_act]
  have k := (g.law.tracks _ g.speaks).cap ok hc cov
  obtain ⟨e⟩ := (m.contactIdeal C).quot_act (l.slots.grade w H (H+A)).obj
  have := IsTorsion.of_monic e.hom_monic
  exact hr.le_of_epic (Sb.quotOfLE_epic k)

theorem thin (hr : IsTorsionSize r) (ok : l.BraidOK w H A B)
    (sep : Disjoint (tsupport A) (tsupport B))
    (hc : C.ContactTest) (one : ∀ p ∈ upper A B, 1 ≤ C p.1)
    (ε : ℝ) (he : 0 < ε) (k : ∀ p ∈ upper A B,
      p.2 * A.mass ≤ A.interaction B p.1 + ε / 2 * A.mass) :
    r (l.BraidCost w H A B) ≤ t.mult *
      (r (m.contactIdeal (A.interaction B)).quot + ε * A.mass * r (m.contactIdeal C).quot) := by
  rcases A.mass_nonneg.eq_or_lt with h|h
  · obtain ⟨D,hd,cov,_⟩ := cover sep
    refine (g.bound hr ok hd cov).trans ?_
    rw [← h, mul_zero, mul_zero, zero_mul, zero_mul, add_zero]
    exact mul_nonneg g.tape.mult_pos.le (hr.nonneg _)
  · have hi := contactInteraction sep
    let i : Profile G := ⟨_,.of_continuous hi.continuous hi.compact,hi.nonneg⟩
    let d : ℝ≥0 := ⟨ε * A.mass,mul_nonneg he.le h.le⟩
    let s : ℝ≥0 := ⟨A.mass⁻¹,inv_nonneg.mpr h.le⟩
    have it : i.ContactTest := ⟨hi.continuous,hi.away⟩
    have cov : (s • (i + d • C)).Covers (upper A B) := by
      intro p hp
      change _ < A.mass⁻¹ * (A.interaction B p.1 + ε * A.mass * C p.1)
      rw [lt_inv_mul_iff₀ h, mul_comm A.mass]
      apply (k _ hp).trans_lt
      apply add_lt_add_right
      calc ε / 2 * A.mass < ε * A.mass := by gcongr; exact half_lt_self he
           _ ≤ _ := le_mul_of_one_le_right (mul_nonneg he.le h.le) (one _ hp)
    refine (g.bound hr ok ((it.add (hc.smul d)).smul s) cov).trans_eq ?_
    change _ * r (m.contactIdeal ((s:ℝ) • (A.interaction B + (d:ℝ) • C.toFun))).quot = _
    have i' := hi.cone g.finite
    have c' := hc.asCone.cone g.finite
    have d' := c'.smul d.coe_nonneg
    rw [g.law.size_smul hr (i'.add d') s.coe_nonneg, g.law.add i' d', hr.ideal_mul,
        g.law.size_smul hr c' d.coe_nonneg, mul_assoc, show (s:ℝ) = A.mass⁻¹ from rfl, mul_inv_cancel_left₀ h.ne']
    rfl

variable [LengthComplete R.G]

theorem chart_le (hr : IsTorsionSize r) (ok : l.BraidOK w H A B)
    (sep : Disjoint (tsupport A) (tsupport B))
    (ha : Continuous A) (hb : Continuous B) :
    r (l.BraidCost w H A B) ≤ t.mult * r (m.contactIdeal (A.interaction B)).quot := by
  obtain ⟨C,hc,cov,one⟩ := cover sep
  have sep' (X : Profile G) (xa : X ≤ A) : Disjoint (tsupport X) (tsupport B) :=
    sep.mono_left (closure_mono fun z hz h => hz (le_antisymm ((xa z).trans_eq h) (X.nonneg z)))
  let i := fun X : Profile G => r (m.contactIdeal (X.interaction B)).quot
  let s := r (m.contactIdeal C).quot
  have lim : Tendsto (fun ε => t.mult * (i A + ε * A.mass * s)) (𝓝[>] 0) (𝓝 (t.mult * i A)) := by
    have k : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((k.mul_const A.mass).mul_const s).const_add (i A)).const_mul t.mult
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  refine (g.charts.splits fun _ _ => g.infChart).step g.zeroChart ⟨ok.left.regular, ha⟩ bot_le
    (fun X => r (l.BraidCost w H X B) ≤ t.mult * (i X + ε * X.mass * s)) ?_ fun z _ => ?_
  · obtain ⟨D,hd,dc,_⟩ := cover (sep' _ (show 0 ≤ A from bot_le))
    refine (g.bound hr (ok.down g.zero ok.right bot_le le_rfl) hd dc).trans ?_
    rw [mass_zero,mul_zero,mul_zero,zero_mul,zero_mul,add_zero]
    exact mul_nonneg g.tape.mult_pos.le (hr.nonneg _)
  obtain ⟨U,hU,η,hη,k⟩ := B.thin_pressure hb z (half_pos he)
  refine ⟨_,hU,_,hη,fun X D hx hd _ xd da small bnd base => ?_⟩
  let Y := D - X
  have d : X + Y = D := add_tsub_cancel_of_le xd
  have hy : l.IsChart Y := g.subChart hd hx
  have ya : Y ≤ A := tsub_le_self.trans da
  have dok : l.BraidOK w H (X+Y) B := d.symm ▸ ok.down hd.reg ok.right da le_rfl
  have yok := (g.priorShift dok.sw hx.reg hy.reg).sw
  have xok := ok.down hx.reg ok.right (xd.trans da) le_rfl
  have sub : upper Y B ⊆ upper A B := by
    apply grow_mono _ Subset.rfl
    rw [shadow_adjoint,shadow_adjoint]
    exact image_mono (shadow_mono ya)
  have thin := g.thin hr yok (sep' Y ya) hc (fun p hp => one _ (sub hp)) ε he (k Y small bnd)
  have add : i (X+Y) = i X + i Y := by
    simp only [i,interaction_add_left,g.law.add (g.cone xok) (g.cone yok),hr.ideal_mul]
  rw [← d,g.size_left hr dok hx.reg hy.reg,add,mass_add]
  refine (add_le_add base thin).trans_eq ?_
  dsimp only [i,s]
  ring

omit g [LengthComplete R.G] in
private theorem tendsto_int {a b : ℕ → Profile G}
    (ha : ∀ n, a n ≤ A) (hb : ∀ n, b n ≤ B)
    (la : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (A z)))
    (lb : ∀ z, Tendsto (fun n => b n z) atTop (𝓝 (B z))) (z : TimeGroup G) :
    Tendsto (fun n => (a n).interaction (b n) z) atTop (𝓝 (A.interaction B z)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((a n).integrable_interaction_row (b n) z).aestronglyMeasurable)
    (A.integrable_interaction_row B z) ?_
    (.of_forall fun x => ((la x).mul_const x.scale).mul (lb _))
  intro n
  refine .of_forall fun x => ?_
  rw [norm_mul,norm_mul,norm_apply,norm_apply,Real.norm_of_nonneg x.scale_pos.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (ha n x) x.scale_pos.le) (hb n _)
    ((b n).nonneg _) (mul_nonneg (A.nonneg _) x.scale_pos.le)

omit g [LengthComplete R.G] in
/-- Closed bounds for interaction masses pass from all smaller chart
braids with separated support. -/
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOK.closed
    (ok : l.BraidOK w H A B) (D : Pleat l.IsChart)
    (μ : Measure (TimeGroup G))
    (cone : ∀ {X Y}, l.BraidOK w H X Y → InCone μ (X.interaction Y))
    {S : Set ℝ} (hs : IsClosed S)
    (test : ∀ {X Y}, l.BraidOK w H X Y → X ≤ A → Y ≤ B →
      Disjoint (tsupport X) (tsupport Y) → l.IsChart X → l.IsChart Y →
      t.mult * (∫ z, X.interaction Y z ∂μ) ∈ S) :
    t.mult * (∫ z, A.interaction B z ∂μ) ∈ S := by
  obtain ⟨a,ca,_,ha,sa,la⟩ := D.below (fun _ h => h.cont) A ok.left.lsc
  obtain ⟨b,cb,_,hb,sb,lb⟩ := D.below (fun _ h => h.cont) B ok.right.lsc
  have on (n) := ok.down (ca n).reg (cb n).reg (ha n) (hb n)
  have sep n : Disjoint (tsupport (a n)) (tsupport (b n)) := by
    refine disjoint_left.mpr fun z za zb => ?_
    have az := lt_of_le_of_ne (A.nonneg z) (Ne.symm ((sa n).2 za))
    have bz := lt_of_le_of_ne (B.nonneg z) (Ne.symm ((sb n).2 zb))
    have k : 0 < (A ⊓ B) z := lt_min az bz
    simp [ok.apart] at k
  refine hs.mem_of_tendsto (Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
    (fun n => (cone (on n)).integrable.aestronglyMeasurable) (cone ok).integrable ?_
    (.of_forall (tendsto_int ha hb la lb))))
    (.of_forall fun n => test (on n) (ha n) (hb n) (sep n) (ca n) (cb n))
  intro n
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg ((cone (on n)).nonneg z)]
  exact interaction_mono (ha n) (hb n) z

theorem size_le (hr : IsBoundedSize r) (ok : l.BraidOK w H A B) :
    r (l.BraidCost w H A B) ≤ t.mult * r (m.contactIdeal (A.interaction B)).quot := by
  have := g.torsion ok
  set M := l.BraidCost w H A B
  set y := t.mult * r (m.contactIdeal (A.interaction B)).quot
  suffices R.deg M - y ≤ R.deg M - r M from sub_le_sub_iff_left _ |>.mp this
  change R.deg M ∈ {z | z - y ≤ R.deg M - r M}
  conv => rhs; rw [g.cost ok]
  refine ok.closed g.charts _ g.cone
    (isClosed_le (continuous_id.sub continuous_const) continuous_const) ?_
  intro X Y on ha hb sep ca cb
  rw [← g.cost on]
  obtain ⟨_,e⟩ := g.onto ok on ha hb
  refine le_trans (sub_le_sub_left ?_ _) (hr.compl.le_of_epic e)
  refine (g.chart_le hr.toIsTorsionSize on sep ca.cont cb.cont).trans ?_
  exact mul_le_mul_of_nonneg_left (hr.ideal_le
    (g.law.antitone (g.cone on) (g.cone ok) (interaction_mono ha hb))) g.tape.mult_pos.le

theorem size (hr : IsBoundedSize r) (ok : l.BraidOK w H A B) :
    r (l.BraidCost w H A B) = t.mult * r (m.contactIdeal (A.interaction B)).quot := by
  have k := g.size_le hr.compl ok
  have e := g.cost ok
  rw [← g.law.mass (g.cone ok)] at e
  change _ = t.mult * R.deg _ at e
  rw [Pi.sub_apply,Pi.sub_apply,mul_sub, ← e] at k
  exact le_antisymm (g.size_le hr ok) (sub_le_sub_iff_left _ |>.mp k)

end Weighs
end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
