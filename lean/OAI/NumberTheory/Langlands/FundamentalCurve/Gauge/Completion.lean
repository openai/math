module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Negative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.After
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica.ReplicaExtract
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic

/-!
# Replica completeness

As in `ArithmeticIntersections.Arith.Replica.ReplicaPassage`, passing to ultralimit and returning.
Here we don't assume near-sharp lower comparisons, but instead use
the formula for replica distance and the model of good coherent limits.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {U : UFrame ℕ} {p : Passage U (fun _ => R) R}

variable {a b : ℕ → Gauge R} {k l : Gauge R}

/-- The target rank converges, and GoodModel realizes the quotient. -/
def Snapshot (m : GoodModel p) (a : ℕ → Gauge R) (k : Gauge R) : Prop :=
  Tendsto (fun n => (a n).B.rank) U.f (𝓝 k.B.rank) ∧
  Nonempty (GoodBridge m (fun n => (a n).U.quot) k.U.quot)

lemma Snapshot.dist {m : GoodModel p} (s : Snapshot m a k) (t : Snapshot m b l) :
    Tendsto (fun n => (a n).delta (b n)) U.f (𝓝 (k.delta l)) := by
  obtain ⟨r,⟨f⟩⟩ := s
  obtain ⟨r',⟨g⟩⟩ := t
  simp only [delta_mass, mass, pair]
  exact ((f.deg.div r k.pos.ne').add (g.deg.div r' l.pos.ne')).sub
    (((f.tensor g).deg.div (r.mul r') (mul_pos k.pos l.pos).ne').const_mul 2)

lemma snap (m : GoodModel p) {A B : R.Bundle}
    (s : Bridge p (fun n => (a n).source) A) (t : Bridge p (fun n => (a n).B) B)
    (V : Sb B.obj) (eq : (s.mor t (fun n => (a n).U.incl)).range = V) :
    IsTorsion V.quot ∧ Nonempty (GoodBridge m (fun n => (a n).U.quot) V.quot) := by
  let u := m.bridge (A := fun n => (a n).U.quot)
    ⟨_,_,s.ui,t.ui,Eventually.of_forall fun n => ⟨_,_,(a n).U.short⟩⟩
  have he := (s.good m).mor_short (t.good m) u
    (f := fun n => (a n).U.incl) (g := fun n => (a n).U.proj)
    (Eventually.of_forall fun n => (a n).U.short)
  rw [s.good_mor] at he
  let v := u.via (he.epic.iso V.proj_epic (by rw [← he.exact.range, eq]; simp))
  refine ⟨R.rk_eq_zero.mp (tendsto_nhds_unique v.rank ?_), ⟨v⟩⟩
  simp only [IsTorsion.rk_eq]
  exact tendsto_const_nhds

lemma limitSnap [Compatible R] [DeviationAPI] (m : GoodModel p)
    (hu : U.f ≤ atTop) (h : Slim a) : ∃ k, Snapshot m a k ∧ k.B.Neutral := by
  obtain ⟨A,⟨s⟩⟩ : ∃ A, Nonempty (Bridge p (fun n => (a n).source) A) :=
    ⟨_, ⟨p.bridge (h.ui hu).2⟩⟩
  obtain ⟨B,⟨t⟩⟩ : ∃ B, Nonempty (Bridge p (fun n => (a n).B) B) :=
    ⟨_, ⟨p.bridge (h.ui hu).1⟩⟩
  have r : B.rank = 1 :=
    tendsto_nhds_unique t.tendsto_rank (by simp only [h.rank]; exact tendsto_const_nhds)
  have b := snap m (a := a) s t _ rfl
  refine ⟨⟨B,_,r.symm ▸ one_pos,b.1⟩, ⟨t.tendsto_rank, b.2⟩,
    B.neutral_iff_dAbs.mpr ?_⟩
  exact tendsto_nhds_unique (t.tendsto_dAbs tendsto_const_nhds) (h.thin.mono_left hu)

-- See also Braid.ReplicaPassage.fixed.
lemma fixed {S : Arith} {q : Passage U (fun _ => R) S} {g : Map R S} {θ}
    (d : Diagonal q g) (b : ReturnFilter g θ) (reg : R.Reg) (f : Gauge R) :
    ∀ᶠ r in b.l, ∀ m : GoodModel (q.after r.toMap r.strong reg),
      Snapshot m (fun _ => f) f := by
  filter_upwards [b.isoC f.source.obj, b.isoC f.B.obj, b.naturalC f.U.incl] with r i j e
  let s := (d.bridge f.source).after _ r.strong reg
  let t := (d.bridge f.B).after _ r.strong reg
  intro m
  refine ⟨tendsto_const_nhds, (snap m (a := fun _ => f) (A := f.source)
    (s.via i.iso) (t.via j.iso) _ ?_).2⟩
  rw [Bridge.via_mor]
  -- The return image of the inclusion is naturally identified.
  erw [Bridge.after_mor, d.mor]
  change (i.iso.inv ≫ₐ r.c.map (g.c.map f.U.incl) ≫ₐ r.backC _).range = _
  rw [e, ← Mor.seq_assoc]
  change ((i.iso.inv ≫ₐ i.iso.hom) ≫ₐ _).range = _
  rw [IsoA.inv_hom, Mor.aid_seq, Sb.range_incl]

lemma closeSnap {m : GoodModel p} (hu : U.f ≤ atTop) (h : Effective a)
    (w : Snapshot m a k) (fx : ∀ n, Snapshot m (fun _ => a n) (a n)) :
    k.Below k ∧ Equivalent a (fun _ => k) := by
  have z : k.delta k = 0 := tendsto_nhds_unique (w.dist w) (h.self.mono_left hu)
  refine ⟨(below_iff_gap ..).mpr ((gap_le_delta ..).trans z.le), ?_⟩
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun _ =>
    lt_of_lt_of_le hn (delta_nonneg ..), fun ε he => ?_⟩
  obtain ⟨i,b⟩ := eventually_atTop_prod_self.mp (h.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop i] with n hn
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine le_of_tendsto ((fx n).dist w) ?_
  filter_upwards [hu (eventually_ge_atTop i)] with j hj
  exact le_of_lt (b n j hn hj)

public theorem completeReplica [LimitsAPI] [DiagonalAPI] [GoodModelAPI]
    [DeviationAPI] [DescentAPI] (scope : R.DescentScope) : CompleteReplica R := by
  obtain ⟨_,ec⟩ := scope.1
  obtain ⟨v,_⟩ := scope.2.1
  let := ec.full
  let := DescentAPI.scales scope
  constructor
  intro b hb
  obtain ⟨a,h,ba⟩ := slim (v 0) scope.2.2 hb
  obtain ⟨_,_,_,l,_,d,F,_,_,_,_,_ci⟩ := ec.exists_loop UFrame.omega
  have reg := l.pass.reg_src 0
  obtain ⟨r,fr⟩ := (eventually_countable_forall.mpr
    (fun n => fixed d F reg (a n))).exists
  obtain ⟨m⟩ := GoodModelAPI.model (l.pass.after r.toMap r.strong reg)
  have hu := UFrame.omega_le_atTop
  obtain ⟨k,w,t⟩ := limitSnap m hu h
  obtain ⟨below,e⟩ := closeSnap hu h.effective w (fun n => fr n m)
  obtain ⟨I,hI⟩ := Replica.extract (DescentAPI.forms scope) k.good t below
  have u : k.Below (ofIdeal I) := (below_ideal ..).mpr hI.symm.le
  have z : k.delta (ofIdeal I) = 0 := by
    rw [u.delta, ideal_mass]
    exact sub_eq_zero.mpr (I.replica_mass k.pos hI)
  refine ⟨I,(ba.trans e).trans ?_⟩
  exact (show Equivalent (fun _ => k) (fun _ => ofIdeal I) by
    simp only [Equivalent, z]
    exact tendsto_const_nhds)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
