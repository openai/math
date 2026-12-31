module

public import OAI.NumberTheory.Langlands.Carrier
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Ideal construction
-/

@[expose] public section
noncomputable section

/-!
## Cost tests and thresholds
-/

namespace OAI.NumberTheory.Langlands

open Profile ArithmeticIntersections Arith Tape.Label _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G}
  {L : ℝ} {t : Tape P L} {l : t.Label G}
  {b d : Profile G}

namespace ArithmeticIntersections.Arith

theorem Ideal.kill_act (I : R.Ideal) (A : R.C) :
    I.act (I.act A).quot = ⊥ := by
  have h := I.push_act (I.act A).proj
  rw [(Sb.proj_epic _).range, I.actSub_top] at h
  have e := Mor.push_ker (I.act A).proj
  rw [Sb.ker_proj, h] at e
  exact e
theorem Ideal.square (I : R.Ideal) (A : R.C) {U : Sb A} (le : U ≤ I.act A) :
    ∃ f : Mor (U.quot ⊗ₒ U.quot) (A ⊗ₒ (I.act A).quot), f.Epic := by
  let N := (I.act A).quot
  have ep := Sb.quotOfLE_epic le
  obtain ⟨i⟩ := I.quot_act A
  obtain ⟨j⟩ := I.quot_act N
  have mono : (I.act N).proj.Monic :=
    Mor.monic_iff_ker.mpr ((Sb.ker_proj _).trans (I.kill_act A))
  let e := (mono.isIso (Sb.proj_epic _)).iso.trans j
  exact ⟨_, ((ep.seq i.hom_epic).tensor ep).seq
    ((tAssoc A I.quot N).hom_epic.seq
      ((Mor.IsIso.aid A).epic.tensor ((tBraid _ _).hom_epic.seq e.inv_epic)))⟩

theorem IsTorsionSize.square {r : R.C → ℝ} (hr : IsTorsionSize r) (I : R.Ideal)
    (A : R.Bundle) {U : Sb A.obj} [IsTorsion U.quot] (le : U ≤ I.act A.obj) :
    A.rank * (A.rank * r I.quot) ≤ r (U.quot ⊗ₒ U.quot) := by
  have := IsTorsion.of_iso (I.quot_act A.obj).some
  rw [← hr.ideal_act, ← hr.tensor]
  obtain ⟨_,e⟩ := I.square _ le
  exact hr.le_of_epic e

end ArithmeticIntersections.Arith
namespace ArithmeticIntersections.PrimeMotion

variable (g : m.Foundry) (hl : l.Speaks m)
include g hl

theorem Foundry.marker (hb : b.ContactTest) (hd : d.ContactTest) (h : d.Covers b.shadow) :
    ∃ w A C, l.BraidOK w 0 A C ∧ 0 < A.mass ∧
      IsGroupTest A.toFun ∧ IsGroupTest C.toFun ∧ Disjoint (tsupport A) (tsupport C) ∧
      C.Covers (grow A.shadow b.shadow) ∧ d.Covers (upper A C) := by
  obtain ⟨_,_,_,q⟩ := (g.twins hl).single hb
  obtain ⟨n,hn⟩ := (q.marker hd h).exists
  have s := q.stamp n
  exact ⟨_,_,_,s.ok,s.positive,s.smoothA,s.smoothB,s.separated,s.cover,hn⟩

theorem Foundry.detects [LengthComplete R.G] (law : m.IsContactIdeal m.contactIdeal)
    {r : R.C → ℝ} (hr : IsTorsionSize r)
    (hb : b.ContactTest)
    (h : ∀ w A C, l.BraidOK w 0 A C →
      IsGroupTest A.toFun → IsGroupTest C.toFun →
      Disjoint (tsupport A) (tsupport C) →
      let M := (l.slots.braid w 0 A C).range.quot
      r (M ⊗ₒ M) = 0) :
    r (m.contactIdeal b).quot = 0 := by
  have mech := g.mechanics hl
  obtain ⟨w,A,C,q⟩ := (g.twins hl).single hb
  have s := q.stamp 0
  have le := (law.tracks _ hl).erode s.ok.left s.ok.right s.ok.left_lt hb s.cover
  let D := l.slots.grade w 0 (0 + A 0)
  let U := (l.slots.braid w 0 (A 0) (C 0)).range
  let I := m.contactIdeal b
  have u : U ≤ I.act D.obj :=
    (Replica.below_ideal (l.braidReplica _ _ _ _) _).mp <|
      (mech.braid_below s.ok _).mpr <|
      (Replica.below_ideal ..).mpr le
  have tq : IsTorsion U.quot := mech.torsion s.ok
  have cost : D.rank * (D.rank * r I.quot) ≤ 0 :=
    (hr.square I D u).trans_eq (h _ _ _ s.ok s.smoothA s.smoothB s.separated)
  have pos : 0 < D.rank := (mech.good_rep s.ok s.positive).1
  exact le_antisymm (not_lt.mp (fun p =>
    (mul_pos pos (mul_pos pos p)).not_ge cost)) (hr.nonneg _)

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands

/-!
## Building an ideal law from carriers

Composition of braids and tracking give a product inclusion up to
arbitrarily small degree errors. L¹ completion.
-/

namespace OAI.NumberTheory.Langlands

open Profile ArithmeticIntersections Arith Tape.Label _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G}
  {L : ℝ} {t : Tape P L} {l : t.Label G}
  {b d : Profile G}

namespace ArithmeticIntersections.PrimeMotion.Forged

variable (g : m.Foundry) (hl : l.Speaks m) {I J : R.Ideal}
include g hl

theorem upperAct (fd : m.Forged l d J) {w H A B}
    (ok : l.BraidOK w H A B) (h : d.Covers (upper A B)) :
    J.act _ ≤ (l.slots.braid w H A B).range :=
  (Replica.ideal_below ..).mp (fd.cap g hl hl ok h)

theorem lowerAct (fg : m.Forged l b I) {w A B}
    (ok : l.BraidOK w 0 A B) (pos : 0 < A.mass)
    (h : B.Covers (grow A.shadow b.shadow))
    (le : J.act _ ≤ (l.slots.braid w 0 A B).range) :
    J ≤ I := by
  have r := g.mechanics hl
  have rank : 0 < (l.slots.grade w 0 (0+A)).rank :=
    (r.rank ok).symm ▸ mul_pos r.slots.valid.mult_pos pos
  exact (Ideal.act_order _ _ _ rank).mp (le.trans <|
    (Replica.below_ideal ..).mp ((r.braid_below ok _).mpr
      (fg.erode g hl hl ok.single ok.right h)))
theorem strict (fg : m.Forged l b I) (fd : m.Forged l d J)
    (hb : b.ContactTest) (hd : d.ContactTest) (h : d.Covers b.shadow) : J ≤ I := by
  obtain ⟨w,A,B,q⟩ := (g.twins hl).single hb
  obtain ⟨n,hn⟩ := (q.marker hd h).exists
  have s := q.stamp n
  exact fg.lowerAct g hl s.ok s.positive s.cover (fd.upperAct g hl s.ok hn)

theorem reflected (fg : m.Forged l b I) (fd : m.Forged l d J)
    (hd : d.ContactTest) (h : d.Covers b.adjoint.shadow) : J ≤ I := by
  obtain ⟨w,A,B,q,lo,-⟩ := fg.filling
  exact (Ideal.pre_below ..).mp (lo _ <| (q.marker hd h).mono fun n hn =>
    fd.cap g hl hl (q.stamp n).ok hn)

variable {e f : Profile G} {K : R.Ideal}
theorem stack
    (hb : b.ContactTest) (he : e.ContactTest) (hd : d.ContactTest) (hf : f.ContactTest)
    (cd : d.Covers b.shadow) (cf : f.Covers e.shadow)
    (fd : m.Forged l d I) (ff : m.Forged l f J)
    (fk : m.Forged l (b+e) K) :
    I * J ≤ K := by
  obtain ⟨w,A,B,E,q,r,twe⟩ := g.twins hl hb he
  obtain ⟨n,hn,hn'⟩ := ((q.marker hd cd).and (r.marker hf cf)).exists
  have ok := (q.stamp n).ok
  have mech := g.mechanics hl
  have ok' := mech.priorShift (twe n).1 ok.right (r.stamp n).ok.right
  apply fk.lowerAct g hl (twe n).1 (q.stamp n).positive (twe n).2
  rw [← mech.compose ok ok']
  exact I.act_comp J (fd.upperAct g hl ok hn) (ff.upperAct g hl ok' hn')
variable [LengthComplete R.G] (fills : R.FillsReplicas)
include fills

private theorem pad (hb : b.ContactTest) (fg : m.Forged l b I) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : Profile G) (K : R.Ideal),
      d.ContactTest ∧ d.Covers b.shadow ∧ m.Forged l d K ∧ K ≤ I ∧ K.mass ≤ I.mass + ε := by
  obtain ⟨d,hd,cov,h⟩ := hb.pad m.intensity he
  obtain ⟨K,fk⟩ := g.forge hl fills hd
  refine ⟨d,K,hd,cov,fk,fg.strict g hl fk hb hd cov,?_⟩
  rw [← sub_le_iff_le_add', fg.mass, fk.mass,
    ← integral_sub (hd.asCone.cone g.finite).integrable (hb.asCone.cone g.finite).integrable]
  exact ((le_abs_self _).trans (norm_integral_le_integral_norm (μ := m.intensity) (fun z => d z - b z))).trans h

theorem reflEq (hb : b.ContactTest) (fg : m.Forged l b I)
    (fd : m.Forged l b.adjoint J) : J = I := by
  refine Ideal.eq_of_mass_le (J.squeeze I ?_) ?_
  · intro ε he
    obtain ⟨d,K,hd,cov,fk,h,u⟩ := pad g hl fills hb.adjoint fd he
    exact ⟨K.replica, K.pre_good, K.pre_mass.trans_le u, (Ideal.pre_below ..).mpr h,
      (Ideal.pre_below ..).mpr (fg.reflected g hl fk hd cov)⟩
  · rw [fg.mass,fd.mass,g.reflect _ hb]
theorem addEq (hb : b.ContactTest) (hd : d.ContactTest)
    (fg : m.Forged l b I) (fd : m.Forged l d J) (fk : m.Forged l (b+d) K) :
    K = I * J := by
  symm
  refine Ideal.eq_of_mass_le ((I*J).squeeze K ?_) ?_
  · intro ε he
    obtain ⟨e,S,eh,ec,fs,si,u⟩ := pad g hl fills hb fg (half_pos he)
    obtain ⟨f,T,fh,fc,ft,tj,v⟩ := pad g hl fills hd fd (half_pos he)
    refine ⟨(S*T).replica, (S*T).pre_good, ?_, (Ideal.pre_below ..).mpr (mul_le_mul' si tj),
      (Ideal.pre_below ..).mpr (stack g hl hb hd eh fh ec fc fs ft fk)⟩
    rw [Ideal.pre_mass, Ideal.mass_mul, Ideal.mass_mul]
    linarith only [u,v]
  · rw [fk.mass, Ideal.mass_mul, fg.mass, fd.mass]
    exact (integral_add (hb.asCone.cone g.finite).integrable
      (hd.asCone.cone g.finite).integrable).ge
end ArithmeticIntersections.PrimeMotion.Forged

namespace ArithmeticIntersections.PrimeMotion.Foundry

open Analysis.Langlands

private theorem test_rep {f : TimeGroup G → ℝ} (hf : ConeTest f) :
    ∃ b : Profile G, b.ContactTest ∧ b.toFun = f :=
  ⟨⟨f, IsSignal.of_continuous hf.continuous hf.compact, hf.nonneg⟩,
    ⟨hf.continuous, hf.away⟩, rfl⟩

theorem ideal (g : m.Foundry) [LengthComplete R.G] [FormComplete R]
    (fills : R.FillsReplicas) :
    m.IsContactIdeal m.contactIdeal := by
  obtain ⟨_,_,l,hl⟩ := g.speaks
  let j (f : TimeGroup G → ℝ) := Classical.epsilon fun I =>
    ∀ b : Profile G, b.toFun = f → m.Forged l b I
  have ok {b : Profile G} (hb : b.ContactTest) : m.Forged l b (j b) := by
    refine Classical.epsilon_spec (p := fun I => ∀ a : Profile G, a.toFun = b → m.Forged l a I) ?_ b rfl
    obtain ⟨I,hi⟩ := g.forge hl fills hb
    exact ⟨I, fun a h => (Profile.ext (congrFun h)).symm ▸ hi⟩
  obtain ⟨i,law,hi⟩ := exists_idealLaw g.finite j
    (by
      intro f hf
      obtain ⟨b,hb,rfl⟩ := test_rep hf
      exact (ok hb).mass)
    (by
      intro f d hf hd
      obtain ⟨b,hb,rfl⟩ := test_rep hf
      obtain ⟨e,he,rfl⟩ := test_rep hd
      exact Forged.addEq g hl fills hb he (ok hb) (ok he) (ok (hb.add he)))
  have oi {b : Profile G} (hb : b.ContactTest) : m.Forged l b (i b) := by
    rw [hi b hb.asCone]
    exact ok hb
  refine Classical.epsilon_spec ⟨i, law, ?_, ?_⟩
  · intro _ _ k hk
    constructor
    · intro w A B b ha hB haw hb cov
      exact (Replica.below_ideal ..).mp ((oi hb).erode g hl hk ⟨ha,haw⟩ hB cov)
    · intro w H A B b br hb cov
      exact (Replica.ideal_below ..).mp ((oi hb).cap g hl hk br cov)
  · intro b hb
    exact Forged.reflEq g hl fills hb (oi hb) (oi hb.adjoint)

end ArithmeticIntersections.PrimeMotion.Foundry
end OAI.NumberTheory.Langlands
