module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! Paper 1 `transfer:kernel`: section cuts persist under strong extension. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open Arith TapeMap
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}

lemma Arith.Bundle.Rational.addMap {A : R.Bundle} {X : A.Cut}
    (hx : A.Rational X) (m : AddMap R S) : (m.bundle A).Rational (m.g.sub X) := by
  have h := Bundle.rational_range (m.bundle hx.subbundle) (m.bundle A)
    (m.c.map (A.sat X).incl)
  rw [m.bundle_map, hx.subbundle_map, ← m.exactG.sub_range, Sb.range_incl] at h
  exact h

namespace Arith.Map

lemma gap_subVia (m : Map R S) {X : R.G} {Y : S.G} (i : IsoA (m.g X) Y) (U V : Sb X) :
    gap (m.g.subVia i U) (m.g.subVia i V) = gap U V := by
  have hrk (Z) : rk (m.g.subVia i Z) = 1 * rk Z := m.dilates.rank_sub i Z
  rw [gap, ← m.exactG.subVia_inf, hrk, hrk, one_mul, one_mul]
  rfl

lemma subVia_mul_tensor (m : Map R S) {X Y : R.G} (U : Sb X) (V : Sb Y) :
    m.g.subVia (m.tg.mul X Y).symm (U.tensor V) = (m.g.sub U).tensor (m.g.sub V) := by
  have h : m.g.sub (U.tensor V) =
      (m.tg.mul X Y).hom.push ((m.g.sub U).tensor (m.g.sub V)) :=
    m.gT.sub_tensor m.exactG.rightExact U V
  change (m.tg.mul X Y).inv.push _ = _
  rw [h, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

lemma subVia_mul_boxPlus (m : Map R S) {X Y : R.G} (U : Sb X) (V : Sb Y) :
    m.g.subVia (m.tg.mul X Y).symm (U.boxPlus V) = (m.g.sub U).boxPlus (m.g.sub V) := by
  simp only [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor, m.exactG.subVia_sup,
    subVia_mul_tensor, AF.sub_top]

variable [Ambient R] [Ambient S] [CoreMapAPI]
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {m : Map R S} {s : Sample P G} {A : R.Bundle} {X : A.Cut}

lemma Matches.act (hm : m.Matches P Q s.uses) (ha : (s.extend m Q).Action)
    (hx : s.Core A X) (z : TimeGroup G) :
    m.g.sub (s.act A z X) = (s.extend m Q).act (m.bundle A) z (m.g.sub X) := by
  simpa only [hx.act_one] using ha.eq_act (CoreMapAPI.family hm hx.family) z

lemma Matches.code (hm : m.Matches P Q s.uses) (hx : s.Code A X) :
    (s.extend m Q).Code (m.bundle A) (m.g.sub X) :=
  ⟨CoreMapAPI.core hm hx.core, hx.rational.addMap _⟩

/-- Section cuts are preserved under strong extension (with comparison isomorphism).
The target kernel here is any one compatible with transport; in particular
the mapped label. -/
lemma Matches.sections [KernelAPI] {k : KernelSource R G} {r v : ℝ}
    (hm : m.Matches P Q s.uses) (hk : k.Good s r)
    (ker : ∀ w : ℝ, Profile G → (m.bundle (k.T w)).Cut)
    (hk' : (KernelSource.mk (k.toTapeSource.map m) ker).Good (s.extend m Q) r)
    (hv : 0 ≤ v) (he : ∀ f, ker v f = m.g.sub (k.ker v f)) (hx : s.Core A X) :
    m.g.subVia (m.tg.mul A.gen (k.T v).gen).symm (k.sections s v A X) =
      (KernelSource.mk (k.toTapeSource.map m) ker).sections (s.extend m Q) v
        (m.bundle A) (m.g.sub X) := by
  refine hk.sectionLaws.map_sections hk'.sectionLaws hk.source.mult_pos hk'.source.mult_pos
    hv hv hx (CoreMapAPI.core hm hx) _ (m.exactG.subVia_inf _) (m.g.subVia_top _) 1 zero_lt_one
    (fun a b => by rw [one_mul]; exact (m.gap_subVia _ a b).le) ?_
  refine .of_forall fun f z => ?_
  rw [KernelSource.test, subVia_mul_boxPlus, hm.act hk'.sample.action hx, ← he]
  rfl

end Arith.Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections
