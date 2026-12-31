module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.TreatyCore
import OAI.NumberTheory.Langlands.CutMetric

/-!
# Reading a stabilized seam in the raw word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open _root_.Filter
open scoped Ac Topology

namespace Mill.Close

variable {S : Space} {M : Mill} {x y : M.α → Cut S}

theorem cinf (h : M.Close x y) (z : M.α → Cut S) :
    M.Close (fun i => x i ⊓ z i) (fun i => y i ⊓ z i) :=
  h.of_bound (.of_forall fun i => by simpa using Cut.dist_inf_le (x i) (y i) (z i) (z i))

theorem csup (h : M.Close x y) (z : M.α → Cut S) :
    M.Close (fun i => x i ⊔ z i) (fun i => y i ⊔ z i) :=
  h.of_bound (.of_forall fun i => by simpa using Cut.dist_sup_le (x i) (y i) (z i) (z i))

end Mill.Close

namespace Thread

open Langlands

open Set Langlands.TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

open scoped Pointwise Classical

variable (p q : Slice G ι)
local notation "P" => p.chart ∅
local notation "Q" => q.chart univ
local notation "word" => p.w.pair q.w

variable {p q} {A : Station G ι K} {T : K.Stabilization}
  {h : A.MDS} {z : TimeGroup G} {j : ι}
  (t : Thread (A.forum T h).slots (p.chart ∅) (q.chart univ) z j)
  (d : t.M.α → (K.sys (p.w.pair q.w)).pred Mat.one)

local notation "F" => PreForum.slots (Forum.toPreForum (A.forum T h))

def pact : Pact A p q z where
  M := t.M
  D := d
  a i := (t.c.R i).base
  b i := (t.c.L i).base

private theorem loL (x i) :
    carry p q T ((t.pact d).footL x i) = ((F).box ((P).cut x) (t.c.L i)).lo :=
  foot p q T A h (p.base + x) (t.c.L i).base

private theorem loR (x i) :
    carry p q T ((t.pact d).footR x i) = ((F).box (t.c.R i) ((Q).cut x)).lo := by
  rw [Pact.footR, sup_comm]
  exact foot p q T A h (t.c.R i).base (q.base + x)

private theorem hiL (i) : carry p q T ⊤ = ((F).box P (t.c.L i)).hi :=
  ceiling p q T A h p.base (t.c.L i).base

private theorem hiR (i) : carry p q T ⊤ = ((F).box (t.c.R i) Q).hi :=
  ceiling p q T A h (t.c.R i).base q.base

private theorem detect {x y : t.M.α → (K.sys word).pred Mat.one}
    (e : t.M.Close (fun i => carry p q T (x i)) (fun i => carry p q T (y i))) :
    t.M.Close x y :=
  e.of_bound (.of_forall fun _ => lower ..)

set_option backward.isDefEq.respectTransparency.types false in
theorem core (cl : t.M.Close (fun i => carry p q T (d i)) t.c.D)
    (hd : ∀ᶠ i in t.M.l, A.gauge j word (d i) = 0) :
    (t.pact d).Core j where
  size := by
    change ∀ᶠ i in t.M.l, stationSize p.level - (t.c.R i).base.mass = scale z * t.M.m i ∧
      stationSize q.level - (t.c.L i).base.mass = t.M.m i
    filter_upwards [t.c.widthR, t.c.widthL] with i hr hl
    rw [Chart.width, size_high _ p.high] at hr
    rw [Chart.width, size_high _ q.high] at hl
    exact ⟨hr, hl⟩
  flat hp hq := hd.mono fun _ hi => ⟨t.earlyR hp _, t.earlyL hq _, hi⟩
  fullL := by
    change t.M.Close (fun i => d i ⊔ (t.pact d).footL 0 i) (fun _ => ⊤)
    apply t.detect
    simp only [carry_join, loL, Chart.cut_zero]
    exact (cl.csup _).trans (t.fullL.trans (.of_eq fun i => (t.hiL i).symm))
  fullR := by
    change t.M.Close (fun i => d i ⊔ (t.pact d).footR 0 i) (fun _ => ⊤)
    apply t.detect
    simp only [carry_join, loR, Chart.cut_zero]
    exact (cl.csup _).trans (t.fullR.trans (.of_eq fun i => (t.hiR i).symm))
  test x := by
    change t.M.Close (fun i => d i ⊓ (t.pact d).footL x i)
      (fun i => d i ⊓ (t.pact d).footR (x.zoom z) i)
    apply t.detect
    simp only [carry_meet, loL, loR]
    exact (cl.cinf _).trans ((t.test x).trans (cl.cinf _).symm)

include t

theorem treaty [NoMinOrder ι] [T2Space G] : ∃ w : Pact A p q z, w.Treaty j ∧ w.M.Scheduled z := by
  have e : ∀ᶠ i in t.M.l, ∃ x, A.gauge j word x = 0 ∧
      dist (carry p q T x) (t.c.D i) ≤ t.M.m i * t.M.m i := by
    filter_upwards [t.from_votes, t.M.pos.pos] with i s pos
    obtain ⟨s, hs, e⟩ := s
    rw [e]
    exact carry_approx p q T A h s hs (mul_pos pos pos)
  have hne : Nonempty ((K.sys word).pred Mat.one) := ⟨⊤⟩
  obtain ⟨s, hs, e'⟩ := eventually_iff_exists_mem.mp e
  choose! d ed using e'
  refine ⟨_, (t.core d ?_ (mem_of_superset hs fun i hi => (ed i hi).1)).treaty h, t.scheduled⟩
  intro ε hε
  filter_upwards [hs, t.M.pos.pos, t.M.small.eventually_le_const hε] with i hi p b
  rw [zero_add]
  exact (ed i hi).2.trans (mul_le_mul_of_nonneg_right b p.le)

end Thread

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
