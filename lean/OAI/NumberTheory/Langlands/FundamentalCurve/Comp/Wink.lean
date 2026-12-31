module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dazzle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.SliceHead
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Tailor

/-! Horizontal certificate on one axis. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter Filter _root_.Topology
open scoped Ac

variable {B : Base} {G : Type}
  {A : B.R.Bundle} {S : SectorRay B G} [∀ i, (S.v i).canSpec.Good]

lemma stays_of_integral {p : Mor A.gen A.gen}
    (m : A.Integral A p)
    {b : Shutter A.gen} (l : p.range ≤ b.lit)
    (r : (aid _ - p).range ≤ b.dim) :
    Stays S b := by
  obtain ⟨f,rfl⟩ := m
  intro i x y h
  apply persists_of_sup
  let v := S.v i
  have k (f : Mor A.obj A.obj) {Z : A.Cut} (l : (A.map A f).range ≤ Z) :
      ((v.reduce x y).map f).range ≤ v.canSpec.sp x y A Z := by
    rw [←Mor.push_top] at *
    simpa using v.canSpec.push_sp_le x y A A f l
  apply top_unique
  intro a _
  let g := (v.reduce x y).map f
  rw [show a = g a + ((v.reduce x y).map (aid _ - f)) a by simp [g]]
  apply Sb.add_mem
  · exact (k _ l).trans le_sup_left ⟨_,rfl⟩
  · apply (k _ _).trans le_sup_right ⟨_,rfl⟩
    simpa using r

namespace HB

variable [Coherent B.R] [Fintype G]
  {w : ℝ} {H : HB B.R w} {c : ℝ}
  (pos : 0 < w) (h : H.Law) (k : H.TwistLaw S c)

omit [Fintype G] in
lemma axis_stays (t) :
    Stays S ((axis pos h).monoLine t) := by
  apply stays_of_integral (h.integral_head t) (h.range t).le
  refine le_trans ?_ (h.ker t).le
  rw [Mor.range_le_ker_iff, Mor.sub_seq, Mor.aid_seq, h.idempotent, sub_self]

omit [Coherent B.R] [∀ i, (S.v i).canSpec.Good] in
lemma TwistLaw.down (k : H.TwistLaw S c)
    {a b} (x : 0 ≤ a) (y : a ≤ b) (z : b ≤ w) :
    H.E.Budget (H.twist S c) (H.slice a b) (-S.lower c a b) := by
  have e := k.gauge.down x y z
  rw [Bundle.budget_form_iff,Form.form_rep] at e
  rw [Bundle.budget_form_iff]
  exact e

def tuck (h : H.Law) (k : H.TwistLaw S c) :
    Tuck S H.E (H.twist S c) (aid _) where
  floor := S.fee c 0 ⊓ S.fee c w
  bound := h.slice_all ▸ k.down le_rfl h.nn le_rfl

lemma wink (i : G) {l : Glimpse H.E.gen} {z}
    (p : l.Value (axis pos h |>.monoLine) z) :
    (tuck h k).Run i l (S.fee c z i) := by
  intro t lt
  change l.Value ((axis pos h).line Station.zero.finite).pre z at p
  have z0 : 0 ≤ z := p.bounds.1
  have zw : z ≤ w := p.bounds.2
  have ev : ∀ᶠ a in 𝓝 z, t < S.fee c a i :=
    (show Continuous (fun a => S.fee c a i) by unfold SectorRay.fee; fun_prop
      ).continuousAt.eventually (lt_mem_nhds lt)
  obtain ⟨l',a,la⟩ := ((eventually_nhdsWithin_of_eventually_nhds ev).and
    (self_mem_nhdsWithin (s := Set.Iio z))).exists
  obtain ⟨r,b,rb⟩ := ((eventually_nhdsWithin_of_eventually_nhds ev).and
    (self_mem_nhdsWithin (s := Set.Ioi z))).exists
  change l' < z at la
  change z < r at rb
  let x := max l' 0
  let y := min r w
  have x0 : 0 ≤ x := le_max_right ..
  have xz : x ≤ z := max_le la.le z0
  have zy : z ≤ y := le_min rb.le zw
  have yw : y ≤ w := min_le_right ..
  let price := S.fee c x ⊓ S.fee c y
  have thick : (tuck h k).floor ≤ price :=
    le_inf (S.fee_inter c x0 (xz.trans zw)).1 (S.fee_inter c (z0.trans zy) yw).1
  have thin : t ≤ price i :=
    le_min (le_trans (le_min a.le lt.le) ((S.fee_inter c (le_max_left ..) xz).1 i))
      (le_trans (le_min lt.le b.le) ((S.fee_inter c zy (min_le_left ..)).1 i))
  obtain ⟨lo,hi⟩ := p.clip la rb
  have ink := h.slice_integral x y
  rw [Bundle.integral_form] at ink
  obtain ⟨f,e⟩ := ink
  refine (Eventually.and lo hi).mono fun V m => Tuck.Pays.less ?_ thin
  apply Tuck.of_proj (p := f) thick
  · rw [e, Mor.seq_aid]
    exact k.down x0 (xz.trans zy) yw
  · rw [e]
    have r : V ≤ (H.head y).range := (h.range y).symm ▸ m.2
    have s : V ≤ (H.head x).ker := (h.ker x).symm ▸ m.1
    intro u v
    simp [slice,(h.head_idem y).mem_range.mp (r v), Mor.mem_ker.mp (s v)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
