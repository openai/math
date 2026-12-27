module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Correspondence.Travel

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Transfer along the interpolation arc

The arc is chosen so the distinguished condition weakens and all output
conditions (including the fee) tighten. The split with input constraints
for **all** parameters is thus a flag convolution test, which transfers.

A fixed spectator jet can be imposed as well: perturb it into a tightening
one, transfer, and pass to the decreasing limit.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory Marker

variable {α β : Type} [Finite α] [Finite β]
variable {u : Ori} {f : Arc.Fresh u} {w : Factorial} {F : Level}
  {c : Qbar} {I : Table α} {O : Table β} {d : ℝ} {q D p y : Pole}

open Pole Count

namespace Arc.Fresh

omit [Finite α] in
theorem flag_top {b t} (hp : p.Valid F) (hb : Pencil.line.GoodPoint b F) (ht : t ≤ 0) :
    f.flag w F p b t = ⊤ := by
  have := f.arith
  apply top_unique
  rw [← show f.flag w F p b 0 = ⊤ from Canvas.jetScore_zero hp hb]
  exact Score.antitone _ ht

end Arc.Fresh

namespace Stage

variable {C : Type*} [Category* C] [Abelian C] [SubobjectComplete C] (T : Stage C)

theorem cut_table (p : Pole) (u) (I : Table α) :
    T.cut p (I.job u) = ⨅ i, T.jet p (I.index u i) (I.depth i) := by
  simp only [Table.job, Stage.cut, Finset.inf_eq_iInf, Job.mem_family]
  simp
  rw [iInf_comm]
  simp

end Stage

namespace Theatre

universe v u'
variable {C : Type u'} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  {K : ProCompletion C} {T : Theatre K}

variable (T) in
def back (y : Pole) {D : Pole} (hD : 0 ≤ D) :=
  T.W.cut (sub_le_self y hD)

omit [Length.Complete C] in
theorem back_zero : T.back y (show 0 ≤ (0 : Pole) from le_rfl) = ⊤ := by
  unfold back; simp

namespace GlobalComparison
variable (W : T.GlobalComparison w f.program F p y)

theorem pair_table (hb : ∀ i, Pencil.line.GoodPoint (I.point i) F) :
    W.pair (f.table w F p I) (T.cut y (I.job u)) :=
  W.family_pair (fun _ => false) I.point hb I.depth

theorem weak_back (hd : D.Valid F) (hD : 0 ≤ D) :
    W.Weak (fun r => f.fee w F p (r⁺ • D))
      (fun r => T.back y (smul_nonneg (posPart_nonneg r) hD)) := by
  rcases hD.eq_or_lt with h|h
  · subst D
    simp only [smul_zero, back_zero, Arc.Fresh.fee, sub_zero, roomCut_self W.valid]
    exact W.weak_top
  · exact W.weak (W.pin _ hd h)

theorem weak_table (hb : ∀ i, Pencil.line.GoodPoint (O.point i) F)
    (hn : ∀ i, 0 ≤ O.depth i) :
    W.Weak (fun r => f.table w F p (O.scale r))
      (fun r => T.cut y ((O.scale r).job u)) := by
  simp only [Stage.cut_table, Arc.Fresh.table, Table.index, Table.scale]
  refine W.weak_iInf fun i => ?_
  rcases (hn i).eq_or_lt with h|h
  · simp only [← h, zero_mul, Arc.Fresh.flag_top W.valid (hb i) le_rfl, Stage.jet_zero]
    exact W.weak_top
  · exact W.weak (W.scale (W.jet false _ (hb i)) h)

include W in
theorem sweep
    (A : Arc u c d I O q D)
    (S : ∀ r : ℝ, 0 ≤ r → 0 ≤ u.aperture - (u.aperture-d)*r →
      Stroke u c (u.aperture - (u.aperture-d)*r) I (O.scale r) (q-r • D) F)
    (hc : Pencil.line.GoodPoint (u.point c) F)
    (hi : ∀ i, Pencil.line.GoodPoint (I.point i) F)
    (ho : ∀ i, Pencil.line.GoodPoint (O.point i) F)
    (hf : f.jet.1.P.GoodPoint f.jet.2 F)
    (hq : q.Valid F) (hd : D.Valid F) (s : ℝ) :
    T.back y A.start ⊓ T.cut y (I.job u) ⊓ T.jet y f.jet s ≤
      T.jet y (u.index c) d ⊔
      (T.back y A.slope ⊓ T.cut y (O.job u) ⊓ T.jet y f.jet s) := by
  rcases A.depth.eq_or_lt with e|e
  · obtain ⟨rfl,h⟩ := A.full e
    apply le_sup_of_le_right
    simp only [back_zero, Stage.cut_table, h, Stage.jet_zero, iInf_top, top_inf_eq]
    exact inf_le_right
  have hg : W.Weak _ _ := W.weak_inf (W.weak_back hd A.slope) (W.weak_table ho A.out)
  have hz := W.jet true _ hf
  have hx := W.inf (W.inf (W.pin_pair _ hq A.start) (W.pair_table hi)) (W.level hz s)
  have htest := W.path (fun x => LengthLattice.sup_iInf x) zero_le_one
    (W.affine (W.jet false _ hc) u.aperture _ (sub_pos.mpr e)) hg hz hx (s := s)
    (div_pos u.aperture_pos (sub_pos.mpr e))
  simp only [mul_neg, ← sub_eq_add_neg, Pi.inf_apply, Table.scale_one, mul_one, sub_sub_cancel,
    posPart_eq_self.mpr zero_le_one, one_smul] at htest
  apply htest
  · apply Arc.Fresh.flag_top W.valid hc
    rw [mul_div_cancel₀ _ (sub_pos.mpr e).ne', sub_self]
  intro r
  rcases le_total 0 r with hr | hr
  · rcases le_total 0 (u.aperture - (u.aperture-d)*r) with hn | hn
    · rw [posPart_eq_self.mpr hr]
      exact Arc.Fresh.split (O := O.scale r) W.valid hq A.start (hd.smul _) (smul_nonneg hr A.slope)
        hi ho hc hf (S _ hr hn) s
    · exact le_sup_of_le_left (le_trans le_top (Arc.Fresh.flag_top W.valid hc hn).ge)
  · apply le_sup_of_le_right
    refine le_inf (le_inf ?_ ?_) inf_le_right
    · rw [posPart_eq_zero.mpr hr, zero_smul, Arc.Fresh.fee, sub_zero, roomCut_self W.valid]
      exact le_top
    · apply le_iInf
      intro i
      exact le_trans le_top (Arc.Fresh.flag_top W.valid (ho i)
        (mul_nonpos_of_nonneg_of_nonpos (A.out i) hr)).ge

end GlobalComparison

open Filter

theorem Trained.sweep (t : T.Trained w) (A : Arc u c d I O q D)
    (f : Arc.Fresh u) (s : ℝ) :
    T.back y A.start ⊓ T.cut y (I.job u) ⊓ T.jet y f.jet s ≤
      T.jet y (u.index c) d ⊔
      (T.back y A.slope ⊓ T.cut y (O.job u) ⊓ T.jet y f.jet s) := by
  have : Pencil.line.IsArith := f.arith false
  have : f.jet.1.P.IsArith := f.arith true
  apply eventually_const (f := (atTop : Filter Level)) |>.mp
  filter_upwards [A.interpolates, q.eventually_atLevel, D.eventually_atLevel,
    Pencil.line.eventually_goodPoint (u.point c), f.jet.1.P.eventually_goodPoint f.jet.2,
    eventually_all.mpr (fun i => Pencil.line.eventually_goodPoint (I.point i)),
    eventually_all.mpr (fun i => Pencil.line.eventually_goodPoint (O.point i))]
    with F S hq hd hc hf hi ho
  have hp : (y.width • H).Valid F := Valid.H.smul _
  exact (t.global f.program hp (by simp)).sweep A S hc hi ho hf
    ⟨A.start_pin,hq⟩ ⟨A.slope_pin,hd⟩ s

omit [Length.Complete C] in
theorem mem_back (hD : 0 ≤ D) (z) :
    z ∈ T.back y hD ↔ T.W.emb y z ∈ T.W.span (y-D) := by
  rw [← Sheet.emb_mem_put, back, Sheet.put_cut]

namespace Trained

variable (t : T.Trained w) (A : Arc u c d I O q D)
include t A

theorem sweep_union_extra (f : Arc.Fresh u) (s : ℝ)
    {x} (hx : x ∈ T.kernel (I.job u)) (hp : x ∈ T.W.span p) (hf : x ∈ T.van f.jet s) :
    ∃ y ∈ T.kernel (O.job u), x-y ∈ T.van (u.index c) d ∧
      y ∈ T.W.span (p+(q-D)) ∧ y ∈ T.van f.jet s := by
  obtain ⟨z,rfl⟩ := (T.W.mem_span ..).mp
    (T.W.span_mono (le_add_of_nonneg_right A.start) hp)
  have h := FM.le_iff.mp (t.sweep A f s) (x := z)
  simp only [FM.mem_inf, mem_back, add_sub_cancel_right, ← Stage.emb_mem_kernel,
    ← Stage.emb_mem_van, FM.mem_sup] at h
  obtain ⟨a, ha, b, ⟨⟨hb,hb'⟩,hb''⟩,rfl⟩ := h ⟨⟨hp,hx⟩,hf⟩
  exact ⟨_, hb', by simpa using ha, by rwa [← add_sub_assoc], hb''⟩

theorem sweep_union
    {x} (hx : x ∈ T.kernel (I.job u)) (hp : x ∈ T.W.span p) :
    ∃ y ∈ T.kernel (O.job u), x-y ∈ T.van (u.index c) d ∧ y ∈ T.W.span (p+(q-D)) := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (Arc.Fresh u))
  obtain ⟨_,h,k,l,-⟩ := t.sweep_union_extra A f 0 hx hp (by simp)
  exact ⟨_,h,k,l⟩

theorem split [IsEmpty α] (hD : D = 0)
    (h : Disjoint (T.kernel (O.job u)) (T.van (u.index c) d)) :
    T.Split (O.job u) {(u.index c,d)} q := by
  subst D
  refine ⟨A.start,h,fun p => ?_⟩
  obtain ⟨f⟩ := (inferInstance : Nonempty (Arc.Fresh u))
  have := t.sweep A f 0 (y := p+q)
  rw [Stage.cut_table (I := I), iInf_of_empty, Stage.jet_zero, inf_top_eq, inf_top_eq,
    back_zero, top_inf_eq, inf_top_eq, sup_comm, back] at this
  rw [Stage.cut_singleton]
  simpa using this

end Trained

/-- Joint vanishing criterion: enough conditions at distinct points. -/
theorem Trained.table_bot (t : T.Trained w) {δ : Type} [Fintype δ]
    (u : Ori) (L : Table δ) (h : u.aperture ≤ ∑ i, L.depth i)
    (inj : Set.InjOn L.point {i | L.depth i ≠ 0}) :
    T.kernel (L.job u) = ⊥ := by
  classical
  obtain ⟨f⟩ := (inferInstance : Nonempty (Arc.Fresh u))
  have := f.arith
  have : Pencil.line.IsArith := f.arith false
  obtain ⟨F,hF⟩ := (eventually_all.mpr
    (fun i => Pencil.line.eventually_goodPoint (L.point i))).exists
  apply (T.kernel_eq_bot_iff _).mpr
  intro y
  let p := y.width • H
  have hp : p.Valid F := Valid.H.smul _
  let W := t.global (q := y) f.program hp (by simp [p])
  apply W.eq (W.pair_table hF) W.bot
  let s := Finset.univ.filter (fun i => L.depth i ≠ 0)
  have hi : Set.InjOn L.point (↑s) :=
    inj.mono (fun i hi => (Finset.mem_filter.mp hi).2)
  let pts := s.image L.point
  have pre (b) (hb : b ∈ pts) := Finset.mem_image.mp hb
  let r (b) := if hb : b ∈ pts then L.depth (pre b hb).choose else 0
  have he (i) (hi' : i ∈ s) : r (L.point i) = L.depth i := by
    have hb := Finset.mem_image_of_mem L.point hi'
    unfold r; rw [_root_.dite_eq_left hb]
    exact congrArg L.depth (hi (pre _ hb).choose_spec.1 hi' (pre _ hb).choose_spec.2)
  have endpt : (⨅ b ∈ pts, f.flag w F p b (r b)) = ⊥ := by
    refine Canvas.iInf_jetScore_eq_bot (C := f.program.canvas w F)
      (P := f.program.P) (i := false) (r := r) hp ?_ ?_
    · intro b hb; obtain ⟨i,-,rfl⟩ := pre b hb; exact hF i
    · change u.aperture ≤ ∑ b ∈ pts, r b
      rw [Finset.sum_image hi, Finset.sum_congr rfl he, Finset.sum_filter_of_ne (fun _ _ => id)]
      exact h
  apply bot_unique
  rw [← endpt]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨i,hi',rfl⟩ := pre b hb
  rw [he i hi']
  exact iInf_le _ i

end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
