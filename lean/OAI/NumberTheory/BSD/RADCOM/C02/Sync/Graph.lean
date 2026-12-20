module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Console
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has

/-!
# Synchronizing matrix graphs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open Graph

variable {F : Frame} [Copies F] {K : Type} [Field K]

namespace Passage

variable {σ : Type*} {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] {z : σ → ℝ}

lemma neg_anchor (p : Passage U W z) {A : F} (t : ℝ) :
    p.Rel (fun i => AR.anchor (-(z i * t))) (AR.anchor (-t) : W A) := by
  simpa only [mul_neg] using p.anchor (A := A) (-t)

lemma axes (p : Passage U W z) {A : F} (I : Slots) (src : I → Bool) (t : ℝ) :
    p.Rel (fun i => G.stack I (fun j => if src j then AR.anchor (-(z i*t)) else 0))
      (G.stack I (fun j => if src j then (AR.anchor (-t) : W A) else 0)) := by
  refine p.stack I (f := fun j i => if src j then AR.anchor (-(z i*t)) else 0) ?_
  intro j
  split
  · simpa [*] using p.neg_anchor (A:=A) t
  · simpa [*] using p.zero (A:=A)

lemma plots (p : Passage U W z) {A : F} {g : Plots K W A} {t : ℝ}
    (f : ∀ i, Plots K (U i) A)
    (h : ∀ᶠ i in p.filter, Laws (z i*t) (f i))
    (rel : ∀ {I n} (c : Code K I n), p.Rel (fun i => f i c) (g c)) :
    Laws t g where
  range c := ⟨(p.neg_anchor _).le (rel c) (h.mono fun _ H => (H.range c).1),
    (rel c).le p.zero (h.mono fun _ H => (H.range c).2)⟩
  shape c := by
    refine (rel c).size_sq.eq ((rel c).len.mul (-t)) ?_
    filter_upwards [p.positive, h] with i pos H
    rw [div_pow, H.shape c]
    field_simp
  axes c hc := (rel c).eq (p.axes _ c.src t) (h.mono fun _ H => H.axes c hc)
  sum J I L n e c u hu := (rel u).eq ((p.stack J fun j => rel (c j)).act _)
    (h.mono fun _ H => H.sum J I L n e c u hu)
  cyl I n m k e c u hu := (rel u).eq (((rel c).ten p.zero).act _)
    (h.mono fun _ H => H.cyl I n m k e c u hu)
  swap n m k e u hu := (rel u).eq
    ((((p.neg_anchor t).pairStack p.zero).mix .two dualShear).act _)
    (h.mono fun _ H => H.swap n m k e u hu)

end Passage

namespace Console

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν} {S : Signals F} {r : R.Beat → Room S}

private lemma rank_reading (C : Console r) (v : P) {A : F}
    (x y : S.Var A) (u B : ℝ)
    (samples : ∀ i t, 0 < t →
      |len ((R.zoom r i).play x t ⊔ (R.zoom r i).play y t) + t*u| ≤ B) :
    -len (C.g.v x ⊔ C.g.v y) = u := by
  let d := C.g.d v
  let f (t : ℝ) := len ((C.localRoom v).play x t ⊔ (C.localRoom v).play y t)
  have hf (t : ℝ) (ht : 0 < t) : |f t + t*u| ≤ B := by
    let w := C.wire v
    have e := ((w.rel x ht.le).sup (w.rel y ht.le)).len_one.add (w.p.const (t*u))
    exact abs_le.mpr ⟨(w.p.const (-B)).le e (.of_forall fun _ =>
      (abs_le.mp (samples _ t ht)).1), e.le (w.p.const B) (.of_forall fun _ =>
      (abs_le.mp (samples _ t ht)).2)⟩
  have hf' : Tendsto (fun t => f t / t) atTop (𝓝 (len (C.g.v x ⊔ C.g.v y))) :=
    ((d.rel x).sup (d.rel y)).len
  suffices len (C.g.v x ⊔ C.g.v y) + u = 0 by linarith
  refine tendsto_nhds_unique (hf'.add_const u) ?_
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=B)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change ‖f t / t + u‖ ≤ B / t
  rw [Real.norm_eq_abs, show f t / t + u = (f t + t*u)/t by field_simp,
    abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (hf t ht) ht.le

lemma graph [Nonempty P] (C : Console r) (vals : P → K → ℝ)
    (h : HasSample K vals Rhythm.Beat.v (R.zoom r)) :
    Has K vals (fun _ => True) C.g.stage := by
  intro t ht
  obtain ⟨s⟩ := h t ht
  inhabit P
  have laws {a : ℝ} (ha : 0 < a) :
      Laws a (fun c => (C.localRoom default).play (s.signal c) a) := by
    let w := C.wire default
    refine w.p.plots (fun i {_ _} c => (R.zoom r (w.beat i)).play (s.signal c) a)
      (.of_forall fun i => ?_) (fun c => w.rel _ ha.le)
    rw [one_mul]; exact s.laws _ a ha
  refine ⟨{
    U := s.U
    fine := s.fine
    A := s.A
    g := fun c => C.g.v (s.signal c)
    bound := fun c => (C.g.bound _).trans (WithTop.coe_le_coe.mpr (s.bound c))
    laws := ?_
    rank := ?_
    spec := ?_
  }⟩
  · change Laws 1 (fun c => C.g.v (s.signal c))
    let d := C.g.d default
    refine d.passage.plots (fun t {_ _} c => (C.localRoom default).play (s.signal c) t)
      (d.passage.positive.mono fun t ht => ?_) (fun c => d.rel _)
    rw [mul_one]; exact laws ht
  · intro I n c c'
    obtain ⟨x, B, hx, hB⟩ := s.rank c c'
    rwa [← C.rank_reading default _ _ x B hB] at hx
  · intro v I n c c' d u _ close hu b
    exact ((C.g.d v).R_var _ hu.le).trans
      ((((C.wire v).rel (s.signal c) hu.le).eq ((C.wire v).rel (s.signal c') hu.le)
          (.of_forall fun a => s.spec ((C.wire v).beat a) c c' d u close hu b)).trans
        ((C.g.d v).R_var _ hu.le).symm)

end Console
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
