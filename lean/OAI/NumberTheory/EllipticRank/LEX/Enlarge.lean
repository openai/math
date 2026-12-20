module

public import OAI.NumberTheory.EllipticRank.LEX.Start

/-! Spectators and trace persistence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

/-- Extension preserves active roots and uniform discounts. -/
structure Extends (τ σ : E.Trace) : Prop where
  sub : τ.roots ⊆ σ.roots
  preserves {v X Y x} : τ.Discount v X Y x → σ.Discount v X Y x

variable {τ σ : E.Trace}

lemma Extends.refl : τ.Extends τ := ⟨fun _ m => m,id⟩
lemma Extends.trans {ρ} (h : τ.Extends σ) (j : σ.Extends ρ) : τ.Extends ρ :=
  ⟨h.sub.trans j.sub, fun l => j.preserves (h.preserves l)⟩

lemma Knows.persist {A B} (h : τ.Knows A B) (e : τ.Extends σ) : σ.Knows A B where
  based l := h.based (Set.Subset.trans e.sub l)
  free d v := e.preserves (h.free d v)

lemma May.persist {A B x} (h : τ.May A B x) (e : τ.Extends σ) : σ.May A B x :=
  fun v => e.preserves (h v)

/-- A general criterion: simulated prolog. -/
lemma Extends.of_prolog (f : Clock → Clock) (tf : Tendsto f σ.far τ.far)
    (u : ∀ κ, τ.origin (f κ) = σ.origin κ)
    (l : ∀ c κ, τ.prolog c (f κ) ≤ σ.prolog c κ)
    (sub : τ.roots ⊆ σ.roots) : τ.Extends σ where
  sub := sub
  preserves := by
    intro v X Y x h δ lt
    filter_upwards [h δ lt] with c g
    filter_upwards [tf.eventually g] with κ k
    intro T

    specialize k (T + widen (σ.prolog c κ))
    rw [← add_assoc, ← add_assoc Y T, add_comm (X + T), add_comm (Y + T),
      bill_eq,bill_eq,u] at k
    rw [bill_eq,bill_eq]
    have r := Test.widen_mono (P := E.port v) (l c κ)
    have a (Z : Test (E.port v) E.Ω) :
        c.q v (σ.origin κ) (widen (τ.prolog c (f κ)) + (widen (σ.prolog c κ) + Z)) =
          c.q v (σ.origin κ) (widen (σ.prolog c κ) + Z) :=
      le_antisymm
        (c.mono _ _ (Test.add_le.mpr ⟨r.trans Test.fst_le,le_rfl⟩))
        (c.mono _ _ Test.snd_le)
    rw [a,a] at k
    linarith only [k]

def tail (τ : E.Trace) (κ : Clock) : Clock := fun i => κ (τ.rows.length + i)

lemma tendsto_tail (τ : E.Trace) : Tendsto τ.tail τ.far (fast 2) := by
  unfold tail far
  induction τ.rows.length with
  | zero => simp only [Nat.zero_add]; exact tendsto_id
  | succ n ih =>
    have rest : Tendsto Clock.rest (fast (n+2+1)) (fast (n+2)) := by
      intro S h
      exact fast.succ.mpr (.of_forall fun _ => h)
    refine (ih.comp rest).congr (fun κ => funext fun i => ?_)
    exact congrArg κ (show n+i+1 = n.succ+i by omega)

variable {s : Finset E.Root}

lemma extends_start (h : s ⊆ τ.roots) : (start s).Extends τ :=
  .of_prolog τ.tail τ.tendsto_tail (fun _ => rfl)
    (fun c κ => by rw [prolog,frozen_start,add_zero]; exact Test.fst_le) h

section
variable (τ : E.Trace) (s : Finset E.Root)

lemma roots_enlarge [DecidableEq E.Root] : (τ.enlarge s).roots = τ.roots ∪ s := by
  ext; simp [enlarge]

@[simp] lemma mem_roots_enlarge (r) :
    r ∈ (τ.enlarge s).roots ↔ r ∈ τ.roots ∨ r ∈ s := by simp [enlarge]
@[simp] lemma rows_enlarge : (τ.enlarge s).rows = τ.rows := rfl
@[simp] lemma earned_enlarge : (τ.enlarge s).earned = τ.earned := rfl
@[simp] lemma enlarge_empty : τ.enlarge ∅ = τ := by simp [enlarge]

lemma left_sub : τ.roots ⊆ (τ.enlarge s).roots := by simp [enlarge]
lemma right_sub : s ⊆ (τ.enlarge s).roots := by simp [enlarge]

lemma extends_left : τ.Extends (τ.enlarge s) :=
  .of_prolog id tendsto_id (fun _ => rfl) (fun _ _ => le_rfl) (left_sub ..)

lemma extends_right : (start s).Extends (τ.enlarge s) := extends_start (right_sub ..)

end

lemma ext (r : τ.roots = σ.roots) (l : τ.rows = σ.rows)
    (e : τ.earned = σ.earned) : τ = σ := by cases τ; cases σ; congr

lemma enlarge_eq (r : s ⊆ τ.roots) : τ.enlarge s = τ := by
  classical
  exact ext (by rw [roots_enlarge,Finset.union_eq_left.mpr r]) rfl rfl

lemma enlarge_union [DecidableEq E.Root] (τ : E.Trace) (s t) :
    τ.enlarge (s ∪ t) = (τ.enlarge s).enlarge t :=
  ext (by simp [roots_enlarge,Finset.union_assoc]) rfl rfl

lemma enlarge_comm (τ : E.Trace) (s t) :
    (τ.enlarge s).enlarge t = (τ.enlarge t).enlarge s := by
  classical
  rw [← enlarge_union, ← enlarge_union, Finset.union_comm]

lemma start_enlarge [DecidableEq E.Root] (s t : Finset E.Root) :
    (start s).enlarge t = start (s ∪ t) :=
  ext (by rw [roots_enlarge,roots_start,roots_start]) rfl rfl

lemma Supported.enlarge (h : τ.Supported) (s) : (τ.enlarge s).Supported :=
  fun _ m => (h _ m).mono (τ.left_sub s)

variable {c d : E.Chart} {v : E.Mode} {X Y : Test (E.port v) E.Ω} {A B : Exact E.Ω}

lemma bill_union [DecidableEq E.Spot] (g : Disjoint τ.roots s)
    (l : τ.Holds c) (r : d.Sound) (dis : Disjoint c d) (h : Scoped c X) (k : Scoped d Y) (κ) :
    (τ.enlarge s).bill (c ∪ d) v (X+Y) κ =
      τ.bill c v X κ + (start s).bill d v Y (τ.tail κ) := by
  classical
  have f : (τ.enlarge s).fee κ = τ.fee κ + τ.w κ * ∑ r ∈ s, r.e := by
    unfold fee
    rw [roots_enlarge, rows_enlarge, Finset.sum_union g, mul_add, add_right_comm]; rfl
  rw [bill_start, bill, bill, f, ← add_assoc]
  change (Chart.inc _ v (τ.w κ) (τ.z κ) (widen (τ.frozen κ) + X + Y) - _) +
    τ.credit v = _ + (d.inc v (τ.w κ) (τ.z κ) _ - τ.w κ * _)
  rw [Chart.union_inc dis l.sound r _ _ _ ((Scoped.widen_iff.mpr (l.frozen κ)).add h) k]
  ring

lemma Limit.enlarge {x y} (l : τ.Limit v X x) (r : (start s).Limit v Y y)
    (t : τ.Supported) (g : Disjoint τ.roots s) (h : Based τ.roots X) (k : Based s Y) :
    (τ.enlarge s).Limit v (X+Y) (x+y) := by
  classical
  obtain ⟨c,⟨_,cw⟩,hc,xc⟩ :=
    (eventually_canvas.and ((t.canvas (Set.Subset.refl _)).and h.canvas)).exists
  obtain ⟨d,⟨rd,dw⟩,yd⟩ := (eventually_canvas.and k.canvas).exists
  have dis := hc.sound.disjoint rd cw dw (Finset.disjoint_coe.mpr g)
  have hu : (τ.enlarge s).Holds (c ∪ d) :=
    ⟨hc.sound.union rd, fun _ m => (hc.rows _ m).mono Finset.subset_union_left⟩
  have hd : (start s).Holds d := ⟨rd,by simp⟩
  rw [hu.limit_iff ((xc.mono Finset.subset_union_left).add (yd.mono Finset.subset_union_right))]
  exact (((hc.limit_iff xc).mp l).add
    (((hd.limit_iff yd).mp r).comp τ.tendsto_tail)).congr
      fun _ => (bill_union g hc rd dis xc yd _).symm

lemma Valid.enlarge (l : τ.Valid v X) (r : (start s).Valid v Y) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Valid v (X+Y) where
  supported := l.supported.enlarge _
  based := (l.based.mono (left_sub ..)).add (r.based.mono (right_sub ..))
  base := by
    rw [Test.add_stamp]
    simpa using l.base.enlarge r.base l.supported g (l.stamp 0).based (r.stamp 0).based
  solid := by
    rw [Test.add_solid,Test.add_stamp]
    simpa using l.solid.enlarge r.solid l.supported g (l.solid_valid.stamp 0).based
      (r.solid_valid.stamp 0).based

lemma Valid.enlarge_q (l : τ.Valid v X) (r : (start s).Valid v Y) (g : Disjoint τ.roots s) :
    (τ.enlarge s).q v (X+Y) = τ.q v X + (start s).q v Y :=
  (l.limit.enlarge r.limit l.supported g l.based r.based).q_eq

lemma good_iff : τ.Good A ↔ ∀ v, τ.Valid v (widen A) := by
  refine ⟨Good.valid, fun h => ?_⟩
  have c : τ.Valid none A := by simpa using h none
  exact ⟨c.supported,c.based,fun v => by simpa using (h v).base⟩

lemma Good.enlarge (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Good (A+B) :=
  good_iff.mpr fun v => by rw [map_add]; exact (l.valid v).enlarge (r.valid v) g

lemma Good.enlarge_p (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).p (A+B) = τ.p A + (start s).p B :=
  l.cold.enlarge_q r.cold g

lemma Valid.spectate (l : τ.Valid v X) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).q v (X + widen (B.stamp 0)) = τ.q v X := by
  rw [l.enlarge_q ((r.stamp 0).valid _) g,r.at_zero,add_zero]

lemma Good.zero (l : τ.Good A) : τ.p (A.stamp 0) = 0 := l.cold.at_zero

lemma Good.spectate (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).p (A + B.stamp 0) = τ.p A := by
  rw [l.enlarge_p (r.stamp 0) g,r.zero,add_zero]

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
