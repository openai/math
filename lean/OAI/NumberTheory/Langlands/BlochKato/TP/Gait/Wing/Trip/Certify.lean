module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Slip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Latitude
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Glacier
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Criterion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Box.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded
import Mathlib.Tactic.LinearCombination

/-! Cold corner, transportation, and the deflection criterion. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

/-! No sections on the edge at the negative corner. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Trip

variable {I : Batch} {t : Trip K I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}

namespace Road

variable (h : t.Road)
include h

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma loss_x : t.p^2 + t.load (t.p^5) ≤ t.load (t.p^10) :=
  (add_le_add_left ((h.hot.grow 2 5 (by decide)).trans (h.load_le (h.swell 5))) _).trans (by
    unfold load
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← two_mul]
    exact h.hot.two _ _ (by decide))

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma loss_y : t.p^2 + t.width t.y ≤ t.load (t.p^3) := by
  have k : t.width t.y ≤ t.p^2 := (h.hot.big _).trans (h.hot.poly _ (by decide))
  apply le_trans (add_le_add_right k _)
  rw [← two_mul]
  exact (h.hot.two 2 3 (by decide)).trans (h.load_le (h.swell 3))

lemma cold (era : Pixel.EraAPI K) (use : P.Use F) (e : P.b = t.d.b) :
    (F.slot {t.cut} t.bx).Van 0 := by
  apply freeze use.loom.pos (h.monic use _ (h.swell 5)) (h.monic use _ (h.swell 3))
    (h.freeze_guard era use)
  apply frozen use.loom.toAligned h.ne h.cut_nonneg
  rw [show P.bed I = t.bed P.P by unfold Panel.bed bed; rw [e]]
  apply (h.mild P.P).cold h.ne
  · simp [stamp, t.bx_rect]
  · rw [Bed.w_sub, Bed.w_add, h.w_bx, t.shift_stamp, t.shift_stamp]
    simp [h.ne.symm]
    linear_combination h.loss_x
  · rw [Bed.w_sub, Bed.w_add, h.w_bx, t.shift_stamp, t.shift_stamp]
    simp [h.ne]
    linear_combination h.loss_y

end Road

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Butterfly measuring mismatch after relay discounts. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Trip

variable {I : Batch} {t : Trip K I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}

open REC Fabric.Op CX

lemma Road.strong (h : t.Road) (use : P.Use F) : Strong pureFees F {t.cut} := by
  rintro ⟨a, b⟩ (hb : b = 0) nn
  subst b
  have he : a = ∑ i ∈ a.support, Finsupp.single i (a i) := by
    exact (Finsupp.sum_single a).symm
  change F.Monic _ (rect a)
  rw [he, map_sum]
  refine Finset.sum_induction _ _ (fun _ _ => monic_add) ?_ ?_
  · simpa using h.regular use t.x (show (0 : HP I K) ≤ 0 from le_rfl)
  · exact fun i _ => h.regular use i (nn.1 i)

namespace Run

variable (h : t.Run) {J : Type} [Fintype J]
  {u : Voice F J t.bx} {n : Voice F J t.by'}
  {s : J → F.W t.a} {z : J → F.W t.b}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma beat (f : Mat F J {t.cut} t.fare)
    (strong : Strong pureFees F {t.cut})
    (hx : ∀ i, Pairs F t.bx t.ix t.a (u i) (s i))
    (hy : ∀ i, Pairs F t.by' t.iy t.b (n i) (z i))
    {c} {g : Mat F J {t.cut} c} (same : Same pureFees f g) (pay : t.by' + c ≤ t.bx)
    (i : J) :
    h.box.Flies ((see {t.cut} u) i - (mh g 1 pay (see {t.cut} n)) i)
      (delta (f i) h.a_v h.b_v (s i) z) := by
  rw [mh_apply, delta]
  apply Cross.Butterfly.sub
  · obtain ⟨_, k⟩ := hx i
    exact (Box.Flies.restrict k (Set.empty_subset {t.cut})).extend h.box h.ix_g h.off_x h.a_v
  · apply Cross.sum
    intro j _
    obtain ⟨_, k⟩ := hy j
    exact (Box.Flies.restrict k (Set.empty_subset {t.cut})).double strong same i j h.box pay
      h.iy_g (h.off_y pay) h.b_v

lemma mismatch (era : Pixel.EraAPI K) (use : P.Use F)
    (hx : ∀ i, Pairs F t.bx t.ix t.a (u i) (s i))
    (hy : ∀ i, Pairs F t.by' t.iy t.b (n i) (z i))
    (f : Mat F J {t.cut} t.fare) :
    ∃ b : J → (F.slot {t.cut} t.bx).H 1,
      (Span f u n ↔ ∀ i, b i = 0) ∧
      ∀ i, h.box.Flies (b i) (delta (f i) h.a_v h.b_v (s i) z) := by
  classical
  have paid : Ready F {t.cut} t.fare t.bx t.by' := h.toRoad.paid era use
  obtain ⟨_, _, a, r, c, d, pay⟩ := paid
  have same := Same.relay_comp f a r c d
  have strong := h.toRoad.strong use
  refine ⟨_, ?_, h.beat f strong hx hy same pay⟩
  rw [span_iff strong same pay]
  simp only [sub_eq_zero]
  exact ⟨fun e i => congrFun e.symm i, fun e => (funext e).symm⟩

end Run

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! The criterion after a shift. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Trip

variable {I : Batch} {t : Trip K I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}

open CX Echo

namespace Run
variable (h : t.Run) (era : Pixel.EraAPI K)
  {L : Dust F} (u : L.Boarded P.Use) (e : P.b = t.d.b)

include h era e

lemma shift_iff {b : (L.X.slot {t.cut} t.bx).H 1} {z : L.X.slot {t.cut} t.v}
    (k : h.box.Flies b z) {m : HZ} (hm : Den m) :
    b = 0 ↔ Deflected h.g_v h.w_v (((u.toOK.shift_goes hm).map {t.cut} t.v).f z) := by
  have good : L.Good {t.cut} := u.good (by
    intro G _ c hc s hs hn
    obtain rfl : c = t.cut := hc
    have : s = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
      hn ((Set.mem_singleton_iff.mp (hs hy)) ▸ hy))
    rw [this]
    exact G.monic_empty h.toRoad.cut_nonneg)
  have inj := good.shift_mono hm t.bx 1 (h.toRoad.cold era (u.fog_use _) e)
  rw [Box.Flies.shift_criterion (u.toOK.shift_goes hm) k inj (h.pullback era (u.fog_use _))]
  constructor <;> rintro ⟨a, ha, b, hb, eq⟩ <;> exact ⟨a, ha, b, hb, eq.symm⟩

theorem criterion {J : Type} [Fintype J] (M : Roll L.X J) :
    t.Criterion u.toOK M := by
  intro v n s z m hm ha hb hg hw hx hy
  obtain ⟨b, detect, flies⟩ := h.mismatch era u.X_use hx hy (M.move t.x t.y t.E t.fare)
  exact detect.trans (forall_congr' fun i => h.shift_iff era u e (flies i) hm)

end Run

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
