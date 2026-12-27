module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Channel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid

/-!
# From square tests to a single window

Suppose a sandwich identity holds on every matched square. Then
it holds on matched pairs of slots with a window cut just on x. We
pass through double slots (unequal widths), using restriction for
the first step and high-slot detection for the second.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log Current QSlot

namespace Panel

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)

def single (σ : Bench p) (d) := [σ.win .fst d]
def double (σ : Bench p) (d w) := σ.win .snd w :: single σ d

lemma live_single (d) : Live P.X (single σ 1) (single σ d) :=
  window_live P.X p σ.x d

lemma sub_double (d w) : Restr P.X (single σ d) (double σ d w) :=
  killed_of_subset _ (List.subset_cons_self ..)

lemma live_double (d w) : Live P.X (single σ 1) (double σ d w) :=
  (P.live_single d).res (P.sub_double d w)

lemma live_sq (m) : Live P.X (single σ 1) (σ.square m) :=
  P.live_win m .fst

lemma restr_double {m d w} (hd : d ≤ m) (hw : w ≤ m) :
    Restr P.X (σ.square m) (double σ d w) := by
  intro v hv
  obtain ⟨(_|_),rfl⟩ := (σ.mem_square ..).mp hv
  · exact (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)).mono
      ((σ.win .fst).monotone' hd)
  · exact (QSlot.killed _ List.mem_cons_self).mono ((σ.win .snd).monotone' hw)

lemma dense_single (d) :
    Across.DensePath (ray p σ.I) (QSlot P.X (single σ d)) :=
  densePath (P.layer.S.sheaf.qslot _)

private lemma heavy (p : Nat.Primes) (b : ℝ) :
    ∃ w, b ≤ mass (windowPole (RefinedPole p) p w).val := by
  have e (w : ℝ≥0) : mass (windowPole (RefinedPole p) p w).val = w * Phase.period p := by
    simp [windowPole, Pole.window_eq, Phase.period]
  refine ⟨(b / Phase.period p).toNNReal,?_⟩
  rw [e]
  exact (div_le_iff₀ (Phase.period_pos p)).mp (le_max_left ..)

lemma detect_double (d) (a : σ.Tw) :
    ∃ w, Mono ((Γmap (res _ _ _ (P.sub_double d w))).app a) := by
  obtain ⟨b,hb⟩ := a.seam.exists_fits
  obtain ⟨w,hw⟩ := heavy p ((b + 0 + a.width) σ.y)
  exact ⟨w, P.layer.S.frame.gates_detect (vs := [σ.x]) (ws := [σ.y]) P.layer.S.sheaf
    (.cons ⟨_,window_eq_unary ..⟩ .nil) hb
    (.cons ⟨Set.mem_univ _,_,window_eq_unary ..,hw⟩ .nil) (by simp [σ.ne.symm])⟩

private lemma widen (J : Slope) (u v : ℝ≥0) :
    ∃ w : ℝ≥0, u ≤ w ∧ (v : ℝ) ≤ J.lo * w := by
  refine ⟨u ⊔ (v / J.lo).toNNReal, le_sup_left, ?_⟩
  rw [← div_le_iff₀' J.pos, ← Real.toNNReal_le_iff_le_coe]
  exact le_sup_right

abbrev Rod := TowerEnd P.X (single σ 1)

variable {J : Slope} {r} (f : P.Move P' r) (shape : Shape J r)
  (L : P.Rod) (R : P'.Rod) (L' : P.Rod) (R' : P'.Rod)
  (sq : ∀ {a b m m'} (h : Sq σ r m m' a b),
    Line f (P.live_sq m) (P'.live_sq m') h L R L' R')
  {a b : σ.Tw} {d e : ℝ≥0}
include shape sq

private lemma dbl {u v} (h : Corners r (double σ d u) (double σ e v) a b) :
    Line f (P.live_double d u) (P'.live_double e v) h L R L' R' := by
  obtain ⟨w,h1,h2⟩ := widen J (d ⊔ u) (e ⊔ v)
  have k := square_corner σ shape h.top h2
  obtain ⟨hd,hu⟩ := sup_le_iff.mp h1
  exact Line.down _ _ _ k (P.restr_double hd hu)
    (P'.restr_double le_sup_left le_sup_right) h (sq k)

private lemma sec_single (h : Corners r (single σ d) (single σ e) a b) :
    Across.sec (edge f (P.live_single d) (P'.live_single e) h L R) =
      Across.sec (edge f (P.live_single d) (P'.live_single e) h L' R') := by
  obtain ⟨v,hv⟩ := detect_double P' e b
  obtain ⟨u,-,hu⟩ := widen J d v
  have k : Corners r (double σ d u) (double σ e v) a b :=
    (shape.win_corner h.top σ.y u v hu).append h
  exact Line.sec_eq f _ _ h (P.sub_double d u) (P'.sub_double e v) k hv
    (dbl P P' f shape _ _ _ _ sq k)

lemma through [PreservesColimitsOfShape (Cut ℝ) P.F]
    (h : Corners r (single σ d) (single σ e) a b) :
    Line f (P.live_single d) (P'.live_single e) h L R L' R' :=
  Line.high f _ _ h (P.dense_single _) (P'.dense_single _).op
    (fun c w => ⟨_, sec_single P P' f shape L R L' R' sq ((shape.corners ..).bump h c w)⟩)

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
