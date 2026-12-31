module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage.Weft
public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer.AllPane
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Stitching J bounds on a pane

We need the assay bound at variable thermal temperature. Read it
instead at the positive limit temperature (or use zero reading if
the limit is zero). By recovery, mixed Lipschitz error along the
spot tends to zero.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage

open Analysis.Langlands

open EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {o : Bool} {Y : Sky T}
    {D : Deck} (s : Y.Stage o D) (N : ℕ → ℕ+)

variable {f : Age T.music.G}

def pane (hf : T.music.Tile f) : (s.lining N).Pane f :=
  (s.lining N).allPane hf (fun _ => TimeGroup.kappa_preserving _ (B.C.tr_surjective _))

def spot {hf : T.music.Tile f} {w : (s.lining N).Spot f} (hw : (s.pane N hf).sees w) : Y.Spot :=
  ⟨w.U.1,hw⟩

lemma sees {hf : T.music.Tile f} {w : (s.lining N).Spot f} (hw : (s.pane N hf).sees w) :
    Y.Sees (s.spot N hw) w.z := w.tendsto

lemma dist_at (h : (s.lining N).Iso) (x y : D.X) (w : Y.Spot) :
    Tendsto (fun p => dist ((s.lining N).rep p.1 x) ((s.lining N).rep p.1 y))
      w.f (𝓝 (dist x y)) := by
  have h := h x y
  change Tendsto (fun _ => 1 * _) Y.V.f _ at h
  simp only [one_mul] at h
  exact h.comp w.fst

private lemma lower_move {α : Type} {l : Filter α} {a b g : ℝ} {J J' F G : α → ℝ}
    (base : Lower l J b) (lip : ∀ i, J i - J' i ≤ F i) (f : Tendsto F l (𝓝 0))
    (hg : Tendsto G l (𝓝 g)) (p : 0 < g) (q : a*g ≤ b) :
    Lower l (fun i => J' i / G i) a := by
  have h : Lower l J' (a*g) := by
    refine ((base.sub f).mono ?_).weak (by simpa)
    exact Eventually.of_forall fun i => show J i - F i ≤ J' i from by linarith [lip i]
  obtain ⟨t,ht,e⟩ := h.support
  have low := Lower.of_tendsto (ht.div hg p.ne')
  rw [mul_div_cancel_right₀ a p.ne'] at low
  exact low.mono ((hg.eventually (lt_mem_nhds p)).mono
    fun i hi => div_le_div_of_nonneg_right (e i) hi.le)

variable {t : Brush T (T.reg · s.a)} {M : ℝ} {g j : Age T.music.G}
    {r : T.music.Time → ℝ} {c : ℝ}

private lemma move (h : Y.Ready) (d : s.Shift t M g j r c)
    (iso : (s.lining N).Iso) (hg : Continuous g) (hj : Continuous j)
    (x y : D.X) (w : Y.Spot) (z : T.music.Time) (hz : Y.Sees w z)
    (p : 0 < g z) (a b : ℝ) (q : a * g z ≤ j z * b)
    (say : 0 < j z → s.Says t w x y b (j z)) :
    Lower w.f (fun I => s.rayJ t x y I.1 I.2 (j (T.blur _ I.2)) / g (T.blur _ I.2)) a := by
  have nn u : 0 ≤ j u := d.nonneg u
  have low : Lower w.f (fun I => s.rayJ t x y I.1 I.2 (j z)) (j z * b) := by
    rcases (nn z).eq_or_lt with e|e
    · rw [← e,zero_mul]
      simpa only [s.rayJ_zero h] using Lower.const (l:=w.f) 0
    exact say e
  refine lower_move low (fun I => s.rayJ_bound N h d x y _ _ (nn _) (nn _)) ?_
    ((hg.tendsto z).comp hz) p q
  have i := (tendsto_const_nhds (x := j z)).sub ((hj.tendsto z).comp hz)
  simpa only [sub_self, abs_zero, zero_mul, mul_zero] using!
    (s.dist_at N iso y x w).mul (i.abs.mul_const (Real.sqrt M))

theorem hot (hf : T.music.Tile f) (h : Y.Ready) (iso : (s.lining N).Iso)
    (d : s.Shift t M g j r c) (hg : Continuous g) (hj : Continuous j)
    (gpos : ∀ z, 0 < f z → 0 < g z)
    {χ : ℝ} (hc : χ ≤ c)
    {test : T.music.Time → D.X → D.X → ℝ → Prop}
    (say : ∀ w z, Y.Sees w z → 0 < f z →
      ∀ x y a, test z x y a → ∃ b, a * g z ≤ j z * b ∧
        (0 < j z → s.Says t w x y b (j z))) :
    (s.pane N hf).Hot g r χ test := by
  choose v hot read using s.hotStep N h d
  refine ⟨_,_,v, Eventually.of_forall hot, tendsto_const_nhds, (Lower.const c).weak hc, ?_⟩
  intro w hw x y a test
  obtain ⟨b,q,m⟩ := say _ _ (s.sees N hw) w.pos _ _ _ test
  exact (s.move N h d iso hg hj x y _ _ (s.sees N hw) (gpos _ w.pos) a b q m).congr
    (Eventually.of_forall fun _ => (read _ _ _ _).symm)

end OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage
