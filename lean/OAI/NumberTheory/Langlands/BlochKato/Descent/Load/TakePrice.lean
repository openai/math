module

public import OAI.NumberTheory.Langlands.BlochKato.SalvageAPI
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Rotate
import OAI.NumberTheory.Langlands.BlochKato.Descent.Readback

/-!
# Refinements give the same price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN
open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A Y : Lab finiteKit}

variable {K : Kit F}
variable {ι : Type}

variable {κ : Type}

namespace Descent.Load

open Analysis.Langlands

variable (l : Load ι κ)

def score {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] (x : ι → Score2 E) :
    κ → Score2 E :=
  fun j => (x (l.prev j)).scale (l.weight j)

@[simp] theorem take_zero : l.take 0 = 0 :=
  funext fun _ => mul_zero _

theorem paved (n : ∀ j, 0 ≤ l.weight j) {p : Mark.Place A} {x} (t : K.Paved p x) :
    K.Paved p (l.score x) where
  center j := by simp [score, Score.mean_scale _ (n j), t.center]
  supp j := by
    intro g h
    rw [score, Score2.smul_eq, RankMono.mapScore2_scale, ← Score2.smul_eq, t.supp _ g h]
  frame j := by
    obtain ⟨_,i,R,v,e⟩ := t.frame (l.prev j)
    exact ⟨_,i,R,_, by rw [R.point_scale v (n j),e]; rfl⟩
variable [Fintype ι] [Fintype κ]

structure Refines (l : Load ι κ) (f : ι → Age G) (g : κ → Age G) : Prop where
  nn (j) : 0 ≤ l.weight j
  span (a) : ∑ j, l.take a j • g j = ∑ j, a j • f j

namespace Refines

variable {l} {f : ι → Age G} {g : κ → Age G}

private theorem read
    {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
    (h : l.Refines f g) (t : Pitched B f) (u : Pitched B g)
    (x : ι → Score2 E) (p) :
    scan (B.rel ∘ g) (l.score x) p = scan (B.rel ∘ f) x p := by
  refine scan_eq (Kit.Rotate.tray u) (Kit.Rotate.tray t) (fun v => ?_) p
  simp only [← map_smul, ← map_sum]
  simp_rw [score, ← Score2.dilate_eq, pairing_dilate _ _ (h.nn _)]
  exact congrArg _ (h.span (fun j => pairing (x j) v))

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Fintype B.Bad] [Kit.SiteAPI]
variable (h : l.Refines f g) (v : K.Valid) (t : Pitched B f) (u : Pitched B g)
include h v t u

theorem reckoning (p : Mark.Place A) (x z) :
    K.reckoning p g (l.score x) z = K.reckoning p f x z :=
  v.meter.price_scan (Kit.Rotate.tray u) (Kit.Rotate.tray t) (v.rich_float _ _)
    (h.read t u _)

theorem reckoning_add {r : Load ι κ} (k : r.Refines f g)
    (p : Mark.Place A) (x y z) :
    K.reckoning p g (l.score x + r.score y) z = K.reckoning p f (x+y) z := by
  refine v.meter.price_scan (Kit.Rotate.tray u) (Kit.Rotate.tray t) (v.rich_float _ _)
    (fun p => ?_)
  rw [scan_additive,scan_additive]
  exact congrArg₂ _ (h.read t u x p) (k.read t u y p)

end Refines
end Descent.Load
end OAI.NumberTheory.Langlands.BlochKato
