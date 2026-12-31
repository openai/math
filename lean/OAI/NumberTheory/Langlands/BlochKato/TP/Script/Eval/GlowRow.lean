module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.GlowGlass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowPattern
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Resolver
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Equations for hue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic
variable [Division] {d : Type} [Fintype d]
variable [TorsionData] [TorsionLaws]

open Classical in
def hueRow {l : Lens (Vect d)} (hl : l.Valid) (i j : l.Index) : Row d l.Index where
  W := band l
  nonneg := by
    obtain ⟨v,e⟩ := band_sq l
    rw [e]
    exact (Width.nonneg_sq v).smul (by norm_num)
  coeff a := (if j = a then pull l.v (l.theta i) else 0) -
    (if i = a then pull l.v (l.theta j) else 0)
  mem _ := by
    apply Submodule.sub_mem <;> split
    · exact gamma_of_unary (hl _) _
    · exact Submodule.zero_mem _
    · exact gamma_of_unary (hl _) _
    · exact Submodule.zero_mem _

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script
open scoped Ac

attribute [local instance] scriptScalar stageSea

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

variable [PencilExtension.{0}] [Phases]
variable {l : Lens (Vect d)}

def liftStep (l : Lens (Vect d)) : g.Step := g.radiant.next g.root l

omit [Phases] in
lemma lift_val : (g.liftStep l).val = band l := by
  simpa only [show g.root.val = 0 from rfl, sub_zero] using! g.radiant.next_width g.root l

def spark (c : Param d) (i : l.Index) :=
  g.ray.go g.root (g.liftStep l) (chip l c i)

def flame (c : Param d) (v : El (Vec l.Index g.master.space)) (i j : l.Index) :=
  g.spark c i (proj g.master.space j v) - g.spark c j (proj g.master.space i v)

lemma flame_zero (c v) : v ∈ g.hue c l ↔ ∀ i j, g.flame c v i j = 0 := by
  simp [hue, Ray.Radiant.color,wedge,wedgeMap,flame,spark,-Sum.forall]
  rfl

variable [HaveManyScalars] {g} {D : B.R.G} (p : g.Port D)

lemma Port.read_spark (c) (i : l.Index) (x) :
    p.read (g.liftStep l) (g.spark c i x) =
      p.still.look (band l) (chip l c i) (p.read g.root x) := by
  rw [spark,← Mor.seq_apply,p.go_read,Mor.seq_apply]
  rw [show g.root.val = 0 from rfl,g.lift_val]
  rfl

lemma Port.tests (hl : l.Valid) (c) (v : El (Vec l.Index g.master.space)) (i j) :
    p.still.Tests c (hueRow hl i j) (fun k => p.read g.root (proj g.master.space k v)) ↔
      p.read (g.liftStep l) (g.flame c v i j) = 0 := by
  rw [flame,Mor.map_sub,p.read_spark,p.read_spark]
  simp only [Still.Tests,hueRow,map_sub,Mor.sub_apply,Finset.sum_sub_distrib,chip]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp
  all_goals simp +contextual [@eq_comm _ j,@eq_comm _ i]

variable (g)

/-- Platen data with ports attached. -/
structure Plate (D : B.R.G) where
  J : Type
  [fin : Fintype J]
  blocks : J → B.R.G
  cut : BiproData.On blocks g.master.space
  x : J → g.Port D
  y : ∀ j, g.Port (blocks j)
  match_cut j : cut.proj j = (y j).read g.root

attribute [instance] Plate.fin

namespace Plate
variable {g} (P : g.Plate D)

def platen : Platen d g.master.space where
  D := D
  J := P.J
  B := P.blocks
  cut := P.cut
  first j := (P.x j).read g.root
  x j := (P.x j).still
  y j := (P.y j).still

lemma back (hl : l.Valid) (c v) (i j) :
    P.platen.back.Tests c (hueRow hl i j) (fun k => proj g.master.space k v) ↔
      ∀ m, (P.y m).read (g.liftStep l) (g.flame c v i j) = 0 := by
  have eq (x) : x = 0 ↔ ∀ m, P.platen.cut.proj m x = 0 := by
    refine ⟨by rintro rfl; simp, fun h => ?_⟩
    rw [← Mor.aid_apply x,← P.platen.cut.total,Mor.sum_apply]
    simp [h]
  rw [Still.Tests,eq]
  refine forall_congr' fun m => ?_
  rw [Mor.map_sum, ← (P.y m).tests hl]
  simp only [← Mor.seq_apply,Mor.seq_assoc,P.platen.back_look]
  simp only [Mor.seq_apply]
  erw [Still.Tests,← P.match_cut]
  rfl

variable [PhaseLaws] [UnaryLaws] [SetupPricesAPI] [PennantAPI]

lemma resolves (hl : l.Valid) {A : ∀ i : g.Step, Sb (g.deck i).space}
    (h : g.ray.Filtering A)
    (hj : ∀ x ∈ A (g.liftStep l),
      (∀ m, x ∈ g.ker (g.liftStep l) (P.y m).slot) → x = 0) :
    P.platen.Resolves (A g.root) (fun c => g.hue c l) := by
  classical
  refine ⟨Finset.univ.image (fun z : l.Index × l.Index => hueRow hl z.1 z.2), ?_, ?_⟩
  · intro c v hv m r hr
    obtain ⟨⟨i,j⟩,-,rfl⟩ := Finset.mem_image.mp hr
    exact ((P.x m).tests hl ..).mpr (by rw [(g.flame_zero _ _).mp hv,Mor.map_zero])
  intro c v hv
  simp only [Finset.forall_mem_image,Finset.mem_univ,forall_true_left,Prod.forall,P.back,g.flame_zero]
  refine forall_congr' fun i => forall_congr' fun j => ⟨fun e _ => by rw [e,Mor.map_zero], ?_⟩
  intro hy
  apply hj
  · apply Sb.sub_mem
    all_goals apply h.send _ _ _ _ (hv _)
    all_goals rw [show g.root.val = 0 from rfl, sub_zero,g.lift_val]; exact chip_mem hl _ _
  · intro m
    rw [← (P.y m).ker_read,Mor.mem_ker]
    exact hy m

end Plate
end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
