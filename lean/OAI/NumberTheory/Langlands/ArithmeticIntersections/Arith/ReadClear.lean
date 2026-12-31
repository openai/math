module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
public import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.Grid.GridGen

/-!
# Clear score grids; constant reading

Clear rays generate clear grids individually and jointly in pairs.
Specializing the reading rule at constant functions gives pure-left
amplification.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

variable {R : Arith} [R.Coherent] {X Y : R.Bundle}

namespace Bundle

def ClearRay (Y : R.Bundle) (a : Score Y.Cut) : Prop :=
  ∀ t, Y.Clear (a.ge t)

lemma ClearGrid.ray {Ω : Type} [MeasurableSpace Ω] [Preorder Ω]
    {G : Grid Ω Y.Cut} (h : Y.ClearGrid G)
    {a f} (hf : G.Realizes a f) : Y.ClearRay a :=
  fun t => hf.cut_ge t ▸ h _ (hf.event_ge t)

lemma clearGrid_of_rays (h : Y.Neutral)
    {Ω : Type} [MeasurableSpace Ω] [PartialOrder Ω] [StandardBorelSpace Ω]
    {G : Grid Ω Y.Cut}
    {ι : Type*} [Countable ι] {a : ι → Score Y.Cut} (ha : ∀ i, Y.ClearRay (a i))
    {f : ι → Ω → ℝ} (hf : ∀ i, G.Realizes (a i) (f i))
    (hsep : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y) :
    Y.ClearGrid G := by
  have hc := h.isRankSub_clear
  intro s hs
  refine G.cut_induction (fun p : ι × ℚ => (hf p.1).event_ge p.2) ?_
    hc.isClosed hc.top_mem hc.bot_mem (@hc.sup_mem) (@hc.inf_mem) ?_ hs
  · intro x y hxy
    refine hsep x y fun i => le_of_not_gt fun hlt => ?_
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact h₁.not_ge (hxy (i,q) h₂.le)
  · rintro ⟨i,q⟩
    rw [(hf i).cut_ge]
    exact ha i q

variable {a b : Score Y.Cut}

lemma ClearRay.grid (ha : Y.ClearRay a) (h : Y.Neutral) :
    Y.ClearGrid a.grid :=
  clearGrid_of_rays h (fun _ : Unit => ha) (fun _ => a.realizes) fun _ _ hxy => hxy ()

lemma ClearRay.pairGrid (ha : Y.ClearRay a) (hb : Y.ClearRay b) (h : Y.Neutral) :
    Y.ClearGrid (a.pairGrid b) := by
  refine clearGrid_of_rays h (ι := Bool) (a := fun i => cond i a b) ?_
    (f := fun i => cond i Prod.fst Prod.snd) ?_ (fun _ _ hxy => ⟨hxy true,hxy false⟩)
  · rintro (_ | _)
    · exact hb
    · exact ha
  · rintro (_ | _)
    · exact a.realizes_snd b
    · exact a.realizes_fst b

lemma Neutral.clearRay_const (h : Y.Neutral) (c : ℝ) : Y.ClearRay (.constant c) := by
  intro t
  rw [Score.ge_constant]
  split
  · exact h.isRankSub_clear.top_mem
  · exact h.isRankSub_clear.bot_mem

lemma ClearRay.map (ha : Y.ClearRay a) (h : Y.Neutral)
    (φ : ℝ → ℝ) (hφ : Monotone φ) :
    Y.ClearRay (a.map φ hφ) :=
  (ha.grid h).ray (a.realizes.map _ hφ)

lemma Neutral.exists_clearGrid (h : Y.Neutral) : ∃ G : Grid ℝ Y.Cut, Y.ClearGrid G :=
  ⟨_, (h.clearRay_const 0).grid h⟩

lemma grid_mass {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] (G : Grid Ω Y.Cut) :
    G.law.real Set.univ = Y.rank := by
  rw [← G.rk_cut .univ, G.cut_univ, Sb.rk_top]
  rfl

end Bundle

namespace Specialization

variable {v : R.Place}

/-- `CanRead` for a fixed pair of bundles. -/
structure ReadPair (s : Specialization v) (len : R.C → ℝ) (X Y : R.Bundle) : Prop where
  neutral : Y.Neutral
  pos : 0 < Y.rank
  read {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω Y.Cut} :
    Y.ClearGrid G → s.ReadDeficit len X Y G

variable {s : Specialization v} {len : R.C → ℝ}

lemma CanRead.pair (h : s.CanRead len)
    (hx : X.Neutral) (hy : Y.Neutral) (hx' : 0 < X.rank) (hy' : 0 < Y.rank) :
    s.ReadPair len X Y :=
  ⟨hy,hy',h hx hy hx' hy'⟩

namespace ReadPair

variable (h : s.ReadPair len X Y) {ι : Type} [Fintype ι]
include h

lemma deficit_left (d : PosReal) (x : ι → X.Cut) :
    s.deficitAt len d (X.tensor Y) (fun i => (Sb.pair X.gen Y.gen).left (x i)) =
    Y.rank * s.deficitAt len d X x := by
  obtain ⟨G,hG⟩ := h.neutral.exists_clearGrid
  have he := (h.read hG d (f := fun _ => x) (fun i => (X.reader Y G).reads_left (x i))).2
  rw [integral_const, Bundle.grid_mass, smul_eq_mul] at he
  exact he

lemma captured_left {x : ι → X.Cut} {d : PosReal} (hx : s.Captured len d X x) :
    s.Captured len d (X.tensor Y) (fun i => (Sb.pair X.gen Y.gen).left (x i)) := by
  intro w
  rw [h.deficit_left, h.deficit_left]
  exact mul_le_mul_of_nonneg_left (hx w) h.pos.le

lemma loss_left (x : ι → X.Cut) :
    s.lossAt len (X.tensor Y) (fun i => (Sb.pair X.gen Y.gen).left (x i)) =
    Y.rank * s.lossAt len X x := by
  simp only [lossAt,h.deficit_left,Real.mul_iSup_of_nonneg h.pos.le]

end ReadPair

end Specialization

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
