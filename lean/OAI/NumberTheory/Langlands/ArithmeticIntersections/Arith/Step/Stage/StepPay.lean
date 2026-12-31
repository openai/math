module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Step
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coordinated step degree linear valuations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


namespace Step.Stage

open Set MeasureTheory
open scoped NNReal

variable {X : Type*} [CompleteLattice X] {s : Stage X}

abbrev Flag (s : Stage X) := {F : Score X // s.Valid F.ge}
abbrev Test (s : Stage X) := ℝ≥0 × {x // s.ok x}

variable {Y : Type*} [CompleteLattice Y] [Ranked Y]

def bonus (J : List (Test s)) (g : CompleteLatticeHom X Y) (y : Y) : ℝ :=
  (J.map fun p => (p.1 : ℝ) * rk (g p.2.val ⊓ y)).sum

@[simp] theorem bonus_nil (g : CompleteLatticeHom X Y) (y : Y) :
    bonus (s := s) [] g y = 0 := rfl

@[simp] theorem bonus_append (J K : List (Test s)) (g : CompleteLatticeHom X Y) (y : Y) :
    bonus (J ++ K) g y = bonus J g y + bonus K g y := by simp [bonus]

universe u

theorem flagPay (F₀ : Flag s) :
    ∃ (J : List (Test s)) (c : ℝ),
      ∀ {Y : Type u} [CompleteLattice Y] [Ranked Y] [CutOK Y]
        (g : CompleteLatticeHom X Y) (y : Y),
        (proj F₀.val g).degree y = ↑(bonus J g y - c * rk y) := by
  classical
  rcases F₀ with ⟨F,h,h'⟩
  obtain ⟨a,b,ha,hb,hu,hl⟩ := endpoints h
  let T := ↥(range F.ge)
  let : Fintype T := h.fintype
  let B (x : T) := Ioc a b ∩ {t | F.ge t = x}
  have m (x : T) : MeasurableSet (B x) :=
    measurableSet_Ioc.inter (OrdConnected.measurableSet ⟨by
      intro t (ht : F.ge t = _) u (hu : F.ge u = _) z hz
      exact le_antisymm ((F.ge_antitone hz.1).trans ht.le)
        (hu.ge.trans (F.ge_antitone hz.2))⟩)
  have ok (x : T) : s.ok x.val := by obtain ⟨_,t,rfl⟩ := x; exact h' t
  let p (x : T) : Test s := ⟨⟨volume.real (B x),measureReal_nonneg⟩,x,ok x⟩
  refine ⟨Finset.univ.toList.map p, volume.real (Ioc a 0), ?_⟩
  intro Y _ _ _ g y

  let f (x : T) := (B x).indicator (fun _ => rk (g x.val ⊓ y))
  have msum (t) : ∑ x, f x t = if t ∈ Ioc a b then rk (y ⊓ g (F.ge t)) else 0 := by
    rw [Finset.sum_eq_single (⟨_, mem_range_self t⟩ : T)]
    · simp [f, B, indicator, inf_comm]
    · intro x _ hx
      exact indicator_of_notMem (fun ht => hx (Subtype.ext ht.2.symm)) _
    · simp
  have eq (t) : rk (y ⊓ g (F.ge t)) - (if t ≤ 0 then rk y else 0) =
      ∑ x, f x t - (Ioc a 0).indicator (fun _ => rk y) t := by
    rw [msum]
    rcases le_or_gt t a with hta|hat
    · rw [top_unique (hu.ge.trans (F.ge_antitone hta))]
      simp [indicator, hta.not_gt, hta.trans ha]
    rcases le_or_gt t b with htb|hbt
    · simp [indicator, hat, htb]
    · rw [bot_unique ((F.ge_antitone hbt.le).trans hl.le)]
      simp [indicator, hbt.not_ge, (hb.trans hbt).not_ge]
  have hf (x) : Integrable (f x) :=
    (integrable_indicator_iff (m x)).mpr <| integrableOn_const
      ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne
  have hc : Integrable ((Ioc a 0).indicator (fun _ => rk y)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr <| integrableOn_const measure_Ioc_lt_top.ne

  have hL := (projFin (F := F) h g).bounded.l2.l1
  rw [Score.degree_apply hL, (Score.pair_ind_by_layer hL y).2]
  change (↑(∫ t : ℝ, rk (y ⊓ g (F.ge t)) - if t ≤ 0 then rk y else 0) : EReal) = _
  simp_rw [eq]
  rw [integral_sub (integrable_finsetSum _ fun x _ => hf x) hc,
    integral_finsetSum _ (fun x _ => hf x), integral_indicator_const _ measurableSet_Ioc]
  simp_rw [f, integral_indicator_const _ (m _), bonus, List.map_map, Finset.sum_map_toList]
  rfl

def send (fs : List (Flag s)) (g : CompleteLatticeHom X Y) : List (Score Y) :=
  fs.map (fun f => proj f.val g)

omit [Ranked Y] in
theorem sendFinite (fs : List (Flag s)) (g : CompleteLatticeHom X Y) :
    ∀ F ∈ send fs g, F.FiniteStep := by
  intro F h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  exact projFin f.2.1 g

theorem pay (fs : List (Flag s)) :
    ∃ (J : List (Test s)) (c : ℝ),
      ∀ {Y : Type u} [CompleteLattice Y] [Ranked Y] [CutOK Y]
        (g : CompleteLatticeHom X Y) (y : Y),
        ((send fs g).map Score.degree).sum y = ↑(bonus J g y - c * rk y) := by
  induction fs with
  | nil => exact ⟨[],0,fun _ _ => by simp [send]⟩
  | cons F fs ih =>
    obtain ⟨J,c,h⟩ := flagPay F
    obtain ⟨K,d,k⟩ := ih
    refine ⟨J ++ K,c+d,?_⟩
    intro Y _ _ _ g y
    change ((proj F.val g).degree + ((send fs g).map Score.degree).sum) y = _
    rw [Degree.add_apply, k, h, bonus_append, ← EReal.coe_add]
    congr 1; ring

end Step.Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
