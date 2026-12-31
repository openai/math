module

public import OAI.CategoryTheory.Langlands.Slicing.Deck
public import OAI.CategoryTheory.Langlands.Skew.Light
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Slice decks and limiting screens
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {M : Model}

/-- Integral projections indexed by subsets of the finite grids.
The asymptotic width controls the limiting profile test. -/
structure Projector (X : Bundle M) (r : ℝ) (Dk : Deck I M.w.Ω) where
  pos : 0 < r
  size_X (e : M.w.Ω) : size e X = r
  aux : Bundle M
  size_aux (e : M.w.Ω) : size e aux = 1
  map : Dk.Card → Mor (X ⊗ₒ aux) (X ⊗ₒ aux)
  top : map ⊤ = aid _
  compl : ∀ s, map sᶜ = aid _ - map s
  inf : ∀ s t, map (s ⊓ t) = map s ≫ₐ map t
  test (e : M.w.Ω) (s) (z : ℝ) (h : Tendsto (Dk.fraction s) (Dk.hear e) (𝓝 z))
      (d : ℝ≥0) (U : Sb (win d X)) (t : ℝ) (ht : 0 ≤ t) :
    see e (screen (map s) U) t = min (see e U t) (z * r)

variable {Dk : Deck I M.w.Ω} {X : Bundle M} {r : ℝ}

namespace Projector

variable (p : Projector X r Dk) {s t : Dk.Card}
  {A B : M.w.Ω → Set ℝ}

lemma gone (h : ∀ e, Dk.Shows e s ∅) :
    p.map s = 0 := by
  apply win_ext
  intro d
  rw [AF.map_zero]
  apply (len_faithful M.C).rk_eq_zero.mp
  let Y := ((win d).map (p.map s)).range.obj
  suffices ∀ e : M.w.Ω, M.w.ev e Y = 0 by
    change len M.C Y = 0
    simp only [← M.w.mean, this, integral_zero]
  intro e
  have h₀ : (M.w.ev e).profile Y 0 ≤ 0 := by
    have ht := p.test e s _ (h e).fraction d ⊤ 0 le_rfl
    rw [screen, Sb.top_tensor_top, Mor.push_top, measureReal_empty, zero_mul] at ht
    exact ht.le.trans (min_le_right ..)
  obtain ⟨b,k⟩ := M.w.torsion Y
  have he := ((M.w.ev e).profile_zero_le_iff Y 0).mp h₀ b
  rw [(M.w.ev e).h_killed k, mul_zero] at he
  exact le_antisymm he ((M.w.ev e).nonneg _)

lemma nested (h : ∀ e, Dk.Shows e s (A e)) (k : ∀ e, Dk.Shows e t (B e))
    (sub : ∀ e, A e ⊆ B e) :
    (p.map s ≫ₐ p.map t = p.map s) ∧ (p.map t ≫ₐ p.map s = p.map s) := by
  have u : p.map (s ⊓ tᶜ) = 0 := p.gone fun e => by
    rw [← (disjoint_compl_right.mono_left (sub e)).inter_eq]
    exact (h e).inf (k e).compl
  rw [p.inf, p.compl, Mor.seq_sub, Mor.seq_aid, sub_eq_zero] at u
  refine ⟨u.symm, ?_⟩
  rw [← p.inf, inf_comm, p.inf]
  exact u.symm

lemma same (A : M.w.Ω → Set ℝ) (h : ∀ e, Dk.Shows e s (A e)) (k : ∀ e, Dk.Shows e t (A e)) :
    p.map s = p.map t :=
  (p.nested h k (fun _ => Subset.rfl)).1.symm.trans (p.nested k h (fun _ => Subset.rfl)).2

lemma works (h : ∀ e, Dk.Shows e s (A e)) :
    Works (p.map s) (fun e => area.real (A e) * r) where
  idem := by rw [← p.inf, inf_idem]
  nonneg _ := mul_nonneg measureReal_nonneg p.pos.le
  le e := by rw [p.size_X]; exact mul_le_of_le_one_left p.pos.le measureReal_le_one
  profile e := p.test _ _ _ (h e).fraction

def light : Light X r where
  pos := p.pos
  size_X := p.size_X
  aux := p.aux
  size_aux := p.size_aux
  slice s := p.map (Dk.event s)
  univ := (p.same (fun _ => univ)
    (fun e => Dk.event_shows e .univ) Dk.top).trans p.top
  inter s t h k := by
    rw [← p.inf]
    exact p.same (fun _ => s ∩ t) (fun e => Dk.event_shows e (h.inter k))
      (fun e => (Dk.event_shows e h).inf (Dk.event_shows e k))
  compl s h := by
    rw [← p.compl]
    exact p.same (fun _ => sᶜ) (fun e => Dk.event_shows e h.compl)
      (fun e => (Dk.event_shows e h).compl)
  works s h := p.works (A := fun _ => s) fun e => Dk.event_shows e h

theorem tracks (h : ∀ U : Sb (win 1 X), ∃ z : I → ℝ, ∀ e : M.w.Ω,
    Tendsto z (Dk.hear e) (𝓝 ((M.w.ev e).sb U))) :
    Nonempty (Tracks p.light) := by
  choose z hz using h
  let q U := Dk.front (fun i => z U i / r)
  let a (U : Sb (win 1 X)) (e : M.w.Ω) := Iic ((M.w.ev e).sb U / r)
  have showq (U) (e) : Dk.Shows e (q U) (a U e) := Dk.front_shows e ((hz U e).div_const r)
  refine ⟨⟨fun U => p.map (q U), ?_, ?_, ?_⟩⟩
  · intro U
    have he : (fun e => (M.w.ev e).sb U) = (fun e => area.real (a U e) * r) := by
      funext e
      have hp := div_nonneg ((M.w.ev e).sb_nonneg U) p.pos.le
      have hl := (div_le_one p.pos).mpr (((M.w.ev e).sb_le U).trans_eq (p.size_X e))
      dsimp only [a]
      rw [area_line, min_eq_left hl, max_eq_left hp, div_mul_cancel₀ _ p.pos.ne']
    rw [he]
    exact p.works (showq U)
  · intro U b he
    refine p.same (a U) (showq U) ?_
    intro e
    simp only [a, he]
    exact Dk.event_shows e measurableSet_Iic
  · intro U V he
    exact p.nested (showq U) (showq V) fun e =>
      Iic_subset_Iic.mpr (div_le_div_of_nonneg_right (he e) p.pos.le)

end Projector

end OAI.CategoryTheory.Langlands.Slicing
