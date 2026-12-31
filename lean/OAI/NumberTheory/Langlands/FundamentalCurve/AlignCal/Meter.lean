module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.Recording.Layers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic

/-!
Subobject meters: nonpositive degree and zero at source/sink,
assembled via biproduct-compatible flows. `Meter.layers` carries
through a filtration via two flow directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording

variable {C : Ac} [Abel C] {X Y : C}

/-- A centered semistable meter on regular subobjects. -/
structure Meter (X : C) where
  d : Sb X → ℝ
  reg : Sb X → Prop

namespace Meter

structure Level (F : Meter X) : Prop where
  bot : F.reg ⊥
  top : F.reg ⊤
  lo : F.d ⊥ = 0
  hi : F.d ⊤ = 0
  bound {U} : F.reg U → F.d U ≤ 0

/-- Compatibility: rank is preserved in total; degree needn't be. -/
def Flow (F : Meter X) (G : Meter Y) (f : Mor X Y) : Prop :=
  ∀ {U V}, F.reg U → G.reg V →
    F.reg (U ⊓ f.pull V) ∧ G.reg (f.push U ⊔ V) ∧
      F.d U + G.d V ≤ F.d (U ⊓ f.pull V) + G.d (f.push U ⊔ V)

variable {L : Type} [LinearOrder L] [Fintype L] {P : Layers X L}
  {F : Meter X} {src : ∀ l, Meter (P.source l)} {out : ∀ l, Meter (P.obj l)}

private def grow (P : Layers X L) (U : Sb X) (s : Finset L) : Sb X :=
  U ⊔ P.span s

/-- Regularity persists through grading by compatible maps, and
total degree can only increase. Does not require validation of layers. -/
theorem layers (hF : F.Level) (hs : ∀ l, (src l).Level) (ho : ∀ l, (out l).Level)
    (hi : ∀ l, (src l).Flow F (P.inc l))
    (hr : ∀ l, (src l).Flow (out l) (P.read l))
    {U} (hu : F.reg U) :
    (∀ l, (out l).reg (P.cut l U)) ∧ F.d U ≤ ∑ l, (out l).d (P.cut l U) := by
  suffices g : ∀ s : Finset L, (∀ i ∈ s, ∀ j, j < i → j ∈ s) →
      F.reg (grow P U s) ∧ (∀ l ∈ s, (out l).reg (P.cut l U)) ∧
      F.d U ≤ (∑ l ∈ s, (out l).d (P.cut l U)) + F.d (grow P U s) by
    obtain ⟨hg, hc, h⟩ := g Finset.univ (by simp)
    exact ⟨fun l => hc l (Finset.mem_univ _),
      h.trans (add_le_of_nonpos_right (hF.bound hg))⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp [grow, hu]
  | insert l s hl ih =>
    intro hdown
    have hnot : l ∉ s := fun h => lt_irrefl _ (hl l h)
    have he (j : L) : j ∈ s ↔ j < l := ⟨fun h => hl j h,
      fun h => (Finset.mem_insert.mp (hdown l (Finset.mem_insert_self ..) j h)).resolve_left h.ne⟩

    obtain ⟨hg, hc, hh⟩ := ih (fun i hi j h => (he j).mpr (h.trans (hl i hi)))
    have hnew : (P.inc l).push ⊤ ⊔ grow P U s = grow P U (insert l s) := by
      simp [grow, P.span_insert, sup_left_comm]
    have hcut : (P.read l).push ((P.inc l).pull (grow P U s)) = P.cut l U := by
      rw [Layers.cut, grow, show (s : Set L) = Set.Iio l from Set.ext he]

    -- First flow (through inc), starting with the whole source.
    have h₁ := hi l (hs l).top hg
    rw [top_inf_eq, hnew, (hs l).hi] at h₁
    obtain ⟨hp,hg',h₁⟩ := h₁
    -- Second flow; uses nonpositivity of discarded term.
    have h₂ := hr l hp (ho l).bot
    rw [sup_bot_eq, hcut, (ho l).lo] at h₂
    obtain ⟨hk,hr',h₂⟩ := h₂

    refine ⟨hg',fun i him => ?_,?_⟩
    · rcases Finset.mem_insert.mp him with rfl|him
      · exact hr'
      · exact hc i him
    rw [Finset.sum_insert hnot]
    linarith only [hh,h₁,h₂,(hs l).bound hk]

/-- Induced meter via mount. -/
def induced (F : Meter X) (f : Mor Y X) : Meter Y where
  d U := F.d (f.push U)
  reg U := F.reg (f.push U)

lemma Flow.induced {G : Meter Y} {X' Y' : C} {f : Mor X Y} {a : Mor X' X}
    {b : Mor Y' Y} {f' : Mor X' Y'}
    (h : F.Flow G f) (hb : b.Monic) (he : f' ≫ₐ b = a ≫ₐ f) :
    (F.induced a).Flow (G.induced b) f' := by
  intro U V hu hv
  have e : f'.pull V = a.pull (f.pull (b.push V)) := by
    rw [← Mor.seq_pull, ← he, Mor.seq_pull, hb.pull_push]
  simp only [Meter.induced, e, Mor.push_inf_pull, Mor.push_sup]
  rw [← Mor.seq_push, he, Mor.seq_push]
  exact @h (a.push U) (b.push V) hu hv

/-- Assemble sectors with compatible inclusions and projections. -/
lemma bipro_level {I : Type} [Finite I] {X : I → C}
    (P : BiproData X) {F : Meter P.obj} {G : ∀ i, Meter (X i)}
    (bot : F.reg ⊥) (lo : F.d ⊥ = 0)
    (hg : ∀ i, (G i).Level)
    (hi : ∀ i, (G i).Flow F (P.incl i)) (hp : ∀ i, F.Flow (G i) (P.proj i)) :
    F.Level := by
  classical
  let := Fintype.ofFinite I

  -- Move towards top and bottom, only increasing degree.
  have span (s : Finset I) :
      ∃ V, F.reg V ∧ 0 ≤ F.d V ∧ ∀ i ∈ s, (P.incl i).range ≤ V := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,bot,lo.ge,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V,hv,hd,h⟩ := ih
      obtain ⟨hs,hv',h'⟩ := hi i (hg i).top hv
      rw [(hg i).hi, zero_add] at h'
      refine ⟨_,hv',hd.trans (h'.trans (add_le_of_nonpos_left ((hg i).bound hs))),fun j hj => ?_⟩
      rw [Mor.push_top]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_sup_left
      · exact le_sup_of_le_right (h j hj)

  have clip {U} (hu : F.reg U) (s : Finset I) :
      ∃ V, F.reg V ∧ F.d U ≤ F.d V ∧ ∀ i ∈ s, V ≤ (P.proj i).ker := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,hu,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V,hv,hd,h⟩ := ih
      obtain ⟨hv',hs,h'⟩ := hp i hv (hg i).bot
      rw [(hg i).lo, add_zero] at h'
      refine ⟨_,hv',hd.trans (h'.trans (add_le_of_nonpos_right ((hg i).bound hs))),fun j hj => ?_⟩
      rw [Mor.pull_bot]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact inf_le_right
      · exact inf_le_of_left_le (h j hj)

  have bound {U} (hu : F.reg U) : F.d U ≤ 0 := by
    obtain ⟨V,_,hd,h⟩ := clip hu Finset.univ
    have e : V.incl = 0 := P.ext_in fun i => by
      rw [Mor.zero_seq, ← Mor.range_le_ker_iff, Sb.range_incl]
      exact h i (Finset.mem_univ _)
    have ev : V = ⊥ := by rw [← V.range_incl, e]; simp
    rwa [ev, lo] at hd
  obtain ⟨V,hv,hd,h⟩ := span Finset.univ
  have e : V.proj = 0 := P.ext_out fun i => by
    rw [Mor.seq_zero, ← Mor.range_le_ker_iff, Sb.ker_proj]
    exact h i (Finset.mem_univ _)
  have ev : V = ⊤ := by rw [← V.ker_proj, e]; simp
  subst V
  exact ⟨bot,hv,lo,le_antisymm (bound hv) hd,bound⟩

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
