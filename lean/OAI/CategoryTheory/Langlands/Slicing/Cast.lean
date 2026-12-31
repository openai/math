module

public import OAI.CategoryTheory.Langlands.Slicing.Sharp
public import OAI.CategoryTheory.Langlands.Slicing.Deck
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Casting grids into prisms
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {B G : Ac.{0}} [Abel G] [Measured G]

/-- Deck criteria, in the presence of a generic-fiber functor. -/
structure Cast (d : Deck I Unit) (Y : B) (g : AF B G) {X : G} (f : Sb X → Sb (g Y)) where
  faithful : Function.Injective (g.map : Mor Y Y → _)
  map : d.Card → Mor Y Y
  full : map ⊤ = aid Y
  compl : ∀ s, map sᶜ = aid Y - map s
  inf : ∀ s t, map (s ⊓ t) = map s ≫ₐ map t
  pos : 0 < len G X
  top : f ⊤ = ⊤
  mono : Monotone f
  test (s z) (h : Tendsto (d.fraction s) (d.hear ()) (𝓝 z)) (U) :
    (len G).sb ((g.map (map s)).push (f U)) = min ((len G).sb U) (z * len G X)

namespace Cast

variable {d : Deck I Unit} {Y : B} {g : AF B G} {X : G}
  {f : Sb X → Sb (g Y)} (p : Cast d Y g f)

lemma gone {s : d.Card} (h : d.Shows () s ∅) : p.map s = 0 := by
  have e := p.test s _ h.fraction ⊤
  rw [p.top, Mor.push_top, measureReal_empty, zero_mul, Length.sb_top,
    min_eq_right p.pos.le] at e
  apply p.faithful
  rw [AF.map_zero]
  exact (len_faithful G).rk_eq_zero.mp e

lemma same {s t : d.Card} {A} (h : d.Shows () s A) (k : d.Shows () t A) :
    p.map s = p.map t := by
  have branch {s t : d.Card} (h : d.Shows () s A) (k : d.Shows () t A) :
      p.map s = p.map (s ⊓ t) := by
    have e : p.map (s ⊓ tᶜ) = 0 := p.gone (by simpa using h.inf k.compl)
    rwa [p.inf, p.compl, Mor.seq_sub, Mor.seq_aid, sub_eq_zero, ← p.inf] at e
  exact (branch h k).trans ((congrArg p.map (inf_comm ..)).trans (branch k h).symm)

def prism : Prism Y where
  slice s := p.map (d.event s)
  full := (p.same (d.event_shows () .univ) (d.top ())).trans p.full
  inter h k := by
    rw [← p.inf]
    exact p.same (d.event_shows () (h.inter k))
      ((d.event_shows () h).inf (d.event_shows () k))
  compl h := by
    rw [← p.compl]
    exact p.same (d.event_shows () h.compl) (d.event_shows () h).compl

theorem effective : Effective f (p.prism.map g) :=
  ⟨p.pos, p.top, p.mono, fun _ h => p.test _ _ (d.event_shows () h).fraction⟩

end Cast

end OAI.CategoryTheory.Langlands.Slicing
