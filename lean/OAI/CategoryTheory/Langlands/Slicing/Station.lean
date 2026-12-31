module

public import OAI.CategoryTheory.Langlands.Slicing.Tape
import OAI.CategoryTheory.Langlands.Slicing.Selector
import OAI.CategoryTheory.Langlands.Skew.Light
import OAI.CategoryTheory.Langlands.Skew.Window

/-!
# From transverse splinters to tapes
-/

noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

open Transverse

open scoped Classical

open Selector

variable {M : Model} {X : Bundle M} {r : ℝ}

section

variable {m : ℕ} (p : Splinter X m)

lemma select_see (e : M.w.Ω) (s : Set (Fin m)) (d) (U : Sb (win d X)) (t) :
    see e (screen (select p s) U) t =
      see e (screen (p.row s.toFinset) U) t := by
  rw [select, screen, screen, AF.map_seq, Mor.seq_push, see_push e (back_monic ..)]

end

def makeTape (g : Grid) (p : Splinter X g.val) (h : Clear p r) :
    Tape X r g where
  aux := p.C
  size_aux := h.aux
  map := select p
  top := select_top p
  compl := select_compl p
  inf := select_inf p
  test e s d U t := by
    rw [select_see]
    exact onTape (h.window e _ d U t)

public theorem station [QLinear M.C] (sizes : Sizes M)
    (pos : 0 < r) (size_X : ∀ e, size e X = r) :
    Station X r where
  pos := pos
  size_X := size_X
  tapes g := by
    obtain ⟨p,h⟩ := transverse_window sizes pos size_X g.2
    exact ⟨makeTape g p h⟩

end OAI.CategoryTheory.Langlands.Slicing
