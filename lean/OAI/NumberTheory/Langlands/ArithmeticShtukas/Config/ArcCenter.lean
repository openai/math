module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic

/-!
# Arc center

Canonical mosaic at the arc-stage word and its bare center geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Config

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)

/-- Cyclic mosaic on the arc-stage word. -/
def sashMosaic : Mosaic ((g.arcForm l).profile ()).word :=
  g.sash_word l ▸ g.d.mosaic g.setup.hn

lemma sashMosaic_eq :
    HEq (g.sashMosaic l) (g.d.mosaic g.setup.hn) :=
  eqRec_heq ..

lemma panel_dim_pos (i : g.clock.Panel) : 0 < g.clock.dim i := by
  rcases i with i | i
  · change 0 < g.n - 1
    exact Nat.sub_pos_of_lt g.data.hn
  · exact isEmptyElim i

lemma clock_dim_pos : 0 < g.clock.totalDim :=
  Finset.sum_pos (fun i _ => g.panel_dim_pos i)
    ⟨.inl (.inr (g.pos 0)),Finset.mem_univ _⟩

def arcCenter : (g.arcForm l).Center where
  i := ()
  eq _ := rfl
  a := g.sashMosaic l
  pos := Nat.pos_of_ne_zero <| by
    intro h
    have p := g.clock_dim_pos
    rw [g.sash_degree l (g.sashMosaic l),h,mul_zero] at p
    exact Nat.lt_irrefl _ p

lemma arc_no_aux : (g.arcForm l).NoAux :=
  ⟨fun _ => g.holder_no_aux l⟩

lemma arc_panel_pos (i : (g.arcForm l).Panel) :
    0 < ((g.arcForm l).profile i.1).panelDim i.2 :=
  ((g.arcRise l).panelDim _ i).symm ▸ g.panel_dim_pos _

/-- Any invariant of mosaics (e.g. self-scalar) evaluated at
the arc center is independent of the scope. -/
lemma arcCenter_inv {X : Sort*}
    (f : {u : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step g.n g.setup.Emb)} → Mosaic u → X) :
    f (g.arcCenter l).a = f (g.d.mosaic g.setup.hn) := by
  have h : ∀ {u v} (a : Mosaic u) (b : Mosaic v), v = u → HEq a b → f a = f b := by
    rintro u v a b rfl e
    rw [eq_of_heq e]
  exact h _ _ (g.sash_word l) (g.sashMosaic_eq l)

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
