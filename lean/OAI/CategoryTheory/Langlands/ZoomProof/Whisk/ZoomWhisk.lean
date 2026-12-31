module

public import OAI.NumberTheory.Langlands.Zoom
public import OAI.CategoryTheory.Langlands.ZoomProof.ZoomGate
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Building bi-action given the right action by objects. -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.ZoomProof

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}
  {A : Active F} {r : N → ℝ}

/-- Right action by objects and its gate. -/
structure Whisk (A : Active F) (r : N → ℝ) where
  cov : EpiGenerates F.obj
  l : N → AF C C
  scales (a) : (l a).Scales (r a)
  gate (a) : Gate F (l a) (· ⊗ₒ a) (fun f => A.wr f a)

namespace Whisk

variable (W : Whisk A r)
variable {X Y : C} {i j a b : N}

theorem side (g : Mor a b) :
    ∃ u : ∀ X, Mor (W.l a X) (W.l b X), ∀ ⦃i X⦄ (p : Mor (F i) X),
      Track ((W.gate a).pt p) ((W.gate b).pt p) (u X) (i ◁ₐ g) :=
  (W.gate a).extend (W.gate b) _ W.cov (fun _ _ f => A.wr_natural f g)

def map (f : Mor X Y) (g : Mor a b) : Mor (W.l a X) (W.l b Y) :=
  (W.l a).map f ≫ₐ (W.side g).choose Y

theorem track {p : Mor (F i) X} {q : Mor (F j) Y} {f : Mor X Y} {k : Mor i j}
    (h : Track p q f k) (g : Mor a b) :
    Track ((W.gate a).pt p) ((W.gate b).pt q) (W.map f g) (k ⊗ₐ g) :=
  wr_seq_wl k g ▸ ((W.gate a).track h (A.wr_passive k a)).seq ((W.side g).choose_spec q)

theorem map_id (f : Mor X Y) (a : N) : W.map f (aid a) = (W.l a).map f := by
  obtain ⟨_, p, hp⟩ := W.cov X
  exact (W.track (.go p f) (aid a)).eq
    ((W.gate a).track (.go p f) (A.wr_passive ..)) ((W.gate a).epi hp) rfl

@[instance_reducible]
def bi : BiAF C N C where
  obj X a := W.l a X
  map := W.map
  map_aid X a := by rw [map_id, AF.map_aid]
  map_seq {X Y Z a b c} f f' g g' := by
    obtain ⟨i, p, hp⟩ := W.cov X
    have h := Track.go p f
    have k := Track.go (p ≫ₐ f) f'
    exact (W.track (h.seq k) (g ≫ₐ g')).eq
      ((W.track h g).seq (W.track k g')) ((W.gate a).epi hp) (tMap_seq ..)
  add_map f f' g := by unfold map; rw [AF.map_add, add_seq]
  map_add {X Y a b} f g g' := by
    obtain ⟨i, p, hp⟩ := W.cov X
    have h := Track.go p f
    exact (W.track h (g+g')).eq
      ((W.track h g).add (W.track h g')) ((W.gate a).epi hp) (tMap_add ..)

theorem bi_scales (a : N) : (W.bi.right a).Scales (r a) := by
  refine (AF.scales_iff_rk (W.scales a).nonneg).mpr ?_
  intro X Y f
  change (len C).rk (W.map f (aid a)) = _
  rw [map_id]
  exact (AF.scales_iff_rk (W.scales a).nonneg).mp (W.scales a) f

end Whisk
end OAI.CategoryTheory.Langlands.ZoomProof
