module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Portion.Keep

/-! # Almost sure representations suffice under raw clipping -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable {D : Console R i} {H : D.Playback} {p : Recipe P i}

namespace Portion

variable (v : Portion H p) (hp : ∀ r, Plump (p.dish r))
variable {a : P.Table} {A : Row L.cat}

include hp

theorem cooked_chop (x : P.Data i a) (hc : p.Cooked x) (t) :
    p.Cooked (fun j => chop (j.ref _) (x j) t) := by
  filter_upwards [hc] with r h
  let b (t) := (p.dish r).cooks.shift (p.ref r (a _)) t
  exact (hp r).full.sup ((hp r).full.inf h (b _)) (b _)


/-- With plump dishes, to include a family among the approximable
sections it's enough that a cooked array represents a.e. in the larger
sites — in fact even representation allowing escaping second moments. -/
theorem accessible_of_rep {g : ∀ e : p.Sample, v.slice.site e A}
    (ha : R.Rep a A) (x : P.Data i a) (hc : p.Cooked x)
    (hr : ∀ᵐ e : p.Sample ∂p.law,
       (H.receiver.channel ha e).Rep (H.receiver.signals x e) (v.slice.inc e (g e))) :
    Aisle v.d g := by
  intro n
  let y : P.Data i a := fun j => chop (j.ref _) (x j) n
  obtain ⟨_,hl⟩ := D.scalar ha y n (by positivity)
    (.of_forall fun _ => ⟨le_chop .., chop_le _ _ (by positivity)⟩)
  obtain ⟨_,hry,_⟩ := H.link_iff.mp hl
  obtain ⟨_,_,_,hf,h⟩ := v.on_rx (cooked_chop hp x hc n) hry hl
  refine ⟨_, h.congr ?_⟩
  filter_upwards [hr] with e he
  apply ((v.slice.inc e).isometry A).injective
  rw [hf e]
  apply (hry e).rep.unique
  rw [chop,Embedding.map_sup,Embedding.map_inf,Embedding.map_shift,Embedding.map_shift,
    Embedding.map_zero]
  refine (((H.receiver.channel ha e).rep_zero).chop he n).congr (.of_forall fun _ => ?_)
  simp [y, Receiver.signals,chop,Resize.map_sup,Resize.map_inf,
    Resize.map_shift,Resize.map_center]

end Portion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
