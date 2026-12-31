module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ExpandAE

/-! # Fiber comparison through sectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open MeasureTheory

variable {R : Arith} [HaveSys] [SystemGrouping R]
    {u v : R.Place} {A : Row R.B}
namespace SectorOf
variable (h : v.SectorOf u)

def port (e : v.Eval) : (e.expand u).system.Embedding e.system :=
  h.system.eval.choose e

theorem port_rep_ae (x : u.system A) :
    ∀ᵐ e ∂v.law, h.port e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e :=
  h.system.eval.choose_spec.2.2.1 x

theorem port_rep {x : u.system A} (hx : u.sections.Good x) (e : v.Eval) :
    h.port e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e :=
  (h.system.eval.choose_spec.2.2.2 hx).2 e

include h in
theorem good_res {x : u.system A} (hx : u.sections.Good x) : v.sections.Good (u.res v x) :=
  (h.system.eval.choose_spec.2.2.2 hx).1

end SectorOf

theorem Groups.ae_rep_iff [GroupingEval R] {ι : Type} {f : ι → R.Place} (h : u.Groups f)
    (x : u.system A) (P : {w : R.Place} → (e : w.Eval) → e.system A → Prop)
    (hP : ∀ i (e : (f i).Eval) y, P (e.expand u) y ↔ P e ((h.sector i).port e y)) :
    (∀ᵐ e ∂u.law, P e (u.sections.rep x e)) ↔
      ∀ i, ∀ᵐ e ∂(f i).law, P e ((f i).sections.rep (u.res (f i) x) e) := by
  rw [h.ae_iff_expand (P := fun e => P e (u.sections.rep x e))]
  apply forall_congr'; intro i
  apply Filter.eventually_congr
  filter_upwards [(h.sector i).port_rep_ae x] with e he
  rw [hP i, he]

theorem Groups.ae_norm_bounded [GroupingEval R] {ι : Type} {f : ι → R.Place} (h : u.Groups f)
    (x : u.system A) :
    (∃ M, ∀ᵐ e ∂u.law, dist (u.sections.rep x e) 0 ≤ M) ↔
      ∀ i, ∃ M, ∀ᵐ e ∂(f i).law, dist ((f i).sections.rep (u.res (f i) x) e) 0 ≤ M := by
  have z (M : ℝ) := h.ae_rep_iff x (fun _ y => dist y 0 ≤ M)
    (fun i e y => by rw [← ((h.sector i).port e).dist_map, LMS.Embedding.map_zero])
  constructor
  · rintro ⟨M, hm⟩ i; exact ⟨M,(z M).mp hm i⟩
  · intro hz
    choose s hs using hz
    have := h.finite
    obtain ⟨M, hM⟩ := (Set.finite_range s).bddAbove
    exact ⟨M,(z M).mpr fun i => (hs i).mono fun _ hy => hy.trans (hM ⟨i,rfl⟩)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
