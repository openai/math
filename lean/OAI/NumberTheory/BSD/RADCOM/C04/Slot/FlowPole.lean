module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Pole rigidity for flows

A rational map of flows has pole independent of width. Rationality at
one width suffices.

Also, an estimate expressing that precomposition by an integral map which
is an epi up to small error detects integrality up to that same error.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr

theorem Coh.pole_le_loss (W : Coh) [W.Strict] {A B D : W.C.Ob} {f g : W.C.Arr} {p : W.G.Arr}
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ D) (hp : p :ₒ W.η.ob B ⟶ W.η.ob D)
    (b : W.Bundle B) (d : W.Bundle D)
    (epi : (W.η.arr f).Epi) (comm : p ⊚ W.η.arr f = W.η.arr g) :
    W.Rational B D p ∧ W.pole B D p ≤ W.loss f := by
  have eq : W.η.arr (f.pair g) = p.src.id.pair p ⊚ W.η.arr f := by
    rwₒ [W.η.arr_pairT, pair_comp, comm, id_comp]
  have im : (W.η.arr (f.pair g)).im = p.graph := by rwₒ [eq, epi.im_comp]; rfl
  refine ⟨⟨b,d,hp,im ▸ (b.plus d).reg_im (hf.pair hg).tgt⟩, ?_⟩
  have h := W.loss_nonneg (hf.pair hg) (b.plus d)
  rwₒ [W.loss_eq (hf.pair hg), im, eq,
    (p.src.mono_id.pair_left p).ker_comp] at h
  rw [Coh.pole, W.loss_of_eta_epi hf epi]
  linarith

theorem Sheet.Arr.map_plus_graph {C : Sheet} {A B X Y : C.Ob} {f g u v : C.Arr}
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ X ⟶ Y) (hu : u :ₒ A ⟶ X) (hv : v :ₒ B ⟶ Y)
    (epi : u.Epi) (comm : g ⊚ u = v ⊚ f) :
    (u ⊞ v).map f.graph = g.graph := by
  have eq : (u ⊞ v) ⊚ f.src.id.pair f = g.src.id.pair g ⊚ u := by
    rwₒ [plus_pair, comp_id, pair_comp, id_comp, comm]
  rwₒ [graph, ← im_comp, eq, epi.im_comp]
  rfl

namespace Sheet.Table.IsHom

variable {W : Coh} [W.Here]
  {X Y : W.C.Radial} {Q : Set Nat.Primes} {f : ℝ → W.G.Arr}
  (hf : (W.η.table X).IsHom (W.η.table Y) f)
  (hx : X.IsFlow Q) (hy : Y.IsFlow Q)
include hf hx hy

theorem map_graph {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr ((X ⊞ Y).rad p u v)).map (f u).graph = (f v).graph := by
  rw [rad_plus, W.η.arr_plusT]
  exact map_plus_graph (hf.on u) (hf.on v)
    (W.η.arr_on (hx.valid.rad ..)) (W.η.arr_on (hy.valid.rad ..))
    (hx.isogeny hp hu).generic.epi (hf.rad ..)

variable {u : ℝ} (r : W.Rational (X.obj u) (Y.obj u) (f u))
include r

theorem rational_all (v : ℝ) : W.Rational (X.obj v) (Y.obj v) (f v) := by
  refine ⟨hx.bundle v, hy.bundle v, hf.on v, ?_⟩
  obtain ⟨p,hp⟩ := hx.two.nonempty
  have h := hx.plus hy
  rcases le_total u v with uv|vu
  · rw [← hf.map_graph hx hy hp uv]
    exact r.graph.map (h.bundle _) (h.valid.rad ..)
  · have i := h.isogeny hp vu
    have := r.graph.comap (h.bundle v) i.on
    rwa [← hf.map_graph hx hy hp vu, i.generic.mono.comap_map] at this
    · rw [(W.η.arr_on i.on).src, obj_plus, W.η.ob_plusT]
      exact (hf.on v).graph_le_full

theorem stable_graph : (X ⊞ Y).Stable Q (fun w ↦ (f w).graph) :=
  ⟨fun w ↦ (hf.rational_all hx hy r w).graph, fun hp ↦ hf.map_graph hx hy hp⟩

theorem pole_eq (v : ℝ) :
    W.pole (X.obj u) (Y.obj u) (f u) = W.pole (X.obj v) (Y.obj v) (f v) :=
  (hx.hasRate.sub ((hx.plus hy).hasRate_deg (hf.stable_graph hx hy r))).const_of_nonneg
    (fun w ↦ (hf.rational_all hx hy r w).pole_nonneg) u v

omit r in
theorem integral_all (i : W.Integral (X.obj u) (Y.obj u) (f u)) (v : ℝ) :
    W.Integral (X.obj v) (Y.obj v) (f v) :=
  (hf.rational_all hx hy i.rational v).pole_zero_iff.mp
    ((hf.pole_eq hx hy i.rational v).symm.trans i.pole_zero)

end Sheet.Table.IsHom
end OAI.NumberTheory.BSD.RADCOM
