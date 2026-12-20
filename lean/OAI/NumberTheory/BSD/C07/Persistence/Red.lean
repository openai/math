module

public import OAI.NumberTheory.BSD.C07.Persistence.Map
import OAI.NumberTheory.BSD.C03.Strong.Sync
import OAI.NumberTheory.BSD.C03.RegularOps

/-!
# Transfer on reductions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.PlaceEnv.Map

open ShaFiniteness Stage Obj

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {M : V.Map V'}
  {B D : A.Bundle} {b d : A'.Bundle}

variable (M) in
@[implicit_reducible] def weak (l : M.F.Link B b) : M.WeakLink B b where
  fiber := l.fiber
  good p := by exact (V'.place p).bireg_fiber l.iso

namespace WeakLink

variable (l : M.WeakLink B b) (p : pr) (t : ℝ)

theorem fiber_change :
    (M.F.root B).fiber.change l.fiber = l.fiber.iso :=
  AddFun.Link.root_change l.fiber

theorem red_change :
    ((M.F.root B).red (M.place p).bare t).change (l.red p t) =
      (l.good p).redIso t :=
  AddFun.Link.change_relink _ _

theorem rel_fiber_iso : (M.F.root B).fiber.relIso l.fiber (.refl _) l.fiber.iso := by
  simpa only [fiber_change] using (M.F.root B).fiber.rel_change l.fiber

theorem rel_redIso :
    ((M.F.root B).red (M.place p).bare t).relIso (l.red p t) (.refl _) ((l.good p).redIso t) := by
  simpa only [red_change] using
    ((M.F.root B).red (M.place p).bare t).rel_change (l.red p t)

theorem rel_spec {U u} (h : l.fiber.relCut U u) :
    (l.red p t).relCut ((V.place p).spec t B U) ((V'.place p).spec t b u) := by
  have hcut := (M.place p).spec t (M.F.root B) ((M.F.root B).fiber.rel_cut U)
  rw [← h.eq, ← (M.F.root B).fiber.change_cut, l.fiber_change, (l.good p).spec_map]
  unfold AddFun.Link.relCut
  rw [← ((M.F.root B).red (M.place p).bare t).change_cut, l.red_change, hcut.eq]

variable {p t l} {m : M.WeakLink D d}

theorem sync {f f' g g'}
    (hf : l.fiber.relHom m.fiber f f')
    (hg : (l.red p t).relHom (m.red p t) g g')
    (hs : (V.place p).Sync t B D f g) :
    (V'.place p).Sync t b d f' g' := by
  have hr := (M.F.root B).fiber.rel_map (M.F.root D).fiber f
  have hr' := ((M.F.root B).red (M.place p).bare t).rel_map
    ((M.F.root D).red (M.place p).bare t) g
  have sync := (M.place p).sync hr hr' hs
  rw [hf.congr_eq (m.rel_fiber_iso.hom.comp (hr.comp l.rel_fiber_iso.symm.hom)) (by simp),
      hg.congr_eq ((m.rel_redIso p t).hom.comp (hr'.comp (l.rel_redIso p t).symm.hom)) (by simp)]
  exact ((m.good p).sync t).comp (sync.comp ((l.good p).sync t).symm)

theorem rel_sync {f f' g g'}
    (hf : l.fiber.relHom m.fiber f f')
    (hs : (V.place p).Sync t B D f g) (hs' : (V'.place p).Sync t b d f' g') :
    (l.red p t).relHom (m.red p t) g g' :=
  (sync hf rfl hs).rhom_eq.symm.trans hs'.rhom_eq

theorem regular {f f'}
    (hf : l.fiber.relHom m.fiber f f')
    (h : (V.place p).Regular B D f) :
    (V'.place p).Regular b d f' :=
  fun t => ⟨_, sync hf rfl (h.sync t)⟩

theorem rel_rhom {f f'}
    (hf : l.fiber.relHom m.fiber f f')
    (h : (V.place p).Regular B D f) (t : ℝ) :
    (l.red p t).relHom (m.red p t)
      ((V.place p).rhom t B D f) ((V'.place p).rhom t b d f') :=
  rel_sync hf (h.sync t) ((regular hf h).sync t)

theorem rel_red (p : pr) (t : ℝ) {f : B ⟶ᵦ D} {f' : b ⟶ᵦ d}
    (hf : l.fiber.relHom m.fiber f.fiber f'.fiber) :
    (l.red p t).relHom (m.red p t)
      (f.red (V.place p) t) (f'.red (V'.place p) t) :=
  rel_sync hf ((V.place p).sync_map t f) ((V'.place p).sync_map t f')

end WeakLink

@[simp] theorem red_weak (M : V.Map V') (l : M.F.Link B b) (p : pr) (t : ℝ) :
    (M.weak l).red p t = l.red (M.place p).bare t := by
  have hf : (M.F.root B).fiber.relIso l.fiber (.refl _) (M.weak l).fiber.iso :=
    (M.weak l).rel_fiber_iso
  have h : ((M.F.root B).red (M.place p).bare t).relIso (l.red (M.place p).bare t)
      (.refl _) (((M.weak l).good p).redIso t) :=
    (M.place p).rel_sync hf.hom ((V.place p).sync_id t B) (((M.weak l).good p).sync t)
  unfold WeakLink.red
  rw [h.unique (AddFun.Link.rel_change ..), AddFun.Link.relink_change]

namespace RLink

variable {X Y : RDiag A pr} {x y : RDiag A' pr} (l : M.RLink X x)

theorem red_res (p : pr) (t : ℝ) {B C : Box} (h : C ≤ B) (w : ℝ) :
    ((l.slot B w).red p t).relHom ((l.slot C w).red p t)
      ((X.res h w).red (V.place p) t) ((x.res h w).red (V'.place p) t) :=
  WeakLink.rel_red p t (l.res h w)

theorem red_srad (p : pr) (t : ℝ) (B : Box) (q : pr) {a b : ℝ} (h : a ≤ b) :
    ((l.slot B a).red p t).relHom ((l.slot B b).red p t)
      ((X.srad B q h).red (V.place p) t) ((x.srad B q h).red (V'.place p) t) :=
  WeakLink.rel_red p t (l.srad B q h)

variable {l}

theorem Rel.red {m : M.RLink Y y} {f g} (h : l.Rel m f g)
    (p : pr) (t : ℝ) (B : Box) (w : ℝ) :
    ((l.slot B w).red p t).relHom ((m.slot B w).red p t)
      ((f.slot B w).red (V.place p) t) ((g.slot B w).red (V'.place p) t) :=
  WeakLink.rel_red p t (h B w)

end RLink
end OAI.NumberTheory.BSD.PlaceEnv.Map
