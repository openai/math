module

public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlaneLat
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Grassmannian coordinates for dial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
open _root_.CategoryTheory AG Space

open LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

abbrev RingSet := cycleSet θ d.σ
abbrev next := cycleSet.step θ d.σ
abbrev Sheet (R : Type) [CommRing R] := Plane n (n-d.r) R

variable {C D : CommAlgCat.{0} k} [PerfectRing C p] [PerfectRing D p]

open Plane

lemma has_coords (x : d.W C) (e : d.RingSet) :
    ∃ q : d.Sheet C, (upward p q).pt = d.endpt.app x e := by
  obtain ⟨L,h⟩ := Lat.pt_bijective.surjective (d.endpt.app x e)
  have hL : Lat.Down d.r L (Lat.std p n C) := Lat.pt_down.mp (by
    rw [h, Lat.pt_std]; exact (d.ends x).1 e)
  obtain ⟨q,rfl⟩ := (mem_upward p d.t.rank_le L).mpr hL
  exact ⟨q,h⟩

def coords (x : d.W C) (e : d.RingSet) : d.Sheet C := (d.has_coords x e).choose

lemma wp_coords (x : d.W C) (e : d.RingSet) :
    (upward p (d.coords x e)).pt = d.endpt.app x e :=
  (d.has_coords x e).choose_spec

lemma coords_eq (x : d.W C) (e : d.RingSet) (q : d.Sheet C)
    (h : d.endpt.app x e = (upward p q).pt) :
    d.coords x e = q :=
  upward_injective p (Lat.pt_bijective.injective ((d.wp_coords x e).trans h))

lemma coords_injective : Function.Injective (d.coords (C := C)) := by
  intro x y h
  have t : d.endpt.app x = d.endpt.app y := by
    funext i
    by_cases hi : i ∈ d.RingSet
    · let e : d.RingSet := ⟨i,hi⟩
      change d.endpt.app x e = d.endpt.app y e
      rw [← d.wp_coords, ← d.wp_coords, h]
    · exact ((d.ends x).2 i hi).symm.trans ((d.ends y).2 i hi)
  have s := (d.src_app x).trans (d.src_app y).symm
  exact Subtype.ext (Prod.ext (d.t.rev.path_ext s t) rfl)

lemma coords_surjective : Function.Surjective (d.coords (C := C)) := by
  classical
  intro f
  let z : latSpace p k n E C := fun i => if h : i ∈ d.RingSet then
    (upward p (f ⟨i,h⟩)).pt else lat.std p n C
  have hz (e : d.RingSet) : z e = (upward p (f e)).pt := dite_eq_left e.property
  have ends : Track.Ends lat.Down d.r d.RingSet false (latSpace.std p n E C) z :=
    ⟨fun e => show lat.Down d.r (z e) (lat.std p n C) from by
      rw [hz, ← Lat.pt_std, Lat.pt_down, ← mem_upward p d.t.rank_le]
      exact ⟨_,rfl⟩, fun _ h => by simp [z,h]⟩
  let x : d.W C := ⟨(d.t.rev.path ends, ⟨⟩), rfl⟩
  exact ⟨x,funext fun e => d.coords_eq _ e _ (hz e)⟩

lemma coords_map (f : C ⟶ D) (x : d.W C) (e : d.RingSet) :
    d.coords (d.W.map f x) e = base f.hom.toRingHom (d.coords x e) := by
  apply d.coords_eq
  rw [d.endpt.naturality, ← map_upward, Lat.pt_map, d.wp_coords]; rfl

lemma coords_spin (x : d.W C) (e : d.RingSet) :
    d.coords (d.spin.app x) e = base (pfrob C p) (d.coords x (d.next.symm e)) := by
  apply d.coords_eq
  change (lat.frob p k n 1).app (d.endpt.app x (d.next.symm e)) = _
  rw [← d.wp_coords, lat.frob_pt, map_upward, pfrobPow_one]

lemma spun_iff (x : d.W C) :
    d.spin.app x = x ↔ ∀ e, d.coords x (d.next e) = base (pfrob C p) (d.coords x e) := by
  constructor
  · intro h e
    have t := d.coords_spin x (d.next e)
    rw [h, Equiv.symm_apply_apply] at t
    exact t
  · intro h
    refine d.coords_injective (funext fun e => ?_)
    rw [d.coords_spin, ← h, Equiv.apply_symm_apply]

local instance basePerfect : PerfectRing (baseAlg k) p := inferInstanceAs (PerfectRing k p)

def ground {X : Space k} : (pt k ⟶ X) ≃ X (baseAlg k) where
  toFun y := y.app ⟨⟩
  invFun x := (ptIso k).hom ≫ ofPoint x
  left_inv y := Space.hom_ext fun A _ => (y.naturality (fromBase A) ⟨⟩).symm
  right_inv x := X.map_id x

abbrev Hub := pt k ⟶ fixed d.spin

def axes (y : d.Hub) : d.RingSet → d.Sheet k :=
  d.coords (ground (y ≫ incl d.spin))

lemma axes_next (y : d.Hub) (e) :
    d.axes y (d.next e) = base (pfrob k p) (d.axes y e) :=
  (d.spun_iff (ground (y ≫ incl d.spin))).mp
    (congrArg ground (congrArg (y ≫ ·) (stable d.spin))) e

lemma axes_injective : Function.Injective d.axes := fun _ _ h =>
  (cancel_mono (incl d.spin)).mp (ground.injective (d.coords_injective h))

lemma axes_exists (f : d.RingSet → d.Sheet k)
    (h : ∀ e, f (d.next e) = base (pfrob k p) (f e)) : ∃ y, d.axes y = f := by
  obtain ⟨x,hx⟩ := d.coords_surjective (C := baseAlg k) f
  obtain ⟨z,rfl⟩ := ground.surjective x
  subst f
  exact ⟨Diag.lift z (ground.injective ((d.spun_iff _).mpr h)),rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
