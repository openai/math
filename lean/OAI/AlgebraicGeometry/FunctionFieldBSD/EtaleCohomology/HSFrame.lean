module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameAPI
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex
public import Mathlib.GroupTheory.Torsion

import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameSingle
import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-! Utilities to prove Hochschild–Serre on Frames. -/

public section
namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx}

lemma fiber.torsion_H (f : X ⟶ₖ Y) (hx : ∀ i, IsAddTorsion (X.H i))
    (hy : ∀ i, IsAddTorsion (Y.H i)) (i) : IsAddTorsion ((fiber f).H i) := by
  intro x
  obtain ⟨m,hm,eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hx i ((π f).H i x))
  rw [← map_nsmul, (les f).left (sub_add_cancel i 1)] at eq
  obtain ⟨y,e⟩ := eq
  obtain ⟨n,hn,eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hy _ y)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_,Nat.mul_pos hn hm,by rw [mul_smul,← e,← map_nsmul,eq,map_zero]⟩

lemma Hom.Qmod.fiber_bijective {f : X ⟶ₖ Y} (h : f.Qmod) (n : ℕ) [NeZero n] (i : ℤ) :
    Function.Bijective (fun x : (fiber f).H i => n • x) := by
  have s : IsCart (n • Hom.id _) f f (n • Hom.id _) :=
    ⟨by ext; simp, h n⟩
  have q : (n • Hom.id (fiber f)).Qiso := s.flip.qiso
  specialize q i
  rw [Hom.nsmul_H, Hom.id_H] at q
  exact q

lemma Hom.Qmod.qiso {f : X ⟶ₖ Y} (h : f.Qmod)
    (hx : ∀ i, IsAddTorsion (X.H i))
    (hy : ∀ i, IsAddTorsion (Y.H i)) :
    f.Qiso := by
  refine fiber.acyclic_iff.mp (fun i => ⟨fun x y => sub_eq_zero.mp ?_⟩)
  obtain ⟨n,hn,eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (fiber.torsion_H f hx hy i (x - y))
  have : NeZero n := ⟨hn.ne'⟩
  exact (h.fiber_bijective n i).1 (eq.trans (smul_zero _).symm)

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
open OAI.NumberTheory.Transcendence Cx

lemma Hom.good_iff_of_qiso {F : Frame} {G : Frame} (f : F.Hom G)
    (ha : f.ar.Qiso) (hg : f.geo.Qiso) : F.Good ↔ G.Good :=
  have hw : f.W.Qiso := fiber.qiso_map _ hg hg
  forall_congr' fun n => forall_congr' fun _ =>
    qiso_iff_square (f.hs_mf n).symm (fiber.qiso_map _ ha ha) (fiber.qiso_map _ hw hw)

lemma good_of_terms (F : Frame)
    (inj : ∀ i, Function.Injective (F.res.f i))
    (ker : ∀ i, Function.Exact (F.res.f i) ((Cx.Hom.id _ - F.Φ).f i))
    (coker : ∀ i (n : ℕ), [NeZero n] →
      Function.Bijective (fun x : ((Cx.Hom.id _ - F.Φ).range.quot.E i) => n • x)) :
    F.Good := by
  let d := Cx.Hom.id _ - F.Φ
  let f := d.range.lift d (fun i x => ⟨x,rfl⟩)
  have s : Cx.ShortExact F.res f :=
    { inj
      surj := fun i y => by
        obtain ⟨x,h⟩ := d.range.val_mem y
        exact ⟨x,d.range.val_ext h⟩
      exact := fun i x => d.range.val_injective.eq_iff.symm.trans (ker i x) }
  intro n _
  exact qiso_mf_lift s d.range.ι n ((d.range.shortExact.mf n).qiso_f_iff.mpr
    (fiber.acyclic_iff.mpr (Cx.Hom.qiso_of_bijective _ (fun i => coker i n))))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
