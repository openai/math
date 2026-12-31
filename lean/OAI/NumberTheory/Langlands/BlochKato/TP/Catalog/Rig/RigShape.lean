module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Rig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.RadCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.TriTransfer

/-!
# Computing rig shapes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [CommRing R]
variable [AddCommMonoid D] [Module ℝ≥0 D]

variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

namespace Rig
variable (r : Rig P S)

structure Valid : Prop where
  a i : 0 ≤ r.a i
  b i : 0 ≤ r.b i
  height i : Shape.Rate (r.height i)

section
variable (B : Budget R (Cost P)) (x y : ℕ)

def base (i : r.Tag) : Shape B ℝ :=
  (Shape.unary B (poi x (r.a i))).triangle (Shape.unary B (poi y (r.b i)))

def shape : Shape B S := ⟨fun I p s => r.level (B.wire I) x y p s⟩

omit [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S] in
theorem assembly :
    r.shape B x y =
      Shape.meetAll (fun i => (r.base B x y i).change (r.height i)) := rfl
end

namespace Valid
variable {r} (h : r.Valid)
include h

theorem left (x : ℕ) (i : r.Tag) : 0 ≤ poi x (r.a i) := by simpa using h.a i
theorem right (y : ℕ) (i : r.Tag) : 0 ≤ poi y (r.b i) := by simpa using h.b i

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.Resonates E] [B.FiniteLength E] [IsReduced R] [RadAPI]

variable (hr : B.Radial E) (x y : ℕ)
include hr

theorem base (i : r.Tag) : (r.base B x y i).Sound E :=
  (Shape.unary_sound hr (h.left ..)).triangle hr (Shape.unary_sound hr (h.right ..))

theorem sound : (r.shape B x y).Sound E := by
  rw [assembly]
  exact Shape.meetAll_sound hr (fun i => (h.base hr ..).change (h.height i))

theorem pulse (hs : B.Shimmers) (G : Type) [AddCommGroup G] [Finite G] (p : Cost P) (s : S) :
    (r.shape B x y).pulse G p s = r.level (B.pulse G) x y p s := by
  rw [assembly, Shape.meetAll_pulse hr.closed
    (fun i => ((h.base hr x y i).change (h.height i)).toRegular), level]
  refine congrArg (_ ⊓ ·) (iInf_congr fun i => ?_)
  rw [(h.base hr x y i).change_pulse G (h.height i), Rig.base,
    (Shape.unary_sound hr (h.left x i)).triangle_pulse hr
      (Shape.unary_sound hr (h.right y i)) hs, sail]
  exact congrArg₂ (fun a b => tri a b _)
    (funext fun _ => Shape.unary_pulse G hr.closed (h.left x i) ..)
    (funext fun _ => Shape.unary_pulse G hr.closed (h.right y i) ..)

theorem cone (I : Band) (p : Cost P) (s : S) :
    (r.shape B x y).cone I p s = r.level (B.ray I) x y p s := by
  rw [assembly, Shape.cone, Shape.meetAll_family, level]
  refine congrArg (_ ⊓ ·) (iInf_congr fun i => ?_)
  rw [← Shape.cone, (h.base hr x y i).change_cone (h.height i), Rig.base,
    (Shape.unary_sound hr (h.left x i)).triangle_cone
      (Shape.unary_sound hr (h.right y i)), sail]
  exact congrArg₂ (fun a b => tri a b _)
    (funext fun _ => Shape.unary_cone hr.closed (h.left x i) ..)
    (funext fun _ => Shape.unary_cone hr.closed (h.right y i) ..)

theorem strip (I : Band) (a p : Cost P) (s : S) :
    (r.shape B x y).strip I a p 0 s = r.level (B.ribbon I a) x y p s := by
  have eq {u : Cost P} (hu : 0 ≤ u) (t : ℝ) :
      (Shape.unary B u).family I (fun z => z • a+p) (fun _ => t) =
        B.ribbon I a (p - t⁺ • u) := by
    rw [Shape.unary, (Shape.flat_regular hr.closed).pay_family
      (Shape.rate_smul hu) _ (I.lip_const t), Shape.flat_family]
    simp only [add_sub_assoc]
  rw [assembly, Shape.strip, Shape.meetAll_family, level]
  simp only [smul_zero,zero_add]
  refine congrArg (_ ⊓ ·) (iInf_congr fun i => ?_)
  rw [(h.base hr x y i).change_family (h.height i) _ (I.lip_const s), Rig.base,
    (Shape.unary_sound hr (h.left x i)).triangle_const
      (Shape.unary_sound hr (h.right y i)) (I.lip_affine a p), sail]
  exact congrArg₂ (fun a b => tri a b _)
    (funext (eq (h.left x i))) (funext (eq (h.right y i)))

end Valid
end Rig

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
