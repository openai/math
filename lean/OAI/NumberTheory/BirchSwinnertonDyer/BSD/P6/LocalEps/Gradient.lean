module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Screen

/-!
# One gradient for all coordinates and frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open CategoryTheory

namespace Coord
variable (c d : Coord V)

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  (a w : R)

private lemma rep_id_double :
    ((d.rep c (𝟙 V) a w).comp (c.rep d (𝟙 V) a w) : Trio.Hom _ _) = Trio.id _ := by
  rw [← rep_comp,Category.id_comp,rep_id]

private lemma quasi_inverse {T : Type} [CommRing T] {A B : Trio T}
    (f : Trio.Hom A B) (g : Trio.Hom B A) (l : g.comp f = A.id) (r : f.comp g = B.id) :
    f.Quasi := by
  constructor
  · refine Function.bijective_iff_has_inverse.mpr ⟨g.h0,fun x => ?_,fun x => ?_⟩
    · simpa only [Trio.Map.comp_h0,Trio.id_h0] using congrArg (fun u => u.h0 x) l
    · simpa only [Trio.Map.comp_h0,Trio.id_h0] using congrArg (fun u => u.h0 x) r
  · refine Function.bijective_iff_has_inverse.mpr ⟨g.h1,fun x => ?_,fun x => ?_⟩
    · simpa only [Trio.Map.comp_h1,Trio.id_h1] using congrArg (fun u => u.h1 x) l
    · simpa only [Trio.Map.comp_h1,Trio.id_h1] using congrArg (fun u => u.h1 x) r
  · refine Function.bijective_iff_has_inverse.mpr ⟨g.h2,fun x => ?_,fun x => ?_⟩
    · simpa only [Trio.Map.comp_h2,Trio.id_h2] using congrArg (fun u => u.h2 x) l
    · simpa only [Trio.Map.comp_h2,Trio.id_h2] using congrArg (fun u => u.h2 x) r

private lemma rep_id_quasi : (c.rep d (𝟙 V) a w).Quasi := by
  have l := c.rep_id_double d a w
  have r := d.rep_id_double c a w
  exact quasi_inverse _ _ l r

end

private lemma rep_id_exp [IsModuleTopology ℚ_[p] V] (a : K) (x : Font V K) :
    (c.rep d (𝟙 V) a 0).h1 (c.exp a x) = d.exp a x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y i j => rw [map_add,map_add,i,j,map_add]
  | tmul => rw [rep_exp,DR.map,Hodge.D.map_id,LinearMap.id_apply]

variable {c d}

private lemma rep_id_vert (h : c.Bright b) (k : d.Bright b) :
    Bijective (c.repVert d (𝟙 V) b) := by
  have e : ⇑(c.repVert d (𝟙 V) b) =
      (d.proj 1 b) ∘ (c.rep d (𝟙 V) 1 b).h1 ∘ (h.up 1) := by
    funext x
    rw [Function.comp_apply, Function.comp_apply,proj_rep]
    exact congrArg _ ((h.up 1).symm_apply_apply x).symm
  rw [e]
  exact (k.proj_bij 1).comp ((c.rep_id_quasi d 1 b).bij1.comp (h.up 1).bijective)

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] {ι κ : Type}

private lemma gap_quasi (A B : Tray D)
    {f : Trio.Hom A.disc B.disc} {g : Trio.Hom A.bot B.bot} {h : Trio.Hom A.top B.top}
    (qf : f.Quasi) (qg : g.Quasi) (qh : h.Quasi)
    (lo : B.low.comp (υ := D.bot.toRingHom) f = g.comp A.low)
    (hi : B.high.comp (υ := D.top.toRingHom) f = h.comp A.high)
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1)
    (x' : Basis ι K B.bot.H1) (y' : Basis κ K B.top.H1)
    (hx : ∀ i, g.h1 (x i) = x' i) (hy : ∀ i, h.h1 (y i) = y' i) :
    A.gap x y = B.gap x' y' :=
  (Tray.ofQuasi A B f g h qf qg qh lo hi).gap hx hy

lemma Shines.slide (D : ColumnDisc K b)
    (h : c.Shines b) (k : d.Shines b)
    (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b)) :
    ∃ z : Basis κ K (d.Vert b), ∀ a (ha : ClearAt V a), h.beam D ha x y = k.beam D ha x z := by
  let e := LinearEquiv.ofBijective _ (rep_id_vert h.toBright k.toBright)
  refine ⟨y.map e, ?_⟩
  intro a ha
  refine gap_quasi (c.tray D a) (d.tray D a)
    (c.rep_id_quasi d _ _) (c.rep_id_quasi d _ _) (c.rep_id_quasi d _ _)
    (c.cubeMap_rep d _ D.bot.toAlgHom D.bot.cont (D.bot_const a) D.bot_w)
    (c.cubeMap_rep d _ D.top.toAlgHom D.top.cont (D.top_const a) D.top_w)
    (h.low ha x) (h.high a y) (k.low ha x) (k.high a (y.map e)) ?_ ?_
  · intro i
    change (c.rep d (𝟙 V) a 0).h1 (h.low ha x i) = _
    rw [h.low_apply,k.low_apply,rep_id_exp]
  · intro i
    change (c.rep d (𝟙 V) a b).h1 (h.high a y i) = _
    apply (k.proj_bij a).1
    rw [proj_rep,h.toBright.proj_high,k.toBright.proj_high,Basis.map_apply]
    rfl

end Coord


private def Consistent (V : CRep ℚ_[p] (Gp p)) (D : ColumnDisc K b) (m : ℝ) : Prop :=
    ∀ [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
      (c : Coord V) (h : c.Shines b)
      {ι κ : Type} (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b))
      {u v : K} (hu : ClearAt V u) (hv : ClearAt V v),
      h.beam D hu x y - h.beam D hv x y =
        deltaAt V u - deltaAt V v + m * (pitch p u - pitch p v)

/-- Raw gradient before dimension correction. Defined simultaneously in
all coordinates, frames and test points; outside the good boundary behavior
the definition may give arbitrary values. -/
@[no_expose] def gradient (V : CRep ℚ_[p] (Gp p)) (D : ColumnDisc K b) : ℝ :=
  Classical.epsilon (Consistent V D)

namespace Coord.Shines

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

theorem beam_diff (D : ColumnDisc K b)
    {c : Coord V} (h : c.Shines b)
    {ι κ : Type} (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b))
    {u v : K} (hu : ClearAt V u) (hv : ClearAt V v) :
    h.beam D hu x y - h.beam D hv x y =
      deltaAt V u - deltaAt V v + gradient V D * (pitch p u - pitch p v) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h.frames
  have hs : ∀ n, ∃ S : Screen K n b, S.D = D := screen_for D
  obtain ⟨m,t,e⟩ := h.line D hs f g
  have hex : ∃ m, Consistent V D m := by
    refine ⟨m,?_⟩
    intro _ _ d k μ ν x' y' a a' ha ha'
    obtain ⟨g',eg⟩ := h.slide D k f g
    rw [← k.beam_change D ha f g' x' y', ← k.beam_change D ha' f g' x' y',
      ← eg a ha, ← eg a' ha', e a ha, e a' ha']
    ring
  exact Classical.epsilon_spec hex c h x y hu hv

end Coord.Shines
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
