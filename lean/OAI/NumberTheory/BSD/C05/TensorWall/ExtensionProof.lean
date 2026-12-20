module
public import OAI.NumberTheory.BSD.C05.TensorWall.Extend
import OAI.NumberTheory.BSD.C05.TensorWall.Approx
import OAI.NumberTheory.BSD.C05.TensorWall.Limit
import OAI.NumberTheory.BSD.C05.TensorWall.Project
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.SquareTensor
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Herm.Topology

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.TensorWall
open C05

variable {ι κ : Type} [Finite ι] [Finite κ]

namespace Round

/-! Each evaluation, restricted to rational widths, is linked over the
identity to the original system. To manage transports, allow general
widths related by the rounding map. -/

variable {C : Stage} [C.Tensor] (W : TensorWall ℚ C) (s : Round)
variable {A : Herm ι ℝ} {A' : Herm ι ℚ}

def atLink (h : s.width A = A') :
    (AddFun.id C).Link (W.obj A') ((s.frame W).obj A) :=
  h ▸ AddFun.Link.id _

theorem at_wall (p : WallPos ι ℚ) {B : Herm ι ℝ} {B' : Herm ι ℚ}
    (h : s.width A = A') (k : s.width B = B') :
    (s.atLink W h).relHom (s.atLink W k) ((W.D p).run A' B')
      ((s.frame W).wall (WallPos.cast ℝ p) A B) := by
  subst A'; subst B'
  rw [(s.maps_cast p).wall]
  exact AddFun.Link.id_map _

theorem at_reindex {B : Herm κ ℝ} {B' : Herm κ ℚ}
    (h : s.width A = A') (k : s.width B = B')
    (f : ι ≃ κ) (hf : A.reindex f = B) (hf' : A'.reindex f = B') :
    (s.atLink W h).relHom (s.atLink W k) (W.reindex f hf').hom
      ((s.frame W).reindex f hf) := by
  subst A'; subst B'
  exact AddFun.Link.id_map _

theorem at_join {B : Herm κ ℝ} {B' : Herm κ ℚ}
    {S : Herm (ι ⊕ κ) ℝ} {S' : Herm (ι ⊕ κ) ℚ}
    (h : s.width A = A') (k : s.width B = B') (m : s.width S = S')
    (hs : A.block B = S) (hs' : A'.block B' = S') :
    ((s.atLink W h).tens (s.atLink W k)).relHom (s.atLink W m)
      (W.join hs').hom ((s.frame W).join hs) := by
  cases h; cases k; cases m
  have t := AddFun.Link.id_map (W.join hs').hom
  rw [← AddFun.Link.tens_id] at t
  exact t

/-- Unit arrow with flexible width. -/
def oneAt (U : Herm Empty ℝ) : C.unit ⟶ₒ (s.frame W).obj U :=
  (W.unitAt (s.width U)).symm.hom

theorem at_one {U : Herm Empty ℝ} {U' : Herm Empty ℚ} (h : s.width U = U') :
    (AddFun.id C).unitLink.relHom (s.atLink W h)
      (W.unitAt U').symm.hom (s.oneAt W U) := by
  subst U'
  exact AddFun.Link.id_map _

end Round

namespace Lift

variable {I : Type} {u : Ultrafilter I} {C D : Env} {e : C.Ext D u}
variable {W : TensorWall ℚ C.C} {V : TensorWall ℝ D.C} {σ : I → Round}
variable (d : Lift e (fun i => (σ i).frame W) V)

theorem rel_oneAt (U : Herm Empty ℝ) :
    e.P.unitLink.relHom (d.app U) (fun i => (σ i).oneAt W U) (V.unitAt U).symm.hom := by
  obtain rfl : U = 0 := Subsingleton.elim ..
  exact d.rel_one

/-! Combine pointwise links and realization links along the diagonal square.
This sends a map to the realization of the corresponding maps in the frames. -/

def link (A : Herm ι ℚ) : e.F.Link (W.obj A) (V.rat.obj A) :=
  e.diag.right (fun i => (σ i).atLink W ((σ i).width_cast A)) (d.app (A.cast ℝ))

theorem compat (A : Herm ι ℚ) :
    e.diag.Compat (fun i => (σ i).atLink W ((σ i).width_cast A)) (d.link A) (d.app (A.cast ℝ)) :=
  e.diag.compat_right ..

theorem link_wall (p : WallPos ι ℚ) (A B : Herm ι ℚ) :
    (d.link A).relHom (d.link B) ((W.D p).run A B) ((V.rat.D p).run A B) := by
  by_cases h : A + p.weight = B
  · exact ((d.compat A).relHom_iff (d.compat B) (fun i => (σ i).at_wall W p _ _)).mpr
      (d.rel_wall _ ((WallAct.rat_cast p).mpr h))
  rw [GOp.off _ (by rwa [WallAct.deg]), GOp.off _ (by rwa [WallAct.deg])]
  exact (d.link _).rel_zero _

theorem link_one :
    e.F.unitLink.relIso (d.link 0) W.unit.symm V.rat.unit.symm :=
  (e.diagMonoidal.unit.relHom_iff (d.compat 0) (fun i => (σ i).at_one W _)).mpr (d.rel_oneAt _)

theorem link_join {A : Herm ι ℚ} {B : Herm κ ℚ} {S} (h : A.block B = S) :
    ((d.link A).tens (d.link B)).relIso (d.link S) (W.join h) (V.rat.join h) :=
  ((e.diagMonoidal.tens (d.compat A) (d.compat B)).relHom_iff (d.compat S)
    (fun i => (σ i).at_join W _ _ _ (Herm.block_cast_rat h) h)).mpr
    (d.rel_join (Herm.block_cast_rat h))

/-- Hence a compatible link from the input tensor wall system. -/
def ratLink : W.Link e.F V.rat where
  app := d.link
  rel_wall := d.link_wall
  rel_reindex f A B h :=
    ((d.compat A).relHom_iff (d.compat B)
      (fun i => (σ i).at_reindex W _ _ f (Herm.reindex_cast_rat h) h)).mpr
      (d.rel_reindex f (Herm.reindex_cast_rat h))
  rel_unit := by
    simpa only [Iso.symm_symm] using d.link_one.symm
  rel_split h := by
    simpa only [join_symm] using (d.link_join h).symm

end Lift

section
variable {I : Type} {l : Filter I} {σ : I → Round}

theorem Rounds.delta (h : Rounds l σ) (A : Herm ι ℝ) :
    Tendsto (fun i => algebraMap ℚ ℝ ((σ i).width A).delta) l (𝓝 A.delta) := by
  have ht : Tendsto (fun i => ((σ i).width A).cast ℝ) l (𝓝 A) :=
    Herm.tendsto_nhds_iff.mpr fun a b => h (A a b)
  simpa only [Function.comp_def, Herm.delta_cast] using
    (Herm.continuous_delta.tendsto A).comp ht

theorem Rounds.toWidth (h : Rounds l σ) : WidthRounds l σ where
  scalar := h
  delta := h.delta
  pd {κ} _ {A} hA := by
    filter_upwards [(h.delta A).eventually (lt_mem_nhds hA.delta_pos)] with i hi
    exact Herm.delta_pos_iff.mp (Rat.cast_pos (K := ℝ) |>.mp hi)

end

/-- Real extension compatible with rational data. -/
public theorem extendFill : ExtendGap where
  extend hu := fun e W => by
    obtain ⟨σ, hs⟩ := exists_rounds_of_le hu
    have hw := hs.toWidth
    obtain ⟨V, ⟨d⟩, _, hm⟩ := realize e (hw.approach W)
    refine ⟨V, ⟨d.ratLink⟩, fun ht => ?_, fun m => ?_⟩
    · exact V.rat_triangle_iff.mp (d.ratLink.triangle ht)
    · exact hm (hw.markApproach m)

end OAI.NumberTheory.BSD.TensorWall
