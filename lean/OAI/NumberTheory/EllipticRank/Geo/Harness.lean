module

public import OAI.NumberTheory.EllipticRank.Geo.Kine
public import OAI.NumberTheory.EllipticRank.Geo.Mural
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

section
variable {p : ★(Stage)}

@[internal] def front (f : Steps p) : Window p := ★(Seat f.head)
@[internal] def sendX (f : Steps p) (j : HFin (cols f)) : Ferries p := ★(f.plugX j)
@[internal] def sendZ (f : Steps p) (i : HFin (Rows p)) : Ferries p := ★(f.plugZ i)
end

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

variable (f : Steps p)

/-- Head subobject. -/
abbrev head := a.view (front f)

abbrev Columns := SAM.Stage (a.X f).obj (cols f)

/-- Insert copies of input palette in corresponding bands. -/
def harness : a.Columns f ⟶ₕ V :=
  Hom.copi fun j => (a.liftS (sendX f j)).comp (a.X f).inc

theorem harness_single (j) (x : (a.X f).obj.El ⊤) :
    a.harness f (Hom.single _ j x) = a.liftS (sendX f j) ((a.X f).inc x) := by
  rw [harness, Hom.copi_single,Hom.comp_apply]

theorem harness_eval (i : HFin (cols f)) :
    (a.backS (sendX f i)).comp (a.harness f) = (a.X f).inc.comp (Hom.eval _ i) := by
  refine Hom.pi_left_ext ?_
  intro j
  ext x
  simp only [Hom.comp_apply, a.harness_single, Hom.eval_apply]
  rw [←Hom.comp_apply]
  by_cases e : i = j
  · subst j
    rw [a.back_lift (P:=mouth f) _ (by standardize; exact f.plugX_src _), Hom.eval_single_self]
    exact a.mem_view.mp ((a.X f).inc_mem x)
  · rw [a.separates _ _ (by
          standardize with e
          exact fun _ h g => e (f.plugX_unique _ _ _ h g)), Hom.eval_single_of_ne e]
    simp

theorem harness_inj : (a.harness f).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  ext i
  have e := Hom.congr (a.harness_eval f i).symm x
  simpa [hx] using e

theorem harness_sub : (a.harness f).range ≤ a.head f := by
  suffices h : (a.proj (front f)).comp (a.harness f) = a.harness f by
    rw [←Hom.image_top,Hom.image_le_iff]; intro x _
    exact a.mem_view.mpr (by simpa using Hom.congr h x)
  refine Hom.pi_left_ext ?_
  intro j
  ext x
  simp only [Hom.comp_apply,a.harness_single]
  apply a.mem_view.mp
  have sub : (a.liftS (sendX f j)).range ≤ a.head f :=
    a.lift_range _ (by standardize; exact f.plugX_head _)
  exact Sub.le_iff.mp sub (Hom.apply_mem_range ..)

/-- Range is the whole head (via lengths). -/
theorem harness_range : (a.harness f).range = a.head f := by
  apply Sub.eq_of_le_of_dim_ge (a.harness_sub f)
  rw [← Hom.rank, (a.harness_inj f).rank]
  unfold Columns SAM.Stage head X
  rw [Obj.dim_pi (fun _ : HFin (cols f) => (a.X f).obj),Scale.sum_const,hcard_hFin,Sub.dim_obj]
  let m : Masks p := ★(f.input)
  let k : Masks p := ★(f.head)
  have e : weight k = cols f * weight m := by
    unfold k m; standardize; exact f.head_mul
  rw [a.view_dim k (by unfold k;standardize;rfl),a.view_dim m (by unfold m;standardize;rfl),
    e,Scale.res_mul (by trop only [Track.link p G]) (by trop)]

end Console
end OAI.NumberTheory.EllipticRank.Geo
