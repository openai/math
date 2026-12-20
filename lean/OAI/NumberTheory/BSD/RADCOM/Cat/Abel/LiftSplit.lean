module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Compare

/-! # Constructing the split by presentations -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

private def Lift (P Q : Presentation j) (u : E.Arr) : Prop :=
  Over (H.slice (P.toSlice * Q.toSlice)) (H.slice P.toSlice * H.slice Q.toSlice)
    (cmp h P.X Q.X) u

omit [H.Total] in
private lemma Lift.on {h : H.ExtendsAlong j F} {P Q u} (l : Lift h P Q u) :
    u :ₒ H.ob (P.obj * Q.obj) ⟶ H.ob P.obj * H.ob Q.obj := Over.obj l

private lemma lift_gen {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    Lift h (.gen dx) (.gen dy) (cmp h X Y) := by
  change Over (H.slice ((j.ob X).whole * (j.ob Y).whole))
    (H.slice (j.ob X).whole * H.slice (j.ob Y).whole) (cmp h X Y) _
  rwₒ [← whole_mul, H.slice_whole, H.slice_whole, H.slice_whole, ← whole_mul]
  exact over_whole (cmp_spec h dx dy).1

variable [D.RightExact] [j.FlatImage]

private lemma natural_induced_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : P.Induced R f) (hg : Q.Induced S g)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    H.arr f * H.arr g ⊚ u = v ⊚ H.arr (f*g) := by
  obtain ⟨a,ha,t⟩ := hf
  obtain ⟨b,hb,w⟩ := hg
  have e := cmp_nat h (ha.src ▸ P.dom) (ha.tgt ▸ R.dom)
    (hb.src ▸ Q.dom) (hb.tgt ▸ S.dom)
  rw [ha.src, ha.tgt, hb.src, hb.tgt] at e
  unfold Lift at pu pv
  have l := ((t.map H).mul_of_valid (w.map H) pu.tgt pv.tgt).comp pu
  have r := pv.comp ((t.mul_of_valid w (P.mul_valid Q) (R.mul_valid S)).map H)
  rw [e] at l
  exact l.unique r

variable [C.Rectangle] [D.Rectangle] [E.Rectangle]
variable [D.Reg] [E.Reg] [E.RightExact]
variable [j.CutSurj] [j.Rect] [F.Rect] [F.FlatImage]

private lemma has_lift (P Q : Presentation j) :
    ∃ u, Lift h P Q u ∧ u.Iso := by
  have f := cmp_spec h P.dom Q.dom
  have phi : P.hi ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.hi_le
  have qhi : Q.hi ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.hi_le
  have plo : P.lo ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.lo_le
  have qlo : Q.lo ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.lo_le
  have v := P.mul_valid Q
  refine over_iso (v.map H) (image_mul_valid h P Q) ?_ f.2.1 ?_ ?_
  · rw [host_mul, H.host_slice, H.host_slice, H.host_slice, host_mul, P.host_eq, Q.host_eq]
    exact f.1
  · rw [v.lo_map H, P.valid.lo_mul Q.valid, H.cut_sup, map_sup,
      cmp_cut h P.dom Q.dom plo qhi, cmp_cut h P.dom Q.dom phi qlo,
      (P.valid.map H).lo_mul (Q.valid.map H), P.valid.lo_map H, Q.valid.lo_map H,
      P.valid.hi_map H, Q.valid.hi_map H]
  · rw [v.hi_map H, hi_mul, cmp_cut h P.dom Q.dom phi qhi, hi_mul,
      P.valid.hi_map H, Q.valid.hi_map H]

private lemma natural_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : f :ₒ P.obj ⟶ R.obj) (hg : g :ₒ Q.obj ⟶ S.obj)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    H.arr f * H.arr g ⊚ u = v ⊚ H.arr (f*g) := by
  obtain ⟨T,et,l,r⟩ := Presentation.fork hf
  obtain ⟨U,eu,l',r'⟩ := Presentation.fork hg
  obtain ⟨w,pw,_⟩ := has_lift h T U
  have on := pw.on
  rw [et,eu] at on
  have eq := natural_induced_pair h l l' pw pu
  rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
    id_comp on.tgt, comp_id pu.on.src] at eq
  exact eq ▸ natural_induced_pair h r r' pw pv

include h in
lemma build_split [j.Spans] :
    ∃ σ, Split H σ ∧ ∀ X Y, j.Dom X → j.Dom Y →
      σ (j.ob X) (j.ob Y) ⊚ H.arr (j.split X Y) = F.split X Y := by
  choose P e using Presentation.exists_obj j
  choose σ l i using fun A B => has_lift h (P A) (P B)
  have on (A B) : σ A B :ₒ H.ob (A*B) ⟶ H.ob A * H.ob B := by
    have hz := (l A B).on
    rw [e A, e B] at hz
    exact hz
  refine ⟨σ, ⟨on, i, ?_⟩, ?_⟩
  · intro A B C₀ D₀ f g hf hg
    exact natural_pair h (by rw [e,e]; exact hf) (by rw [e,e]; exact hg)
      (l A B) (l C₀ D₀)
  · intro X Y dx dy
    have hp := cmp_spec h dx dy
    have eq := natural_pair h (f := (j.ob X).id) (g := (j.ob Y).id)
      ⟨(e _).symm,rfl⟩ ⟨(e _).symm,rfl⟩ (l (j.ob X) (j.ob Y)) (lift_gen h dx dy)
    rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
      id_comp (on _ _).tgt, comp_id hp.1.src] at eq
    rw [eq, hp.2.2]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
