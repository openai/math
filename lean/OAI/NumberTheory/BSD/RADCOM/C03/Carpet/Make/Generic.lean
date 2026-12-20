module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Task
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorReflect
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Sheet Sheet.Map Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR
variable {S : Studio} {P : Carpet S} {C D G : Sheet}

namespace Render

private theorem spans_comp (j : C.Map D) [j.Spans]
    (k : D.Map G) [k.Total] [k.PP] [k.EssSurj] : (k.comp j).Spans where
  presents X := by
    obtain ⟨l,rfl⟩ := EssSurj.ess_surj (F := k) X
    obtain ⟨Z,hz,A,i,p,ion,im,pon,pe⟩ := j.presents l.src
    exact ⟨Z, ⟨hz,by wt⟩, k.ob A, k.arr i, l.iso ⊚ k.arr p,
      by wt, by wt, by wt, by wt⟩

private theorem cell_of_span [G.Ab] {X Y Z : G.Ob} {i p : G.Arr}
    (ion : i :ₒ Z ⟶ X) (im : i.Mono) (pon : p :ₒ Z ⟶ Y) (pe : p.Epi) :
    ∃ lo hi f, lo ≤ hi ∧ hi ≤ X.full ∧ (f :ₒ X.cell lo hi ⟶ Y) ∧ f.Iso := by
  let j := X.incl i.im
  let q := p ⊚ j.into i
  have je : (j.into i).Iso := by
    apply iso_into (by wt) (by wt) (by wt)
    exact im_incl (by wt)
  have qe : q.Epi := by wt
  let lo := j.map q.ker
  have le : lo ≤ i.im := X.incl_map_le ..
  have ke : (X.cls lo i.im).ker = q.ker := by
    rw [ker_cls]
    exact Mono.comap_map (f := j) (by wt) (by wt)
  exact ⟨lo, i.im, q.outOf (X.cls lo i.im), le, by wt, by wt,
    iso_outOf (by wt) (by wt) (by wt) ke.symm⟩

private theorem transport_id (F : P.toSeed.Display C) {A B} (e : A = B) :
    F.arr (S.transport e) = (F.obj A).id := by
  subst B; exact F.arr_id A

/-- Render via sheet-map links. -/
private theorem via
    [C.Tensor] [C.Rectangle] [C.PureRects] [C.Length]
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (F : P.toSeed.Display C) (sim : F.Simulation)
    (z : F.obj S.zero = 0) (t : P.Realizes F) (r : P.PreservesLen F)
    (j : C.Map G) [j.Total] [j.PP] [j.Sym] [j.Rect] [j.Embeds]
    [j.LengthPreserving] [j.Spans] :
    ∃ R : P.Render G, R.Generated := by
  let L (A) := {l : j.Link // F.obj A = l.src}
  have on {A B} (l : L A) (m : L B) (f : S.Hom A B) :
      F.arr f :ₒ l.val.src ⟶ m.val.src := by
    rw [← l.property, ← m.property]; exact F.arr_on f
  have le {A} (x : P.Cut A) : F.cut x ≤ (F.obj A).full := by
    rw [← F.cut_top, sim.cut_le]; exact le_top
  have le' {A} (l : L A) (x : P.Cut A) : F.cut x ≤ l.val.src.full := by
    rw [← l.property]; exact le x
  let R : P.Render G := {
    Link := L
    ob := fun l => l.val.tgt
    arr := fun l m f => l.val.arr m.val (F.arr f)
    cut := fun l x => l.val.cut (F.cut x)
    pick := fun A => ⟨j.link (F.obj A), by wt⟩
    zero := ⟨0,z⟩
    one := ⟨1,t.obj_one⟩
    plus := fun l m => ⟨l.val ⊞ m.val, by
      rw [sim.obj_plus,Link.src_plus, ← l.property, ← m.property]⟩
    mul := fun l m => ⟨l.val * m.val, by
      rw [t.obj_mul,Link.src_mul, ← l.property, ← m.property]⟩

    ob_zero := rfl
    ob_one := rfl
    ob_plus := fun _ _ => rfl
    ob_mul := fun _ _ => rfl
    ext_link := fun {A} {l m} h => by
      rw [F.arr_id, Link.arr_id_cmp _ _ l.property] at h
      exact Subtype.ext (Link.eq_of_cmp (l.property.symm.trans m.property) h)
    lift_iso := fun {A} l g i s => by
      rw [F.arr_id]
      have h : (F.obj A).id.src = l.val.src := l.property
      exact ⟨⟨l.val.step (F.obj A).id g, by rw [Link.src_step _ h s (by wt) i]; wt⟩,
        Link.arr_step _ h s (by wt) i⟩

    arr_on := fun _ _ _ => Link.arr_on ..
    arr_id := fun l => by rw [F.arr_id, Link.arr_id_of _ l.property]
    arr_comp := fun m l n g f => by
      rw [F.arr_comp, Link.arr_comp _ _ _ (on l m f) (on m n g)]
    arr_add := fun l m f g => by
      rw [F.arr_add, Link.arr_add _ _ (on l m f) (on l m g)]
    arr_inl := fun l m => by rw [sim.arr_inl]; exact Link.arr_inl_of _ _ l.property m.property
    arr_inr := fun l m => by rw [sim.arr_inr]; exact Link.arr_inr_of _ _ l.property m.property
    arr_tensor := fun l m n p f g => by
      rw [t.arr_tensor]
      exact Link.arr_mul _ _ _ _ (on l n f) (on m p g)
    arr_braid := fun l m => by rw [t.arr_braid]; exact Link.arr_swap_of _ _ l.property m.property
    coherence_one_mul := fun l => by
      dsimp only
      rw [transport_id, one_mul, one_mul, Link.arr_id_of _ l.property]
    coherence_mul_one := fun l => by
      dsimp only
      rw [transport_id, mul_one, mul_one, Link.arr_id_of _ l.property]
    coherence_mul_assoc := fun l m n => by
      dsimp only
      rw [transport_id, ← mul_assoc, t.obj_mul, t.obj_mul, ← Link.tgt_mul, ← Link.tgt_mul]
      apply Link.arr_id_of
      rw [Link.src_mul, Link.src_mul, ← l.property, ← m.property, ← n.property]

    cut_top := fun l => by rw [F.cut_top, Link.cut_full_of _ l.property]
    cut_le_cut := fun l x y => by rw [Link.cut_le_cut _ (le' l x), sim.cut_le]
    cut_surj := fun l _ h => by
      obtain ⟨U,hu,rfl⟩ := l.val.cut_surj h
      rw [← l.property] at hu
      obtain ⟨x,rfl⟩ := sim.cut_surj hu
      exact ⟨x,rfl⟩
    len_cut := fun l x => by rw [Link.len_cut _ (le' l x), r]
    cut_map := fun l m f x => by rw [F.cut_map, Link.cut_map _ _ _ (on l m f)]
    cut_box := fun l m x y => by
      rw [box, F.cut_inf, left, F.cut_map, t.arr_braid, t.cut_right, t.cut_right,
        map_swap_mul (le y) le_rfl, Cut.exchange (le x) (le y)]
      exact Link.cut_mul _ _ (le' l x) (le' m y) }
  refine ⟨R, fun X => ?_⟩
  obtain ⟨Z,hz,U,i,p,ion,im,pon,pe⟩ := j.presents X
  obtain ⟨A,rfl⟩ := sim.obj_bij.2 Z
  refine ⟨A,R.pick A,?_⟩
  have h : R.ob (R.pick A) = j.ob (F.obj A) := j.tgt_link hz
  rw [h]
  exact cell_of_span ion im pon pe

theorem exists_render [SimulationTheory] [AbelTheory] [FreeReplacement] (hp : P.Pure) :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Biexact)
      (_ : G.Rectangle) (_ : G.Tag) (_ : G.StrictZero) (_ : G.FreeShape)
      (_ : G.Length) (_ : G.Complete) (_ : G.ProductLength)
      (R : P.Render G), R.Generated := by
  obtain ⟨C,_,_,_,F,h,_,_,sim,z,t,r⟩ := SimulationTheory.simulation P hp
  obtain ⟨D,_,_,_,_,j,_,_,_,_,_,-,-,_,-,-,bi⟩ := AbelTheory.tensor C
  have := bi h
  obtain ⟨G,gab,gt,tag,gz,gf,k,_,_,_,_⟩ := FreeReplacement.exists_free D
  let gr := k.liftRectangle
  have : k.Rect := k.liftRect
  have gb := k.reflect_biexact
  have := spans_comp j k.quasi
  obtain ⟨gl,_⟩ := AbelTheory.length (k.quasi.comp j)
  exact ⟨G,gab,gt,gb,gr,tag,gz,gf,gl,
    AbelTheory.complete (k.quasi.comp j),
    AbelTheory.product_length (k.quasi.comp j),
    via F sim z t r (k.quasi.comp j)⟩

end Render
end OAI.NumberTheory.BSD.RADCOM.Carpet
