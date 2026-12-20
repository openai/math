module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Natural

/-!
# Functor compatibility on rank ultrapowers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter UP


variable [UPTheory] {ι : Type} {U : Ultrafilter ι} {C D : Sheet} [C.Length] [D.Length]

/-- Functorial compatibility, including bounds on objects and arrows. -/
structure Moves (F : C.Map D)
    (G : (UP U (fun _ => C)).Map (UP U (fun _ => D))) : Prop where
  fits {X} : Fits U X → Fits U (fun i => F.ob (X i))
  fitsArr {a} : FitsArr U a → FitsArr U (fun i => F.arr (a i))
  ob {X} : Fits U X → G.ob (UP.ob U X) = UP.ob U (fun i => F.ob (X i))
  arr {a} : FitsArr U a → G.arr (UP.arr U a) = UP.arr U (fun i => F.arr (a i))

variable {F : C.Map D} {G : (UP U (fun _ => C)).Map (UP U (fun _ => D))}

theorem Moves.comp {E : Sheet} [E.Length] {F' : D.Map E}
    {G' : (UP U (fun _ => D)).Map (UP U (fun _ => E))}
    (k : Moves F' G') (h : Moves F G) : Moves (F'.comp F) (G'.comp G) where
  fits hx := k.fits (h.fits hx)
  fitsArr ha := k.fitsArr (h.fitsArr ha)
  ob hx := (congrArg _ (h.ob hx)).trans (k.ob (h.fits hx))
  arr ha := (congrArg _ (h.arr ha)).trans (k.arr (h.fitsArr ha))

/-- The image cuts given by natural projectors move naturally too. -/
theorem Moves.send_im [C.Reg] [F.Total] [G.Total] (h : Moves F G) (η : F.Trans F)
    {X Y : ι → C.Ob} (hx : Fits U X) (hy : Fits U Y)
    {a} (ha : a :ₒ UP.ob U X ⟶ UP.ob U Y) :
    (G.arr a).map (cut U (fun i => (η.app (X i)).im)) ≤
      cut U (fun i => (η.app (Y i)).im) := by
  have fe {Z} (hz : Fits U Z) : FitsArr U (fun i => η.app (Z i)) :=
    .of_on (h.fits hz) (h.fits hz) (Eventually.of_forall fun _ => η.on _)
  choose rep fits eq using (fun x : (UP U (fun _ => C)).Ob => ob_lift x)
  let e x := UP.arr U (fun i => η.app (rep x i))
  have e_eq {Z} (hz : Fits U Z) : e (UP.ob U Z) = UP.arr U (fun i => η.app (Z i)) :=
    arr_congr ((ob_reflect (fits _) hz (eq _)).mono fun _ => congrArg η.app)
  have on x : e x :ₒ G.ob x ⟶ G.ob x := by
    obtain ⟨_,hz,rfl⟩ := ob_lift x
    rw [e_eq hz, h.ob hz]
    exact arr_on (Eventually.of_forall fun _ => η.on _)
  have n := natural_extend G G e on ?_ a
  · rw [ha.src, ha.tgt] at n
    rw [cut_im (fe hx), cut_im (fe hy), ← e_eq hx, ← e_eq hy,
      ← Arr.im_comp, n]
    exact Arr.im_comp_le_im ..
  · intro b hb
    rw [src_arr,tgt_arr,e_eq hb.src,e_eq hb.tgt,h.arr hb,
      ← arr_comp (h.fitsArr hb) (fe hb.src), ← arr_comp (fe hb.tgt) (h.fitsArr hb)]
    exact arr_congr (Eventually.of_forall fun _ => η.natural' _ (F.dom_all _) (F.dom_all _))

theorem moves_map [C.Reg] (U : Ultrafilter ι) (F : C.Map D)
    [F.Total] [F.PP] [Uniform U (fun _ => F)] :
    Moves F (UP.map U (fun _ => F)) where
  fits hx := hx.ob _
  fitsArr ha := ha.arr _
  ob := map_ob _
  arr := map_arr _

theorem moves_right [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
    (U : Ultrafilter ι) (Y : C.Ob) :
    Moves Y.tensorRight ((diag U C).ob Y).tensorRight where
  fits hx := hx.mul (.const U Y)
  fitsArr ha := ha.mul (.const U Y.id)
  ob hx := (ob_mul hx (.const U Y)).symm
  arr ha := by
    rw [Ob.tensorRight_arr, diag_ob, ← arr_id (.const U Y)]
    exact (arr_mul ha (.const U Y.id)).symm

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
