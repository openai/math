module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Atlas
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.DescPP

/-!
# Atlas functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP
open Filter Topology

universe v
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet} [D.Length]

namespace Atlas
variable (A : Atlas U C D)

variable {X Y : ∀ i, (C i).Ob} {f g : ∀ i, (C i).Arr}

def dest (x : (UP U C).Ob) : D.Ob :=
  (A.source (fits_rep x)).choose

def point (x : (UP U C).Ob) : A.Bind (rep x) (A.dest x) :=
  (A.source (fits_rep x)).choose_spec.some

def pass (f : ∀ i, (C i).Arr) : D.Arr :=
  A.arr (A.point (ob U fun i => (f i).src)) (A.point (ob U fun i => (f i).tgt)) f

theorem pass_arr (x y : (UP U C).Ob)
    (h : ∀ᶠ i in U, f i :ₒ rep x i ⟶ rep y i) :
    A.Arr (A.point x) (A.point y) f (A.pass f) := by
  rw [pass,ob_congr (h.mono fun _ e => e.src),ob_rep,ob_congr (h.mono fun _ e => e.tgt),ob_rep]
  exact A.self _ _ h

theorem pass_of (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in U, f i :ₒ X i ⟶ Y i) :
    A.Arr (A.point (ob U X)) (A.point (ob U Y)) f (A.pass f) := by
  apply A.pass_arr
  filter_upwards [h,rep_ob hx,rep_ob hy] with i hi x y
  rwa [x,y]

theorem pass_self (hf : FitsArr U f) :
    A.Arr (A.point (ob U fun i => (f i).src)) (A.point (ob U fun i => (f i).tgt))
      f (A.pass f) :=
  A.pass_of hf.src hf.tgt (.of_forall fun _ => ⟨rfl,rfl⟩)

theorem pass_eq {x y : (UP U C).Ob} {k} (h : A.Arr (A.point x) (A.point y) f k) :
    A.pass f = k :=
  A.unique (A.pass_arr _ _ (A.host h)) h

def pre : PreFun U C D where
  ob X := A.dest (ob U X)
  arr := A.pass
  ob_congr _ e := congrArg _ (ob_congr e)
  arr_congr hf e := (A.pass_eq (A.congr (A.pass_self hf) e)).symm
  arr_on hf := A.on (A.pass_self hf)
  arr_id hx := A.pass_eq (A.congr (A.id (A.point _))
    ((rep_ob hx).mono fun _ e => congrArg _ e))
  arr_add hf _ t := A.pass_eq (A.add (A.pass_self hf)
    (A.pass_of hf.src hf.tgt (t.mono fun _ z => ⟨z.src.symm,z.tgt.symm⟩)))
  arr_comp hg hf t := A.pass_eq (A.comp
    (A.pass_of hf.tgt hg.tgt (t.mono fun _ e => ⟨e.symm,rfl⟩)) (A.pass_self hf))

instance : A.pre.MidExact where
  mid hf hg h := A.exact_of (A.pass_self hf)
    (A.pass_of hf.tgt hg.tgt (h.mono fun _ e => ⟨e.mid.symm,rfl⟩)) h

instance : A.pre.LengthPreserving where
  tendsto_rk hx := (A.rk (A.point _)).congr' ((rep_ob hx).mono fun _ e => congrArg _ e)

variable [∀ i, (C i).Reg] [D.Ranked]

/-- Exact transport through the atlas. -/
abbrev functor : (UP U C).Map D := A.pre.desc


theorem ob_functor (x : (UP U C).Ob) : A.functor.ob x = A.dest x := by
  rw [← ob_rep x,functor,A.pre.desc_ob (fits_rep x)]
  rfl

theorem arr_functor (hf : FitsArr U f) : A.functor.arr (UP.arr U f) = A.pass f :=
  A.pre.desc_arr hf

end Atlas
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
