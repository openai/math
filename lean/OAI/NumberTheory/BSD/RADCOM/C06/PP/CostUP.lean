module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Algebra
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Cost convergence on rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

open Filter Topology

namespace Rep
variable {Q : Shape} [UPTheory]
variable {ι : Type*} [Small.{1} ι] {C : ι → Sheet} [∀ i, (C i).Length]

def ul (U : Ultrafilter ι) (e : ∀ i, Rep Q (C i)) : Rep Q (UP U C) where
  ob x := UP.ob U (fun i => (e i).ob x)
  arr p := UP.arr U (fun i => (e i).arr p)

structure Fits (U : Ultrafilter ι) (e : ∀ i, Rep Q (C i)) : Prop where
  fits (x) : UP.Fits U (fun i => (e i).ob x)
  valid : ∀ᶠ i in (U : Filter ι), (e i).Valid

variable {U : Ultrafilter ι} {e : ∀ i, Rep Q (C i)}

omit [UPTheory] [Small.{1} ι] in
theorem Fits.obj (h : Fits U e) (X) : UP.Fits U (fun i => (e i).obj X) := by
  induction X with
  | leaf x => simpa using h.fits x
  | plus _ _ ih jh => simpa using ih.plus jh

variable {X Y : Tree Q}

omit [UPTheory] [Small.{1} ι] in
theorem Fits.eval (h : Fits U e) (w : Wire X Y) :
    UP.FitsArr U (fun i => (e i).eval w) :=
  .of_on (h.obj X) (h.obj Y) (h.valid.mono fun _ hi => hi.eval w)

theorem Fits.valid_ul (h : Fits U e) : (ul U e).Valid :=
  fun _ _ p => UP.arr_on (h.valid.mono fun _ hi => hi p)

theorem Fits.obj_ul (h : Fits U e) (X) :
    (ul U e).obj X = UP.ob U (fun i => (e i).obj X) := by
  induction X with
  | leaf x => simp [ul]
  | plus _ _ ih jh => simp [UP.ob_plus, h.obj, ih, jh]

theorem Fits.eval_ul (h : Fits U e) (w : Wire X Y) :
    (ul U e).eval w = UP.arr U (fun i => (e i).eval w) := by
  induction w with
  | edge _ => simp [ul]
  | _ => simp [*, h.obj_ul, UP.arr_id, UP.arr_fst, UP.arr_snd, UP.arr_inl,
      UP.arr_inr, UP.arr_zero, UP.arr_neg, UP.arr_add, UP.arr_comp, h.obj, h.eval]

theorem Fits.tendsto (h : Fits U e) (t) :
    Tendsto (fun i => (e i).cost t) U (𝓝 ((ul U e).cost t)) := by
  unfold cost
  rw [h.eval_ul]
  apply UP.arr_len (h.eval _)

theorem tendsto_cost {D : Sheet} [D.Length] {d : Rep Q D}
    {F : (UP U C).Map D} [F.Total] [F.PP] [F.LengthPreserving]
    (l : Q.Lane → F.UPLink)
    (valid : ∀ᶠ i in (U : Filter ι), (e i).Valid) (hd : d.Valid)
    (src : ∀ x, (l x).src = fun i => (e i).ob x)
    (tgt : ∀ x, (l x).tgt = d.ob x)
    (arr : ∀ {x y} (p : Q.Edge x y), (l x).Arr (l y) (fun i => (e i).arr p) (d.arr p))
    (t) : Tendsto (fun i => (e i).cost t) U (𝓝 (d.cost t)) := by
  have h : Fits U e := ⟨fun x => src x ▸ (l x).fits, valid⟩
  have eq : (((ul U e).map F).cost t) = (ul U e).cost t := by
    rw [h.valid_ul.cost_map_len, F.len_arr] <;> simp [cost]
  have m : ((ul U e).map F).Hom d (fun x => (l x).iso) := by
    constructor
    · intro x
      simpa [ul, src, tgt] using (l x).iso_on
    · intro x y p
      rw [← (arr p).eq]
      have ex : (l x).toLink.src = (ul U e).ob x := by
        change UP.ob U (l x).src = _
        rw [src]
        rfl
      exact (l x).toLink.arr_iso (l y).toLink ((h.valid_ul p).src.trans ex.symm)
  rw [← m.cost_eq (h.valid_ul.map F) hd (fun x => (l x).isIso) t, eq]
  exact h.tendsto t

end Rep

end OAI.NumberTheory.BSD.RADCOM.C06.PP
