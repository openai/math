module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Raw
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr

/-!
# Radial and RF laws pass under covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Cover
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory]
  {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  {L : Ultra U W V} {P : GoodSet}

section Radial
variable {X : ∀ i, (W i).C.Radial} {Y : V.C.Radial}
  (a : L.Cover X Y)

theorem rad (p : Nat.Primes) (u v : ℝ) :
    (a.pt u).Arr (a.pt v) (fun i => (X i).rad p u v) (Y.rad p u v) :=
  a.arr ⟨p,u,v⟩

include a in
theorem radialLaws (h : ∀ᶠ i in U, (X i).RadialLaws P) : Y.RadialLaws P where
  valid := a.valid
  rad_zero z := (a.rad ..).eq_of (.zero _ _) (h.mono fun _ l => l.rad_zero z)
  rad_self hp u := (a.rad ..).eq_of (.id _) (h.mono fun _ l => l.rad_self hp u)
  rad_comp p _ _ _ hu hv :=
    ((a.rad ..).comp (a.rad ..)).eq_of (a.rad ..) (h.mono fun _ l => l.rad_comp p hu hv)
  rad_comm p q _ _ _ _ e :=
    ((a.rad ..).comp (a.rad ..)).eq_of ((a.rad ..).comp (a.rad ..))
      (h.mono fun _ l => l.rad_comm p q e)

end Radial

theorem isHom {N : Net} {X X' : ∀ i, (W i).C.Table N} {Y Y' : V.C.Table N}
    (a : L.Cover X Y) (b : L.Cover X' Y')
    {f : ∀ i, N.V → (W i).C.Arr} {g : N.V → V.C.Arr}
    (arr : ∀ j, (a.pt j).Arr (b.pt j) (fun i => f i j) (g j))
    (h : ∀ᶠ i in U, (X i).IsHom (X' i) (f i)) :
    Y.IsHom Y' g where
  on j := (arr j).on
  comm e :=
    ((arr _).comp (a.arr e)).eq_of ((b.arr e).comp (arr _))
      (h.mono fun _ l => l.comm e)

variable {X : ∀ i, (W i).C.RF} {Y : V.C.RF} (a : L.Cover X Y)

def tape : L.Cover (fun i => (X i).tape) Y.tape where
  bind w := a.bind (.tape w)
  edge e := a.edge (.tape e)

def slot (B : Box) : L.Cover (fun i => (X i).slot B) (Y.slot B) where
  bind w := a.bind (.slot B w)
  edge e := a.edge (.slot B e)

theorem eval (B : Box) (w : ℝ) :
    (a.pt (.tape w)).Arr (a.pt (.slot B w))
      (fun i => (X i).eval B w) (Y.eval B w) :=
  a.arr (.eval B w)

theorem res (B A : Box) (w : ℝ) :
    (a.pt (.slot B w)).Arr (a.pt (.slot A w))
      (fun i => (X i).res B A w) (Y.res B A w) :=
  a.arr (.res B A w)

include a in
theorem rfLaws (h : ∀ᶠ i in U, (X i).RFLaws P) : Y.RFLaws P where
  tape_laws := a.tape.radialLaws (h.mono fun _ l => l.tape_laws)
  slot_laws B := (a.slot B).radialLaws (h.mono fun _ l => l.slot_laws B)
  eval_hom B := a.tape.isHom (a.slot B) (a.eval B) (h.mono fun _ l => l.eval_hom B)
  res_hom B A := (a.slot B).isHom (a.slot A) (a.res B A) (h.mono fun _ l => l.res_hom B A)
  res_zero z w := (a.res ..).eq_of (.zero _ _) (h.mono fun _ l => l.res_zero z w)
  res_self B w := (a.res ..).eq_of (.id _) (h.mono fun _ l => l.res_self B w)
  res_comp ha hd w :=
    ((a.res ..).comp (a.res ..)).eq_of (a.res ..) (h.mono fun _ l => l.res_comp ha hd w)
  res_eval ha w :=
    ((a.res ..).comp (a.eval ..)).eq_of (a.eval ..) (h.mono fun _ l => l.res_eval ha w)

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Cover
