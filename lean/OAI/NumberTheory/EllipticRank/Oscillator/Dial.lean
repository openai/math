module
public import OAI.NumberTheory.RankCircuits.Glaze.Spiral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096

open scoped Classical

variable {z : Station}
variable (p : z.Scope) {o : Obs z.G}

abbrev tape := z.V p.w
abbrev tape3 := p.tape ×ₕ (p.tape ×ₕ p.tape)

/-- Test matrices for pinning. -/
@[internal] def Affordable (M : z.intGrid) :=
  z.Scoped (2*p.pay) (z.gloss M)

theorem Affordable.image {M} (h : p.Affordable M) :
    (z.v p.w).image (z.strut M) ≤ z.v p.triple := by
  refine image_strut h p.width (by trop) ?_
  rw [pay,mul_div_assoc,mul_div_cancel_left₀ _ (by trop)]
  trop

def roll (M) (h : p.Affordable M) : p.tape ⟶ₕ z.V p.triple :=
  (z.v _).map _ _ (h.image p)

theorem roll_val {M} (h) (x : p.tape.El o) :
    (z.v p.triple).val (p.roll M h x) =
    z.C.act (z.strut M) ((z.v p.w).val x) :=
  Zone.val_map ..

def first : z.V p.triple ⟶ₕ p.tape :=
  (Hom.fst _ _).comp (p.wind (by trop : z.Width p.double)).symm.hom

def head (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.first.comp (p.roll M h) else 0

def neck (M : z.intGrid) : p.tape.End :=
  if h : p.Affordable M then p.middle.comp (p.roll M h) else 0

def digit : Bool → z.intGrid → p.tape.End
  | false => p.head
  | true => p.neck

@[legal] theorem legal_head : Legal p.head := by unfold head roll; legal
@[legal] theorem legal_neck : Legal p.neck := by unfold neck roll; legal
@[legal] theorem legal_digit (b : Bool) : Legal (p.digit b) := by cases b <;> unfold digit <;> legal

abbrev val (x : p.tape.El o) := (z.v p.w).val x

variable {p} {M : z.intGrid}

theorem digits_of (a : p.Affordable M) {x y w : p.tape.El o} (r : p.tape.El o)
    (e : z.C.act (z.strut M) (p.val x) =
      p.val y + p.raise (p.val w + p.raise (p.val r))) :
    p.head M x = y ∧ p.neck M x = w := by
  have e' : (p.wind (by trop : z.Width p.double)).symm (p.roll M a x) =
      y.pair (p.wind p.width (w.pair r)) := by
    apply (p.wind (by trop)).injective
    rw [HX.Obj.Iso.apply_symm_apply, ← Zone.val_inj, p.roll_val, wind_val]
    simp only [HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,wind_val]
    exact e
  simp [head,neck,a,first,middle,e']

theorem digits_val (a : p.Affordable M) (x : p.tape.El o) :
    ∃ r : p.tape.El o, z.C.act (z.strut M) (p.val x) =
      p.val (p.head M x) + p.raise (p.val (p.neck M x) + p.raise (p.val r)) := by
  let d := p.wind (by trop : z.Width p.double)
  let y := d.symm (p.roll M a x)
  let w := (p.wind p.width).symm y.snd
  refine ⟨w.snd, ?_⟩
  rw [← p.roll_val a, head, neck, dite_eq_left a, dite_eq_left a]
  simp only [first,middle,Hom.comp_apply,Hom.fst_apply,Hom.snd_apply]
  change _ = p.val y.fst + p.raise (p.val w.fst + p.raise _)
  rw [← p.wind_val p.width w, show p.wind p.width w = y.snd from
    HX.Obj.Iso.apply_symm_apply .., ← p.wind_val (by trop) y]
  rw [show d y = _ from d.apply_symm_apply _]

theorem digit_zero (p : z.Scope) (b : Bool) : p.digit b 0 = 0 := by
  ext x; rw [Hom.zero_apply]
  have a : p.Affordable 0 := by
    standardize
    simpa [pushZ] using Guard.zero (I := _) (K := ℝ) (J := _)
  have e := digits_of a (x := x) (y := 0) (w := 0) 0
    (by simp [val,raise,z.strut_zero])
  cases b
  · exact e.1
  · exact e.2

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
