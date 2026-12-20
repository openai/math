module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Maps on anchors

Expression operations strictly through links. Strict maps, anchor API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {x y : Expr I}

namespace Sheet.Map
variable {C D : Sheet} [C.Tensor] [D.Tensor] {F : C.Map D} [F.Sym]

namespace Link

variable (L : I → F.Link) {a : I → C.Ob} {b : I → D.Ob}

lemma src_eval (h : ∀ i, (L i).src = a i) (x : Expr I) :
    (x.eval L).src = x.eval a := by
  induction x <;> simp [*]

lemma tgt_eval (h : ∀ i, (L i).tgt = b i) (x : Expr I) :
    (x.eval L).tgt = x.eval b := by
  induction x <;> simp [*]

lemma arr_eval (h : ∀ i, (L i).src = a i) (k : ∀ i, (L i).tgt = b i)
    (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    (x.eval L).arr (y.eval L) (f.eval a) = f.eval b := by
  have ok {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
      f.eval a :ₒ (x.eval L).src ⟶ (y.eval L).src := by
    simp [src_eval L h]
  induction f with
  | id | zero | fst | snd | inl | inr | swap =>
    simp [← src_eval L h, ← tgt_eval L k, arr_swap]
  | add f g ih ig => rw [Hom.eval_add, Hom.eval_add, arr_add _ _ (ok f) (ok g), ih, ig]
  | neg f ih => rw [Hom.eval_neg, Hom.eval_neg, arr_neg _ _ (ok f), ih]
  | comp g f ig ih => rw [Hom.eval_comp, Hom.eval_comp, arr_comp _ _ _ (ok f) (ok g), ig, ih]
  | mul f g ih ig =>
    rw [Hom.eval_mul, Hom.eval_mul, Expr.eval_mul, Expr.eval_mul,
      arr_mul _ _ _ _ (ok f) (ok g), ih, ig]

end Link

section Strict
variable (F) [F.Total] [F.StrictAdd] [F.StrictMul]

lemma link_eval (a : I → C.Ob) (x : Expr I) :
    F.link (x.eval a) = x.eval (F.link ∘ a) := by
  induction x <;> simp [*, link_zero, link_one, link_plus, link_mul, dom_all]

lemma ob_eval (a : I → C.Ob) (x : Expr I) :
    F.ob (x.eval a) = x.eval (F.ob ∘ a) := by
  rw [← F.tgt_link (F.dom_all (x.eval a)), F.link_eval]
  exact Link.tgt_eval _ (fun i => F.tgt_link (F.dom_all (a i))) x

lemma arr_eval (a : I → C.Ob) (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    F.arr (f.eval a) = f.eval (F.ob ∘ a) := by
  rw [← F.link_arr (f.on_eval a) (F.dom_all _) (F.dom_all _), F.link_eval, F.link_eval]
  exact Link.arr_eval _
    (fun i => F.src_link (F.dom_all (a i))) (fun i => F.tgt_link (F.dom_all (a i))) f

lemma arr_eval_wire (a : I → C.Ob) {f : Wire I} (h : f.Valid) :
    F.arr (f.eval a) = f.eval (F.ob ∘ a) := by
  simpa [Hom.eval_hom] using F.arr_eval a (f.hom ⟨h,rfl,rfl⟩)

end Strict
end Sheet.Map

namespace Coh.Anchors
variable {W V : Coh} (A : W.Anchors I)

/-- `A.bun` etc are abbrevs. API lemmas not simp, to avoid normal-form issues.
Try `simp [Anchors.arr, Anchors.top, Anchors.host, Anchors.bun]` in simple cases. -/
lemma bundle (x : Expr I) : W.Bundle (A.bun x) := by
  induction x with
  | atom i => exact A.ok i
  | zero => exact W.bundle_zero
  | one => exact W.bundle_one
  | plus x y hx hy => simpa [bun] using hx.plus hy
  | mul x y hx hy => simpa [bun] using hx.mul hy

lemma bun_atom (i : I) : A.bun (.atom i) = A.val i := rfl
lemma bun_zero : A.bun 0 = 0 := rfl
lemma bun_one : A.bun 1 = 1 := rfl
lemma bun_plus (x y) : A.bun (x ⊞ y) = A.bun x ⊞ A.bun y := Expr.eval_plus ..
lemma bun_mul (x y) : A.bun (x * y) = A.bun x * A.bun y := Expr.eval_mul ..

lemma src_arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : (A.arr f).src = A.host x := by
  simp [arr, host, bun]
lemma tgt_arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : (A.arr f).tgt = A.host y := by
  simp [arr, host, bun]
lemma on_arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : A.arr f :ₒ A.host x ⟶ A.host y :=
  ⟨A.src_arr _, A.tgt_arr _⟩

lemma integral (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : W.Integral (A.bun x) (A.bun y) (A.arr f) :=
  ⟨A.bundle x, A.bundle y, A.on_arr _, _, f.on_eval _, rfl⟩

lemma map_le (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) (U) : (A.arr f).map U ≤ A.top y := by
  rw [top, ← A.tgt_arr f]; exact Arr.map_le_full ..
lemma comap_le (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) (U) : (A.arr f).comap U ≤ A.top x := by
  rw [top, ← A.src_arr f]; exact Arr.comap_le_full ..

abbrev fiber : I → W.G.Ob := W.η.ob ∘ A.val

variable [W.Strict]

lemma host_eq (x : Expr I) : A.host x = x.eval A.fiber := W.η.ob_eval ..
lemma arr_eq (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : A.arr f = f.eval A.fiber := W.η.arr_eval ..

lemma host_zero : A.host 0 = 0 := A.host_eq _
lemma host_one : A.host 1 = 1 := A.host_eq _
lemma host_plus (x y) : A.host (x ⊞ y) = A.host x ⊞ A.host y := by simp [host_eq]
lemma host_mul (x y) : A.host (x * y) = A.host x * A.host y := by simp [host_eq]

lemma mul_le {U V} (h : U ≤ A.top x) (k : V ≤ A.top y) : U * V ≤ A.top (x * y) := by
  rw [top, host_mul]
  exact Cut.mul_le_full h k

variable [V.Strict]

/-- Image anchors. -/
def image (F : W.Map V) : V.Anchors I where
  val := F.c.ob ∘ A.val
  ok i := F.bundle (A.ok i)

variable (F : W.Map V)

lemma image_bun (x) : (A.image F).bun x = F.c.ob (A.bun x) := (F.c.ob_eval ..).symm
lemma image_host (x) : (A.image F).host x = F.g.ob (A.host x) := by
  rw [host, A.image_bun, F.eta_ob]
lemma image_arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : (A.image F).arr f = F.g.arr (A.arr f) := by
  change V.η.arr (f.eval (F.c.ob ∘ A.val)) = _
  rw [← F.c.arr_eval, F.eta_arr]
lemma image_top (x) : (A.image F).top x = F.g.cut (A.top x) := by
  rw [top, A.image_host, top, F.g.cut_full (F.g.dom_all _)]

end Coh.Anchors

namespace Sheet.Map.Link
variable {C D : Sheet} [C.Tensor] [D.Tensor] {F : C.Map D}

omit [C.Tensor] [D.Tensor] in
lemma plus_iso_strict [F.StrictAdd] (l m : F.Link) :
    (l ⊞ m).iso = l.iso ⊞ m.iso := by
  rwₒ [iso_plus, F.addator_eq_id, Arr.comp_id]

lemma mul_iso_strict [F.Sym] [F.StrictMul] (l m : F.Link) :
    (l * m).iso = l.iso * m.iso := by
  rwₒ [iso_mul, F.split_id, Arr.comp_id]

end Sheet.Map.Link

namespace Coh.Comparison
open OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} {A : W.Anchors I} {B : V.Anchors I}

namespace Via
variable [W.Strict] [V.Strict] {F : W.Map V} {P : Comparison A B} (v : P.Via F)

def link (x : Expr I) : F.g.Link where
  src := A.host x
  tgt := B.host x
  dom := F.g.dom_all _
  iso := V.η.arr (v.iso x)
  iso_on := by
    rw [Anchors.host, ← F.eta_ob]
    simp [(v.on x).src,(v.on x).tgt, Anchors.host]
  isIso := by have := v.isIso x; wt

@[simp] lemma link_src (x) : (v.link x).src = A.host x := rfl
@[simp] lemma link_tgt (x) : (v.link x).tgt = B.host x := rfl
lemma link_iso (x) : (v.link x).iso = V.η.arr (v.iso x) := rfl

open Sheet.Map

lemma link_zero : v.link 0 = 0 :=
  Link.eq_zero A.host_zero B.host_zero
lemma link_one : v.link 1 = 1 := by
  apply Link.ext A.host_one
  rw [link_iso, v.one, V.η.arr_one, Link.iso_one, F.g.unit_eq_one]
lemma link_plus (x y) : v.link (x ⊞ y) = v.link x ⊞ v.link y := by
  apply Link.ext (A.host_plus x y)
  rwₒ [Link.plus_iso_strict, link_iso, link_iso, link_iso, v.plus, V.η.arr_plus]
lemma link_mul (x y) : v.link (x * y) = v.link x * v.link y := by
  apply Link.ext (A.host_mul x y)
  rwₒ [Link.mul_iso_strict, link_iso, link_iso, link_iso, v.mul, V.η.arr_mul]

lemma link_eval (x) : v.link x = x.eval (v.link ∘ Expr.atom) := by
  induction x <;> simp [*, link_zero, link_one, link_plus, link_mul]

lemma link_cut {U} (h : U ≤ A.top x) : (v.link x).cut U = P.cut x U := by
  rw [(v.link x).cut_eq h]
  exact v.cut h

lemma link_arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    (v.link x).arr (v.link y) (A.arr f) = B.arr f := by
  rw [v.link_eval, v.link_eval y, A.arr_eq, B.arr_eq]
  exact Link.arr_eval _ (fun _ => rfl) (fun _ => rfl) f

end Via

variable (P : Comparison A B) {U U' : W.G.Cut}

lemma gap_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    gap (P.cut x U) (P.cut x U') = gap U U' := by
  rw [gap_eq, gap_eq, ← P.inf h h', P.len_cut h, P.len_cut (inf_le_left.trans h)]

lemma dist_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    dist (P.cut x U) (P.cut x U') = dist U U' := by
  rw [Cut.dist_eq, Cut.dist_eq, d1, d1, P.gap_cut h h', P.gap_cut h' h]

lemma inj (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    P.cut x U = P.cut x U' ↔ U = U' := by
  rw [← dist_eq_zero, P.dist_cut h h', dist_eq_zero]

lemma cut_le_cut (h : U ≤ A.top x) (h' : U' ≤ A.top x) :
    P.cut x U ≤ P.cut x U' ↔ U ≤ U' := by
  rw [← sup_eq_right, ← P.sup h h', P.inj (sup_le h h') h', sup_eq_right]

include P in
lemma rk (x) : (B.host x).rk = (A.host x).rk := by
  change len (B.top x) = len (A.top x)
  rw [← P.top, P.len_cut le_rfl]

variable [W.Strict] [V.Strict]

lemma left (x) (h : U ≤ A.top y) :
    P.cut (x*y) (A.top x * U) = B.top x * P.cut y U := by
  have a := P.map (.swap y x) (A.mul_le h le_rfl)
  have ea : A.arr (.swap y x) = (A.host y).swap (A.host x) := by
    simp [A.arr_eq, A.host_eq]
  have eb : B.arr (.swap y x) = (B.host y).swap (B.host x) := by
    simp [B.arr_eq, B.host_eq]
  rwa [P.right x h, ea, eb, Ob.map_swap_mul h le_rfl, Ob.map_swap_mul (P.le h) le_rfl] at a

lemma tensor (h : U ≤ A.top x) (h' : U' ≤ A.top y) :
    P.cut (x*y) (U * U') = P.cut x U * P.cut y U' := by
  have a := P.inf (A.mul_le (y:=y) h le_rfl) (A.mul_le le_rfl h')
  rwa [P.right y h, P.left x h', Cut.exchange h h', Cut.exchange (P.le h) (P.le h')] at a

end Coh.Comparison
end OAI.NumberTheory.BSD.RADCOM
