module
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Blind
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Local

/-!
# Local exactness for masks

Over the chosen place, a mask specializes exactly with respect to
intersection or sum with a blind cut: unwind moves sector by sector.
Also it combines distributively with a base cylinder and such a
specialized cut. As consequences one can pull back modulo mask,
or test kernel membership modulo mask, for arrows on the base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Lodge
open Sheet Arr Cut Coh

set_option linter.unusedSectionVars false

variable {W : Coh} {R : Type*} [Fintype R] [AddCommGroup R]
variable (L : Lodge W R)

/-- Local mask. -/
def lmask (v : W.Place) (h : ℝ) (A : W.C.Ob) (r : R) :=
  v.bar h (A * L.U) (L.mask A r)

structure Window (v : W.Place) (h : ℝ) (A : W.C.Ob) : Prop where
  lodge : L.Good v
  ext : v.Extended
  nn : 0 ≤ h
  base : W.Bundle A

def ltwine (v : W.Place) (h : ℝ) (A : W.C.Ob) (r : R) (P : W.C.Back.Cut) :=
  L.Z.lsum v h fun s => (v.bredArr h (L.move A (s-r))).map P

variable [BackAPI] [W.Strict] [W.Metric] [W.TensorCompat] [BackLocal]

variable {L} {v : W.Place} {h : ℝ} {A B : W.C.Ob}
variable {X Y : W.G.Back.Cut} {P Q : W.C.Back.Cut}

namespace Window
variable (w : L.Window v h A)
include w

theorem bundle : W.Bundle (A * L.U) := w.base.mul w.lodge.register_U.bundle

theorem pkt : W.Bundle (A * L.pkt) := w.base.mul w.lodge.pkt.bundle

theorem sep : W.Bundle (A * L.pkt * L.sep) := w.pkt.mul w.lodge.sep.bundle

theorem frame : L.Z.Frame v h := ⟨w.lodge.even.toGood,w.lodge.here,w.ext,w.nn⟩

private lemma moved (s P) : (v.bredArr h (L.move A s)).map P ≤
    (v.bred h (A * L.pkt * L.sep)).full := by
  have := v.bredArr_on h (w.lodge.move_on A s)
  wt

lemma ltwine_inf (r P Q) :
    L.ltwine v h A r (P ⊓ Q) = L.ltwine v h A r P ⊓ L.ltwine v h A r Q := by
  unfold ltwine
  rw [← w.frame.lsum_inf w.sep (fun _ => w.moved ..) (fun _ => w.moved ..)]
  congr 1
  funext s
  exact (v.iso_bredArr h (w.lodge.move_iso ..)).mono.map_inf ..

lemma ltwine_sup (r P Q) :
    L.ltwine v h A r (P ⊔ Q) = L.ltwine v h A r P ⊔ L.ltwine v h A r Q := by
  unfold ltwine
  simp only [Arr.map_sup]
  exact w.frame.lsum_sup w.sep (fun _ => w.moved ..) (fun _ => w.moved ..)

lemma bar_twine (r) (x : X ≤ (W.H (A * L.pkt * L.sep)).full) :
    v.bar h (A * L.U) (L.twine A r X) =
      L.ltwine v h A r (v.bar h (A * L.pkt * L.sep) X) := by
  have ht (s) := (w.lodge.atShift_props A s).1
  have m (s) : (L.atShift A s).map X ≤ (W.H (A * L.pkt * L.sep)).full := by
    have := ht s
    wt
  rw [show A * L.U = A * L.pkt * L.sep * L.Z.E by simp [U, mul_assoc],
    twine, w.frame.bar_sum w.sep (fun _ => m _), ltwine]
  congr 1
  funext s
  rw [w.ext.map_bar_of_iso w.nn ⟨w.sep,x⟩ w.sep
    (w.lodge.move_on ..) (w.lodge.move_iso ..), Harr_move]

lemma bar_pad (x : L.Fixed A X) (r) :
    v.bar h (A * L.U) (L.pad X) =
      L.ltwine v h A r (v.bar h (A * L.pkt) X ⊛ (v.bred h L.sep).full) := by
  have := x.le
  rwₒ [x.twined w.lodge r, w.bar_twine,
    w.ext.bar_mul w.nn ⟨w.pkt,x.le⟩ ⟨w.lodge.sep.bundle,le_rfl⟩,
    v.bar_full w.nn w.lodge.sep.bundle]

lemma lmask_twined (r) : L.lmask v h A r =
    L.ltwine v h A r ((v.bred h (A * L.pkt)).full ⊛ v.bar h L.sep L.X) := by
  have := w.lodge.regular.le
  rwₒ [lmask, w.lodge.mask_twined, w.bar_twine,
    w.ext.bar_mul w.nn ⟨w.pkt,le_rfl⟩ w.lodge.regular.toBHost,v.bar_full w.nn w.pkt]

lemma bar_inf_mask (x : L.Blind A X) (r) :
    v.bar h (A * L.U) (X ⊓ L.mask A r) =
      v.bar h (A * L.U) X ⊓ L.lmask v h A r := by
  obtain ⟨_,x,rfl⟩ := x
  have := x.le
  have := w.lodge.regular.le
  rwₒ [w.bar_pad x r,w.lmask_twined,← w.ltwine_inf,
    Cut.exchange_rmul (v.bar_le ..) (v.bar_le ..), x.inf_mask w.lodge,w.bar_twine,
    w.ext.bar_mul w.nn ⟨w.pkt,x.le⟩ w.lodge.regular.toBHost]

lemma bar_sup_mask (x : L.Blind A X) (r) :
    v.bar h (A * L.U) (X ⊔ L.mask A r) =
      v.bar h (A * L.U) X ⊔ L.lmask v h A r := by
  obtain ⟨_,x,rfl⟩ := x
  have := x.le
  have := w.lodge.regular.le
  rwₒ [w.bar_pad x r,w.lmask_twined,← w.ltwine_sup,x.twined w.lodge r,
    w.lodge.mask_twined,← twine_sup,w.bar_twine,← Ob.cross,
    w.ext.bar_cross w.nn ⟨w.pkt,x.le⟩ w.lodge.regular.toBHost]

lemma bar_bonus (x : L.Blind A X) (y : L.Blind A Y) (l : X ≤ Y) (r) :
    v.bar h (A * L.U) (X ⊔ Y ⊓ L.mask A r) =
      v.bar h (A * L.U) X ⊔ v.bar h (A * L.U) Y ⊓ L.lmask v h A r := by
  apply le_antisymm
  · have yh : W.BHost (A * L.U) Y := ⟨w.bundle,y.le⟩
    rw [inf_comm _ (L.lmask ..), ← sup_inf_assoc_of_le _ (w.ext.bar_mono w.nn yh l),
      ← w.bar_sup_mask x]
    exact le_inf (w.ext.bar_mono w.nn ⟨w.bundle,
        sup_le x.le (w.lodge.regular_mask w.base r).le⟩ (sup_le_sup_left inf_le_right _))
      (w.ext.bar_mono w.nn yh (sup_le l inf_le_left))
  · rw [← w.bar_inf_mask y]
    exact w.ext.le_bar_sup w.nn ⟨w.bundle,x.le⟩ ⟨w.bundle,inf_le_left.trans y.le⟩

lemma cyl (p : P ≤ (v.bred h A).full) (r) :
    P ⊛ (v.bred h L.U).full =
      L.ltwine v h A r (P ⊛ (v.bred h L.pkt).full ⊛ (v.bred h L.sep).full) := by
  have nn := w.nn
  have fx (s) : (v.bredArr h (L.move A s)).map (P ⊛ (v.bred h (L.pkt * L.sep)).full) =
      P ⊛ (v.bred h (L.pkt * L.sep)).full := by
    obtain ⟨a,b⟩ := v.bredArr_on h (w.lodge.on s)
    have i := v.iso_bredArr h (w.lodge.iso s)
    rwₒ [move,v.bredArr_mul w.nn,v.bredArr_id,
      (Ob.iso_id _).map_rmul i, Ob.map_id, inf_of_le_left p, ← a, Arr.map_full,
      i.epi.im, b, a]
  rw [U, v.bred_mul w.nn, ← Ob.full_rmul_full, ← Cut.rmul_assoc p le_rfl le_rfl]
  rw [Cut.rmul_assoc p le_rfl le_rfl (W := (v.bred h L.sep).full),
    Ob.full_rmul_full, ← v.bred_mul w.nn]
  simp only [ltwine,fx]
  exact (w.frame.lsum_const w.sep (by wt)).symm

omit w [BackAPI] [BackLocal] in
private lemma distrib_swap {S : Type*} [Lattice S] [IsModularLattice S] {a b c : S}
    (h : (a ⊔ c) ⊓ b = a ⊓ b ⊔ c ⊓ b) : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c := by
  calc
    _ = (a ⊔ b) ⊓ (a ⊔ c) ⊓ c := by rw [inf_assoc,inf_of_le_right (le_sup_right : c ≤ a ⊔ c)]
    _ = (a ⊔ c ⊓ b) ⊓ c := by
      rw [sup_inf_assoc_of_le _ le_sup_left, inf_comm b,h,
        ← sup_assoc,sup_inf_self]
    _ = _ := by rw [sup_comm, sup_inf_assoc_of_le _ inf_le_left, sup_comm,
      inf_comm c b]

lemma distrib (x : L.Blind A X) (p : P ≤ (v.bred h A).full) (r) :
    (v.bar h (A * L.U) X ⊔ L.lmask v h A r) ⊓ P ⊛ (v.bred h L.U).full =
      v.bar h (A * L.U) X ⊓ P ⊛ (v.bred h L.U).full ⊔
        L.lmask v h A r ⊓ P ⊛ (v.bred h L.U).full := by
  apply distrib_swap
  obtain ⟨T,x,rfl⟩ := x
  rw [w.bar_pad x r,w.lmask_twined,w.cyl p r]
  simp only [← w.ltwine_sup, ← w.ltwine_inf]
  have nn := w.nn
  have pp : P ⊛ (v.bred h L.pkt).full ≤ (v.bred h (A * L.pkt)).full := by wt
  have s := w.ext.sup_rmul_bar nn w.pkt (v.bar_le h (A * L.pkt) T) pp
    (Y := (W.H L.sep).full) ⟨w.lodge.sep.bundle,le_rfl⟩
  rw [v.bar_full nn w.lodge.sep.bundle] at s
  rw [← s,Cut.exchange_rmul (sup_le (v.bar_le ..) pp) (v.bar_le ..),
    Cut.exchange_rmul (v.bar_le ..) (v.bar_le ..),Cut.exchange_rmul pp (v.bar_le ..),
    w.ext.sup_rmul_bar nn w.pkt (v.bar_le ..) pp w.lodge.regular.toBHost]

lemma lmask_cyl (r) : L.lmask v h A r =
    (v.bred h A).full ⊛ v.bar h L.U (L.I r) := by
  rw [lmask,mask,w.ext.bar_mul w.nn ⟨w.base,le_rfl⟩ (w.lodge.regular_I r).toBHost,
    v.bar_full w.nn w.base]

variable {f : W.C.Back.Arr}

private lemma im_far (b : L.Window v h B) (on : f :ₒ v.bred h A ⟶ v.bred h B) :
    (f * (v.bred h L.U).id).im = f.im ⊛ (v.bred h L.U).full := by
  have m := w.ext.map_rmul_bar w.nn w.base b.base on le_rfl
    (Y := (W.H L.U).full) ⟨w.lodge.register_U.bundle,le_rfl⟩
  rwₒ [v.bar_full w.nn w.lodge.register_U.bundle,Arr.map_full on.1,
    Ob.full_rmul_full,Arr.map_full] at m
  exact m

lemma map_mask (b : L.Window v h B) (on : f :ₒ v.bred h A ⟶ v.bred h B) (r) :
    (f * (v.bred h L.U).id).map (L.lmask v h A r) =
      L.lmask v h B r ⊓ (f * (v.bred h L.U).id).im := by
  have le : f.im ≤ (v.bred h B).full := by wt
  rw [w.lmask_cyl,b.lmask_cyl,w.im_far b on,inf_comm,
    Cut.exchange_rmul le (v.bar_le ..),
    w.ext.map_rmul_bar w.nn w.base b.base on le_rfl (w.lodge.regular_I r).toBHost,
    Arr.map_full on.1]

lemma ker_mask (x : L.Blind A X) (on : f.src = v.bred h A) (r) :
    (v.bar h (A * L.U) X ⊔ L.lmask v h A r) ⊓ (f * (v.bred h L.U).id).ker ≤
      v.bar h (A * L.U) X ⊓ (f * (v.bred h L.U).id).ker ⊔ L.lmask v h A r := by
  rw [Arr.ker_rmul_full,w.distrib x (by wt) r]
  exact sup_le_sup le_rfl inf_le_left

lemma pull_mask (b : L.Window v h B) (on : f :ₒ v.bred h A ⟶ v.bred h B)
    (x : L.Blind B X) (r) :
    (f * (v.bred h L.U).id).comap (v.bar h (B * L.U) X ⊔ L.lmask v h B r) ≤
      (f * (v.bred h L.U).id).comap (v.bar h (B * L.U) X) ⊔ L.lmask v h A r := by
  let j := f * (v.bred h L.U).id
  have trim (Q) : j.comap (Q ⊓ j.im) = j.comap Q := by
    rw [Arr.comap_inf,Arr.comap_im,inf_of_le_left (j.comap_le_full _)]
  unfold j at trim
  rw [← trim, w.im_far b on,b.distrib x (by wt) r,← w.im_far b on,← w.map_mask b on,
    Arr.comap_sup_map,trim]
  exact sup_le_sup le_rfl inf_le_left

end Window
end OAI.NumberTheory.BSD.RADCOM.C14.Lodge
