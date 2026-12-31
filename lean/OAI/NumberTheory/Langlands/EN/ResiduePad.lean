module

public import OAI.NumberTheory.Langlands.EntropyTensorBasic
public import OAI.NumberTheory.Langlands.EN.Piece
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Padding a piece (e.g. residue) by cold fiber coordinates

Paper 7 Wv:gates:residue and the paragraph "A value acting on a
quotient". This gives the generic geometry argument, i.e., how to
lift the assertions from states (e.g. profiles on residues) to the
register containing them. Joint residues can be treated as a single
residue (caps and emissions behave well with products). Requires
`Addable` and `Control`, both available for finite labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K}
variable {A B C D : Lab K} {S T : ALab K}

lemma High.emit_const {y : State G T.lab} {u : ℝ} (hy : High (.reg T) y u)
    (x : State G A) (b : T) :
    Emit T (.const A _ b) x y := by
  let f := Map.const A T.lab b
  let z := anchor G A u
  have : Emit T f z y := hy.control f le_rfl
  exact (emit_fst_iff T f x y z).mp ((emit_snd_iff T f z y x).mpr this)

namespace Piece

variable (p : Piece A B)

/-- State on the piece, padded by fibers at temperature zero. -/
def pad (x : State G B) : State G A :=
  push p.coord.symm (x ⊗ₑ 0)

lemma push_pad (x : State G B) : push p.coord (p.pad x) = x ⊗ₑ 0 :=
  push_push_symm _ _

lemma dist_pad (x y : State G B) : dist (p.pad x) (p.pad y) = dist x y := by
  rw [pad, pad, dist_push, dist_tens_tens_right]

lemma lon_pad (x : State G B) : lon (p.pad x) = lon x := by
  rw [pad, lon_push, lon_tens, lon_zero, add_zero]

lemma pad_zero : p.pad (0 : State G B) = 0 := by rw [pad, zero_tens_zero, push_zero]

lemma pad_prod (q : Piece C D) (x : State G B) (y : State G D) :
    (p.prod q).pad (x ⊗ₑ y) = p.pad x ⊗ₑ q.pad y := by
  apply push_injective (p.prod q).coord
  rw [push_pad]
  change _ = push ((p.coord.prod q.coord).trans (.shuffle ..)) _
  rw [push_trans, push_prod, push_pad, push_pad, push_shuffle, zero_tens_zero]
  rfl

lemma pad_all (x : State G A) : (Piece.all A).pad x = x := push_prodUnit x

lemma pad_disp (T : ALab K) (f : Map B T.lab) (x : State G B) (y : State G T.lab) :
    disp T (f.comp p.toMap) (p.pad x) y = disp T f x y := by
  rw [← disp_fst T f x y (0 : State G p.rest), ← push_pad, disp_push]
  rfl

lemma pad_emit (p : Piece A T.lab) {x y : State G T.lab}
    (h : Emits T x y) : Emit T p.toMap (p.pad x) y :=
  disp_eq_zero.mp ((pad_disp p T (.id _) x y).trans h.disp_zero)

variable [K.Addable] [Control G]

lemma low_pad {x : State G B} (hx : LowAll x 0) : LowAll (p.pad x) 0 :=
  (hx.tens (lowAll_zero G p.rest)).push _

lemma push_pad_to (q : Piece C D) (e : Gate A C) (i : Gate B D)
    (he : ∀ a, q (e a) = i (p a)) {x : State G B} (hx : LowAll x 0) :
    push e (p.pad x) = q.pad (push i x) := by
  let g := ((p.coord.symm.trans e).trans q.coord).trans (i.symm.prod (.refl _))
  have h := hx.control g (fun z => by
    change i.symm (q (e (p.coord.symm z))) = _
    rw [he, Gate.symm_apply_apply, apply_symm])
  apply push_injective q.coord
  apply push_injective (i.symm.prod (.refl q.rest))
  rw [push_pad, push_prod, push_symm_push, push_refl]
  rwa [push_trans, push_trans, push_trans, anchor_zero, anchor_zero] at h

lemma pad_eq (q : Piece A B) (h : ∀ a, q a = p a)
    {x : State G B} (hx : LowAll x 0) : p.pad x = q.pad x := by
  simpa only [push_refl] using push_pad_to p q (.refl _) (.refl _) h hx

lemma displacement_pad (e : Gate A A) (i : Gate B B)
    (he : ∀ a, p (e a) = i (p a)) {x : State G B} (hx : LowAll x 0) :
    displacement e (p.pad x) = displacement i x := by
  rw [displacement, push_pad_to p p e i he hx, dist_pad]; rfl

/-- A value acting on the quotient: the displacement is the one before
padding. -/
lemma shear_quotient (p : Piece A T.lab) (f : Map C T.lab)
    (g : Gate (C.prod A) (C.prod A))
    (hg₁ : ∀ z, (g z).1 = z.1)
    (hg₂ : ∀ z, p (g z).2 = (p z.2 : T) + (f z.1 : T))
    {x : State G C} {y : State G T.lab} (hx : LowAll x 0) (hy : LowAll y 0) :
    displacement g (x ⊗ₑ p.pad y) = disp T f x y := by
  have h := displacement_pad ((Piece.all C).prod p) g (shear T f)
    (fun z => Prod.ext (hg₁ z) (hg₂ z)) (hx.tens hy)
  rwa [pad_prod, pad_all] at h

variable (r : Piece S.lab T.lab)
  (hr : ∀ a b : S, r (a+b) = (r a : T) + ((r b : T) - (r (0:S) : T)))

include hr

lemma emits_to_pad_iff
    {u : ℝ} {x : State G S.lab} {y : State G T.lab}
    (hx : LowAll x 0) (hy : Caps T y 0 u) :
    Emits S x (r.pad y) ↔ Emit T r.toMap x y := by
  let b := (r (0:S) : T)
  let f := valueAdd T r.toMap (.const _ _ (-b))
  have h := shear_quotient r f (shear S (.id _)) (fun _ => rfl)
    (fun z => by
      rw [shear_apply, hr, sub_eq_add_neg]
      rfl) hx hy.lowAll
  change disp S _ _ _ = _ at h
  rw [Emits, ← disp_eq_zero, h, disp_eq_zero]
  refine ⟨fun he => ?_, fun he => he.add (hy.high.emit_const x (-b))⟩
  rw [show r.toMap = valueAdd T f (.const _ _ b) from
    Map.ext fun z => (neg_add_cancel_right (r z : T) b).symm]
  exact he.add (hy.high.emit_const x b)

lemma caps_pad {u : ℝ} {y : State G T.lab} (hy : Caps T y 0 u) :
    Caps S (r.pad y) 0 u := by
  exact ⟨hy.le, r.low_pad hy.lowAll S _,
    (emits_to_pad_iff r hr ((lowAll_anchor G _ u).mono hy.le) hy).mpr
      (hy.high.control r.toMap le_rfl)⟩

lemma emits_pad {u : ℝ} {x y : State G T.lab}
    (hx : LowAll x 0) (hy : Caps T y 0 u) (h : Emits T x y) :
    Emits S (r.pad x) (r.pad y) :=
  (emits_to_pad_iff r hr (low_pad r hx) hy).mpr (r.pad_emit h)

lemma even_pad {u : ℝ} {x : State G T.lab}
    (hx : Caps T x 0 u) (h : Emits T x x) :
    IsEven S (r.pad x) :=
  (emits_pad r hr hx.lowAll hx h).isEven

end Piece
end OAI.NumberTheory.Langlands.EN
