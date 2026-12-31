module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reshape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.UnitForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScalePlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Conjugation: compatibility of places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {S R' S' : Arith}

variable {r : Reversal R R'} {s : Reversal S S'}

private theorem place_ext {v w : R.Place} (h : v.path = w.path) (h' : v.weight = w.weight) :
    v = w := by
  cases v; cases w; simp_all

namespace Conjugation

variable {m : TMap R S} {n : TMap R' S'} (c : Conjugation r s m n)

theorem form {X : R.G} (L : Form X) :
    (s.form (m.form L)).reframe (c.app X) = n.form (r.form L) := by
  induction L using Form.induction with
  | _ A =>
    rw [m.form_bundle, s.form_form, r.form_form, n.form_bundle]
    exact (c.fits A).form_eq

include c

theorem unitForm (l : R.UnitForm) :
    s.scalar (m.unitForm l) = n.unitForm (r.scalar l) := by
  rw [Reversal.scalar, TMap.unitForm, TMap.unitForm, Reversal.scalar,
    s.form_reframe, n.form_reframe, ← c.form, ← Form.reframe_trans,
    ← Form.reframe_trans, ← Form.reframe_trans]
  congr 1
  have hi {X Y : S'.G} {e d : IsoA X Y} (h : e.inv = d.inv) : e = d :=
    congrArg IsoA.symm (show e.symm = d.symm from IsoA.ext h)
  apply hi
  change _ = (n.tg.unit.hom ≫ₐ n.g.map r.unit.hom) ≫ₐ (c.app _).inv
  rw [← c.unit, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rfl

theorem reshape {p : ℝ → ℝ → Prop}
    (hp : ∀ {a b}, p a b → p (-a) (-b))
    {v v' w w'} (hr : r.Reflects v v') (hs : s.Reflects w w')
    (h : m.Reshape p v w) : n.Reshape p v' w' where
  zero := h.zero
  add := h.add
  le := h.le
  path a b hab := by
    have t : m.unitForm (v.path (-a)) = w.path (-b) := h.path (hp hab)
    change n.unitForm _ = _
    rw [← hr.path_eq (neg_add_cancel a), ← c.unitForm, t, hs.path_eq (neg_add_cancel b)]

end Conjugation

namespace Conjugation

variable {m : Map R S} {n : Map R' S'} (c : Conjugation r s m.toTMap n.toTMap)
include c

theorem place (v : R.Place) : s.place (m.place v) = n.place (r.place v) :=
  place_ext (funext fun _ => c.unitForm (v.path _)) rfl

theorem reflects {v v'} (hr : r.Reflects v v') :
    s.Reflects (m.place v) (n.place v') := by
  rw [Reversal.reflects_iff, c.place, hr.place_eq]

end Conjugation

namespace Reversal

variable (t : {x : ℝ // 0 < x})

theorem form_scale (r : Reversal R R') {X : R.G} (L : Form X) :
    (r.scale t).form (L.scale t) = (r.form L).scale t := by
  induction L using Form.induction with
  | _ A =>
    erw [← Bundle.form_scale, form_form, form_form, ← Bundle.form_scale]
    rfl

theorem scalar_scale (r : Reversal R R') (l : R.UnitForm) :
    (r.scale t).scalar (l.scale t) = (r.scalar l).scale t := by
  erw [scalar, scalar, r.form_scale t l, Form.scale_reframe]; rfl

theorem place_scale (r : Reversal R R') (v : R.Place) :
    (r.scale t).place (v.scale t) = (r.place v).scale t :=
  place_ext (funext fun a => by
    change (r.scale t).scalar ((v.path (-a / t)).scale t) = _
    rw [scalar_scale, neg_div]; rfl) rfl

theorem Reflects.scale {v w} (h : r.Reflects v w) :
    (r.scale t).Reflects (v.scale t) (w.scale t) := by
  rw [reflects_iff, place_scale, h.place_eq]

end Reversal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
