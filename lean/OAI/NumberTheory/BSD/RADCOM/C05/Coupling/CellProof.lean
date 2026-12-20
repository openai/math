module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Cells
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Fold
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Reading a family of cells out of a folded system. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Sheet

variable {T : Tower} {C : Sheet} [C.Length]

private theorem full [C.Ranked] {x y z w} {f g h k : C.Arr}
    (p : IsPullback f g h k) (a : f :ₒ x ⟶ y) (b : g :ₒ x ⟶ z) (d : h :ₒ y ⟶ w)
    (len : y.rk + z.rk = x.rk + w.rk) :
    h.im ⊔ k.im = w.full := by
  have r := p.exact.rk_eq.trans_le (add_le_add_left (f.pair g).len_le_src _)
  have e : ((-h).copair k).Epi := by
    apply Arr.epi_of_le
    simpa [a.tgt, a.src, b.tgt, d.tgt, len] using r
  rw [← Arr.im_neg h, ← Arr.im_copair, e, Arr.tgt_copair, Arr.tgt_neg, d.tgt]
  exact p.right

variable (a : PairData) {I A H : HMat ℕ} {s : Finset ℕ}

private theorem para (v : QRow ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (n : a.volume s A ≠ 0) (r : ℝ) :
    r * a.volume s (A + p • v.sq) + r * a.volume s (A + q • v.sq) =
    r * a.volume s A + r * a.volume s (A + p • v.sq + q • v.sq) := by
  have d : A.PosDefOn (a.output s) :=
    HMat.posDef_restr_iff.mp (by_contra fun h => n (HMat.detP_eq_zero.mpr h))
  have le := d.span_nonneg v
  have e {x : ℝ} (hx : 0 ≤ x) : a.volume s (A + x • v.sq) =
      a.volume s A * (1 + x / A.span (a.output s) v) := by
    have h := d.detP_restr_sub v (-x)
    rw [neg_div, sub_neg_eq_add, max_eq_left (by positivity), neg_smul, sub_neg_eq_add] at h
    exact h
  rw [add_assoc, ← add_smul, e hp, e hq, e (add_nonneg hp hq)]
  ring

private def loc (I A : HMat ℕ) := A - I + I.pull a.P

private theorem substitute : a.P.Allowed := by
  constructor
  · intro i j h
    rw [a.same i ((a.p.on_pairing _).1 h), a.same j ((a.p.on_pairing _).2 h)]
  · exact fun i j => a.p.entries_pairing _ _ i j

private theorem shifted (s : Finset ℕ) (g : a.grade H) : a.G s (H.pull a.P) :=
  (a.mono_R.allows ⟨HMat.on_pull H (a.p.cols_pairing _),
    HMat.EntriesIn.pull g.2 (a.p.entries_pairing _ _)⟩).mono a.R_sub

private theorem vloc (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    (a.D s).Valid (a.loc I A) :=
  (((a.mono_out hs).valid (v.sub (i.mono Finset.subset_union_left))).mono a.out_sub).add_mark
    (a.shifted s i)

private theorem floc (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    a.fold (a.loc I A) = A := by
  have l := (v.sub (i.mono Finset.subset_union_left)).on
  have g := a.shifted s i
  rw [loc, fold, half, half, HMat.onSet_add, HMat.onSet_add,
    g.onSet_true, g.onSet_false, (a.mono_out hs).onSet_eq_self l,
    (a.mono_out hs).onSet_eq_zero (by decide) l, add_zero, zero_add, ← HMat.pull_mul,
    a.valid.pairing_mul_adj, i.on.pull_diagId, sub_add_cancel]

private theorem move (I A B) : a.loc I (A + B) = a.loc I A + B := by unfold loc; abel
private theorem shift (I H A) : a.loc (I+H) (A+H) = a.loc I A + H.pull a.P := by
  rw [loc, loc, HMat.add_pull]; abel

private theorem dom (hs : s ⊆ a.pad) : (a.finalDom s).Subdom (a.D s) := by
  rw [finalDom, WallDom.rat, ← (a.mono_out hs).dom_eq]
  exact a.k.dom_mono _ a.out_sub

private theorem padDom (hs : s ⊆ a.pad) : (WallDom.rat s).Subdom (a.E s) := by
  rw [E, (a.mono_pad hs).dom_eq]

omit [C.Length] in
private def readout (W : Padded T C) (I : HMat ℕ) : Padded T C where
  wall s := {
    X A := W.X s (a.loc I A)
    d p A := W.d s p (a.loc I A)
  }
  mark s H A x := W.mark s (H.pull a.P) (a.loc I A) (T.pull a.P x)
  mul s t A B := W.mul s t (a.loc I A) B

variable [C.Tensor] [C.Linear KB] {W : Padded T C} {Y : TensorWalls C} {r : ℝ}
variable (h : a.Folded W Y r)
include h

private theorem len (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    ((a.readout W I).X s A).rk = r * a.volume s A := by
  change (W.X s _).rk = _
  rw [h.rk hs (a.vloc i hs v), a.floc i hs v]

private theorem action (i : a.grade I) :
    (a.readout W I).toTensorWalls.RightAction a.pad a.finalDom WallDom.rat Y where
  on hs ht e v w := by
    simp only [readout, TensorWalls.X, move]
    exact h.laws.action.on hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
  iso hs ht e v w := h.laws.action.iso hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
  mul_unit hs v := h.laws.action.mul_unit hs (a.vloc i hs v)
  assoc hs ht hu e f g v w z := by
    simp only [readout, TensorWalls.X, move]
    exact h.laws.action.assoc hs ht hu e f g (a.vloc i hs v)
      ((a.padDom ht).valid w) ((a.padDom hu).valid z)
  d_left hs ht e v w p := by
    simp only [readout, TensorWalls.d, move]
    exact h.laws.action.d_left hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
      ((a.dom hs).step p)
  d_right hs ht e v w p := by
    simp only [readout, TensorWalls.d, TensorWalls.X, move]
    exact h.laws.action.d_right hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
      ((a.padDom ht).step p)

private theorem read_laws (i : a.grade I) (hs : s ⊆ a.pad) :
    ((a.readout W I).wall s).Laws (a.finalDom s) where
  on v p := by
    simp only [readout, move]
    exact (h.laws.laws hs).on (a.vloc i hs v) ((a.dom hs).step p)
  zero v p e := (h.laws.laws hs).zero (a.vloc i hs v) ((a.dom hs).step p) e
  add v p q e := by
    simp only [readout, move]
    exact (h.laws.laws hs).add (a.vloc i hs v) ((a.dom hs).step p) ((a.dom hs).step q) e
  comm v p q := by
    simp only [readout, move]
    exact (h.laws.laws hs).comm (a.vloc i hs v) ((a.dom hs).step p) ((a.dom hs).step q)

variable [T.Laws]

private theorem mark {x} (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    (g : a.grade H) (u : x ∈ T.H H) :
    (a.readout W I).mark s H A x :ₒ (a.readout W I).X s A ⟶
      (a.readout W (I+H)).X s (A+H) := by
  simp only [readout, TensorWalls.X, shift]
  exact (h.laws.markLaws hs).on (a.vloc i hs v) (a.shifted _ g) (T.pull_mem a.substitute u)

variable [C.Ranked]

private theorem read_cells : a.Cells (a.readout W) Y r where
  len := a.len h
  wall := a.read_laws h
  action := a.action h
  mark := a.mark h
  one i hs v := by
    simp only [readout, TensorWalls.X, HMat.zero_pull, map_one]
    exact (h.laws.markLaws hs).one (a.vloc i hs v)
  add i hs v g x y := by
    simp only [readout, map_add]
    exact (h.laws.markLaws hs).add (a.vloc i hs v) (a.shifted _ g)
      (T.pull_mem a.substitute x) (T.pull_mem a.substitute y)
  lin i hs v b := by
    simp only [readout, TensorWalls.X, HMat.zero_pull, AlgHom.commutes]
    exact h.laws.linear hs (a.vloc i hs v) b
  mul i hs v g j x y := by
    simp only [readout, HMat.add_pull, map_mul, shift]
    exact (h.laws.markLaws hs).mul (a.vloc i hs v) (a.shifted _ g)
      (a.shifted _ j) (T.pull_mem a.substitute x) (T.pull_mem a.substitute y)
  comm i hs v g x p := by
    simp only [readout, TensorWalls.d, shift]
    rw [move]
    exact (h.laws.markLaws hs).comm (a.vloc i hs v) (a.shifted _ g)
      (T.pull_mem a.substitute x) ((a.dom hs).step p)
  compat i hs ht e v w g x := by
    simp only [readout, shift]
    rw [move]
    exact h.laws.compat hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
      (a.shifted _ g) (T.pull_mem a.substitute x)
  cover i hs v p q e n := by
    have L := a.read_laws h i hs
    have vp := a.frame.base.step v p
    refine full ?_ (L.on v p) (L.on v q) (L.on vp q) ?_
    · simp only [readout, TensorWalls.d, move]
      exact h.laws.lex hs (a.vloc i hs v) ((a.dom hs).step p) ((a.dom hs).step q) e
    · rw [a.len h i hs vp, a.len h i hs (a.frame.base.step v q), a.len h i hs v,
        a.len h i hs (a.frame.base.step vp q), Wall.wt, Wall.wt, e.1]
      exact a.para _ p.nonneg q.nonneg n r
  pencil i hs v g j e n := by
    have i' := i.add g
    have v' := a.frame.mark v g
    refine full ?_ (a.mark h i hs v g e.left) (a.mark h i hs v g e.right)
      (a.mark h i' hs v' g e.right) ?_
    · simp only [readout, shift]
      exact h.laws.markLex hs (a.vloc i hs v) (a.shifted _ g)
        (j.pull a.substitute) (e.pull a.substitute)
    · rw [a.len h i' hs v', a.len h i hs v, a.len h (i'.add g) hs (a.frame.mark v' g)]
      obtain ⟨_, u, q, _, hp, rfl⟩ := j
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      have p : 0 ≤ (q:ℝ) := by positivity
      exact a.para _ p p n r

public theorem cells : ∃ V, a.Cells (T := T) V Y r :=
  ⟨_, a.read_cells h⟩

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
