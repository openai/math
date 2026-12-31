module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.PairAlgebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Row-column doubling: goodness, and tail amplification

Combine the test algebra with old scrolls, whose `col` and `row` rules say
that the mass *missing* the threshold is at most the square of the original
miss, if both cylinders factor. For column doubling the miss is measured
at the source; for row doubling, at the target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

namespace PairTest

open Probability.Langlands

theorem good_single (ha : k.good A) (hb : k.good B)
    (pa : 0 < k.rank A) (pb : 0 < k.rank B) : (single A B).Good k :=
  have hu : 0 < k.rank (tUnit C) := k.rank_unit.symm ▸ zero_lt_one
  ⟨ha, k.good_unit, k.good_unit, hb, pa, hu, hu, pb,
    fun _ => (k.free_lunit _).2, fun _ => (k.free_runit _).1⟩

private theorem change_of {X Y : Dress C} {f g} (hf : s.Change k X Y f)
    (he : f.hom = g.hom) : s.Change k X Y g := IsoA.ext he ▸ hf

theorem single_law (h : s.Law k) (ha : k.good A) (hb : k.good B) (c e f) :
    (single A B).law s c e f = s.law (.leaf A c) (.leaf B e) f := by
  have a := valid_leaf ha c
  have b := valid_leaf hb e
  have l : s.Change k ((single A B).src c e) (.leaf A c) (tRUnit _) := by
    exact change_of (h.trans (h.pair (h.refl a) (h.fuse_one' e).symm) (h.runit' a)) (by simp)
  have r : s.Change k ((single A B).tgt c e) (.leaf B e) (tLUnit _) := by
    exact change_of (h.trans (h.pair (h.fuse_one' c).symm (h.refl b)) (h.lunit' b)) (by simp)
  rw [law]
  exact h.square l r (by simp [single_eval])

private theorem swap_free (X : C) (b : Bool) : k.Free (swap X b) := by
  cases b
  · exact k.free_id _
  · exact (k.free_braid ..).1

private theorem tagIn_free {X : C} (b : Bool) : k.Free (tagIn (X := X) b) := by
  cases b
  · exact k.free_inl ..
  · exact k.free_inr ..

private theorem tagOut_free {X : C} (b : Bool) : k.Free (tagOut (X := X) b) := by
  cases b
  · exact k.free_fst ..
  · exact k.free_snd ..

theorem pos_pair {X Y} (hx : 0 < k.rank X) (hy : 0 < k.rank Y) :
    0 < k.rank (X ⊗ₒ Y) := by rw [k.rank_tensor]; exact mul_pos hx hy

private theorem pos_bip {X} (hx : 0 < k.rank X) :
    0 < k.rank (bip X X) := by rw [k.rank_bip]; exact add_pos hx hx

variable {T : PairTest A B}

theorem good_pad (g : T.Good k) {P Q} (hp : k.good P) (hq : k.good Q)
    (pp : 0 < k.rank P) (pq : 0 < k.rank Q) : (T.pad P Q).Good k :=
  ⟨hp.tensor g.good_X, g.good_Y.tensor hq, hp.tensor g.good_U, g.good_V.tensor hq,
    pos_pair pp g.pos_X, pos_pair g.pos_Y pq, pos_pair pp g.pos_U, pos_pair g.pos_V pq,
    fun _ => ((g.enter _).wl _).seq (k.free_assoc ..).2,
    fun _ => (k.free_assoc ..).2.seq ((g.exit _).wr _)⟩

theorem Good.col (g : T.Good k) : T.col.Good k :=
  have p := good_pad g g.good_X g.good_Y g.pos_X g.pos_Y
  ⟨p.good_X, p.good_Y, p.good_U, p.good_V.bip p.good_V,
    p.pos_X, p.pos_Y, p.pos_U, pos_bip p.pos_V,
    fun l => (swap_free _ l.1).seq ((p.enter l.2).seq ((k.free_id _).wr _)),
    fun l => ((swap_free _ l.1).wl _).seq ((p.exit l.2).seq (tagIn_free _))⟩

theorem Good.row (g : T.Good k) : T.row.Good k :=
  have p := good_pad g g.good_U g.good_V g.pos_U g.pos_V
  ⟨p.good_X.bip p.good_X, p.good_Y, p.good_U, p.good_V,
    pos_bip p.pos_X, p.pos_Y, p.pos_U, p.pos_V,
    fun l => (tagOut_free l.1).seq ((p.enter l.2).seq ((swap_free _ l.1).wr _)),
    fun l => ((k.free_id _).wl _).seq ((p.exit l.2).seq (swap_free _ l.1))⟩

private theorem col_swap (h : s.Law k) {A B D D' : Dress C}
    (ha : A.Valid k) (hb : B.Valid k)
    (f g) {q : Bool → Mor D'.obj (B.pair A).obj} {p} (hp : s.Change k (A.pair A) D p)
    (hq : ∀ b : Bool, s.Move k D' (B.pair A) (q b))
    (he : ∀ b, p.hom ≫ₐ g ≫ₐ q b = swap _ b ≫ₐ f ▷ₐ A.obj) (t) :
    k.rank A.obj ^ 2 - tail (s.law D D' g) t ≤ (k.rank A.obj - tail (s.law A B f) t) ^ 2 := by
  have l := hq false
  have r := h.move_seq (hq true) (h.braid' hb ha).hom
  rw [← h.pre_change l.src hp]
  refine h.col ha hb l.src f _ l.clean r.clean l.free r.free ?_ ?_ t
  · rw [Mor.seq_assoc, he, swap, Mor.aid_seq]
  · rw [← Mor.seq_assoc, Mor.seq_assoc p.hom, he, swap, Mor.seq_assoc, tBraid_nat,
      ← Mor.seq_assoc, tSymmetry, Mor.aid_seq]

private theorem row_swap (h : s.Law k) {A B D D' : Dress C}
    (ha : A.Valid k) (hb : B.Valid k)
    (f g) {q : Bool → Mor (A.pair B).obj D.obj} {p} (hp : s.Change k D' (B.pair B) p)
    (hq : ∀ b : Bool, s.Move k (A.pair B) D (q b))
    (he : ∀ b, q b ≫ₐ g ≫ₐ p.hom = f ▷ₐ B.obj ≫ₐ swap _ b) (t) :
    k.rank B.obj ^ 2 - tail (s.law D D' g) t ≤ (k.rank B.obj - tail (s.law A B f) t) ^ 2 := by
  have l := hq false
  have r := h.move_seq (h.braid' hb ha).hom (hq true)
  rw [← h.post_change l.tgt _ hp]
  refine h.row ha hb l.tgt f _ l.clean r.clean l.free r.free ?_ ?_ t
  · rw [he, swap, Mor.seq_aid]
  · rw [Mor.seq_assoc, he, swap, tBraid_nat, ← Mor.seq_assoc, tSymmetry, Mor.aid_seq]

theorem slide_change (h : s.Law k) {X Y P Q}
    (hx : k.good X) (hy : k.good Y) (hp : k.good P) (hq : k.good Q) (c e) :
    s.Change k
      (.pair (.pair (.leaf X c) (.leaf Y e)) (.pair (.leaf P c) (.leaf Q e)))
      (.pair (.leaf (P ⊗ₒ X) c) (.leaf (Y ⊗ₒ Q) e))
      (slide X Y P Q) := by
  have x := valid_leaf hx c
  have y := valid_leaf hy e
  have p := valid_leaf hp c
  have q := valid_leaf hq e
  have m := h.trans (h.assoc' (x.pair y) p q).symm
    (h.trans (h.pair (h.braid' (x.pair y) p) (h.refl q))
      (h.trans (h.pair (h.assoc' p x y).symm (h.refl q)) (h.assoc' (p.pair x) y q)))
  refine change_of (h.trans m (h.pair (h.fuse_pair' hp hx c) (h.fuse_pair' hy hq e))) ?_
  change (slide X Y P Q).hom ≫ₐ aid _ ⊗ₐ aid _ = _
  rw [tMap_aid, Mor.seq_aid]

theorem call_pad (h : s.Law k) (g : T.Good k) {P Q} (hp : k.good P) (hq : k.good Q)
    (c e f t) :
    callPayoff ((T.pad P Q).law s c e f) t =
      k.rank P * k.rank Q * callPayoff (T.law s c e f) t := by
  have l := slide_change h g.good_X g.good_Y hp hq c e
  have r := slide_change h g.good_U g.good_V hp hq c e
  rw [law, ← h.square l r (T.pad_eval P Q f),
    h.spectator_right (g.src ..) (g.tgt ..)
      ((valid_leaf hp _).pair (valid_leaf hq _)),
    callPayoff_smul_measure, ENNReal.toReal_ofReal (k.rank_nonneg _), ← k.rank_tensor]
  rfl

theorem Good.col_tail (g : T.Good k) (h : s.Law k) (c e f t) :
    T.source k ^ 2 - tail (T.col.law s c e f) t ≤
      (T.source k - tail (T.law s c e f) t) ^ 2 := by
  have l := slide_change h g.good_X g.good_Y g.good_X g.good_Y c e
  have r := slide_change h g.good_U g.good_V g.good_X g.good_Y c e
  have u := h.move_id (valid_leaf (g.good_X.tensor g.good_U) c)
  have v b := h.move_leaf g.col.good_V (g.good_V.tensor g.good_Y) (tagOut_free b) e
  have q b := h.move_seq (h.move_tensor u (v b)) r.inv
  rw [← src_rank (c := c) (e := e)]
  exact col_swap h (g.src c e) (g.tgt c e) (T.eval f) (T.col.eval f) l q (T.col_cylinder f) t

theorem Good.row_tail (g : T.Good k) (h : s.Law k) (c e f t) :
    T.target k ^ 2 - tail (T.row.law s c e f) t ≤
      (T.target k - tail (T.law s c e f) t) ^ 2 := by
  have l := slide_change h g.good_X g.good_Y g.good_U g.good_V c e
  have r := slide_change h g.good_U g.good_V g.good_U g.good_V c e
  have x b := h.move_leaf (g.good_U.tensor g.good_X) g.row.good_X (tagIn_free b) c
  have y := h.move_id (valid_leaf (g.good_Y.tensor g.good_V) e)
  have q b := h.move_seq l.hom (h.move_tensor (x b) y)
  rw [← tgt_rank (c := c) (e := e)]
  refine row_swap h (g.src c e) (g.tgt c e) (T.eval f) (T.row.eval f) r.symm q ?_ t
  intro b
  rw [Mor.seq_assoc]
  exact T.row_cylinder f b

theorem col_source : T.col.source k = T.source k ^ 2 := by
  simp only [source, k.rank_tensor]
  ring

theorem row_target : T.row.target k = T.target k ^ 2 := by
  simp only [target, k.rank_tensor]
  ring

theorem Good.col_ratio (g : T.Good k) : T.col.ratio k = 2 * T.ratio k := by
  have ht : T.col.target k = 2 * T.target k * T.source k := by
    simp only [target, source, k.rank_bip, k.rank_tensor]
    ring
  have := g.source_pos
  rw [ratio, ht, col_source, ratio]
  field_simp

theorem Good.row_ratio (g : T.Good k) : T.row.ratio k = T.ratio k / 2 := by
  have hs : T.row.source k = 2 * T.source k * T.target k := by
    simp only [target, source, k.rank_bip, k.rank_tensor]
    ring
  have := g.target_pos
  rw [ratio, hs, row_target, ratio]
  field_simp

theorem Good.col_right (g : T.Good k) : T.col.right k = 2 * T.right k := by
  simp only [right, k.rank_bip, k.rank_tensor, ← two_mul]
  have := g.pos_Y
  field_simp

theorem Good.row_right (g : T.Good k) : T.row.right k = T.right k := by
  simp only [right, k.rank_tensor]
  have := g.pos_V
  field_simp

end PairTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
