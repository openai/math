module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.RankCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.PairCylinder

/-!
# Closing step and bin inequalities

A split play has one stable test step with spectators and one step which
closes off both junctions with the original test gates. A high call of the
whole play requires both

* a high call on the stable test, and
* enough rank through a cut in the closing step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

namespace PairTest.Split

open Probability.Langlands

variable {c e : ℝ≥0} {f : Mor A B} {T : PairTest A B}

/-!
## Call through a narrow gate

For dissociation of relaxed pair tests. One step of the split has the form
of a duet: two independent agents, summed over shared labels. When the
right-hand output has high log rank relative to the right-hand input, this
step factors (termwise) through an object of small rank.
-/

section

theorem sum_through (h : s.Law k) {P Q : Dress C} (hp : P.Valid k) (hq : Q.Valid k)
    {ι : Type} [Fintype ι] {x z : ℝ} (hz : 0 ≤ z) (u : ι → Mor P.obj Q.obj)
    (cap : ∀ i, callPayoff (s.law P Q (u i)) (x+z) ≤ 0)
    (M : C) (through : ∀ i, ∃ l : Mor P.obj M, ∃ r, u i = l ≫ₐ r) :
    callPayoff (s.law P Q (∑ i, u i)) x ≤ Fintype.card ι * (k.rank M * z) := by
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (h.sum hp hq _ u x).trans (Finset.sum_le_sum fun i _ => ?_)
  have a := (h.capped hp hq (u i)).interval (le_add_of_nonneg_right (a := x) hz)
  rw [add_sub_cancel_left] at a
  apply (le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (cap i))) a).trans
  obtain ⟨l,r,e⟩ := through i
  rw [e]
  exact mul_le_mul_of_nonneg_right (h.mass hp hq ..) hz

structure Quiet (s : Scroll C) (k : Kit C) (P Q : Dress C)
    (u : Mor P.obj Q.obj) (r : ℝ) : Prop where
  src : P.Valid k
  tgt : Q.Valid k
  bound (z : ℝ) : 0 ≤ z → callPayoff (s.law P Q u) (-z) ≤ r * z

abbrev duet (X Y : C) (c e : ℝ≥0) : Dress C :=
  .pair (.leaf X c) (.leaf Y e)

theorem quiet_sum (h : s.Law k)
    {X Y U V} (hx : k.good X) (hy : k.good Y) (hu : k.good U) (hv : k.good V)
    {ι : Type} [Fintype ι] {l : ι → Mor X U} {r : ι → Mor Y V}
    (hl : ∀ i, k.Free (l i)) (hr : ∀ i, k.Free (r i)) (c e) :
    Quiet s k (duet X Y c e) (duet U V c e) (∑ i, l i ⊗ₐ r i)
      (Fintype.card ι * (k.rank U * k.rank Y)) := by
  have p := (valid_leaf hx c).pair (valid_leaf hy e)
  have q := (valid_leaf hu c).pair (valid_leaf hv e)
  refine ⟨p, q, fun z hz => ?_⟩
  rw [mul_assoc, ← k.rank_tensor]
  refine sum_through h p q hz _ ?_ _ (fun i => ⟨_,_,(wr_seq_wl _ _).symm⟩)
  intro i
  rw [neg_add_cancel]
  exact le_of_eq (h.move_tensor (h.move_leaf hx hu (hl i) c) (h.move_leaf hy hv (hr i) e)).clean

variable {P Q R : Dress C} {r : ℝ} {u : Mor P.obj Q.obj}

theorem Quiet.clean (g : Quiet s k P Q u r) : s.clean P Q u := by
  apply le_antisymm _ (callPayoff_nonneg ..)
  simpa using g.bound 0 le_rfl

theorem Quiet.pre (g : Quiet s k P Q u r) (h : s.Law k) (ha : R.Valid k)
    {v x z} (hz : 0 ≤ z) (cap : callPayoff (s.law Q R v) (x+z) ≤ 0) :
    callPayoff (s.law P R (u ≫ₐ v)) x ≤ min (callPayoff (s.law Q R v) x) (r * z) := by
  refine le_min (h.pre g.src g.tgt ha g.clean v _) ?_
  have a := h.seq g.src g.tgt ha u v (-z) (x+z)
  rw [add_comm x, neg_add_cancel_left, add_comm z] at a
  exact a.trans ((add_le_of_nonpos_right cap).trans (g.bound z hz))

theorem Quiet.post (g : Quiet s k P Q u r) (h : s.Law k) (ha : R.Valid k)
    {v x z} (hz : 0 ≤ z) (cap : callPayoff (s.law R P v) (x+z) ≤ 0) :
    callPayoff (s.law R Q (v ≫ₐ u)) x ≤ min (callPayoff (s.law R P v) x) (r * z) := by
  refine le_min (h.post ha g.src g.tgt v g.clean _) ?_
  have a := h.seq ha g.src g.tgt v u (x+z) (-z)
  rw [add_neg_cancel_right] at a
  exact a.trans ((add_le_of_nonpos_left cap).trans (g.bound z hz))

end

/-!
## Two junctions inserted around a pair

We analyze an original relaxed test by placing a junction on either side of
the central arrow. This file defines the resulting operation and bounds
what happens in a small-rank error.
-/

section

variable {X Y U V L R M N : C}

/-- Endpoint with rank-positive, slope-bounded bath. -/
structure Fat (k : Kit C) (X : C) : Prop where
  good : k.good X
  pos : 0 < k.rank X

/-! ## Left and right wiring -/

def left (u : Mor X (U ⊗ₒ A)) (g : Mor (L ⊗ₒ A) M) :
    Mor (X ⊗ₒ L) (U ⊗ₒ M) :=
  u ▷ₐ L ≫ₐ (tAssoc ..).hom ≫ₐ U ◁ₐ (tBraid ..).hom ≫ₐ U ◁ₐ g

def reply (v : Mor (B ⊗ₒ Y) V) (g : Mor R (N ⊗ₒ B)) :
    Mor (R ⊗ₒ Y) (N ⊗ₒ V) :=
  g ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ N ◁ₐ v

abbrev Chan (A L M : C) := Mor (L ⊗ₒ A) (M ⊗ₒ A)

/-- Test modified by sending messages through two channels. -/
abbrev joined (T : PairTest A B) (a : Chan A L M) (b : Chan B R N) : PairTest A B where
  X := T.X ⊗ₒ L
  Y := R ⊗ₒ T.Y
  U := T.U ⊗ₒ M
  V := N ⊗ₒ T.V
  L := T.L
  enter l := left (T.enter l) a ≫ₐ (tAssoc ..).inv
  exit l := (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ T.Y ≫ₐ reply (T.exit l) b

theorem left_free {u : Mor X (U ⊗ₒ A)} {g : Mor (L ⊗ₒ A) M}
    (hu : k.Free u) (hg : k.Free g) : k.Free (left u g) :=
  (hu.wr _).seq ((k.free_assoc ..).1.seq (((k.free_braid ..).1.wl _).seq (hg.wl _)))

theorem reply_free {v : Mor (B ⊗ₒ Y) V} {g : Mor R (N ⊗ₒ B)}
    (hv : k.Free v) (hg : k.Free g) : k.Free (reply v g) :=
  (hg.wr _).seq ((k.free_assoc ..).1.seq (hv.wl _))

def pass (T : PairTest A B) (f : Mor A B) (a : Chan A L M) (b : Chan B R N) :
    Mor ((T.X ⊗ₒ L) ⊗ₒ R ⊗ₒ T.Y) ((T.U ⊗ₒ M) ⊗ₒ N ⊗ₒ T.V) :=
  (joined T a b).eval f

theorem pass_add_left (a a' : Chan A L M) (b : Chan B R N) :
    pass T f (a+a') b = pass T f a b + pass T f a' b := by
  rw [pass, pass, pass, eval, eval, eval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [term, joined, left, Mor.seq_add, Mor.add_seq, tMap_add, add_tMap]

theorem pass_add_right (a : Chan A L M) (b b' : Chan B R N) :
    pass T f a (b+b') = pass T f a b + pass T f a b' := by
  rw [pass, pass, pass, eval, eval, eval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [term, joined, reply, Mor.seq_add, Mor.add_seq, tMap_add, add_tMap]

abbrev face (X Y L R : C) (c e : ℝ≥0) : Dress C := duet (X ⊗ₒ L) (R ⊗ₒ Y) c e

theorem valid_face (hx : k.good X) (hy : k.good Y) (hl : k.good L) (hr : k.good R) (c e) :
    (face X Y L R c e).Valid k :=
  (valid_leaf (hx.tensor hl) c).pair (valid_leaf (hr.tensor hy) e)

variable {a : Chan A L M} {b : Chan B R N}

theorem good_joined (g : T.Good k)
    (hl : Fat k L) (hr : Fat k R) (hm : Fat k M) (hn : Fat k N)
    (ha : k.Free a) (hb : k.Free b) : (joined T a b).Good k :=
  ⟨g.good_X.tensor hl.good, hr.good.tensor g.good_Y,
    g.good_U.tensor hm.good, hn.good.tensor g.good_V,
    pos_pair g.pos_X hl.pos, pos_pair hr.pos g.pos_Y,
    pos_pair g.pos_U hm.pos, pos_pair hn.pos g.pos_V,
    fun i => (left_free (g.enter i) ha).seq (k.free_assoc ..).2,
    fun i => (k.free_assoc ..).2.seq (((k.free_braid ..).1.wr _).seq (reply_free (g.exit i) hb))⟩

private theorem through (i : T.L) {Z : C} (l : Mor (L ⊗ₒ A) Z) (r) (he : a = l ≫ₐ r) :
    ∃ p : Mor _ ((T.U ⊗ₒ Z) ⊗ₒ R ⊗ₒ T.Y), ∃ q, (joined T a b).term f i = p ≫ₐ q := by
  have step : (joined T a b).enter i = left (T.enter i) l ≫ₐ T.U ◁ₐ r ≫ₐ (tAssoc ..).inv := by
    simp only [he, joined, left, Mor.seq_assoc, wl_seq]
  rw [term, step, wr_seq, Mor.seq_assoc]
  exact ⟨_,_,rfl⟩

structure Probe (s : Scroll C) (k : Kit C) (c e : ℝ≥0) (f : Mor A B) (x z : ℝ) : Prop where
  src : k.good A
  tgt : k.good B
  room : 0 ≤ z
  cap : callPayoff (s.law (.leaf A c) (.leaf B e) f) (x+z) = 0

variable {x z : ℝ}

theorem Probe.eval (p : Probe s k c e f x z) (h : s.Law k) (g : T.Good k) :
    callPayoff (T.law s c e f) (x+z) ≤ 0 := by
  simpa only [p.cap, mul_zero] using g.call_bound h p.src p.tgt c e f (x+z)

/-- Rank product at an independent-gate cut. -/
theorem cut (g : T.Good k) : k.rank T.U * k.rank T.Y = T.target k / T.right k := by
  have := g.pos_Y
  have := g.pos_V
  unfold target right
  field_simp

open Pricing

/-- The error cut: only within the first channel. -/
theorem error_through (g : T.Good k)
    {δ : ℝ} (throughA : Through k a (k.rank L * δ)) :
    Through k (pass T f a b)
      (Fintype.card T.L * (T.target k / T.right k) * (k.rank L * k.rank R) * δ) := by
  obtain ⟨Z,hz,l,r,he⟩ := throughA
  rw [pass, eval, ← finsum_eq_sum_of_fintype]
  refine (Through.finsum
    (fun i => ⟨_, le_rfl, through (T := T) (b := b) i l r he⟩)).mono ?_
  rw [← cut g, k.rank_tensor, k.rank_tensor, k.rank_tensor, Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card T.L * (k.rank T.U * (k.rank L * δ) * (k.rank R * k.rank T.Y)) := by
      have := k.rank_nonneg R
      have := g.pos_Y
      have := g.pos_U
      gcongr
    _ = _ := by ring

end

/-! ## Closing and bin estimates -/

section

variable {L R M N : C} {J : Type} [Fintype J]

def closeTerm (T : PairTest A B) (a : Mor (L ⊗ₒ A) M) (b : Mor R (N ⊗ₒ B)) (i : T.L) :
    Mor ((T.X ⊗ₒ L) ⊗ₒ R ⊗ₒ T.Y) ((T.U ⊗ₒ M) ⊗ₒ N ⊗ₒ T.V) :=
  left (T.enter i) a ⊗ₐ reply (T.exit i) b

def close (T : PairTest A B) (a : J → Mor (L ⊗ₒ A) M) (b : J → Mor R (N ⊗ₒ B)) :
    Mor ((T.X ⊗ₒ L) ⊗ₒ R ⊗ₒ T.Y) ((T.U ⊗ₒ M) ⊗ₒ N ⊗ₒ T.V) :=
  ∑ i : J × T.L, closeTerm T (a i.1) (b i.1) i.2

private theorem quietClose (h : s.Law k) (g : T.Good k)
    (hl : k.good L) (hr : k.good R) (hm : k.good M) (hn : k.good N)
    {a : J → Mor (L ⊗ₒ A) M} {b : J → Mor R (N ⊗ₒ B)}
    (ha : ∀ j, k.Free (a j)) (hb : ∀ j, k.Free (b j)) (c e) :
    Quiet s k (face T.X T.Y L R c e) (face T.U T.V M N c e) (close T a b)
      (Fintype.card J * Fintype.card T.L * (T.target k / T.right k) *
        (k.rank M * k.rank R)) := by
  rw [← cut g,
    show ∀ v : ℝ, v * (k.rank T.U * k.rank T.Y) * (k.rank M * k.rank R) =
      v * (k.rank (T.U ⊗ₒ M) * k.rank (R ⊗ₒ T.Y)) by
        intro; rw [k.rank_tensor, k.rank_tensor]; ring,
    ← Nat.cast_mul, ← Fintype.card_prod]
  exact quiet_sum h (g.good_X.tensor hl) (hr.tensor g.good_Y)
    (g.good_U.tensor hm) (hn.tensor g.good_V)
    (fun i : J × T.L => left_free (g.enter i.2) (ha i.1))
    (fun i => reply_free (g.exit i.2) (hb i.1)) _ _

/-- Bound for a split bin with new test `S`, regardless of order. -/
def ceiling (s : Scroll C) (k : Kit C) (c e : ℝ≥0) (f : Mor A B)
    (T S : PairTest A B) (w x z : ℝ) : ℝ :=
  min ((T.source k + T.target k) * callPayoff (S.law s c e f) x)
    (w * Fintype.card T.L * (T.target k / T.right k) * (S.source k * S.right k) * z)

variable {S : PairTest A B} {x z : ℝ}

private theorem cut' (h : S.Good k) :
    k.rank S.X * k.rank S.V = S.source k * S.right k := by
  have := h.pos_Y
  unfold source right
  field_simp

structure Bill (s : Scroll C) (P Q : Dress C) (u : Mor P.obj Q.obj) (x z b : ℝ) : Prop where
  amount : callPayoff (s.law P Q u) x ≤ b
  cap : callPayoff (s.law P Q u) (x+z) ≤ 0

/-- Restore the error through a narrow cut. Its own call ceiling comes from
the identity since the error is the only term with no given ceiling. -/
theorem restore (h : s.Law k) {P Q : Dress C} (hp : P.Valid k) (hq : Q.Valid k)
    {u v : Mor P.obj Q.obj} {w : J → Mor P.obj Q.obj} {b : J → ℝ} {r : ℝ}
    (he : u = (∑ j, w j) + v) (hz : 0 ≤ z)
    (cap : callPayoff (s.law P Q u) (x+z) ≤ 0)
    (cut : Pricing.Through k v r)
    (terms : ∀ j, Bill s P Q (w j) x z (b j)) :
    callPayoff (s.law P Q u) x ≤ (∑ j, b j) + r * z := by
  have small : callPayoff (s.law P Q v) (x+z) ≤ 0 := by
    rw [show v = -(∑ j, w j) + u by rw [he, neg_add_cancel_left]]
    apply (h.add hp hq ..).trans
    rw [h.neg hp hq]
    exact add_nonpos ((h.sum hp hq ..).trans
      (Finset.sum_nonpos fun j _ => (terms j).cap)) cap
  rw [he]
  refine (h.add hp hq ..).trans (add_le_add
    ((h.sum hp hq ..).trans (Finset.sum_le_sum fun j _ => (terms j).amount)) ?_)
  have a := (h.capped hp hq v).interval (le_add_of_nonneg_right (a := x) hz)
  rw [add_sub_cancel_left] at a
  refine (le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right small)) a).trans ?_
  obtain ⟨_, hr, _, _, rfl⟩ := cut
  exact mul_le_mul_of_nonneg_right ((h.mass hp hq ..).trans hr) hz

variable {w : ℝ}

private theorem cut_rank (g : T.Good k) (v : S.Good k)
    {m r : ℝ} (hr : m * r ≤ w * (k.rank S.X * k.rank S.V)) :
    m * Fintype.card T.L * (T.target k / T.right k) * r ≤
      w * Fintype.card T.L * (T.target k / T.right k) * (S.source k * S.right k) := by
  have t := g.target_pos
  have u := g.right_pos
  rw [cut' v] at hr
  convert! mul_le_mul_of_nonneg_right hr
    (show 0 ≤ Fintype.card T.L * (T.target k / T.right k) by positivity) using 1 <;> ring

theorem test_first (h : s.Law k) (g : T.Good k) (v : S.Good k)
    (p : Probe s k c e f x z)
    (hm : k.good M) (hn : k.good N) (hr : Fintype.card J * k.rank M ≤ w * k.rank S.X)
    {a : J → Mor (S.U ⊗ₒ A) M} {b : J → Mor S.V (N ⊗ₒ B)}
    (ha : ∀ j, k.Free (a j)) (hb : ∀ j, k.Free (b j)) :
    Bill s (face T.X T.Y S.X S.Y c e) (face T.U T.V M N c e)
      ((S.pad T.X T.Y).eval f ≫ₐ close T a b)
      x z (ceiling s k c e f T S w x z) := by
  have t := quietClose h g v.good_U v.good_V hm hn ha hb c e
  have d := good_pad v g.good_X g.good_Y g.pos_X g.pos_Y
  have cap := p.eval h d
  refine ⟨(t.post h (d.src ..) p.room cap).trans (min_le_min ?_ ?_),
    (h.post (d.src ..) t.src t.tgt _ t.clean _).trans cap⟩
  · exact (call_pad h v g.good_X g.good_Y c e f x).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right g.target_pos.le)
        (callPayoff_nonneg ..))
  · refine mul_le_mul_of_nonneg_right (cut_rank g v ?_) p.room
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr v.pos_V.le

theorem test_second (h : s.Law k) (g : T.Good k) (v : S.Good k)
    (p : Probe s k c e f x z)
    (hl : k.good L) (hr : k.good R) (rank : Fintype.card J * k.rank R ≤ w * k.rank S.V)
    {a : J → Mor (L ⊗ₒ A) S.X} {b : J → Mor R (S.Y ⊗ₒ B)}
    (ha : ∀ j, k.Free (a j)) (hb : ∀ j, k.Free (b j)) :
    Bill s (face T.X T.Y L R c e) (face T.U T.V S.U S.V c e)
      (close T a b ≫ₐ (S.pad T.U T.V).eval f)
      x z (ceiling s k c e f T S w x z) := by
  have t := quietClose h g hl hr v.good_X v.good_Y ha hb c e
  have d := good_pad v g.good_U g.good_V g.pos_U g.pos_V
  have cap := p.eval h d
  refine ⟨(t.pre h (d.tgt ..) p.room cap).trans (min_le_min ?_ ?_),
    (h.pre t.src t.tgt (d.tgt ..) t.clean _ _).trans cap⟩
  · exact (call_pad h v g.good_U g.good_V c e f x).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left g.source_pos.le)
        (callPayoff_nonneg ..))
  · refine mul_le_mul_of_nonneg_right (cut_rank g v ?_) p.room
    rw [mul_left_comm, mul_left_comm w]
    exact mul_le_mul_of_nonneg_left rank v.pos_X.le

end

end PairTest.Split
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
