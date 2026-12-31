module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Song
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Bringing degree and specialization constraints to graph coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Flow.Image

open scoped Ac
open LMS Filter Graph Song Read OC

attribute [local instance] Measured.rows

variable {R : Arith}

section
variable {A B : R.Bundle} (e : IsoA A.inB B.inB)

private lemma d_push (D : A.Cut) :
    B.d ((R.gen.iso e).hom.push D) = A.d D :=
  A.d_map_iso B (R.obj.iso e) D

private lemma sp_push (v : R.Place) (t) {D} (hd : A.Rational D) :
    v.spRat 0 t B ((R.gen.iso e).hom.push D) =
    ((v.reduce 0 t).iso (R.obj.iso e)).hom.push (v.spRat 0 t A D) := by
  have h : B.sat ((R.gen.iso e).hom.push D) = (R.obj.iso e).hom.push (A.sat D) := by
    rw [IsoA.push_eq_pull, IsoA.push_eq_pull]
    exact hd.sat_pull B (R.obj.iso e).inv
  unfold Arith.Place.spRat
  rw [h]
  exact (v.reduce 0 t).sub_push_of_monic (R.obj.iso e).hom_monic _

end

variable {Y : LMS R.G} {rd : Readout Y} {w : ℝ}
section
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : Step → LMS C} {F : Flow S w}
  (I : F.Image rd) {A : Row C} {B : R.Bundle}
  (e : IsoA B.inB (I.T.row A).obj) {x : ∀ i, ℝ → S i A} {c : ℝ} {D : B.Cut}

lemma degree_frame (hx : F.cap x c)
    (h : Label I.tr rd x ((R.gen.iso e).hom.push D)) :
    ((-(c * A.dim) : ℝ) : EReal) ≤ B.d D := by
  exact (I.degree hx h).trans (d_push e D).le

lemma rational_frame (hx : F.cap x c)
    (h : Label I.tr rd x ((R.gen.iso e).hom.push D)) :
    B.Rational D :=
  Arith.Bundle.d_ne_bot.mp
    ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le (I.degree_frame e hx h)).ne'

lemma calibrate_frame (hx : F.cap x c)
    (h : Label I.tr rd x ((R.gen.iso e).hom.push D))
    {y : ∀ i, ℝ → S i A} {b} (hy : F.cap y b)
    {E} (k : Label I.tr rd y ((R.gen.iso e).hom.push E))
    {t} (ht : 0 < t)
    (he : ∀ᶠ i in atTop, x (.loc i) (Step.rate i * t) = y (.loc i) (Step.rate i * t)) :
    I.v.spRat 0 t B D = I.v.spRat 0 t B E := by
  apply ((I.v.reduce 0 t).iso (R.obj.iso e)).hom_monic.push_injective
  erw [← sp_push _ _ _ (I.rational_frame e hx h), ← sp_push _ _ _ (I.rational_frame e hy k)]
  exact I.calibrate hx h hy k ht he

lemma label_iso (a : (generize I.T).Over A)
    {p} (hp : I.tr.gives x p) {D}
    (h : ∀ t, rd.cut (a.run Y p) t = if t ≤ 0 then ⊤ else if t ≤ 1 then D else ⊥) :
    Label I.tr rd x (a.iso.hom.push D) := by
  refine ⟨p, hp, fun t => ?_⟩
  have he : Y.act a.iso (a.run Y p) = p := by
    change Y.act _ (Y.act _ _) = _
    simp [← act_trans]
  rw [← he, rd.act, h]
  split
  · rw [Mor.push_top]
    exact a.iso.hom_epic.range
  · split
    · rfl
    · rw [Mor.push_bot]
end

variable {K : LField} {B : Type} {a : Assay K B} [DecorKit]
  {S : LMS a.fabric.C} {X : Step → LMS a.C}
  {emb : ∀ i, S.Embedding (a.fabric.pull (X i))}
  {F : Flow (fun i => rebase (emb i)) w} (I : F.Image rd)

@[instance_reducible] def pair : Pairing (generize I.T) X Y :=
  ⟨emb, I.tr, rd.graphical⟩

variable {x y : Syntax} (k : (parse S x).r.Same (parse S y).r)
  {f f' : Mor (parse S x).obj (parse S y).obj}
  {g g' : Mor (bundle I.T x).gen (bundle I.T y).gen} {c c' : ℝ}

private lemma label_graph
    (h : I.pair.GraphRel (over I.T x) (over I.T y) k f g) :
    Label I.tr rd (A := k.sum) (fun i => (X i).graphPoint (bareSame k) f)
      (((over I.T x).sum (over I.T y) k).iso.hom.push g.graph) := by
  obtain ⟨p, hp, he⟩ := h
  exact I.label_iso _ hp (by rw [he]; exact rd.graphPoint _ _)

lemma degree_graph
    (h : I.pair.GraphRel (over I.T x) (over I.T y) k f g)
    (hc : F.cap (A := k.sum) (fun i => (X i).graphPoint (bareSame k) f) c) :
    ((-(c * k.sum.dim) : ℝ) : EReal) ≤
      ((bundle I.T x).bip (bundle I.T y)).d g.graph := by
  obtain ⟨e, he⟩ := promoted_sum I.T x y k
  apply I.degree_frame e hc
  rw [he]
  exact I.label_graph _ h

lemma calibrate_graph
    (h : I.pair.GraphRel (over I.T x) (over I.T y) k f g)
    (hc : F.cap (A := k.sum) (fun i => (X i).graphPoint (bareSame k) f) c)
    (h' : I.pair.GraphRel (over I.T x) (over I.T y) k f' g')
    (hc' : F.cap (A := k.sum) (fun i => (X i).graphPoint (bareSame k) f') c')
    {t} (ht : 0 < t) (he : ∀ᶠ i in atTop,
      (X (.loc i)).graphPoint (bareSame k) f (Step.rate i * t) =
      (X (.loc i)).graphPoint (bareSame k) f' (Step.rate i * t)) :
    I.v.spRat 0 t ((bundle I.T x).bip (bundle I.T y)) g.graph =
    I.v.spRat 0 t ((bundle I.T x).bip (bundle I.T y)) g'.graph := by
  obtain ⟨e, hi⟩ := promoted_sum I.T x y k
  apply I.calibrate_frame e hc _ hc' _ ht he
  · rw [hi]; exact I.label_graph _ h
  · rw [hi]; exact I.label_graph _ h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Flow.Image

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory

open scoped Ac
open LMS Filter Graph Song Read OC

attribute [local instance] Measured.rows

variable {R : Arith} {Y : LMS R.G} {rd : Readout Y}
  {K : LField} {B : Type} {a : Assay K B} [DecorKit]
  {S : LMS a.fabric.C} {X : Floor a S} {v : FinPlace K}
  {s : Scale} (p : Factory (s.U.map (size s)) v X)
  (I : p.flow.Image rd)

lemma total : I.pair.AllGraphs := by
  apply I.pair.allGraphs_of_traced
  intro _ _ k h h' f
  obtain ⟨_, hc⟩ := p.exists_graph_cap h h' k f
  exact I.traced hc

variable (hs : Function.Injective s.K)

include hs in
lemma song : Song I.T s I.pair where
  inj := hs
  total := p.total I
  congr := by
    intro _ _ _ _ k f g _ _ hf hg he
    apply I.pair.graphic.inj
    apply Pairing.Match.transfer hf hg
    exact Eventually.of_forall fun _ => p.raw.congr _ f g he _ _

@[instance_reducible] def action := Song.action I.pair s

include hs in
lemma height {x y : Syntax} {M : Mat (x.space s) (y.space s) K} {b} (h : M.Under b) :
    ((-(bundle I.T x).rank * b : ℝ) : EReal) ≤
      ((bundle I.T x).bip (bundle I.T y)).d ((p.action I).map x y M).graph := by
  let k := (parse S x).same (parse S y) h.grade
  obtain ⟨f, reads, -, bound, -⟩ := exists_read hs (parse S x) (parse S y) h
  have hcap := p.graph_cap (parse S x).clear (parse S y).clear k f b h.nonneg
    (Eventually.of_forall bound)
  have hd := I.degree_graph k ((p.song I hs).graph k reads) hcap
  rw [div_mul_cancel₀ _ k.sum.dim_pos.ne'] at hd
  rw [rank, neg_mul]
  exact hd

variable {x y : Syntax} (k : (parse S x).r.Same (parse S y).r)

lemma rel_zero : I.pair.GraphRel (over I.T x) (over I.T y) k 0 0 :=
  I.pair.graphRel_of_lifts (a := over I.T x) (b := over I.T y) (s := k)
    (parse S x).clear (parse S y).clear
    ((frame I.T x).lifts_zero (frame I.T y))

include hs in
lemma scalar_rel (z : s.ι → K) (h : (Mat.scalar z).Integral) :
    ∃ f, I.pair.GraphRel (over I.T .unit) (over I.T .unit) .rfl f
      ((p.action I).map .unit .unit (.scalar z)) ∧
      ∀ i j k, a.ev f (size s i) j k = z i := by
  obtain ⟨_, f, reads, hf⟩ := (p.song I hs).aligned (x := .unit) (y := .unit) h
  refine ⟨f, hf, ?_⟩
  intro i j k
  obtain ⟨_, rfl⟩ := ((parse S .unit).coord s i).surjective j
  obtain ⟨_, rfl⟩ := ((parse S .unit).coord s i).surjective k
  exact reads i _ _

include hs in
lemma nonzero (z : s.ι → K) (h : (Mat.scalar z).Integral) (hne : ∀ᶠ i in s.U, z i ≠ 0) :
    ((p.action I).map .unit .unit (.scalar z)).IsIso := by
  obtain ⟨f, hf, reads⟩ := p.scalar_rel I hs z h
  have hn : ∀ᶠ K in s.U.map (size s), a.ev f K ≠ 0 := by
    apply eventually_map.mpr
    filter_upwards [hne] with i hi hi'
    exact hi <| (reads i ((parse S .unit).coord s i ()) ((parse S .unit).coord s i ())).symm.trans
      (by rw [hi']; rfl)
  have h0 := p.rel_zero I (x := .unit) (y := .unit) .rfl
  apply I.pair.graphic.iso (A := (over I.T .unit).row)
  rw [← graphPoint_zero_arrow]
  apply (Pairing.Match.sup hf h0).transfer
    (I.pair.high _ ((parse S .unit).clear.sum (parse S .unit).clear .rfl))
  exact I.tr.pos.mono fun _ ht => p.raw.complementary f hn _ _ ht.le

include I hs in
lemma input : Nonempty (Input s K R) := by
  refine ⟨{
    toSyntaxAction := p.action I
    v := v
    place := I.v
    weight := I.weight
    neutral := I.neutral _
    rank := rank_reg _
    law := (p.song I hs).law
    height := p.height I hs
    nonzero := p.nonzero I hs
    calibrate := ?_
  }⟩
  intro z h t ht bound
  obtain ⟨f, hf, reads⟩ := p.scalar_rel I hs z h
  have hu := (parse S .unit).clear
  obtain ⟨_, hc⟩ := p.exists_graph_cap hu hu .rfl f
  obtain ⟨_, h0⟩ := p.exists_graph_cap hu hu .rfl 0
  apply I.calibrate_graph .rfl hf hc (p.rel_zero I .rfl) h0 ht
  refine Eventually.of_forall (p.raw.local_eq _ f t ht ?_)
  apply eventually_map.mpr
  refine Eventually.of_forall fun i j k => ?_
  rw [reads]
  exact bound i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
end
end
