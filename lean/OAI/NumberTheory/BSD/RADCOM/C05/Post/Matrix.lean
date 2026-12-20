module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Action
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

/-!
# Matrices

Operations on natural families of arrows tested over a base set of axes.
Changing base, addition/composition, binary stacks, finite sums and
finite stacks.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t u : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}

variable {l : Lane C} {c d q : Carrier C} {f g : Ev C.Arr}

namespace Mat

theorem comm (hf : Mat W s c d f) (he : W.TestEdge s t e) :
    f t e.tgtF e.tgtA ⊚ (c.grid W t).arrow e =
    (d.grid W t).arrow e ⊚ f t e.srcF e.srcA :=
  (hf.hom he.axes).comm he.edge

theorem comm_d (hf : Mat W s c d f) {p : Wall ℤ}
    (h : W.Test s t F A) (hp : W.Step t p) :
    f t F (A + p.wt) ⊚ (c.grid W t).d F p A =
    (d.grid W t).d F p A ⊚ f t F A :=
  hf.comm (h.wall hp)

theorem comm_mark (hf : Mat W s c d f) (h : W.Test s t F A)
    (hb : W.k.Allows t B) {z} (hz : z ∈ T.H B) :
    f t F (A + B) ⊚ (c.grid W t).mark F B A z =
    (d.grid W t).mark F B A z ⊚ f t F A :=
  hf.comm (h.mark hb hz)


theorem comm_res (hf : Mat W s c d f) (h : W.Test s t F A)
    (hg : W.IsFace (t \ s) G) (hr : G.Refines F) :
    f t G A ⊚ (c.grid W t).res F G A =
    (d.grid W t).res F G A ⊚ f t F A :=
  hf.comm (h.res hg hr)

theorem gridHom (hf : Mat W s c d f) (ht : W.Above s t) :
    (c.grid W t).Hom (W.fresh s t) (d.grid W t) (f t) :=
  hf.hom ht

theorem comm_mul (hf : Mat W s c d f) (h : W.Test s t F A)
    (k : W.At u G B) (hd : Disjoint t u) :
    f (t ∪ u) (F ∪ G) (A + B) ⊚ c.mul W t u F G A B =
    d.mul W t u F G A B ⊚ f t F A * (W.X u G B).id :=
  hf.mul h k hd

theorem ofHom (hc : c.Valid W s) (hd : d.Valid W s)
    (h : ∀ ⦃t⦄, W.Above s t → (c.grid W t).Hom (W.fresh s t) (d.grid W t) (f t))
    (m : ∀ ⦃t u F G A B⦄, W.Test s t F A → W.At u G B → Disjoint t u →
      f (t ∪ u) (F ∪ G) (A + B) ⊚ c.mul W t u F G A B =
      d.mul W t u F G A B ⊚ f t F A * (W.X u G B).id) :
    Mat W s c d f :=
  ⟨⟨fun ht => h ht, fun a b d => m a b d⟩, hc, hd⟩


theorem make (hc : c.Valid W s) (hd : d.Valid W s)
    (on : ∀ ⦃t F A⦄, W.Test s t F A → (f t F A :ₒ c.X W t F A ⟶ d.X W t F A))
    (comm : ∀ ⦃t e⦄, W.TestEdge s t e →
      f t e.tgtF e.tgtA ⊚ (c.grid W t).arrow e =
      (d.grid W t).arrow e ⊚ f t e.srcF e.srcA)
    (mul : ∀ ⦃t u F G A B⦄, W.Test s t F A → W.At u G B → Disjoint t u →
      f (t ∪ u) (F ∪ G) (A + B) ⊚ c.mul W t u F G A B =
      d.mul W t u F G A B ⊚ f t F A * (W.X u G B).id) :
    Mat W s c d f :=
  ofHom hc hd (fun _ ht => ⟨fun x y => on ⟨ht,x,y⟩, fun he => comm ⟨ht,he⟩⟩) mul

theorem congr (hf : Mat W s c d f)
    (e : ∀ ⦃t F A⦄, W.Test s t F A → f t F A = g t F A) : Mat W s c d g := by
  refine ofHom hf.src hf.tgt
    (fun _ ht => (hf.gridHom ht).congr (W.fresh_closed ..) fun _ _ x y => e ⟨ht,x,y⟩) ?_
  intro _ _ _ _ _ _ h k hd
  rw [← e h, ← e (h.split k hd), hf.comm_mul h k hd]


theorem freeze (hf : Mat W s c d f) (h : W.Test s t F A) :
    Mat W t (c.freeze F A) (d.freeze F A) (f.freeze F A) := by
  refine ofHom (hf.src.freeze h) (hf.tgt.freeze h) ?_ ?_
  · intro _ ht
    rw [Carrier.grid_freeze, Carrier.grid_freeze]
    exact (hf.gridHom (h.above.trans ht)).freeze (h.freeze ht)
  · intro _ _ _ _ _ _ g k hd
    rw [Carrier.mul_freeze, Carrier.mul_freeze, Ev.freeze_apply, Ev.freeze_apply,
      ← Finset.union_assoc F, ← add_assoc A, hf.comm_mul (h.trans g) k hd]

theorem shift (hf : Mat W s c d f) (h : W.Valid s A) :
    Mat W s (c.shift A) (d.shift A) (f.shift A) := by
  simpa using hf.freeze (.base hf.src.has h)

theorem mono (hf : Mat W s c d f) (h : W.Above s t) : Mat W t c d f := by
  simpa using hf.freeze (.zero h)

open Arr

theorem comp (hg : Mat W s d q g) (hf : Mat W s c d f) :
    Mat W s c q (fun t F A => g t F A ⊚ f t F A) := by
  refine ofHom hf.src hg.tgt (fun _ ht => (hg.gridHom ht).comp (hf.gridHom ht)) ?_
  intro _ _ _ _ _ _ h k hd
  have a := hf.on h
  have b := hg.on h
  rwₒ [comp_assoc, hf.comm_mul h k hd, ← comp_assoc, hg.comm_mul h k hd,
    comp_assoc, comp_mul_id]


open scoped Typing

theorem neg (hf : Mat W s c d f) : Mat W s c d (fun t F A => -f t F A) := by
  refine ofHom hf.src hf.tgt (fun _ ht => (hf.gridHom ht).neg) ?_
  intro _ _ _ _ _ _ h k hd
  rw [neg_comp, hf.comm_mul h k hd, neg_mul_arr, comp_neg]

theorem add (hf : Mat W s c d f) (hg : Mat W s c d g) :
    Mat W s c d (fun t F A => f t F A + g t F A) := by
  refine ofHom hf.src hf.tgt
    (fun _ ht => (hf.gridHom ht).add (hg.gridHom ht) (W.fresh_closed ..)) ?_
  intro _ _ _ _ _ _ h k hd
  have test := h.split k hd
  rwₒ [add_comp, hf.comm_mul h k hd, hg.comm_mul h k hd, add_mul_arr, comp_add]

theorem sub (hf : Mat W s c d f) (hg : Mat W s c d g) :
    Mat W s c d (fun t F A => f t F A - g t F A) :=
  hf.add hg.neg


variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

theorem id (hc : c.Valid W s) : Mat W s c c (fun t F A => (c.X W t F A).id) := by
  refine ofHom hc hc (fun _ ht => .id (hc.typed ht)) ?_
  intro _ _ _ _ _ _ h k hd
  rw [id_comp (hc.mul_on h k hd).tgt, ← Ob.id_mul, comp_id (hc.mul_on h k hd).src]

theorem zero (hc : c.Valid W s) (hd : d.Valid W s) :
    Mat W s c d (fun t F A => (c.X W t F A).zero (d.X W t F A)) := by
  refine ofHom hc hd (fun _ ht => .zero (hc.typed ht) (hd.typed ht)) ?_
  intro _ _ _ _ _ _ h k disj
  rw [zero_comp, zero_mul_arr, comp_zero, (hc.mul_on h k disj).src,
      (hd.mul_on h k disj).tgt]
  rfl

theorem sum {ι : Type*} {a : Finset ι} {v : ι → Ev C.Arr}
    (hc : c.Valid W s) (hd : d.Valid W s) (hv : ∀ i ∈ a, Mat W s c d (v i)) :
    Mat W s c d (fun t F A => (c.X W t F A).sum (d.X W t F A) a (v · t F A)) := by
  induction a using Finset.induction_on with
  | empty => simpa using zero hc hd
  | @insert i a hi ih =>
    have h := hv i (Finset.mem_insert_self ..)
    refine (h.add (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))).congr ?_
    intro t F A x
    exact (Ob.sum_insert (f := (v · t F A)) hi (h.on x)).symm

theorem sumAll {ι : Type*} [Finite ι] {v : ι → Ev C.Arr}
    (hc : c.Valid W s) (hd : d.Valid W s) (hv : ∀ i, Mat W s c d (v i)) :
    Mat W s c d (fun t F A => (c.X W t F A).sumAll (d.X W t F A) (v · t F A)) := by
  unfold Ob.sumAll
  exact sum hc hd (fun i _ => hv i)

/-! ## Binary sums -/

open Carrier


theorem inl (hc : c.Valid W s) (hd : d.Valid W s) :
    Mat W s c (c ⊞ d) (fun t F A => (c.X W t F A).inl (d.X W t F A)) := by
  refine make hc (hc.plus hd) (by wt) ?_ ?_
  · intro _ _ he
    have a := hc.arrow_on he
    have b := hd.arrow_on he
    rw [arrow_plus, plus_inl a.src b.src, a.tgt, b.tgt]
  · intro _ _ _ _ _ _ h k j
    have a := hc.mul_on h k j
    have b := hd.mul_on h k j
    rw [mul_plus, comp_assoc, Ob.plusMul_inl, plus_inl a.src b.src, a.tgt, b.tgt]

theorem fst (hc : c.Valid W s) (hd : d.Valid W s) :
    Mat W s (c ⊞ d) c (fun t F A => (c.X W t F A).fst (d.X W t F A)) := by
  refine make (hc.plus hd) hc (by wt) ?_ ?_
  · intro _ _ he
    have a := hc.arrow_on he
    have b := hd.arrow_on he
    rw [arrow_plus, fst_plus a.tgt b.tgt, a.src, b.src]
  · intro _ _ _ _ _ _ h k j
    have a := hc.mul_on h k j
    have b := hd.mul_on h k j
    rw [mul_plus, ← comp_assoc, fst_plus a.tgt b.tgt, a.src, b.src,
      comp_assoc, Ob.fst_plusMul]

theorem inr (hc : c.Valid W s) (hd : d.Valid W s) :
    Mat W s d (c ⊞ d) (fun t F A => (c.X W t F A).inr (d.X W t F A)) := by
  refine make hd (hc.plus hd) (by wt) ?_ ?_
  · intro _ _ he
    have a := hc.arrow_on he
    have b := hd.arrow_on he
    rw [arrow_plus, plus_inr a.src b.src, a.tgt, b.tgt]
  · intro _ _ _ _ _ _ h k j
    have a := hc.mul_on h k j
    have b := hd.mul_on h k j
    rw [mul_plus, comp_assoc, Ob.plusMul_inr, plus_inr a.src b.src, a.tgt, b.tgt]

theorem snd (hc : c.Valid W s) (hd : d.Valid W s) :
    Mat W s (c ⊞ d) d (fun t F A => (c.X W t F A).snd (d.X W t F A)) := by
  refine make (hc.plus hd) hd (by wt) ?_ ?_
  · intro _ _ he
    have a := hc.arrow_on he
    have b := hd.arrow_on he
    rw [arrow_plus, snd_plus a.tgt b.tgt, a.src, b.src]
  · intro _ _ _ _ _ _ h k j
    have a := hc.mul_on h k j
    have b := hd.mul_on h k j
    rw [mul_plus, ← comp_assoc, snd_plus a.tgt b.tgt, a.src, b.src,
      comp_assoc, Ob.snd_plusMul]


theorem pair (hf : Mat W s q c f) (hg : Mat W s q d g) :
    Mat W s q (c ⊞ d) (fun t F A => (f t F A).pair (g t F A)) := by
  refine (((inl hf.tgt hg.tgt).comp hf).add ((inr hf.tgt hg.tgt).comp hg)).congr ?_
  intro _ _ _ h
  rw [Arr.pair, (hf.on h).tgt, (hg.on h).tgt]

theorem copair (hf : Mat W s c q f) (hg : Mat W s d q g) :
    Mat W s (c ⊞ d) q (fun t F A => (f t F A).copair (g t F A)) := by
  refine ((hf.comp (fst hf.src hg.src)).add (hg.comp (snd hf.src hg.src))).congr ?_
  intro _ _ _ h
  rw [Arr.copair, (hf.on h).src, (hg.on h).src]

theorem plus {r} (hf : Mat W s c q f) (hg : Mat W s d r g) :
    Mat W s (c ⊞ d) (q ⊞ r) (fun t F A => f t F A ⊞ g t F A) := by
  refine ((hf.comp (fst hf.src hg.src)).pair (hg.comp (snd hf.src hg.src))).congr ?_
  intro _ _ _ h
  rw [plus_eq_pair, (hf.on h).src, (hg.on h).src]


/-! ## Finite stacks -/

theorem inc (hc : c.Valid W s) (i : c.idx) :
    Mat W s (c.lane i).single c (c.inc W i) := by
  refine make (hc.lane i).single hc (by wt) ?_ ?_
  · intro _ _ he
    rw [grid_single]
    exact ((hc.arrow_blockDiag he).inc i).symm
  · intro _ _ _ _ _ _ h k hd
    rw [(hc.lane i).mul_single h k hd]
    exact (hc.mul_inc h k hd i).symm

theorem pr (hc : c.Valid W s) (i : c.idx) :
    Mat W s c (c.lane i).single (c.pr W i) := by
  refine make hc (hc.lane i).single (by wt) ?_ ?_
  · intro _ _ he
    rw [grid_single]
    exact (hc.arrow_blockDiag he).pr i
  · intro _ _ _ _ _ _ h k hd
    rw [(hc.lane i).mul_single h k hd]
    exact hc.pr_mul h k hd i

theorem lift {v : c.idx → Ev C.Arr} (hc : c.Valid W s) (hd : d.Valid W s)
    (hv : ∀ i, Mat W s d (c.lane i).single (v i)) :
    Mat W s d c (fun t F A => (c.stack W t F A).lift (d.X W t F A) (v · t F A)) :=
  sumAll hd hc (fun i => (inc hc i).comp (hv i))

theorem desc {v : c.idx → Ev C.Arr} (hc : c.Valid W s) (hd : d.Valid W s)
    (hv : ∀ i, Mat W s (c.lane i).single d (v i)) :
    Mat W s c d (fun t F A => (c.stack W t F A).desc (d.X W t F A) (v · t F A)) :=
  sumAll hc hd (fun i => (hv i).comp (pr hc i))

theorem mat {v : d.idx → c.idx → Ev C.Arr} (hc : c.Valid W s) (hd : d.Valid W s)
    (hv : ∀ j i, Mat W s (c.lane i).single (d.lane j).single (v j i)) :
    Mat W s c d (fun t F A => (c.stack W t F A).mat (d.stack W t F A)
      (fun j i => v j i t F A)) :=
  lift hd hc (fun j => desc hc (hd.lane j).single (hv j))

theorem diag {ι : Type} [Fintype ι] {l l' : ι → Lane C} {v : ι → Ev C.Arr}
    (hs : W.Has s) (hv : ∀ i, Mat W s (l i).single (l' i).single (v i)) :
    Mat W s (family l) (family l')
      (fun t F A => ((family l).stack W t F A).diag ((family l').stack W t F A)
        (v · t F A)) :=
  let hc := valid_family hs (fun i => valid_single.mp (hv i).src)
  let hd := valid_family hs (fun i => valid_single.mp (hv i).tgt)
  lift hd hc (fun i => (hv i).comp (pr hc i))

/-! ## Changing coefficient -/

theorem coeff {X Y : C.Ob} {a : C.Arr} (h : W.At s F A) (ha : a :ₒ X ⟶ Y) :
    Mat W s (Lane.mk X F A).single (Lane.mk Y F A).single
      (fun t G B => a * (W.X t (F ∪ G) (A + B)).id) := by
  have x : (Lane.mk X F A).Valid W s := Lane.valid_iff.mpr h
  have y : (Lane.mk Y F A).Valid W s := Lane.valid_iff.mpr h
  refine make x.single y.single ?_ ?_ ?_
  · intro _ _ _ _
    exact ha.mul ⟨rfl,rfl⟩
  · intro _ _ he
    have b := W.arrow_on (he.plug h)
    simp only [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA, Grid.Edge.freeze_tgtF,
      Grid.Edge.freeze_tgtA] at b
    simp only [grid_single, Lane.arrow_eq]
    rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]
  · intro _ _ _ _ _ _ g k hd
    have b := W.action.on (h.plug g) k hd
    rw [x.mul_single g k hd, y.mul_single g k hd]
    simp only [Lane.mul_eq]
    rwₒ [← Finset.union_assoc, ← add_assoc, mul_assoc, ← Ob.id_mul,
      ← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]

end Mat
end OAI.NumberTheory.BSD.RADCOM.C05.Post
