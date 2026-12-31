module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellInduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellFacets

/-!
# Cell support and binary cuts
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

variable {a : Apt N} {c e : Cell Plane} {l : Plane} {b : ℝ} {f : Price}

structure Supp (a : Apt N) (c : Cell Plane) (X : d.Name w t) : Prop where
  bound : Bound X
  fence : Fence (Beam a X) c

section
omit [Law d] [Nontrivial N]

lemma Bound.top (hx : Bound X) (a) : Supp a ⊤ X := by
  refine ⟨hx, ∅, ?_, by simp, by simp, .inl (Cell.mem_top _)⟩
  ext
  simp [region]

lemma Bound.support (hx : Bound X)
    (h : ∀ f, (∀ z ∈ c, eval f z ≤ 0) → Beam a X f) :
    Supp a c X := by
  classical
  obtain ⟨s,hs,hn,hg⟩ := c.exists_facets
  refine ⟨hx, s.image (fun i => (i.1,-i.2)), ?_, ?_, ?_, ?_⟩
  · ext z
    rw [SetLike.mem_coe, hs]
    simp only [region, Set.mem_ofPred_eq, Finset.forall_mem_image, eval, ← sub_eq_add_neg,
      sub_neg]
  · simpa only [Finset.forall_mem_image] using hn
  · intro f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    refine h _ fun z hz => ?_
    simpa [eval] using ((hs z).mp hz i hi).le
  · by_cases hc : c.IsCentral
    · left; exact hc
    · right
      obtain ⟨i,hi,hi'⟩ := hg hc
      exact ⟨_, Finset.mem_image_of_mem _ hi, neg_pos.mpr hi'⟩

end

omit [Nontrivial N] in
lemma supp_zero : Supp a c (0 : d.Name w t) :=
  bound_zero.support (fun _ _ => beam_zero)

omit [Nontrivial N] in
lemma Supp.extend (hx : Supp a c X) (h : w ≤ u) : Supp a c (map h X) :=
  ⟨hx.bound.extend h, hx.fence.mono (fun _ hf => hf.extend h)⟩

omit [Law d] [Nontrivial N] in
lemma Supp.inf (hx : Supp a c X) (hy : Supp a e X) : Supp a (c ⊓ e) X :=
  ⟨hx.bound, hx.fence.inter hy.fence⟩

lemma Supp.beam (hx : Supp a c X) (h : ∀ z ∈ c, eval f z ≤ 0) : Beam a X f :=
  hx.bound.beam_of_fence hx.fence h

lemma Supp.mono (hx : Supp a c X) (h : c ≤ e) : Supp a e X :=
  hx.bound.support fun _ hf => hx.beam (fun z hz => hf z (h hz))

lemma Supp.bot (hx : Supp a ⊥ X) : X = 0 :=
  zero_of_fence hx.fence

lemma Supp.disjoint (hx : Supp a c X) (hy : Supp a e X) (h : Disjoint c e) : X = 0 :=
  Supp.bot (h.eq_bot ▸ hx.inf hy)

lemma Supp.add (hx : Supp a c X) (hy : Supp a c Y) : Supp a c (X+Y) :=
  (hx.bound.add hy.bound).support fun _ h => (hx.beam h).add (hy.beam h)

lemma Supp.sub (hx : Supp a c X) (hy : Supp a c Y) : Supp a c (X-Y) :=
  (hx.bound.sub hy.bound).support fun _ h => (hx.beam h).sub (hy.beam h)

lemma Supp.smul (hx : Supp a c X) (z : Cp p) : Supp a c (z • X) :=
  ⟨hx.bound.smul z, hx.fence.mono (fun _ hf => hf.smul z)⟩

lemma Supp.pass (hx : Supp a c X) {s} {Z : d.Name w s}
    (p : Pass a X Z) : Supp a c Z := by
  obtain ⟨r,g⟩ := exists_grade X
  exact ⟨(p _ (hx.bound.vertical a g)).bound, hx.fence.mono (fun _ hf => p.beam hf)⟩

omit [Law d] [Nontrivial N] in
lemma Supp.cut (hx : Supp a c X) (h : c.CanCut l b) (hl : l ≠ 0)
    (r : Beam a X (l,-b)) :
    Supp a (c.cut l b h) X := by
  refine ⟨hx.bound, ?_⟩
  have E : (c.cut l b h : Set Plane) = side (l,-b) ∩ c := by
    ext; simp [eval, and_comm]
  rw [E]
  rcases show b ≠ 0 ∨ (l ≠ 0 ∧ ¬c.IsCentral) from h with B|B
  · exact (Fence.single r hl (neg_ne_zero.mpr B)).inter hx.fence
  · exact hx.fence.cut B.2 r hl

lemma Supp.split (hx : Supp a c X) (h : c.CanCut l b) :
    ∃ Y Z, X = Y+Z ∧ Supp a (c.cut l b h) Y ∧ Supp a (c.cut (-l) (-b) h.neg) Z ∧
      Pass a X Y := by
  by_cases hl : l = 0
  · subst l
    have hn : b ≠ 0 := h.resolve_right (fun g => g.1 rfl)
    rcases hn.lt_or_gt with hb|hb
    · refine ⟨0,X, (zero_add _).symm, supp_zero, hx.mono (fun z hz => ?_), fun _ _ => sec_zero⟩
      exact Cell.mem_cut.mpr ⟨hz, by simpa⟩
    · refine ⟨X,0, (add_zero _).symm, hx.mono (fun z hz => ?_), supp_zero, fun _ g => g⟩
      exact Cell.mem_cut.mpr ⟨hz, by simpa⟩
  have guard : -b = 0 → ∃ k, Beam a X k ∧ k.1 ≠ 0 ∧ 0 < k.2 := by
    intro hb
    obtain ⟨k,n,r,g,-⟩ := hx.fence.guard (h.resolve_left
      (not_not.mpr (neg_eq_zero.mp hb))).2
    exact ⟨k,g,n,r⟩
  obtain ⟨Y,Z,rfl,y,z,p⟩ := hx.bound.split a (f := (l,-b)) hl guard
  exact ⟨Y,Z,rfl, (hx.pass p).cut h hl y,
    (hx.pass p.other).cut _ (neg_ne_zero.mpr hl) z, p⟩

lemma Beam.zero_flat (h : Beam a X (0,b)) (hb : 0 < b) : X = 0 := by
  obtain ⟨r,g⟩ := exists_grade X
  refine eq_zero_of_grade (fun s => ?_)
  rcases le_total s r with hle|hle
  · exact g.mono hle
  have sec := (h.bound.vertical a g).along h
    (div_nonneg (sub_nonneg.mpr hle) hb.le)
  have E : vert t r + ((s-r)/b) • ((0,b) : Price) = vert t s := by
    apply Prod.ext <;> simp [vert, div_mul_cancel₀ _ hb.ne']
  exact (E ▸ sec : Sec a X (vert t s)).grade

lemma supp_half {hb : b ≠ 0} :
    Supp a (Cell.halfCell l b hb) X ↔ Beam a X (l,-b) := by
  constructor
  · intro h
    refine h.beam (fun z hz => ?_)
    simpa [eval] using (Cell.mem_halfCell.mp hz).le
  intro h
  by_cases hl : l = 0
  · subst l
    rcases hb.lt_or_gt with hn|hn
    · rw [h.zero_flat (neg_pos.mpr hn)]
      exact supp_zero
    · exact (h.bound.top a).mono fun z _ => Cell.mem_halfCell.mpr (by simpa)
  refine ⟨h.bound, ?_⟩
  have E : (Cell.halfCell l b hb : Set Plane) = side (l,-b) := by
    ext; simp [eval]
  rw [E]
  exact Fence.single h hl (neg_ne_zero.mpr hb)

lemma Bound.test (hx : Bound X) (a) (c : Cell Plane) {P : d.Name w t → Prop}
    (on : ∀ Y, Supp a c Y → P Y)
    (off : ∀ e, Disjoint c e → ∀ Y, Supp a e Y → P Y)
    (add : ∀ Y Z, Bound Y → Bound Z → P Y → P Z → P (Y+Z)) : P X := by
  refine Cell.induction_from (P := fun e => ∀ Y, Supp a e Y → P Y) le_top on ?_ X (hx.top a)
  intro e _ l b h le ih Y hy
  obtain ⟨Z,W,rfl,z,w,-⟩ := hy.split h
  exact add _ _ z.bound w.bound (ih _ z) (off _ ((Cell.disjoint_cut h).mono_left le) _ w)

structure GoodProj (a : Apt N) (row col : Cell Plane) (g : d.Name w t → d.Name w t) :
    Prop where
  supp {X : d.Name w t} : Supp a row X → Supp a col (g X)
  pass {X : d.Name w t} : Supp a row X → Pass a X (g X)
  add {X Y : d.Name w t} : Supp a row X → Supp a row Y → g (X+Y) = g X + g Y
  eq {X : d.Name w t} : Supp a col X → g X = X

lemma GoodProj.comp {row mid col : Cell Plane} {g h : d.Name w t → d.Name w t}
    (hh : GoodProj a mid col h) (hg : GoodProj a row mid g) (le : col ≤ mid) :
    GoodProj a row col (fun X => h (g X)) where
  supp x := hh.supp (hg.supp x)
  pass x := (hg.pass x).trans (hh.pass (hg.supp x))
  add x y := by rw [hg.add x y, hh.add (hg.supp x) (hg.supp y)]
  eq x := by rw [hg.eq (x.mono le), hh.eq x]

lemma goodProj_cut (a) (h : c.CanCut l b) :
    ∃ g : d.Name w t → d.Name w t, GoodProj a c (c.cut l b h) g := by
  let S := Supp (w := w) (t := t) a c
  let Ls := Supp (w := w) (t := t) a (c.cut l b h)
  let Rs := Supp (w := w) (t := t) a (c.cut (-l) (-b) h.neg)
  have aux (X) (hx : S X) : ∃ Y, Ls Y ∧ Rs (X-Y) ∧ Pass a X Y := by
    obtain ⟨Y,Z,rfl,y,z,p⟩ := hx.split h
    exact ⟨Y,y,by simpa,p⟩
  choose! g gl gr gp using aux
  have eq {X Y} (x : S X) (y : Ls Y) (r : Rs (X-Y)) : g X = Y := by
    refine sub_eq_zero.mp (((gl X x).sub y).disjoint ?_ (Cell.disjoint_cut h))
    rw [show g X - Y = (X - Y) - (X - g X) by abel]
    exact r.sub (gr X x)
  refine ⟨g, fun x => gl _ x, fun x => gp _ x, ?_, ?_⟩
  · intro X Y x y
    refine eq (x.add y) ((gl _ x).add (gl _ y)) ?_
    rw [add_sub_add_comm]
    exact (gr _ x).add (gr _ y)
  · intro X x
    exact eq (x.mono (Cell.cut_le h)) x (by rw [sub_self]; exact supp_zero)

lemma exists_goodProj (a) (col) :
    ∃ g : d.Name w t → d.Name w t, GoodProj a ⊤ col g := by
  refine Cell.induction_from (P := fun row =>
    ∃ g : d.Name w t → d.Name w t, GoodProj a row col g) (d := col) le_top ?_ ?_
  · exact ⟨id, fun x => x, fun _ _ h => h, fun _ _ => rfl, fun _ => rfl⟩
  intro row _ v b h le ih
  obtain ⟨g,hg⟩ := ih
  obtain ⟨f,hf⟩ := goodProj_cut (w := w) (t := t) a h
  exact ⟨_, hg.comp hf le⟩

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
