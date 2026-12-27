module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Runs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Word

/-!
# Sailing path estimates

A family of ponds (with removal labels preselected if needed) *sails* if it
has quantitative two-parameter estimates for all controlled steps.
We deduce the corresponding Ticks (or Runs) estimates on expressions,
including Rope expressions at any fixed configuration, in short and long
geometries alike, given a quality bridge.

This is phrased abstractly via DRuns, so it applies to PM and static paths.
See Word for the underlying estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Paired

variable {I : Type} {u v : I → ℝ} {n : I → ℤ}

lemma nat_cost (hn : Poly u (fun i => n i)) : Poly u (fun i => (n i).toNat) :=
  hn.of_le fun i => by
    rw [Nat.abs_cast]
    exact_mod_cast (show ((n i).toNat : ℤ) ≤ |n i| by rw [abs_eq_max_neg]; omega)

lemma dst_cost (hn : Poly u (fun i => n i)) (t : I → Tag) :
    Poly u (fun i => ((t i).dst (n i) : ℤ)) :=
  (hn.abs.add (.const u 2)).of_le' fun i => by
    exact_mod_cast (show |(t i).dst (n i)| ≤ |n i| + 2 by
      cases t i <;> simp only [Tag.dst, abs_eq_max_neg] <;> omega)

lemma control_cell {P : I → Config} {k : I → ℕ}
    (hw : P3.Stars.Window.Control v (fun i => (P i).window (k i)))
    (hn : Poly u (fun i => n i)) (x : ∀ i, Center (n i)) :
    Slice.Test.Control u v (fun i => (P i).cell (k i) (n i) (x i)) := by
  apply Slice.Test.Control.of_leaf
  · simpa [Config.cell] using nat_cost hn
  · exact hw.comp Sigma.fst

end BSD.P4.Rope

namespace BSD.P4.Pond

open Slice P3.Stars
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

variable {C : Type*} [Category* C]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [IsTopCat C]
    {O : Type*} {M : MatSystem C O} [M.Law]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R] [RunTag R]

variable {I J ι : Type} [DecidableEq ι]

section

variable {p : I → Aster ι Unit → Prop} {N : I → Type}
    {W : ∀ i, N i → Window}

omit [IsTopCat C] in
/-- Step estimates, with padding of upper delays. The labels of this pond
should all be affordable at these parameters. -/
structure Sails (S : WSys.{0} C R) (u v : I → ℝ)
    (X : ∀ i, Pond (p i) (W i) M.Cat) : Prop where
  edge {J : Type} (t : J → I) {a b : ∀ j, Test (p (t j))}
    (e : ∀ j, Step (p (t j)) (W (t j)) (a j) (b j)) :
    Test.Control (u ∘ t) (v ∘ t) a → Test.Control (u ∘ t) (v ∘ t) b →
    (∀ j, (e j).Simple) →
    DRuns S (u ∘ t) (v ∘ t) (fun j => (e j).lo) (fun j => (e j).upper)
      (fun j => ((X (t j)).step (e j)).mat)

variable {S : WSys.{0} C R} {u v : I → ℝ} {X : ∀ i, Pond (p i) (W i) M.Cat}
    {a b : ∀ i, Test (p i)}

section
omit [IsTopCat C]

lemma Sails.reindex (h : Sails S u v X) (t : J → I) :
    Sails S (u ∘ t) (v ∘ t) (fun j => X (t j)) where
  edge s _ _ := h.edge (t ∘ s)

lemma Sails.step (h : Sails S u v X) (e : ∀ i, Step (p i) (W i) (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple) :
    DRuns S u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => ((X i).step (e i)).mat) :=
  h.edge id e ha hb hs

lemma Sails.format (h : Sails S u v X) (ha : Test.Control u v a) :
    Format u (fun i => ((X i).obj (a i)).seq.toShape) :=
  (h.step (a := a) (fun _ => .arr le_rfl) ha ha
    (fun _ => Step.simple_arr _)).source

lemma Sails.relabel (h : Sails S u v X)
    {N' : I → Type} (s : ∀ i, N' i → N i) :
    Sails S u v (fun i => (X i).relabel (s i)) where
  edge t _ _ e ha hb he :=
    (h.edge t (fun j => (e j).relabel (s (t j))) ha hb
      (fun j => (Step.relabel_simple ..).mpr (he j))).congr (fun j => by
        rw [relabel_step])

end

lemma Sails.route [S.Law] (h : Sails S u v X)
    {d D : I → ℝ} {g : ∀ i, Expr (Step (p i) (W i)) (a i) (b i)}
    (r : Route u v d D g) :
    DRuns S u v d D (fun i => ((g i).eval (X i).val).mat) := by
  obtain ⟨_,_,hl,hc,hg⟩ := r.bounds
  refine DRuns.expr (fun i => (X i).val) (fun _ => Step.lo) (fun _ => Step.upper)
    g hl hc r.low r.high r.le hg
    (DRuns.id (h.format r.source)) (h.format r.target) ?_
  intro J t x y e he
  obtain ⟨hx,hy,hs⟩ := r.edge _ t e he
  exact h.edge t e hx hy hs

end

variable {S : WSys.{0} C R} [S.Law] {u v : I → ℝ}
    {p : Aster ι Unit → Prop} {N : Type} {W : N → Window}
    {P : Rope.Config} {r : Renaming (Rope.short P) p} {B : Rope.Bridge P r W}
    {X : I → Pond p W M.Cat}

lemma Sails.bridge_step (h : Sails S u v X) (hv : Poly u v)
    (hB : B.Quality) {a b : I → Rope.Test P}
    (e : ∀ i, Rope.Step P (a i) (b i))
    (hs : ∀ i, (e i).Simple)
    {s : Set Window} (fs : s.Finite)
    (ha : ∀ i, (a i).ColoredBy s) (hb : ∀ i, (b i).ColoredBy s)
    {n : I → ℕ} (hn : Poly u (fun i => n i))
    (na : ∀ i, (a i).face.card ≤ n i) (nb : ∀ i, (b i).face.card ≤ n i) :
    DRuns S u v (fun i => (e i).lo) (fun i => (e i).upper)
      (fun i => ((B.sys (X i)).step (e i)).mat) := by
  obtain ⟨s',fs',hB'⟩ := hB s fs
  have hw (i) := hB'.passage (e i) (hs i) (ha i) (hb i) (na i) (nb i)
  have hb' : Test.Control u v b := .of_colored fs hb hn nb
  obtain ⟨lower,_,upper⟩ := Rope.Step.lin_range e hb'
  simp only [B.step]
  have hn' : Poly u (fun i => (n i + 1 : ℕ)) := by simpa using hn.add (.const u 1)
  have ha' : Test.Control u v a := .of_colored fs ha hn na
  refine (DRuns.word (fun i => (X i).val) (fun _ => Step.lo) (fun _ => Step.upper)
    (fun i => B.word (e i)) ?_ (lower.neg.max (.const v 0))
    (fun i => (hw i).bounds.neg)
    (DRuns.id (h.format (ha'.rename (fun _ => r)))) ?_).widen
    (lower.poly.mono hv) (upper.poly.mono hv)
    (fun i => (hw i).bounds.lo) (fun i => (hw i).bounds.hi)
  · exact (Poly.const u 4).of_le' fun i => by
      rw [Nat.abs_cast]; exact_mod_cast (hw i).bounds.length
  · intro J t _ _ e' he
    exact h.edge t e'
      (.of_colored fs' (fun j => ((hw _).windows.edge (he j)).1) (hn'.comp t)
        (fun j => ((hw _).card.edge (he j)).1))
      (.of_colored fs' (fun j => ((hw _).windows.edge (he j)).2) (hn'.comp t)
        (fun j => ((hw _).card.edge (he j)).2))
      (fun j => (hw _).simple.edge (he j))

lemma Sails.goodExpr (h : Sails S u v X) (hv : Poly u v)
    (hB : B.Quality) {a b : I → Rope.Test P}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    {s : Set Window} (fs : s.Finite)
    {l n : I → ℕ} (hl : Poly u (fun i => l i)) (hn : Poly u (fun i => n i))
    {k : ℕ} {d D : ℝ} (hd : d ≤ D) (hD : 0 ≤ D)
    {g : ∀ i, Expr (Rope.Step P) (a i) (b i)}
    (hg : ∀ i, Rope.GoodExpr s (l i) (n i) k d D (g i)) :
    DRuns S u v (fun _ => d) (fun _ => D+(D+4.1*k)/4)
      (fun i => ((B.sys (X i)).eval (g i)).mat) := by
  refine DRuns.expr (fun i => (B.sys (X i)).val)
    (fun _ => Rope.Step.lo) (fun _ => Rope.Step.upper) g hl (.const v k)
    (.const u d) (.const ..)
    (fun _ => hd.trans (le_add_of_nonneg_right (by positivity)))
    (fun i => (hg i).bounds)
    (DRuns.id (h.format (ha.rename (fun _ => r))))
    (h.format (hb.rename (fun _ => r))) ?_
  intro J t _ _ e he
  choose w hw hu using he
  have hh (j) := (hg _).all (w j) (hw j)
  refine (h.reindex t).bridge_step (hv.comp t) hB e
    (fun j => (hh j).simple.edge (hu j)) fs
    (fun j => ((hh j).windows.edge (hu j)).1)
    (fun j => ((hh j).windows.edge (hu j)).2)
    (hn.comp t) ?_ ?_
  · intro j; simpa using Finset.card_le_card ((hh j).vertices.edge (hu j)).1
  · intro j; simpa using Finset.card_le_card ((hh j).vertices.edge (hu j)).2

variable {n : I → ℤ} {s : Rope.Script P}

/-- All four blocks, for fixed configuration and varying lane. -/
lemma Sails.delta (h : Sails S u v X) (hv : Poly u v)
    (hB : B.Quality) (hs : s.Quality)
    (hn : Poly u (fun i => n i)) (t : I → P3.Paired.Tag)
    (x : ∀ i, Rope.Center (n i)) (y : ∀ i, Rope.Center ((t i).dst (n i))) :
    DRuns S u v (fun _ => 5) (fun _ => 10*P.T)
      (fun i => ((B.sys (X i)).run (s.delta (t i) (n i)) (x i) (y i)).mat) := by
  obtain ⟨_,c,hf,hs⟩ := hs 0
  have ha := Rope.control_cell (.const v (P.window 0)) hn x
  have hb := Rope.control_cell (.const v (P.window 0)) (Rope.dst_cost hn t) y
  have hn' : Poly u (fun i => ((n i).toNat + 2 : ℕ)) := by
    simpa using (Rope.nat_cost hn).add (.const u 2)
  refine (h.goodExpr hv hB ha hb hf ?_ hn' ?_ ?_
    (fun i => hs.delta (t i) (n i) (x i) (y i))).widen (.const ..) (.const ..) ?_ ?_
  · simpa using hn'.pow c
  all_goals try intro
  all_goals push_cast; linarith [P.min_le,P.le_max]

end BSD.P4.Pond

end OAI.NumberTheory.BirchSwinnertonDyer
