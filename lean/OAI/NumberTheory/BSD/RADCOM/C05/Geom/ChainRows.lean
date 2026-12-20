module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central
public import Mathlib.Data.Sigma.Order

/-!
# Lexicographic refinement and row description
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L] (c : FChain L)

namespace Refine
variable {c} {d : FChain L} (r : Refine c d)

/-- Description of a refinement by chains per layer of the original.
Each row step `j` is a child index `idx i j`, with endpoints identified
in the original lattice.

This interface works uniformly for:
* a given refinement (`r.rowsFiber`),
* a given family of chains (`c.rowsLex`). -/
structure Rows (g : ∀ i, FChain (c.Layer i)) where
  idx : ∀ i, (g i).ι → d.ι
  mono i : StrictMono (idx i)
  parent i j : r.parent (idx i j) = i
  onto (u : d.ι) : ∃ j, idx (r.parent u) j = u
  lo i j : d.lo (idx i j) = (g i).lo j
  hi i j : d.hi (idx i j) = (g i).hi j

theorem lo_mem (i) (u : d.ι) (h : r.parent u = i) :
    d.lo u ∈ Set.Icc (c.lo i) (c.hi i) := by
  subst i; exact ⟨r.lo_le _, (d.le u).trans (r.le_hi u)⟩

theorem hi_mem (i) (u : d.ι) (h : r.parent u = i) :
    d.hi u ∈ Set.Icc (c.lo i) (c.hi i) := by
  subst i; exact ⟨(r.lo_le u).trans (d.le u), r.le_hi u⟩

/-- The fiber chain of a refinement. -/
def fiber (i) : FChain (c.Layer i) where
  ι := {u // r.parent u = i}
  lo u := ⟨d.lo u.1, r.lo_mem _ _ u.2⟩
  hi u := ⟨d.hi u.1, r.hi_mem _ _ u.2⟩
  le u := d.le u.1
  disjoint h := d.disjoint h
  telesc f := by
    let φ u := f (layerCut (c.lo i) (c.hi i) u)
    have e (u : c.Layer i) : φ u.val = f u := congrArg f (layerCut_self ..)
    rw [← e ⊤, ← e ⊥]
    rw [Set.Icc.coe_top, Set.Icc.coe_bot, ← r.telesc i φ]
    rw [Finset.sum_subtype _ (p := fun u => r.parent u = i) (by simp)]
    exact Finset.sum_congr rfl fun u _ =>
      congrArg₂ (· - ·) (e _).symm (e _).symm

def rowsFiber : r.Rows r.fiber where
  idx _ j := j.1
  mono _ _ _ h := h
  parent _ j := j.2
  onto u := ⟨⟨u,rfl⟩,rfl⟩
  lo _ _ := rfl
  hi _ _ := rfl

end Refine

section
variable (g : ∀ i, FChain (c.Layer i))

/-- Chain assembled from refining each interval; steps indexed lexicographically. -/
def lex : FChain L where
  ι := Lex (Σ i, (g i).ι)
  lo u := (g (ofLex u).1).lo (ofLex u).2
  hi u := (g (ofLex u).1).hi (ofLex u).2
  le u := (g (ofLex u).1).le (ofLex u).2
  disjoint h := by
    cases h with
    | left a b h =>
      exact ((g _).hi a).2.2.trans ((c.disjoint h).trans ((g _).lo b).2.1)
    | right a b h => exact (g _).disjoint h
  telesc f := by
    rw [← Equiv.sum_comp toLex, Fintype.sum_sigma, ← c.telesc f]
    exact Finset.sum_congr rfl fun i _ => (g i).telesc (fun U => f U.1)

/-- The assembled refinement. -/
def lexRefine : Refine c (c.lex g) :=
  .of (fun u => (ofLex u).1)
    (fun _ _ h => by cases h with
      | left _ _ l => exact l.le
      | right => exact le_rfl)
    (fun _ => ((g _).lo _).2.1)
    (fun _ => ((g _).hi _).2.2)

def rowsLex : (c.lexRefine g).Rows g where
  idx i j := toLex ⟨i,j⟩
  mono _ _ _ h := Sigma.Lex.right _ _ h
  parent _ _ := rfl
  onto u := ⟨(ofLex u).2,rfl⟩
  lo _ _ := rfl
  hi _ _ := rfl

end

namespace Refine.Rows

variable {c} {d : FChain L} {r : Refine c d} {g : ∀ i, FChain (c.Layer i)} (w : r.Rows g)

theorem onto' {u : d.ι} {i} (h : r.parent u = i) : ∃ j, w.idx i j = u := by
  subst i; exact w.onto _

@[elab_as_elim] theorem cases {P : d.ι → Prop} (u : d.ι)
    (row : ∀ i j, P (w.idx i j)) : P u := by
  obtain ⟨j,h⟩ := w.onto u
  rw [← h]
  exact row _ _

def equiv : (Σ i, (g i).ι) ≃ d.ι :=
  Equiv.ofBijective (fun a => w.idx a.1 a.2) <| by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ (e : w.idx i j = w.idx k l)
      obtain rfl : i = k := by rw [← w.parent i j, e, w.parent]
      exact congrArg (Sigma.mk i) ((w.mono i).injective e)
    · exact fun u => (w.onto u).imp' (fun j => ⟨_,j⟩) (fun _ => id)

theorem sum {A : Type*} [AddCommMonoid A] (f : d.ι → A) :
    ∑ u, f u = ∑ i, ∑ j, f (w.idx i j) :=
  (w.equiv.sum_comp f).symm.trans (Fintype.sum_sigma _)

theorem sum_row {A : Type*} [AddCommMonoid A] (i) (f : d.ι → A) :
    ∑ u with r.parent u = i, f u = ∑ j, f (w.idx i j) := by
  rw [Finset.sum_filter, w.sum]
  simp [w.parent]

theorem mass (i j) : d.mass (w.idx i j) = (g i).mass j := by
  unfold FChain.mass
  rw [w.hi, w.lo, len_Icc, len_Icc, sub_sub_sub_cancel_right]

include w in
theorem strict : d.Strict ↔ ∀ i, (g i).Strict := by
  constructor
  · intro h i j
    have h := h (w.idx i j)
    rw [w.lo, w.hi] at h
    exact h
  · intro h u
    cases u using w.cases with
    | row i j =>
      rw [w.lo, w.hi]
      exact h i j

include w in
theorem edge (i) {U} (h : (g i).Edge U) : d.Edge U.val := by
  rcases h with rfl|⟨j,rfl⟩
  · exact r.edge (c.edge_lo i)
  · rw [← w.hi]; exact d.edge_hi _

include w in
theorem edge_cases {P : L → Prop} {U} (h : d.Edge U) (bot : P ⊥)
    (row : ∀ i u, (g i).Edge u → P u.val) : P U := by
  rcases h with rfl|⟨j,rfl⟩
  · exact bot
  · cases j using w.cases with
    | row i j => rw [w.hi]; exact row _ _ ((g i).edge_hi _)

/-- Identify the interval at a row step. -/
def layer (i j) : RIso (d.Layer (w.idx i j)) ((g i).Layer j) where
  toOrderIso := {
    toFun x :=
      have lo : ((g i).lo j : L) ≤ x := (w.lo i j).ge.trans x.2.1
      have hi : (x : L) ≤ (g i).hi j := x.2.2.trans (w.hi i j).le
      ⟨⟨x, ((g i).lo j).2.1.trans lo, hi.trans ((g i).hi j).2.2⟩,lo,hi⟩
    invFun y :=
      have lo : ((g i).lo j : L) ≤ y.1 := y.2.1
      have hi : (y.1 : L) ≤ (g i).hi j := y.2.2
      ⟨y.1, (w.lo i j).le.trans lo, hi.trans (w.hi i j).ge⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl
  }
  len_eq x :=
    (sub_sub_sub_cancel_right ..).trans
      (congrArg (fun z : L => len x.val - len z) (w.lo i j).symm)

theorem layer_val (i j x) : (w.layer i j x).val.val = x.val := rfl

theorem layer_symm_val (i j y) : ((w.layer i j).symm y).val = y.val.val := rfl

/-- Reassociate the product of graded pieces. -/
def split (U : d.Gr) : RProd (fun i => (g i).Gr) :=
  WProd.mk fun i => WProd.mk fun j => w.layer i j (U (w.idx i j))

theorem split_le_iff (U V : d.Gr) : w.split U ≤ w.split V ↔ U ≤ V :=
  ⟨fun h u => w.cases (P := fun u => U u ≤ V u) u (fun i j => h i j), fun h _ _ => h _⟩

theorem split_bijective : Function.Bijective w.split := by
  constructor
  · exact fun _ _ h => le_antisymm ((w.split_le_iff ..).mp h.le) ((w.split_le_iff ..).mp h.ge)
  · intro U
    let v (a : Σ i, (g i).ι) : d.Layer (w.equiv a) := (w.layer a.1 a.2).symm (U a.1 a.2)
    let V : d.Gr := WProd.mk (w.equiv.piCongrLeft d.Layer v)
    refine ⟨V,WProd.ext fun i => WProd.ext fun j => ?_⟩
    have h : V (w.idx i j) = (w.layer i j).symm (U i j) :=
      w.equiv.piCongrLeft_apply_apply d.Layer v ⟨i,j⟩
    exact (congrArg (w.layer i j) h).trans ((w.layer i j).apply_symm_apply _)

theorem split_apply (U : d.Gr) (i j) : w.split U i j = w.layer i j (U (w.idx i j)) := rfl

theorem len_split (U : d.Gr) : len (w.split U) = len U := by
  rw [RProd.len_eq, RProd.len_eq U, w.sum (fun j => len (U j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RProd.len_eq]
  exact Finset.sum_congr rfl fun j _ => (w.layer i j).len_eq _

def iso : RIso d.Gr (RProd (fun i => (g i).Gr)) where
  toOrderIso := {
    toEquiv := Equiv.ofBijective w.split w.split_bijective
    map_rel_iff' := w.split_le_iff _ _
  }
  len_eq := w.len_split

theorem iso_apply (U : d.Gr) (i j) : w.iso U i j = w.layer i j (U (w.idx i j)) := rfl

theorem iso_val (U : d.Gr) (i j) : (w.iso U i j).val.val = (U (w.idx i j)).val := rfl

theorem iso_tr (U : c.Gr) (i) : w.iso (r.tr U) i = (g i).grade (U i) := by
  refine WProd.ext fun j => Subtype.ext (Subtype.ext ?_)
  rw [iso_val]
  change d.lo _ ⊔ d.hi _ ⊓ (U (r.parent (w.idx i j))).val =
    ((g i).lo j).val ⊔ ((g i).hi j).val ⊓ (U i).val
  rw [w.lo, w.hi, w.parent]

theorem iso_grOn_iff (D : Set L) (U : d.Gr) :
    U ∈ d.grOn D ↔ ∀ i, w.iso U i ∈ (g i).grOn {v | v.val ∈ D} :=
  ⟨fun h i j => h (w.idx i j), fun h u => w.cases u (fun i j => h i j)⟩

/-- Iterated grading representation. -/
def iter (x : F d.Gr) : F (RProd fun i => (g i).Gr) :=
  pushF w.iso x

theorem cut_iter (x t) : cut (w.iter x) t = w.iso (cut x t) :=
  w.iso.toPush.cut_pushF ..

open OAI.NumberTheory.ShaFiniteness.WProd (get)

theorem get_get_iter (x i j) :
    get (get (w.iter x) i) j = pushF (w.layer i j) (get x (w.idx i j)) := by
  refine cut_ext fun t => ?_
  rw [WProd.cut_get, WProd.cut_get, cut_iter,
      (w.layer i j).toPush.cut_pushF, WProd.cut_get]
  rfl

theorem get_iter_trF (x : F c.Gr) (i) :
    get (w.iter (r.trF x)) i = (g i).gradeF (get x i) := by
  refine cut_ext fun t => ?_
  rw [WProd.cut_get, cut_iter, r.cut_trF, cut_gradeF, WProd.cut_get]
  exact w.iso_tr ..

theorem get_iter_center (s : d.ι → ℝ) (i) :
    get (w.iter (d.center s)) i = (g i).center (s ∘ w.idx i) := by
  refine WProd.get_ext fun j => ?_
  rw [get_get_iter, center, center, WProd.get_central, WProd.get_central,
      (w.layer i j).toPush.pushF_anchor, Function.comp_apply]

theorem isometry_iter : Isometry w.iter := w.iso.isometry_pushF

theorem surjective_iter : Function.Surjective w.iter :=
  fun x => ⟨_, w.iso.pushF_symm_pushF x⟩

theorem len_iter (x) : len (w.iter x) = len x :=
  (w.iso.embed.toGrade.len_pushF x).trans (one_mul _)

theorem pair_iter (x y) : pair (w.iter x) (w.iter y) = pair x y :=
  (w.iso.embed.pair_pushF x y).trans (one_mul _)

theorem simple_iter (x) : Simple (w.iter x) ↔ Simple x := by
  refine ⟨fun h => ?_, fun h => h.pushF w.iso.toPush⟩
  rw [← w.iso.symm_pushF_pushF x]
  exact h.pushF w.iso.symm.toPush

theorem simpleOn_get_iter_iff (D : Set L) (x : F d.Gr) :
    (∀ i, SimpleOn ((g i).grOn {u | u.val ∈ D}) (get (w.iter x) i)) ↔
    SimpleOn (d.grOn D) x := by
  rw [← WProd.simpleOn_get_iff]
  refine ⟨fun h => ⟨(w.simple_iter _).mp h.simple, fun t => ?_⟩,
    fun h => ⟨(w.simple_iter _).mpr h.simple, fun t => ?_⟩⟩
  · rw [w.iso_grOn_iff, ← w.cut_iter]; exact h.mem t
  · rw [cut_iter]; exact (w.iso_grOn_iff ..).mp (h.mem t)

end Refine.Rows
end OAI.NumberTheory.BSD.RADCOM.FChain
