module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest

/-!
# Space to add a spare axis

To add an axis we shrink the supporting set of the current active
block B to A; choose the spare unary Y disjoint from A; include both
in one block D with support inside B. All these choices are allowed.
This is a Cabin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Plus

variable {α β I : Type}

/-- A joint block, right child on the old axes. -/
structure Foyer (Y : α → AxBlock ℝ Unit) (A : α → AxBlock ℝ I)
    (D : α → AxBlock ℝ (Plus I)) : Prop where
  spare (i) : (Y i).Sub fresh (D i)
  active (i) : (A i).Sub old (D i)
  disjoint (i) : Disjoint (Y i).s (A i).s

structure Cabin (M : ModelPlan) (B : α → AxBlock ℝ I) (Y : α → AxBlock ℝ Unit)
    (A : α → AxBlock ℝ I) (D : α → AxBlock ℝ (Plus I)) : Prop where
  allowsB (i) : M.Allows (B i)
  allowsY (i) : M.Allows (Y i)
  allowsA (i) : M.Allows (A i)
  allowsD (i) : M.Allows (D i)
  foyer : Foyer Y A D
  shrink (i) : (A i).Sub (.refl I) (B i)
  sub (i) : (D i).s ⊆ (B i).s

def Space (M : ModelPlan) (B : α → AxBlock ℝ I) (Y : α → AxBlock ℝ Unit) : Prop :=
  ∃ A D, Cabin M B Y A D

variable {M : ModelPlan} {B A : α → AxBlock ℝ I} {Y Z : α → AxBlock ℝ Unit}
    {D : α → AxBlock ℝ (Plus I)}

lemma Foyer.pull (h : Foyer Y A D) (r : β → α) :
    Foyer (Y ∘ r) (A ∘ r) (D ∘ r) :=
  ⟨fun _ => h.spare _, fun _ => h.active _, fun _ => h.disjoint _⟩

lemma Cabin.pull (h : Cabin M B Y A D) (r : β → α) :
    Cabin M (B ∘ r) (Y ∘ r) (A ∘ r) (D ∘ r) :=
  ⟨fun _ => h.allowsB _, fun _ => h.allowsY _, fun _ => h.allowsA _, fun _ => h.allowsD _,
    h.foyer.pull _, fun _ => h.shrink _, fun _ => h.sub _⟩

lemma Space.pull (h : Space M B Y) (r : β → α) :
    Space M (B ∘ r) (Y ∘ r) :=
  let ⟨_,_,c⟩ := h
  ⟨_,_,c.pull _⟩

lemma Foyer.allows (h : Foyer Y A D) {i} (hY : M.Allows (Y i))
    (hA : M.Allows (A i)) : M.Allows (D i) := by
  have old : ∀ x, (D i).k (Plus.old x) = (A i).k x := (h.active i).eq
  have new : (D i).k Plus.new = (Y i).k () := (h.spare i).eq ()
  constructor
  · intro x; cases x using Plus.cases
    · rw [old]; exact hA.mem _
    · rw [new]; exact hY.mem _
  · intro x; cases x using Plus.cases
    · rw [old]; exact (hA.pool _).trans (h.active i).subset
    · rw [new]; exact (hY.pool _).trans (h.spare i).subset

private def labels {Y : AxBlock ℝ Unit} {A : AxBlock ℝ I}
    (h : Disjoint Y.s A.s) : Plus I ↪ ℝ where
  toFun := Plus.cases A.k (Y.k ())
  inj' := by
    have diff (i) : Y.k () ≠ A.k i :=
      fun e => Set.disjoint_left.mp h (Y.mem _) (e ▸ A.mem _)
    intro x y; cases x using Plus.cases <;> cases y using Plus.cases
    · exact fun e => congrArg _ (A.k.injective e)
    · exact fun e => (diff _ e.symm).elim
    · exact fun e => (diff _ e).elim
    · exact fun _ => rfl

private lemma siblings {s u : α → Set ℝ}
    (y : ∀ i, (Y i).s ⊆ s i)
    (a : ∀ i, (A i).s ⊆ s i)
    (d : ∀ i, Disjoint (Y i).s (A i).s)
    (h : ∀ i, s i ⊆ u i) :
    ∃ K G, Foyer Y A K ∧ Foyer Y A G ∧
      (∀ i, (K i).Sub (.refl _) (G i)) ∧
      (∀ i, (K i).s = s i) ∧ (∀ i, (G i).s = u i) := by
  have mem (i j) : labels (d i) j ∈ s i := by
    cases j using Plus.cases
    · exact a i ((A i).mem _)
    · exact y i ((Y i).mem _)
  exact ⟨fun i => ⟨labels (d i), s i, mem i⟩, fun i => ⟨labels (d i), u i, fun j => h i (mem i j)⟩,
    ⟨fun i => ⟨y i, fun _ => rfl⟩, fun i => ⟨a i, fun _ => rfl⟩, d⟩,
    ⟨fun i => ⟨(y i).trans (h i), fun _ => rfl⟩, fun i => ⟨(a i).trans (h i), fun _ => rfl⟩, d⟩,
    fun i => ⟨h i, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

lemma Space.mk
    (hB : ∀ i, M.Allows (B i)) (hY : ∀ i, M.Allows (Y i)) (hA : ∀ i, M.Allows (A i))
    (y : ∀ i, (Y i).s ⊆ (B i).s)
    (a : ∀ i, (A i).Sub (.refl I) (B i))
    (d : ∀ i, Disjoint (Y i).s (A i).s) :
    Space M B Y := by
  have a' (i) := (a i).subset
  obtain ⟨_,G,_,f,_,_,e⟩ :=
    siblings (s := fun i => (B i).s) y a' d (fun _ => Set.Subset.rfl)
  exact ⟨A,G,hB,hY,hA,fun i => f.allows (hY i) (hA i),f,a,fun i => (e i).subset⟩

lemma cabin_trio (t : ∀ i, M.Trio (B i) (A i) (Y i) (Z i)) :
    ∃ D, Cabin M B Y A D ∧ Space M D Z := by
  obtain ⟨K,D,g,f,hk,e,e'⟩ :=
    siblings (Y:=Y) (A:=A) (s := fun i => (Y i).s ∪ (A i).s) (u := fun i => (B i).s)
      (fun _ => Set.subset_union_left) (fun _ => Set.subset_union_right)
      (fun i => (t i).disjointAY.symm)
      (fun i => Set.union_subset (t i).subY (t i).subA.subset)
  let c : Cabin M B Y A D :=
    ⟨fun i => (t i).allows, fun i => (t i).allowsY, fun i => (t i).allowsA,
      fun i => f.allows (t i).allowsY (t i).allowsA, f,
      fun i => (t i).subA, fun i => (e' i).subset⟩
  refine ⟨D,c,Space.mk c.allowsD (fun i => (t i).allowsZ)
    (fun i => g.allows (t i).allowsY (t i).allowsA)
    (fun i => (t i).subZ.trans (e' i).symm.subset) hk ?_⟩
  intro i
  rw [e i, Set.disjoint_union_right]
  exact ⟨(t i).disjointYZ.symm, (t i).disjointAZ.symm⟩

end BSD.P4.Short

/-!
# Slot fusion

One spare axis is adjoined. The two twists combine, and the cuts
stack (up to permutation); all three slots are regular. The same
applies to readings.
-/

namespace BSD.P4.Short
open P2 Plus Log SharedCat

variable {α I J : Type} {u : α → ℝ}

def knot (x : Tw u Unit) (y : Tw u I) : Tw u (Plus I) :=
  y.extend old + x.extend fresh

@[simp]
lemma knot_heft (d : Ctrl u ℝ) (y : Tw u I) :
    knot (heft u () d) y = hang y d := by simp [knot, hang]

lemma join_knot (p : Ctrl u Pole) (x : Tw u Unit) (y : Tw u I) :
    Twist.joinMap p fresh old x y = knot x y := by
  have miss (i : I) : old i ∉ Set.range fresh := by simp [Set.mem_range]
  rw [Twist.joinMap_apply]
  unfold Twist.boxplus knot
  apply Twist.ext
  · funext k
    cases k using Plus.cases
    · simp [miss]
    · simp
      rw [show (new : Plus I) = fresh () from rfl]
      simp [-fresh_apply]
  · simp [add_comm]

def castCut (e : I ↪ J) : Cut (Tw u I) →+o Cut (Tw u J) :=
  (Twist.inflateMap 0 e).cut

@[simp]
lemma val_castCut (e : I ↪ J) (p : Cut (Tw u I)) : (castCut e p).val = p.val.extend e := rfl

@[simp]
lemma castCut_archMark (e : I ↪ J) (i) (d : Cut (Ctrl u ℝ)) :
    castCut e (archMark i d) = archMark (e i) d := Subtype.ext (extend_heft ..)

def Seamless (ps : List (Cut (Tw u Unit))) (qs : List (Cut (Tw u I)))
    (rs : List (Cut (Tw u (Plus I)))) : Prop :=
  rs.Perm (ps.map (castCut fresh) ++ qs.map (castCut old))

namespace Seamless
variable {ps : List (Cut (Tw u Unit))} {qs : List (Cut (Tw u I))}
    {rs : List (Cut (Tw u (Plus I)))}

lemma arranges (h : Seamless ps qs rs) (x) :
    (Twist.joinMap x fresh old).Arranges ps qs rs :=
  fun _ => List.Perm.mem_iff h

lemma nil : Seamless (u:=u) (I:=I) [] [] [] := List.Perm.refl _

lemma left (h : Seamless ps qs rs) (p) :
    Seamless (p :: ps) qs (castCut fresh p :: rs) :=
  List.Perm.cons _ h

lemma right (h : Seamless ps qs rs) (q) :
    Seamless ps (q :: qs) (castCut old q :: rs) := by
  unfold Seamless at *
  exact (h.cons _).trans List.perm_middle.symm

lemma new (h : Seamless ps qs rs) (d) :
    Seamless (archMark () d :: ps) qs (archMark Plus.new d :: rs) := by
  simpa using h.left (archMark () d)

lemma old (h : Seamless ps qs rs) (i) (d) :
    Seamless ps (archMark i d :: qs) (archMark (Plus.old i) d :: rs) := by
  simpa using h.right (archMark i d)

end Seamless

namespace Net

variable {b : Budget α} {N : Net b}

lemma Pt.cast_pin (i : N.Pt) (e : I ↪ J) (p : Cut (OTb b.bump I)) :
    i.pinCut (castCut e p) = castCut e (i.pinCut p) :=
  Subtype.ext (Twist.reindex_extend ..)

variable {ps : N.Ps Unit} {qs : N.Ps I} {rs : N.Ps (Plus I)}

lemma Pt.seamless (i : N.Pt) (h : Seamless ps qs rs) :
    Seamless (i.see ps).cuts (i.see qs).cuts (i.see rs).cuts := by
  unfold Seamless at *
  simp only [cuts_see]
  simpa only [List.map_append,List.map_map,Function.comp_def,cast_pin] using h.map i.pinCut

namespace Weft

def knot (x : N.Weft Unit) (y : N.Weft I) : N.Weft (Plus I) where
  val i := Short.knot (x i) (y i)
  le e := by
    simp only [Short.knot, Link.turn, Twist.reindex_add, Twist.reindex_extend]
    exact add_le_add ((Twist.extendHom old).monotone' (y.le e))
      ((Twist.extendHom fresh).monotone' (x.le e))

def hang (y : N.Weft I) (d : Ctrl b.bump.u ℝ) : N.Weft (Plus I) :=
  knot (fixed (heft _ () d)) y

@[simp]
lemma knot_val (x : N.Weft Unit) (y : N.Weft I) (i) :
    knot x y i = Short.knot (x i) (y i) := rfl

@[simp]
lemma hang_val (y : N.Weft I) (d : Ctrl b.bump.u ℝ) (i) :
    hang y d i = Short.hang (y i) (Ctrl.reindex i.rr i.lift.lin d) := by
  change Short.knot (Twist.reindex (heft _ () d) i.rr i.lift.lin) _ = _
  simp

end Weft

variable [Fintype I] [LinearOrder I]

structure Fuse (x : N.Weft Unit) (ps : N.Ps Unit) (y : N.Weft I) (qs : N.Ps I)
    (z : N.Weft (Plus I)) (rs : N.Ps (Plus I)) : Prop where
  left : N.Secure ps
  right : N.Secure qs
  joint : N.Secure rs
  degree (i) : z i = knot (x i) (y i)
  cuts : Seamless ps qs rs

variable {V : Set Unit} {W : Set I} {U : Set (Plus I)} {s : Audience N}

def Together (p : Reading s V ps) (q : Reading s W qs) (r : Reading s U rs) : Prop :=
  ∀ i w, Seamless (p.atPt i w).shield.cuts (q.atPt i w).shield.cuts (r.atPt i w).shield.cuts

def Retreat (A B : Walls α I) : Prop := ∀ i, (A i).Sub (.refl I) (B i)

omit [Fintype I] [LinearOrder I] in
lemma Retreat.under {A B : Walls α I} (h : Retreat A B) : Under A B :=
  fun i => (h i).subset

omit [Fintype I] [LinearOrder I] in
lemma Fabric.old_keys (y : N.Fabric I) :
    (y.reaxis (.refl I)).keys ⊆ y.keys := by
  rintro _ ⟨i,h,rfl⟩
  exact h

end Net

namespace Foyer
open Net
variable {A : Walls α I} {Y : Walls α Unit} {D : Walls α (Plus I)}

lemma fork (h : Foyer Y A D) : Fork Y A D :=
  fun i => ⟨(h.spare i).subset, (h.active i).subset, h.disjoint i⟩

end Foyer

end BSD.P4.Short

/-!
# Fusing two cells
-/

namespace BSD.P4.Short.Net
open P2 Log _root_.CategoryTheory CategoryTheory

variable {α I : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

variable {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {v : N.Fabric Unit} {w : N.Fabric I} {o : N.Fabric (Plus I)}

/-- Compatibility of two sets of cells with their stack. -/
structure Splice (d : Foyer Y A D) (hv : Ready C Y v) (hw : Ready C A w)
    (ho : Ready C D o) where
  iso {x ps y qs z rs} (f : Fuse x ps y qs z rs) :
    (tensor d.fork).obj (v.cell R Y x ps) (w.cell R A y qs) ≅ o.cell R D z rs
  square {x ps y qs z rs x' ps' y' qs' z' rs'}
    (f : Fuse x ps y qs z rs) (f' : Fuse x' ps' y' qs' z' rs')
    (l : Ride R Y x ps x' ps') (r : Ride R A y qs y' qs') (j : Ride R D z rs z' rs') :
    (iso f).hom ≫ o.ride j = (tensor d.fork).map (v.ride l) (w.ride r) ≫ (iso f').hom
  bright {s : Audience N} {x ps y qs z rs} (f : Fuse x ps y qs z rs)
    {p : Reading s v.keys ps} {q : Reading s w.keys qs} {r : Reading s o.keys rs}
    (g : Together p q r) :
    ((hv.mural p x).times d.fork (hw.mural q y)).Bright (ho.mural r z) (iso f)

variable {u : N.Fabric I}

structure Widen (d : Retreat A B) (hw : Ready C A w) (hu : Ready C B u)
    (k : u.keys ⊆ w.keys) where
  iso (x) {ps} (f : N.Secure ps) :
    (grow d.under).obj (w.cell R A x ps) ≅ u.cell R B x ps
  square {x y ps qs} (f : N.Secure ps) (g : N.Secure qs)
    (a : Ride R A x ps y qs) (b : Ride R B x ps y qs) :
    (iso x f).hom ≫ u.ride b = (grow d.under).map (w.ride a) ≫ (iso y g).hom
  bright {s : Audience N} (x) {ps} (f : N.Secure ps) (p : Reading s w.keys ps) :
    ((hw.mural p x).grow d.under).Bright (hu.mural (p.mono k) x) (iso x f)

end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
