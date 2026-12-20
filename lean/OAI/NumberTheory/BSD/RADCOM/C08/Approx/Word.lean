module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Route
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Inc
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Finite words of operator positions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical


/-- A primitive position. -/
@[ext]
structure Letter (C : Sheet) [C.Length] where
  color : ℕ
  idx : ℕ
  ob : C.Ob
  pos : 0 < ob.rk

/-- A finite word. No canonical order is needed. -/
structure Word (C : Sheet) [C.Tensor] [C.Length] where
  ls : List (Letter C)
  ob : C.Ob
  nodup : ls.Nodup
  eqn : ls.ten Letter.ob = ob

variable {C : Sheet} [C.Length]

def Letter.move (σ : Equiv.Perm ℕ) (a : Letter C) : Letter C :=
  { a with color := σ a.color }

lemma Letter.inj (σ : Equiv.Perm ℕ) : Function.Injective (move (C := C) σ) := by
  intro a b h
  have i := congrArg idx h
  have o := congrArg ob h
  exact Letter.ext (σ.injective (congrArg color h)) i o

namespace Word
variable [C.Tensor]

def set (w : Word C) : Set (Letter C) := {a | a ∈ w.ls}

lemma fin (w : Word C) : w.set.Finite := List.finite_toSet _

instance : Preorder (Word C) := Preorder.lift set

lemma of_set {s : Set (Letter C)} (h : s.Finite) : ∃ w : Word C, w.set = s := by
  refine ⟨⟨_, _, h.toFinset.nodup_toList, rfl⟩, ?_⟩
  ext; simp [set]

lemma le_iff {v w : Word C} : v ≤ w ↔ v.set ⊆ w.set := Iff.rfl

instance : IsDirectedOrder (Word C) := by
  constructor
  intro a b
  obtain ⟨w,e⟩ := of_set (a.fin.union b.fin)
  refine ⟨w, ?_⟩
  rw [le_iff, le_iff, e]
  exact ⟨Set.subset_union_left, Set.subset_union_right⟩

def nil : Word C := ⟨[],1,List.nodup_nil,rfl⟩

instance : Nonempty (Word C) := ⟨nil⟩

def single (a : Letter C) : Word C := ⟨[a], a.ob, by simp, by simp⟩

def move (σ : Equiv.Perm ℕ) (w : Word C) : Word C :=
  ⟨w.ls.map (Letter.move σ), w.ob, w.nodup.map (Letter.inj _), by
    simpa [List.ten, Function.comp_def, Letter.move] using w.eqn⟩

def join (v w : Word C) (d : Disjoint v.set w.set) : Word C :=
  ⟨v.ls ++ w.ls, v.ob*w.ob,
    List.nodup_append'.mpr ⟨v.nodup, w.nodup, fun _ hx => Set.disjoint_left.mp d hx⟩,
    by rw [List.ten_append, v.eqn, w.eqn]⟩

variable {u v w : Word C}

@[simp] lemma set_join (d : Disjoint v.set w.set) :
    (v.join w d).set = v.set ∪ w.set := Set.ext fun _ => List.mem_append

@[simp] lemma set_single (a : Letter C) : (single a).set = {a} :=
  Set.ext fun _ => List.mem_singleton

@[simp] lemma set_move (σ) (v : Word C) : (move σ v).set = Letter.move σ '' v.set :=
  Set.ext fun _ => List.mem_map

lemma move_le (σ) (h : v ≤ w) : move σ v ≤ move σ w := by
  rw [le_iff, set_move, set_move]; exact Set.image_mono (le_iff.mp h)

lemma left_le (d : Disjoint v.set w.set) : v ≤ v.join w d := by
  rw [le_iff, set_join]; exact Set.subset_union_left

lemma right_le (d : Disjoint v.set w.set) : w ≤ v.join w d := by
  rw [le_iff, set_join]; exact Set.subset_union_right

def colors (w : Word C) := Letter.color '' w.set

lemma colors_join (d : Disjoint v.set w.set) : (v.join w d).colors = v.colors ∪ w.colors := by
  rw [colors, set_join, Set.image_union]; rfl

lemma colors_move (σ) (w : Word C) : (move σ w).colors = σ '' w.colors := by
  rw [colors, colors, set_move, Set.image_image, Set.image_image]; rfl

lemma disjoint_colors (h : Disjoint v.colors w.colors) : Disjoint v.set w.set :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

lemma fresh (w : Word C) (X : C.Ob) (pos : 0 < X.rk) (i : ℕ) :
    ∃ n, (⟨i,n,X,pos⟩ : Letter C) ∉ w.set := by
  obtain ⟨n,h⟩ := (w.fin.image Letter.idx).exists_notMem
  exact ⟨n, fun hx => h ⟨_, hx, rfl⟩⟩

abbrev path (v w : Word C) := Route Letter.ob v.ls w.ls

lemma path_on {a} (h : path v w a) : a :ₒ v.ob ⟶ w.ob := by
  rw [← v.eqn, ← w.eqn]; exact h.on

lemma path_id (v : Word C) : path v v v.ob.id := by
  rw [← v.eqn]; exact Route.id _

variable [C.Rectangle]

lemma pos [C.ProductLength] (w : Word C) : 0 < w.ob.rk := by
  rw [← w.eqn]
  induction w.ls with
  | nil => rw [List.ten_nil, rk_one]; exact one_pos
  | cons a _ ih => rw [List.ten_cons, rk_mul]; exact mul_pos a.pos ih

open Slot

/-- Coherent placements. -/
def Placed (v w : Word C) (s : Slot v.ob w.ob) : Prop :=
  ∃ (z : Word C) (a : C.Arr) (_ : Route Letter.ob (v.ls ++ z.ls) w.ls a)
    (h : a :ₒ v.ob * z.ob ⟶ w.ob) (i : a.Iso),
      s = byFactor z.ob a h i

lemma exists_placed (h : v ≤ w) : ∃ s, Placed v w s := by
  obtain ⟨z,e⟩ := of_set (w.fin.sdiff (t := v.set))
  have d : Disjoint v.set z.set := by rw [e]; exact Set.disjoint_sdiff_right
  have k : (v.join z d).set = w.set := by rw [set_join, e]; exact Set.union_sdiff_cancel (le_iff.mp h)
  obtain ⟨a,r⟩ := Route.exists_of_perm Letter.ob ((List.perm_ext_iff_of_nodup
    (v.join z d).nodup w.nodup).mpr (Set.ext_iff.mp k))
  exact ⟨_, z, a, r, path_on r, r.iso, rfl⟩

def embed (h : v ≤ w) : Slot v.ob w.ob := (exists_placed h).choose

lemma placed_embed (h : v ≤ w) : Placed v w (embed h) := (exists_placed h).choose_spec

lemma Placed.eq {s} (p : Placed v w s) (h : v ≤ w) : embed h = s := by
  obtain ⟨y,b,q,hb,ib,rfl⟩ := p
  obtain ⟨z,a,r,ha,ia,e⟩ := placed_embed h
  have perm : y.ls.Perm z.ls := (List.perm_append_left_iff _).mp (q.perm.trans r.perm.symm)
  obtain ⟨c,t⟩ := Route.exists_of_perm Letter.ob perm
  rw [e, byFactor_change ha ia (path_on t) t.iso]
  exact byFactor_congr rfl ((r.comp ((path_id v).mul t)).unique q (q.perm.symm.nodup w.nodup))

lemma embed_trans (h : u ≤ v) (k : v ≤ w) :
    embed (h.trans k) = (embed k).comp (embed h) := by
  apply Placed.eq
  obtain ⟨y,a,r,ha,ia,e⟩ := placed_embed h
  obtain ⟨z,b,t,hb,ib,f⟩ := placed_embed k
  have p := t.comp (r.mul (path_id z))
  rw [List.append_assoc] at p
  have d : Disjoint y.set z.set :=
    Set.disjoint_left.mpr fun _ hy =>
      (List.nodup_append'.mp (List.nodup_append'.mp (p.perm.symm.nodup w.nodup)).2.1).2.2 hy
  rw [e, f, byFactor_comp]
  exact ⟨y.join z d, _, p, _, _, rfl⟩

lemma embed_path {a} (h : v ≤ w) (r : path v w a) :
    embed h = ofIso a (path_on r) r.iso := by
  have ha := path_on r
  refine Placed.eq ⟨nil, a, ?_, show a :ₒ v.ob * 1 ⟶ w.ob by wt, r.iso, ?_⟩ _
  · rw [show nil.ls = ([] : List (Letter C)) from rfl, List.append_nil]; exact r
  · exact (byFactor_one ..).symm

lemma embed_refl (v : Word C) : embed (le_refl v) = ofEq rfl :=
  embed_path _ (path_id v)

lemma embed_first (d : Disjoint v.set w.set) :
    embed (left_le d) = right v.ob w.ob :=
  Placed.eq ⟨w, _, path_id (v.join w d), path_on (path_id _), (path_id _).iso,
    (ofEq_refl_comp _).symm⟩ _

omit [C.Rectangle] in
lemma path_swap (d : Disjoint v.set w.set) :
    path (v.join w d) (w.join v d.symm) (v.ob.swap w.ob) := by
  rw [← v.eqn, ← w.eqn]; exact Route.swap ..

lemma embed_second (d : Disjoint v.set w.set) :
    embed (right_le d) = left v.ob w.ob :=
  Placed.eq ⟨v, _, path_swap d.symm, _, _, rfl⟩ _

lemma embed_move (σ) (h : v ≤ w) :
    embed (move_le σ h) = embed h := by
  apply Placed.eq
  obtain ⟨z,a,r,ha,ia,e⟩ := placed_embed h
  refine ⟨move σ z, a, ?_, ha, ia, e⟩
  simpa [move] using (r.map (Z := Letter.ob) (e := Letter.move σ))

end Word
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
