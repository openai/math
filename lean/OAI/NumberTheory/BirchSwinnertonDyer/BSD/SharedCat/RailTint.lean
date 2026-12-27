module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailDiff

/-!
# Kernel contractions for zigzags

Through-degree, coloring-compatible contraction of a transition from a rail
to another, assuming source piece and overlap contractions. As input one
produces individual solutions for the difference map with values in the
target rail, with prescribed step at each overlap in turn.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C] {B : Type*} {T : B → C}
variable {I : Type*} [Preorder I]

namespace Rail

variable {n : ℕ}

section solution

variable (r : Rail n C) (x : ∀ i, Color T (r.piece i))
variable {S : C} (c : Color T S)

/-- Solve the difference problem for step value `g` at overlap `l`. -/
def Solve (l : Fin n) (g : S ⟶ r.overlap l) : Prop :=
  ∃ f : ∀ i, S ⟶ r.piece i, (∀ i, Color.Good c (x i) (f i)) ∧
    f l.succ ≫ r.right l - f l.castSucc ≫ r.left l = g ∧
    ∀ i, i ≠ l → f i.succ ≫ r.right i = f i.castSucc ≫ r.left i

lemma solve_of_legs {l} {g : S ⟶ r.overlap l}
    (d : r.Legs S) (eq : d.π l.succ ≫ r.right l = g)
    (gd : ∀ i, Color.Good c (x i) (d.π i)) : r.Solve x c l g := by
  refine ⟨fun i => if l.val < i.val then d.π i else 0, fun i => ?_, ?_, ?_⟩
  all_goals dsimp only
  · split
    · exact gd i
    · exact .zero
  · simpa using eq
  · intro i h
    simp only [Fin.val_succ, Fin.val_castSucc]
    obtain lo | hi := lt_or_gt_of_ne h
    · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), zero_comp, zero_comp]
    · rw [_root_.ite_eq_left (by omega), _root_.ite_eq_left (by omega), d.eq]

lemma solve_of_right {l} {g : S ⟶ r.overlap l}
    (y : ∀ i, Color T (r.overlap i))
    (left : ∀ i, Color.Good (x i.castSucc) (y i) (r.left i))
    (right : ∀ i, ∃ s, s ≫ r.right i = 𝟙 _ ∧ Color.Good (y i) (x i.succ) s)
    (good : Color.Good c (y l) g) :
    r.Solve x c l g := by
  choose s k d using right
  let w (i : Fin n) : S ⟶ r.overlap i := if h : i = l then h ▸ g else 0
  have gw (i) : Color.Good c (y i) (w i) := by
    unfold w
    split
    · subst i; exact good
    · exact .zero
  let u : ∀ i, S ⟶ r.piece i :=
    Fin.induction 0 (fun i f => (w i + f ≫ r.left i) ≫ s i)
  have t i : u i.succ = (w i + u i.castSucc ≫ r.left i) ≫ s i :=
    Fin.induction_succ ..
  refine ⟨u, fun i => ?_, ?_, ?_⟩
  · induction i using Fin.induction with
    | zero => exact .zero
    | succ i ih =>
      rw [t]
      exact ((gw i).add (ih.comp (left i))).comp (d i)
  · rw [t, Category.assoc, k, Category.comp_id, add_sub_cancel_right]
    simp [w]
  · intro i ne
    rw [t, Category.assoc, k, Category.comp_id]
    simp [w, ne]

variable {E O : C} (e : Parts r.piece E) (o : Parts r.overlap O)

lemma Solve.into {r : Rail n C} {x : ∀ i, Color T (r.piece i)}
    (e : Parts r.piece E) (o : Parts r.overlap O)
    {c : Color T S} {l} {g : S ⟶ r.overlap l} (h : r.Solve x c l g) :
    ∃ a, a ≫ r.diff e o = g ≫ o.ι l ∧
      Color.Good c (Color.induced e.π x) a := by
  obtain ⟨f,good,eq,eq'⟩ := h
  refine ⟨e.lift f, o.π_ext ?_, (Color.good_induced_iff ..).mpr ?_⟩
  · intro i
    rw [Category.assoc,Category.assoc,diff_π,comp_sub,e.lift_π_assoc,e.lift_π_assoc]
    obtain rfl | ne := eq_or_ne i l
    · rw [eq,o.ι_π,Category.comp_id]
    · rw [eq' _ ne,sub_self,o.ι_π_ne ne.symm,comp_zero]
  · intro i
    rw [e.lift_π]
    exact good _


lemma solve_sum {F : Fin n → C} {Q : C} (p : Parts F Q)
    (y : ∀ i, Color T (F i)) (g : ∀ i, F i ⟶ r.overlap i)
    (h : ∀ i, r.Solve x (y i) i (g i)) {f : Q ⟶ O}
    (ι : ∀ i, p.ι i ≫ f = g i ≫ o.ι i) :
    ∃ a, a ≫ r.diff e o = f ∧
      Color.Good (Color.induced p.π y) (Color.induced e.π x) a := by
  choose v eq good using fun i => (h i).into e o
  refine ⟨∑ i, p.π i ≫ v i, ?_, .sum (fun i _ => (Color.good_induced ..).comp (good i))⟩
  have t : ∑ i, p.π i ≫ p.ι i = 𝟙 _ := p.total (by simp)
  simpa only [sum_comp, Category.assoc, eq, ι, Category.id_comp] using (t =≫ f)

end solution
end Rail

namespace Parts

variable {J : Type*} {K E : I ⥤ C} {F : J → I ⥤ C}
variable (e : Parts F E) (x : ∀ j, Tint T (F j))

def tint : Tint T E where
  app i := Color.induced (fun j => (e.π j).app i) (fun j => (x j).app i)
  map f := (Color.good_induced_iff ..).mpr (fun j => by
    rw [NatTrans.naturality]
    exact (Color.good_induced ..).comp ((x j).map _))

lemma good_tint_π (j) : (e.tint x).Good (x j) (e.π j) := fun _ => Color.good_induced ..

lemma good_tint {k : Tint T K} {f : K ⟶ E}
    (h : ∀ j, k.Good (x j) (f ≫ e.π j)) : k.Good (e.tint x) f :=
  fun i => (Color.good_induced_iff ..).mpr (fun j => h j i)

lemma good_tint_ι (j) : (x j).Good (e.tint x) (e.ι j) := by
  refine good_tint _ _ (fun k => ?_)
  obtain rfl | ne := eq_or_ne j k
  · rw [e.ι_π]
    exact .id
  · rw [e.ι_π_ne ne]
    exact fun _ => .zero

lemma good_diag {F' : J → I ⥤ C} {E' : I ⥤ C} (e' : Parts F' E')
    {x' : ∀ j, Tint T (F' j)} {f : ∀ j, F j ⟶ F' j}
    (h : ∀ j, (x j).Good (x' j) (f j)) :
    (e.tint x).Good (e'.tint x') (e.diag e' f) := by
  refine good_tint _ _ (fun k => ?_)
  rw [diag_π]
  exact (e.good_tint_π x k).comp (h k)

lemma contractible_tint (c : Cell I) [c.HasCochain C] [Fintype J] {k : ℤ}
    (h : ∀ j, c.Contractible k (x j)) :
    c.Contractible k (e.tint x) :=
  .of_sum e.π e.ι (e.total (by simp)) (e.good_tint_π x) (e.good_tint_ι x) h

end Parts

namespace Rail

variable {n m : ℕ} {K L E O : I ⥤ C}
variable {r : Rail n (I ⥤ C)} {s : Rail m (I ⥤ C)}

/-- Coloring of the core, induced from colors on the rail. -/
structure Profile (d : r.Legs K) (k : Tint T K) where
  piece w : Tint T (r.piece w)
  overlap w : Tint T (r.overlap w)
  left w : (piece w.castSucc).Good (overlap w) (r.left w)
  right w : (piece w.succ).Good (overlap w) (r.right w)
  induce i : k.app i = Color.induced ((d.app i).π) (fun w => (piece w).app i)
  core i : Core (d.app i)

variable {d : r.Legs K} {a : s.Legs L} {k : Tint T K} {l : Tint T L}

namespace Profile
variable (p : Profile d k) (q : Profile a l)
variable (e : Parts r.piece E) (o : Parts r.overlap O)

lemma good_diff : (e.tint p.piece).Good (o.tint p.overlap) (r.diff e o) := by
  refine Parts.good_tint _ _ (fun w => ?_)
  rw [diff_π]
  exact fun i => (((e.good_tint_π p.piece _).comp (p.right w)) i).sub
    (((e.good_tint_π p.piece _).comp (p.left w)) i)

lemma strict_ι : k.Strict (e.tint p.piece) (d.ι e) := by
  intro i j f
  rw [p.induce]
  refine forall_congr' (fun w => ?_)
  rw [Category.assoc, ← NatTrans.comp_app, Legs.ι_π]
  rfl

end Profile

/-- A transition equipped with solutions for differences.
Casts here allow heterogeneously indexed rails. -/
structure Link (p : Profile d k) (q : Profile a l) (f : K ⟶ L) where
  len : n = m
  piece w : r.piece w ⟶ s.piece (w.cast (congrArg Nat.succ len))
  overlap w : r.overlap w ⟶ s.overlap (w.cast len)
  left w : r.left w ≫ overlap w = piece w.castSucc ≫ s.left (w.cast len)
  right w : r.right w ≫ overlap w = piece w.succ ≫ s.right (w.cast len)
  square w : d.π w ≫ piece w = f ≫ a.π _
  good w : (p.piece w).Good (q.piece _) (piece w)
  solve i w : (s.app i).Solve (fun u => (q.piece u).app i)
    ((p.overlap w).app i) (w.cast len) ((overlap w).app i)

section
variable (r) (e : Parts r.piece E) (o : Parts r.overlap O)

lemma diff_app (i : I) :
    (r.diff e o).app i = (r.app i).diff
      (e.map ((evaluation ..).obj i)) (o.map ((evaluation ..).obj i)) :=
  (diff_post r e o ((evaluation ..).obj i)).symm

lemma Legs.ι_app (d : r.Legs K) (i : I) :
    (d.ι e).app i = (d.app i).ι (e.map ((evaluation ..).obj i)) :=
  (d.ι_post e ((evaluation ..).obj i)).symm
end

variable {p : Profile d k} {q : Profile a l} {f : K ⟶ L}

/-- If the sending pieces and overlaps have colored contractions
through the given degree, then so does the transition on the core. -/
theorem Link.null (c : Cell I) [HasFiniteBiproducts C] [c.HasCochain C]
    (v : Link p q f) {h : ℤ}
    (hp : ∀ w, c.Contractible h (p.piece w))
    (ho : ∀ w, c.Contractible h (p.overlap w)) :
    c.Null h k l f := by
  obtain rfl := v.len
  let g : r ⟶ s := ⟨v.piece,v.overlap,v.left,v.right⟩
  let e : Parts r.piece _ := Parts.product .finite
  let o : Parts r.overlap _ := Parts.product .finite
  let e' : Parts s.piece _ := Parts.product .finite
  let o' : Parts s.overlap _ := Parts.product .finite
  have sol (i) : ∃ b, b ≫ (s.diff e' o').app i = (o.diag o' g.overlap).app i ∧
      Color.Good ((o.tint p.overlap).app i) ((e'.tint q.piece).app i) b := by
    rw [diff_app]
    exact (s.app i).solve_sum (fun u => (q.piece u).app i) _ _
      (o.map ((evaluation ..).obj i)) (fun w => (p.overlap w).app i)
      (fun w => (g.overlap w).app i) (v.solve i)
      (fun w => NatTrans.congr_app (o.ι_diag o' g.overlap w) i)
  choose b lift good using sol
  refine Cell.Null.of_kernel c (d.ι e) (r.diff e o) (a.ι e') (s.diff e' o') f
    (e.diag e' g.piece) (o.diag o' g.overlap) b
    (e.contractible_tint _ c hp) (o.contractible_tint _ c ho) (d.ι_diff e o) ?_ ?_
    (d.ι_naturality e e' a g f v.square) (diff_naturality ..) lift
    (p.strict_ι e).good (p.good_diff e o)
    (e.good_diag _ e' (f:=g.piece) v.good) good (q.strict_ι e')
  · intro i
    rw [Legs.ι_app]
    exact (q.core i).mono_ι _
  · intro i
    rw [Legs.ι_app, diff_app]
    exact fun _ => (q.core i).factor _ _

end Rail

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
