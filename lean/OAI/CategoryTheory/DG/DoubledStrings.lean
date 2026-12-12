import OAI.CategoryTheory.DG.GapProjections
import OAI.CategoryTheory.DG.StringPalindromes

/-!
The doubled diagram splits into positive and negative copies of the path diagram by projecting to
complementary gaps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift.CenteredString.Split

open Palindrome hiding pos tip
open VertexString (GapEmbedding steps)

variable {m : Bool} {V W : Type}
  {x y : CenteredString m V} {l l' : CenteredString false V} {r r' : CenteredString m V}
  (p : Split x l r)

abbrev innerGap (p : Split x l r) (i : Fin (width l)) : Fin (width x) :=
  ⟨i.val + gapCount r, by have := p.lengths; omega⟩

abbrev fill (l : CenteredString false V) (r : CenteredString m V) (i : ℕ) : ℕ :=
  if i < gapCount r then i else i + width l

abbrev outerGap (p : Split x l r) (i : Fin (width r)) : Fin (width x) :=
  ⟨fill l r i.val, by have := p.lengths; unfold fill; split <;> omega⟩

theorem outer_strict : StrictMono p.outerGap := by
  intro i j h
  change i.val < j.val at h
  change fill l r i.val < fill l r j.val
  unfold fill
  split_ifs <;> omega

theorem outer_west (i : Fin (width r)) (h : i.val < gapCount r) :
    (p.outerGap i).castSucc = p.westV i.castSucc ∧
    (p.outerGap i).succ = p.westV i.succ :=
  have e : fill l r i.val = i.val := ite_eq_left h
  ⟨Fin.ext e, Fin.ext (congrArg (· + 1) e)⟩

theorem outer_east (i : Fin (width r)) (h : ¬ i.val < gapCount r) :
    (p.outerGap i).castSucc = p.eastV i.castSucc ∧
    (p.outerGap i).succ = p.eastV i.succ :=
  have e : fill l r i.val = i.val + width l := ite_eq_right h
  ⟨Fin.ext e, Fin.ext (by change fill _ _ _ + 1 = i.val + 1 + width l; omega)⟩

theorem inner_succ (i : Fin (width l)) :
    (p.innerGap i).succ = p.innerV i.succ :=
  Fin.ext (by change i.val + gapCount r + 1 = i.val + 1 + gapCount r; omega)

def inner : GapEmbedding (x.palindrome p.openSize) (l.palindrome (algebra_size_ne_zero l)) where
  gap := p.innerGap
  strict _ _ h := Nat.add_lt_add_right h _
  colors i := ⟨p.innerV_color i.castSucc, by rw [inner_succ]; exact innerV_color ..⟩

def outer : GapEmbedding (x.palindrome p.openSize) (r.palindrome p.suffixSize) where
  gap := p.outerGap
  strict := p.outer_strict
  colors i := by
    by_cases h : i.val < gapCount r
    · rw [(p.outer_west i h).1, (p.outer_west i h).2]
      exact ⟨p.westV_color _ (Nat.le_of_lt h), p.westV_color _ h⟩
    · rw [(p.outer_east i h).1, (p.outer_east i h).2]
      have := Nat.le_of_not_gt h
      exact ⟨p.eastV_color _ this, p.eastV_color _ (Nat.le_succ_of_le this)⟩

theorem east_top :
    p.eastV (r.palindrome p.suffixSize).top = (x.palindrome p.openSize).top :=
  Fin.ext (by
    change width r + width l = width x
    have := p.lengths;omega)

theorem top_east : gapCount r ≤ (r.palindrome p.suffixSize).top.val := by
  change gapCount r ≤ width r; have := p.lengths;omega

theorem outerEnds :
    GapEmbedding.Ends (x.palindrome p.openSize) (r.palindrome p.suffixSize) :=
  ⟨p.westV_color 0 (Nat.zero_le _), by rw [← east_top]; exact p.eastV_color _ p.top_east⟩

theorem split : p.inner.Split p.outer := by
  have s := p.lengths
  ext i
  change Fin (width x) at i
  constructor
  · rintro ⟨j, rfl⟩ ⟨k, e⟩
    change Fin (width l) at k
    have t := congrArg Fin.val e
    change k.val + gapCount r = fill l r j.val at t
    unfold fill at t
    split at t <;> omega
  · intro hi
    by_cases h : i.val < gapCount r
    · refine ⟨(⟨i.val, by omega⟩ : Fin (width r)), Fin.ext ?_⟩
      exact ite_eq_left h
    by_cases h' : i.val < gapCount r + width l
    · exfalso
      refine hi ⟨(⟨i.val-gapCount r, by omega⟩ : Fin (width l)), Fin.ext ?_⟩
      exact Nat.sub_add_cancel (Nat.le_of_not_gt h)
    refine ⟨(⟨i.val - width l, by omega⟩ : Fin (width r)), Fin.ext ?_⟩
    change fill l r (i.val-width l) = i.val
    unfold fill; split <;> omega

/-! ## Associativity -/

section
variable {ab a b : CenteredString false V} {bc c : CenteredString m V}
  (j : Split x ab c) (k : Split ab a b) (s : Split x a bc) (t : Split bc b c)

include t in
theorem assoc_inner :
    j.inner.comp k.inner = s.inner :=
  GapEmbedding.ext fun i => Fin.ext (by
    change i.val + gapCount b + gapCount c = i.val + gapCount bc
    have := t.lengths; omega)

theorem assoc_mid :
    j.inner.comp k.outer = s.outer.comp t.inner :=
  GapEmbedding.ext fun i => Fin.ext (by
    change fill a b i.val + gapCount c = fill a bc (i.val + gapCount c)
    have := t.lengths
    unfold fill; split_ifs <;> omega)

include k in
theorem assoc_outer :
    s.outer.comp t.outer = j.outer :=
  GapEmbedding.ext fun i => Fin.ext (by
    change fill a bc (fill b c i.val) = fill ab c i.val
    have := k.lengths; have := t.lengths
    unfold fill; split_ifs <;> omega)

end

theorem outer_start {p : Split x l x} :
    p.outer = .refl _ :=
  GapEmbedding.ext fun i => Fin.ext (by
    have := p.lengths
    change fill l x i.val = i.val
    unfold fill; split <;> omega)

theorem inner_finish {x : CenteredString false V} {r} {p : Split x x r} :
    p.inner = .refl _ :=
  GapEmbedding.ext fun i => Fin.ext (by
    change i.val + gapCount r = i.val; have := p.lengths;omega)

theorem inner_steps (i j) :
    steps (p.innerV i) (p.innerV j) = (steps i j).map p.inner.gap :=
  (VertexString.map_steps_of _ (Nat.add_sub_add_right ..).symm
    (fun k _ _ => by change k.val + gapCount r + i.val = k.val + (i.val + gapCount r); omega)).symm

theorem outer_west_steps (i j) (h : j.val ≤ gapCount r) :
    steps (p.westV i) (p.westV j) = (steps i j).map p.outer.gap :=
  by
    refine (VertexString.map_steps_of _ ?_ ?_).symm
    · rfl
    · intro k hk hkj
      have : fill l r k.val = k.val := ite_eq_left (lt_of_lt_of_le hkj h)
      exact congrArg (· + i.val) this

theorem outer_east_steps (i j) (h : gapCount r ≤ i.val) :
    steps (p.eastV i) (p.eastV j) = (steps i j).map p.outer.gap :=
  (VertexString.map_steps_of _ (Nat.add_sub_add_right ..).symm (fun k hk _ => by
    change fill l r k.val + i.val = k.val + (i.val + width l)
    unfold fill; split <;> omega)).symm

namespace Fits
variable {p} {q : Split y l' r'}
  {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
  (e : p.Fits q f g h)
include e

theorem inner : p.inner.Fits q.inner
    (map p.openSize q.openSize f) (map (algebra_size_ne_zero l) (algebra_size_ne_zero l') g) := by
  intro i
  change steps (map p.openSize q.openSize f (q.innerV i.castSucc)) (map p.openSize q.openSize f
      (q.innerGap i).succ) = _
  rw [inner_succ, e.innerV, e.innerV, p.inner_steps]

theorem outer : p.outer.FitsAll q.outer
    (map p.openSize q.openSize f) (map p.suffixSize q.suffixSize h) where
  fits := by
    intro i
    change steps (map p.openSize q.openSize f (q.outerGap i).castSucc)
      (map p.openSize q.openSize f (q.outerGap i).succ) = _
    by_cases hi : i.val < gapCount r'
    · rw [(q.outer_west i hi).1, (q.outer_west i hi).2,
        (e.westV i.castSucc (Nat.le_of_lt hi)).1, (e.westV i.succ hi).1]
      exact p.outer_west_steps _ _ (e.westV i.succ hi).2
    · have hi' := Nat.le_of_not_gt hi
      rw [(q.outer_east i hi).1, (q.outer_east i hi).2,
        (e.eastV i.castSucc hi').1, (e.eastV i.succ (Nat.le_succ_of_le hi')).1]
      exact p.outer_east_steps _ _ (e.eastV i.castSucc hi').2
  first := by
    have t := e.westV 0 (Nat.zero_le _)
    change steps (p.westV 0) (map p.openSize q.openSize f (q.westV 0)) = _
    rw [t.1]
    exact p.outer_west_steps _ _ t.2
  last := by
    have t := e.eastV _ q.top_east
    rw [← q.east_top, ← p.east_top, t.1]
    exact p.outer_east_steps _ _ t.2

end Fits
end RepLift.CenteredString.Split

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace VertexString

open RepLift.CenteredString

variable {V : Type} {x y : VertexString V} {m : Bool}

theorem plainSize (m : Bool) (x : VertexString V) : (plain m x).size ≠ 0 := Nat.succ_ne_zero _

abbrev palindrome (x : VertexString V) : VertexString V :=
  (plain false x).palindrome (plainSize _ _)

/-- Wind map. Preserves both outer endpoints when m=false. -/
abbrev palindromeMap (f : ActiveMap m x y) :
    VertexString.palindrome x ⟶ VertexString.palindrome y :=
  Palindrome.map (plainSize m x) (plainSize m y) (Path.plainHom f)

theorem palindromeMap_id (m : Bool) (x : VertexString V) :
    palindromeMap (ActiveMap.id (loose := m) x) = 𝟙 _ :=
  Palindrome.map_id (plainSize m x)

theorem palindromeMap_comp (f : ActiveMap m x y) {z} (g : ActiveMap m y z) :
    palindromeMap (f.comp g) = palindromeMap f ≫ palindromeMap g :=
  Palindrome.map_comp (plainSize m x) (plainSize m y) (plainSize m z) (Path.plainHom f)
    (Path.plainHom g)

theorem palindrome_n (x : VertexString V) : x.palindrome.n = x.n + x.n := rfl

abbrev posIndex (x : VertexString V) (i : x.Pos) : x.palindrome.Pos :=
  Palindrome.pos (x := plain false x) i

abbrev negIndex (x : VertexString V) (i : x.Pos) : x.palindrome.Pos :=
  Palindrome.neg (x := plain false x) i

theorem posIndex_val (i : x.Pos) : (x.posIndex i).val = x.n + i.val := rfl

theorem negIndex_val (i : x.Pos) : (x.negIndex i).val = x.n - i.val := rfl

theorem posIndex_color (i : x.Pos) :
    x.palindrome.color (x.posIndex i) = x.color i :=
  Palindrome.color_pos (plainSize false x) i

theorem negIndex_color (i : x.Pos) :
    x.palindrome.color (x.negIndex i) = x.color i :=
  Palindrome.color_neg (plainSize false x) i

theorem posIndex_top (x : VertexString V) :
    x.posIndex x.top = x.palindrome.top := rfl

theorem negIndex_top (x : VertexString V) :
    x.negIndex x.top = 0 := Fin.ext (Nat.sub_self _)

theorem palindromeMap_posIndex (f : ActiveMap m x y) (i) :
    palindromeMap f (y.posIndex i) = x.posIndex (f i) :=
  Palindrome.map_pos (plainSize m x) (plainSize m y) (Path.plainHom f) i

theorem palindromeMap_negIndex (f : ActiveMap m x y) (i) :
    palindromeMap f (y.negIndex i) = x.negIndex (f i) :=
  Palindrome.map_neg (plainSize m x) (plainSize m y) (Path.plainHom f) i

theorem palindromeMap_ends (f : ActiveMap false x y) :
    palindromeMap f 0 = 0 ∧ palindromeMap f y.palindrome.top = x.palindrome.top :=
  Palindrome.map_ends _ _ (Path.plainHom f) rfl

abbrev posGap (x : VertexString V) (i : x.Gap) : x.palindrome.Gap :=
  ⟨x.n + i.val, Nat.add_lt_add_left i.isLt _⟩

abbrev negGap (x : VertexString V) (i : x.Gap) : x.palindrome.Gap :=
  ⟨i.val, by rw [palindrome_n]; omega⟩

theorem posGap_strict : StrictMono x.posGap :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem negGap_strict : StrictMono x.negGap :=
  fun _ _ h => h

theorem posGap_start (i : x.Gap) : (x.posGap i).castSucc = x.posIndex i.castSucc := rfl

theorem posGap_end (i : x.Gap) : (x.posGap i).succ = x.posIndex i.succ := rfl

theorem negGap_start (i : x.Gap) :
    (x.negGap i).castSucc = x.negIndex i.rev.succ :=
  Fin.ext (by rw [negIndex_val]; simp only [Fin.val_succ, Fin.val_rev]; change i.val = _; omega)

theorem negGap_end (i : x.Gap) :
    (x.negGap i).succ = x.negIndex i.rev.castSucc :=
  Fin.ext (by rw [negIndex_val]; simp only [Fin.val_castSucc, Fin.val_rev]; change i.val+1 = _; omega)

theorem posGap_steps (i j : x.Pos) :
    steps (x.posIndex i) (x.posIndex j) =
      (steps i j).map x.posGap :=
  (map_steps_of _ (Nat.add_sub_add_left ..).symm
    (fun k _ _ => by rw [posIndex_val]; change x.n + k.val + i.val = _; omega)).symm

theorem negGap_steps (i j : x.Pos) :
    steps (x.negIndex j) (x.negIndex i) =
      ((steps i j).reverse.map Fin.rev).map x.negGap := by
  rw [reverse_steps]
  have e (k : x.Pos) : (x.negIndex k).val = k.rev.val := by
    rw [negIndex_val, Fin.val_rev];omega
  symm
  apply map_steps_of
  · rw [e, e]
  · intro k _ _
    rw [e]

theorem negGap_compl :
    Set.range x.negGap = (Set.range x.posGap)ᶜ := by
  ext k
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, h⟩
    have : x.n + j.val = i.val := congrArg Fin.val h
    omega
  · intro hk
    by_cases h : k.val < x.n
    · exact ⟨⟨k.val, h⟩, rfl⟩
    have := palindrome_n x
    exact (hk ⟨⟨k.val - x.n, by omega⟩, Fin.ext (Nat.add_sub_of_le (by omega))⟩).elim

namespace CutAt

variable {l r : VertexString V}

abbrev path (m : Bool) (p : VertexString.CutAt x l r) :=
  RepLift.CenteredString.Split.of_vertexString m false p

abbrev palindromeFst (p : VertexString.CutAt x l r) : GapEmbedding x.palindrome l.palindrome :=
  (p.path false).inner

abbrev palindromeSnd (p : VertexString.CutAt x l r) : GapEmbedding x.palindrome r.palindrome :=
  (p.path false).outer

theorem palindromeEnds (p : VertexString.CutAt x l r) :
    GapEmbedding.Ends x.palindrome r.palindrome :=
  (p.path false).outerEnds

abbrev gapFst (p : VertexString.CutAt x l r) (i : l.Gap) : x.Gap :=
  ⟨i.val, by rw [p.size];omega⟩

abbrev gapSnd (p : VertexString.CutAt x l r) (i : r.Gap) : x.Gap :=
  ⟨l.n + i.val, by rw [p.size];omega⟩

abbrev backFst (p : VertexString.CutAt x l r) (i : l.Gap) : x.Gap :=
  ⟨r.n + i.val, by rw [p.size];omega⟩

abbrev backSnd (p : VertexString.CutAt x l r) (i : r.Gap) : x.Gap :=
  ⟨i.val, by rw [p.size];omega⟩

variable (p : VertexString.CutAt x l r)

theorem backFst_eq (i) : (p.gapFst i.rev).rev = p.backFst i :=
  Fin.ext (by
    simp only [Fin.val_rev, gapFst]; have := p.size; omega)

theorem backSnd_eq (i) : (p.gapSnd i.rev).rev = p.backSnd i :=
  Fin.ext (by
    simp only [Fin.val_rev, gapSnd]; have := p.size; omega)

theorem posGap_fst (i) : x.posGap (p.gapFst i) =
    p.palindromeFst.gap (l.posGap i) :=
  Fin.ext (by change x.n + i.val = l.n + i.val + r.n; rw [p.size];omega)

theorem negGap_fst (i) : x.negGap (p.backFst i) =
    p.palindromeFst.gap (l.negGap i) :=
  Fin.ext (Nat.add_comm ..)

theorem posGap_snd (i) : x.posGap (p.gapSnd i) =
    p.palindromeSnd.gap (r.posGap i) :=
  Fin.ext (by
    change x.n + (l.n+i.val) =
      (if r.n+i.val < r.n then r.n+i.val else r.n+i.val+(l.n+l.n))
    rw [p.size]
    split <;> omega)

theorem negGap_snd (i) : x.negGap (p.backSnd i) =
    p.palindromeSnd.gap (r.negGap i) :=
  Fin.ext (ite_eq_left i.isLt).symm

namespace Fits
variable {p} {l' r' : VertexString V} {q : VertexString.CutAt y l' r'}
    {f : ActiveMap m x y} {g : ActiveMap false l l'} {h : ActiveMap m r r'}
    (e : p.Fits q f g h)
include e

theorem palindromeFst :
    p.palindromeFst.Fits q.palindromeFst (palindromeMap f) (palindromeMap g) :=
  (RepLift.CenteredString.Split.Fits.of_vertexString e).inner

theorem palindromeSnd :
    p.palindromeSnd.FitsAll q.palindromeSnd (palindromeMap f) (palindromeMap h) :=
  (RepLift.CenteredString.Split.Fits.of_vertexString e).outer

end Fits

end CutAt
end VertexString

namespace PathColor
open VertexString InputOrder SubstitutionSystem
variable {V W : Type} {x y l r : VertexString V}

theorem palindrome_assoc {ab a b c bc : VertexString V}
    (p : CutAt x ab c) (q : CutAt ab a b) (s : CutAt x a bc) (t : CutAt bc b c) :
    p.palindromeFst.comp q.palindromeFst = s.palindromeFst ∧
    p.palindromeFst.comp q.palindromeSnd = s.palindromeSnd.comp t.palindromeFst ∧
    s.palindromeSnd.comp t.palindromeSnd = p.palindromeSnd :=

  ⟨(p.path false).assoc_inner (q.path false) (s.path false) (t.path false),
    (p.path false).assoc_mid (q.path false) (s.path false) (t.path false),
    (p.path false).assoc_outer (q.path false) (s.path false) (t.path false)⟩

def double (V : Type) : AlgebraDiagram.Indexing V (OrderedContext (PathColor V)) where
  obj x := (edgeContext V).obj x.palindrome
  map f := (edgeContext V).map (palindromeMap f)
  active f := active_edgeContext _ (palindromeMap_ends f).1 (palindromeMap_ends f).2
  map_id x := by rw [palindromeMap_id,(edgeContext V).map_id]
  map_comp _ _ := by rw [palindromeMap_comp,map_comp]
  blank _ := ⟨fun i => Fin.elim0 i⟩
  fst p := p.palindromeFst.project
  snd p := p.palindromeSnd.project
  cuts p := GapEmbedding.project_cuts _ _ (p.path false).split
  nat e := ⟨GapEmbedding.project_nat _ _ _ _ e.palindromeFst,
    GapEmbedding.project_nat _ _ _ _ e.palindromeSnd.fits⟩
  coassoc p q s t := by
    simp only [GapEmbedding.project_comp]
    exact ⟨congrArg GapEmbedding.project (palindrome_assoc p q s t).1,
      congrArg GapEmbedding.project (palindrome_assoc p q s t).2.1,
      congrArg GapEmbedding.project (palindrome_assoc p q s t).2.2⟩
  start x := congrArg GapEmbedding.project ((CutAt.start x).path false).outer_start
  finish x := congrArg GapEmbedding.project ((CutAt.finish x).path false).inner_finish

theorem plus_order (f : VertexString.ActiveMap false x y) (i : y.Gap) :
    order (((plus V).map f).hom.term i) = steps (f i.castSucc) (f i.succ) :=
  order_edgeContext f.hom i

theorem minus_order (f : VertexString.ActiveMap false x y) (i : y.Gap) :
    order (((minus V).map f).hom.term i) =
      (steps (f i.rev.castSucc) (f i.rev.succ)).reverse.map Fin.rev := by
  refine (order_reverse ((plus V).map f) i).trans ?_
  rw [plus_order]

theorem plus_fst (p : CutAt x l r) (i : l.Gap) :
    order (((plus V).fst p).hom.term i) = [p.gapFst i] :=
  (order_edgeContext p.fst i).trans (steps_one (p.gapFst i))

theorem plus_snd (p : CutAt x l r) (i : r.Gap) :
    order (((plus V).snd p).hom.term i) = [p.gapSnd i] :=
  (order_edgeContext p.snd i).trans (steps_one (p.gapSnd i))

theorem minus_fst (p : CutAt x l r) (i : l.Gap) :
    order (((minus V).fst p).hom.term i) = [p.backFst i] := by
  refine (order_reverse ((plus V).fst p) i).trans ?_
  rw [plus_fst, ← p.backFst_eq]; rfl

theorem minus_snd (p : CutAt x l r) (i : r.Gap) :
    order (((minus V).snd p).hom.term i) = [p.backSnd i] := by
  refine (order_reverse ((plus V).snd p) i).trans ?_
  rw [plus_snd, ← p.backSnd_eq]; rfl

private def proj {u v : OrderedContext (PathColor V)} (k : v.obj.Pos → u.obj.Pos) (s : StrictMono k)
    (c : ∀ i, u.obj.color (k i) = v.obj.color i) :
    u ⟶ v :=
  ⟨u.obj.select v.obj k s.injective c, InputOrder.proj (TermContext.projects_select _ s _)⟩

theorem posGap_color (i) :
    ((double V).obj x).obj.color (x.posGap i) =
    ((plus V).obj x).obj.color i := by
  change of (x.palindrome.color _) (x.palindrome.color _) = of (x.color _) (x.color _)
  rw [posGap_start, posGap_end, posIndex_color, posIndex_color]

theorem negGap_color (i) :
    ((double V).obj x).obj.color (x.negGap i) =
    ((minus V).obj x).obj.color i := by
  change of (x.palindrome.color _) (x.palindrome.color _) = of (x.color _) (x.color _)
  rw [negGap_start, negGap_end, negIndex_color, negIndex_color]

def toPlus (x : VertexString V) : (double V).obj x ⟶ (plus V).obj x :=
  PathColor.proj x.posGap posGap_strict posGap_color

def toMinus (x : VertexString V) : (double V).obj x ⟶ (minus V).obj x :=
  PathColor.proj x.negGap negGap_strict negGap_color

theorem toPlus_order (x : VertexString V) (i) :
    order ((toPlus x).hom.term i) = [x.posGap i] :=
  order_asVar _ (posGap_color i)

theorem toMinus_order (x : VertexString V) (i) :
    order ((toMinus x).hom.term i) = [x.negGap i] :=
  order_asVar _ (negGap_color i)

theorem double_cuts (x : VertexString V) : Cuts (toPlus x) (toMinus x) := by
  refine ⟨TermContext.projects_select _ posGap_strict posGap_color,
    TermContext.projects_select _ negGap_strict negGap_color, ?_⟩
  have op : live (toPlus x) = Set.range x.posGap :=
    TermContext.select_live _ posGap_strict.injective posGap_color
  have ov : live (toMinus x) = Set.range x.negGap :=
    TermContext.select_live _ negGap_strict.injective negGap_color
  rw [op, ov]
  exact negGap_compl

private theorem square
    {u u' v v' : OrderedContext (PathColor V)}
    {a : u ⟶ u'} {b : v ⟶ v'} {c : u ⟶ v} {d : u' ⟶ v'}
    {r : v.obj.Pos → u.obj.Pos} {s : v'.obj.Pos → u'.obj.Pos}
    (hc : ∀ i, order (c.hom.term i) = [r i])
    (hd : ∀ i, order (d.hom.term i) = [s i])
    (h : ∀ i, order (a.hom.term (s i)) = (order (b.hom.term i)).map r) :
    a ≫ d = c ≫ b :=
  PathColor.hom_ext fun i => by
    simp only [ProjectionSubcategory.comp_hom, TermContext.term_comp, order_sub, hd, hc,
        List.flatMap_singleton, h]
    generalize order (b.hom.term i) = l
    induction l <;> simp [*]

def unpair (V : Type) :
    AlgebraDiagram.Indexing.Unpair (double V) (plus V) (minus V) where
  west := toPlus
  east := toMinus
  cuts := double_cuts
  nat {x y} f := by
    refine ⟨square (toPlus_order x) (toPlus_order y) ?_,
      square (toMinus_order x) (toMinus_order y) ?_⟩
    · intro i
      rw [plus_order]
      refine (order_edgeContext (palindromeMap f) (y.posGap i)).trans ?_
      rw [posGap_start, posGap_end, palindromeMap_posIndex, palindromeMap_posIndex, posGap_steps]
    · intro i
      rw [minus_order]
      refine (order_edgeContext (palindromeMap f) (y.negGap i)).trans ?_
      rw [negGap_start, negGap_end, palindromeMap_negIndex, palindromeMap_negIndex, negGap_steps]
  grid {x l r} p := by
    refine ⟨(square (toPlus_order x) (toPlus_order l) ?_).symm,
      (square (toPlus_order x) (toPlus_order r) ?_).symm,
      (square (toMinus_order x) (toMinus_order l) ?_).symm,
      (square (toMinus_order x) (toMinus_order r) ?_).symm⟩
    · intro i
      rw [plus_fst, List.map_singleton, p.posGap_fst]
      exact p.palindromeFst.project_order _
    · intro i
      rw [plus_snd, List.map_singleton, p.posGap_snd]
      exact p.palindromeSnd.project_order _
    · intro i
      rw [minus_fst, List.map_singleton, p.negGap_fst]
      exact p.palindromeFst.project_order _
    · intro i
      rw [minus_snd, List.map_singleton, p.negGap_snd]
      exact p.palindromeSnd.project_order _

theorem change_double_map (j : V → W) (f : VertexString.ActiveMap false x y) :
    (change j).map ((double V).map f) = (double W).map (f.relabel j) :=
  change_edgeContext j (palindromeMap f)

theorem change_double_fst (j : V → W) (p : CutAt x l r) :
    (change j).map ((double V).fst p) = (double W).fst (p.relabel j) :=
  p.palindromeFst.project_change j

theorem change_double_snd (j : V → W) (p : CutAt x l r) :
    (change j).map ((double V).snd p) = (double W).snd (p.relabel j) :=
  p.palindromeSnd.project_change j

theorem change_toPlus (j : V → W) (x : VertexString V) :
    (change j).map (toPlus x) = toPlus (x.relabel j) :=
  PathColor.hom_ext fun i => by rw [change_order,toPlus_order,toPlus_order]; rfl

theorem change_toMinus (j : V → W) (x : VertexString V) :
    (change j).map (toMinus x) = toMinus (x.relabel j) :=
  PathColor.hom_ext fun i => by rw [change_order,toMinus_order,toMinus_order]

end PathColor

end

end OAI.CategoryTheory.DG
