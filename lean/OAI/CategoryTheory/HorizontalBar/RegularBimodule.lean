import OAI.CategoryTheory.HorizontalBar.ExternalProduct

/-!
A distinguished letter between two strings realizes the regular bimodule of a horizontal algebra.
-/

/-! Strand action with a distinguished letter. -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

structure MarkedLength where
  width : ℕ → ℕ → ℕ
  length : ∀ l r, width l r = l+1+r

namespace MarkedLength

def plain : MarkedLength := ⟨_, fun _ _ => rfl⟩

instance : Subsingleton MarkedLength where
  allEq s t := by
    have e : s.width = t.width := funext fun i => funext fun j => by rw [s.length,t.length]
    cases s; cases t; congr

variable (s : MarkedLength)

def flip : MarkedLength :=
  ⟨fun l r => s.width r l, fun l r => by rw [s.length]; omega⟩

variable {l l' l'' r r' r'' : ℕ}

lemma prefixEq (r : ℕ) {i j} (e : i+j = l) :
    i+s.width j r = s.width l r := by rw [s.length,s.length]; omega

lemma suffixEq (l : ℕ) {i j} (e : i+j = r) :
    s.width l i+j = s.width l r := by rw [s.length,s.length]; omega

section
variable (f : SimplexMap l l') (g : SimplexMap r r')

def joinAtMark : SimplexMap (s.width l r) (s.width l' r') where
  cut i := if i ≤ l' then f i else l+1 + g (i-(l'+1))
  mono := by
    intro i j h
    simp only
    by_cases hj : j ≤ l'
    · rw [ite_eq_left (le_trans h hj), ite_eq_left hj]
      exact f.mono h
    rw [ite_eq_right hj]
    split
    · exact le_trans (f.le _) (by omega)
    · exact Nat.add_le_add_left (g.mono (by omega)) _
  le i := by
    have := s.length l r
    split
    · have := f.le i; omega
    · have := g.le (i-(l'+1)); omega
  top i h := by
    have e := s.length l' r'
    rw [ite_eq_right (by omega), ite_eq_right (by omega), g.top _ (by omega),
      show s.width l' r' - (l'+1) = r' by omega]

lemma first (i) (h : i ≤ l') : s.joinAtMark f g i = f i := ite_eq_left h

lemma last (j) : s.joinAtMark f g (l'+1+j) = l+1+g j := by
  change (if l'+1+j ≤ l' then _ else _) = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma final_cut : s.joinAtMark f g (s.width l' r') = l+1+g r' :=
  (congrArg _ (s.length ..)).trans (s.last ..)

lemma cuts (i) (h : i ≤ s.width l r) :
    i ≤ l ∨ ∃ j, j ≤ r ∧ i = l+1+j := by
  rw [s.length] at h
  by_cases e : i ≤ l
  · exact Or.inl e
  · exact Or.inr ⟨i-(l+1), by omega, by omega⟩

lemma joinAtMark_rev : (s.joinAtMark f g).rev = s.flip.joinAtMark g.rev f.rev := by
  have := s.length l' r'
  have := s.length l r
  refine SimplexMap.ext fun i hi => ?_
  rw [SimplexMap.rev_apply]
  rcases s.flip.cuts (l := r') (r := l') i hi with h|⟨j,h,rfl⟩
  · erw [s.flip.first _ _ i h, SimplexMap.rev_apply,
      show s.width l' r'-i=l'+1+(r'-i) by omega, s.last]
    omega
  · erw [s.flip.last, SimplexMap.rev_apply,
      show s.width l' r'-(r'+1+j)=l'-j by omega,s.first _ _ _ (by omega)]
    have := f.le (l'-j)
    omega

lemma joinAtMark_seq (f' : SimplexMap l' l'') (g' : SimplexMap r' r'') :
    (s.joinAtMark f g).seq (s.joinAtMark f' g') = s.joinAtMark (f.seq f') (g.seq g') := by
  refine SimplexMap.ext fun i h => ?_
  rw [SimplexMap.seq_apply]
  rcases s.cuts i h with h|⟨j,h,rfl⟩
  · rw [s.first _ _ i h,s.first _ _ i h,s.first _ _ _ (f'.le _),SimplexMap.seq_apply]
  · rw [s.last f' g', s.last f g, s.last, SimplexMap.seq_apply]

end

lemma joinAtMark_id (l r) : s.joinAtMark (.id l) (.id r) = .id _ := by
  refine SimplexMap.ext fun i h => ?_
  rw [SimplexMap.id_at h]
  rcases s.cuts i h with h|⟨j,hj,rfl⟩
  · rw [s.first _ _ i h, SimplexMap.id_at h]
  · rw [s.last, SimplexMap.id_at hj]

variable {i j i' j' : ℕ}

/-- Splitting in the left segment. -/
lemma prefixCut {f : SimplexMap l l'} (g : SimplexMap r r')
    {p : SimplexMap i i'} {q : SimplexMap j j'} (b : f.Bisects p q) :
    (s.joinAtMark f g).Bisects p (s.joinAtMark q g) where
  src := s.prefixEq _ b.src
  tgt := s.prefixEq _ b.tgt
  fst a h := by
    rw [s.first _ _ a (by have := b.tgt; omega), b.fst a h]
  snd a h := by
    have := b.tgt
    rcases s.cuts a h with h|⟨t,h,rfl⟩
    · rw [s.first _ _ a h, s.first _ _ _ (by omega), b.snd a h]
    · rw [show i'+(j'+1+t) = l'+1+t by omega, s.last, s.last]
      have := b.src; omega

lemma suffixCut (f : SimplexMap l l') {g : SimplexMap r r'}
    {p : SimplexMap i i'} {q : SimplexMap j j'} (b : g.Bisects p q) :
    (s.joinAtMark f g).Bisects (s.joinAtMark f p) q := by
  have := (s.flip.prefixCut f.rev b.rev).rev
  rw [joinAtMark_rev, joinAtMark_rev, SimplexMap.rev_rev, SimplexMap.rev_rev, SimplexMap.rev_rev,
      SimplexMap.rev_rev] at this
  exact this

def joinTail (f : SimplexMap l l') (g : LastPreserving r r') :
    LastPreserving (s.width l r) (s.width l' r') where
  toSimplexMap := s.joinAtMark f g.toSimplexMap
  last := by
    rw [s.final_cut, g.last, s.length]

lemma joinTail_id (l r) : s.joinTail (.id l) (.id r) = .id _ :=
  LastPreserving.ext_simplexMap (s.joinAtMark_id l r)

lemma joinTail_seq (f : SimplexMap l l') (g : LastPreserving r r')
    (f' : SimplexMap l' l'') (g' : LastPreserving r' r'') :
    (s.joinTail f g).seq (s.joinTail f' g') = s.joinTail (f.seq f') (g.seq g') :=
  LastPreserving.ext_simplexMap (s.joinAtMark_seq ..)

/-- Just right action. -/
def rightWord (l : ℕ) (g : LastPreserving r r') : ActiveMap (s.width l r) (s.width l r') where
  toLastPreserving := s.joinTail (.id l) g
  first := (s.first (.id l) g.toSimplexMap 0 (Nat.zero_le _)).trans
    (SimplexMap.id_at (Nat.zero_le _))

lemma rightWord_id (l r) : s.rightWord l (.id r) = .id _ :=
  ActiveMap.ext_lastPreserving (s.joinTail_id l r)

lemma rightWord_seq (l : ℕ) (g : LastPreserving r r') (g' : LastPreserving r' r'') :
    (s.rightWord l g).seq (s.rightWord l g') = s.rightWord l (g.seq g') := by
  have e := s.joinTail_seq (.id l) g (.id l) g'
  rw [SimplexMap.seq_id] at e
  exact ActiveMap.ext_lastPreserving e

def leftWord (r : ℕ) (f : LastPreserving l l') : ActiveMap (s.width l r) (s.width l' r) :=
  (s.flip.rightWord r f).rev

lemma leftWord_simplexMap (r : ℕ) (f : LastPreserving l l') :
    (s.leftWord r f).toSimplexMap = s.joinAtMark f.toSimplexMap.rev (.id r) := by
  change (s.flip.joinAtMark (.id r) f.toSimplexMap).rev = _
  rw [joinAtMark_rev, SimplexMap.rev_id]
  rfl

lemma leftWord_rightWord (f : LastPreserving l l') (g : LastPreserving r r') :
    (s.leftWord r f).seq (s.rightWord l' g) = (s.rightWord l g).seq (s.leftWord r' f) := by
  apply ActiveMap.ext_simplexMap
  change (s.leftWord r f).toSimplexMap.seq (s.joinAtMark _ _) =
    (s.joinAtMark _ _).seq (s.leftWord r' f).toSimplexMap
  rw [s.leftWord_simplexMap, s.leftWord_simplexMap, s.joinAtMark_seq, s.joinAtMark_seq]
  rw [SimplexMap.seq_id, SimplexMap.seq_id, SimplexMap.id_seq, SimplexMap.id_seq]

lemma leftWord_suffixCut (f : LastPreserving l l') (e : i+j = r) :
    (s.leftWord r f).toSimplexMap.Bisects (s.leftWord i f).toSimplexMap (.id j) := by
  rw [s.leftWord_simplexMap, s.leftWord_simplexMap]
  exact s.suffixCut _ (SimplexMap.id_bisects e)

def insertPrefix (l r) : ActiveMap r (s.width l r) where
  cut i := min (i-(l+1)) r
  mono := fun _ _ h => min_le_min (Nat.sub_le_sub_right h _) le_rfl
  le _ := min_le_right ..
  top i h := by
    have := s.length l r
    omega
  first := by omega
  last := by rw [s.length]; omega

lemma insertPrefix_cut {i} (h : i ≤ s.width l r) : s.insertPrefix l r i = i-(l+1) := by
  rw [s.length] at h
  exact min_eq_left (by omega)

lemma insertPrefix_rightWord (l : ℕ) (g : ActiveMap r r') :
    (s.insertPrefix l r).seq (s.rightWord l g.toLastPreserving) = g.seq (s.insertPrefix l r') := by
  refine ActiveMap.ext fun i h => ?_
  change s.insertPrefix l r ((s.joinAtMark (.id l) g.toSimplexMap) i) =
    g (s.insertPrefix l r' i)
  rw [s.insertPrefix_cut h, s.insertPrefix_cut ((s.joinAtMark _ _).le _)]
  rcases s.cuts i h with h|⟨j,_,rfl⟩
  · rw [s.first _ _ i h, SimplexMap.id_at h,
      Nat.sub_eq_zero_of_le (show i ≤ l+1 by omega), g.first]
  · rw [s.last, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

lemma insertPrefix_suffixCut (l : ℕ) (e : i+j = r) :
    (s.insertPrefix l r).toSimplexMap.Bisects (s.insertPrefix l i).toSimplexMap (.id j) where
  src := e
  tgt := s.suffixEq l e
  fst a h := by
    have h' : a ≤ s.width l r := by rw [← s.suffixEq l e]; omega
    rw [s.insertPrefix_cut h, s.insertPrefix_cut h']
  snd a h := by
    have h' : s.width l i + a ≤ s.width l r := by rw [← s.suffixEq l e]; omega
    rw [s.insertPrefix_cut h', SimplexMap.id_at h, s.length]
    omega

def erase (l r : ℕ) : LastPreserving (s.width l r) r where
  cut i := l+1+min i r
  mono := fun _ _ h => Nat.add_le_add_left (min_le_min h le_rfl) _
  le i := by rw [s.length]; omega
  top _ h := by rw [min_eq_right h,min_self]
  last := by rw [s.length,min_self]

lemma erase_cut (l : ℕ) {i} (h : i ≤ r) :
    s.erase l r i = l+1+i :=
  congrArg _ (min_eq_left h)

lemma joinTail_erase (f : SimplexMap l l') (g : LastPreserving r r') :
    (s.joinTail f g).seq (s.erase l' r') = (s.erase l r).seq g := by
  refine LastPreserving.ext fun i h => ?_
  change s.joinAtMark f _ (s.erase l' r' i) = s.erase l r (g i)
  rw [s.erase_cut _ h, s.last, s.erase_cut _ (g.le i)]

lemma erase_suffixCut (l : ℕ) (e : i+j = r) :
    (s.erase l r).toSimplexMap.Bisects (s.erase l i).toSimplexMap (.id j) where
  src := s.suffixEq l e
  tgt := e
  fst a h := by
    rw [s.erase_cut _ h, s.erase_cut l (by omega)]
  snd a h := by
    rw [s.erase_cut _ (by omega), SimplexMap.id_at h, s.length]; omega

end MarkedLength

namespace LastPreserving

variable {n m : ℕ} (f : LastPreserving n m)

lemma seq_id : f.seq (.id m) = f := ext_simplexMap f.toSimplexMap.seq_id

lemma id_seq : (id n).seq f = f := ext_simplexMap f.toSimplexMap.id_seq

end LastPreserving

end

end OAI.CategoryTheory.HorizontalBar

/-! ## Regular bimodule -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {l l' r r' : ℕ}

namespace MarkedLength
variable (s : MarkedLength) (A : BarAlgebra)

def regularAction (l : ℕ) : ModuleAction A (fun r => A.obj (s.width l r)) where
  act f := A.forward.act (s.rightWord l f)
  split _ _ h := A.forward.split _ _ (s.suffixEq l h)
  act_id _ := by rw [s.rightWord_id,A.forward.act_id]
  act_seq _ _ := by rw [←s.rightWord_seq,A.forward.act_seq]
  act_split h e t :=
    A.forward.act_split (s.suffixEq l h) (s.suffixEq l e)
      (s.suffixCut (.id l) ⟨t, h, e⟩).toSplits
  split_zero _ := A.forward.split_zero _
  coassoc _ _ _ _ _ _ _ _ _ := A.forward.coassoc ..
  weakEq _ _ _ := A.forward.weakEq _ _ _

def hasUnitLift (l : ℕ) : (s.regularAction A l).UnitLift where
  app r := A.forward.act (s.insertPrefix l r)
  act g := by
    change _ = _ ≫ A.forward.act (s.rightWord l g.toLastPreserving)
    rw [← A.forward.act_seq, ← A.forward.act_seq, s.insertPrefix_rightWord]
  split i j h := by
    change _ ≫ A.forward.split _ _ _ = _
    rw [A.forward.act_split (q := ActiveMap.id j) h (s.suffixEq l h)
        (s.insertPrefix_suffixCut l h).toSplits,
      A.forward.act_id, tensorHom_id]

lemma reverse_act (r : ℕ) (f : LastPreserving l l') :
    (s.flip.regularAction A.rev r).act f = A.forward.act (s.leftWord r f) :=
  A.backward_act _

lemma reverse_split (r i j : ℕ) (h : i+j = l) :
    (s.flip.regularAction A.rev r).split i j h =
      A.forward.split j (s.width i r) (s.prefixEq r ((Nat.add_comm ..).trans h)) ≫
        (β_ _ _).hom :=
  A.backward_split _ _ _ _

lemma actL (f : LastPreserving l l') (i j) (e : i+j = r) :
    (s.flip.regularAction A.rev r).act f ≫ (s.regularAction A l').split i j e =
      (s.regularAction A l).split i j e ≫ (s.flip.regularAction A.rev i).act f ▷ₘ _ := by
  rw [s.reverse_act, s.reverse_act]
  change _ ≫ A.forward.split _ _ (s.suffixEq l' e) = _
  rw [A.forward.act_split (q := ActiveMap.id j) (s.suffixEq l e) (s.suffixEq l' e)
    (s.leftWord_suffixCut f e).toSplits, A.forward.act_id, tensorHom_id]
  rfl

def regular : Bimodule A.rev A where
  obj l r := A.obj (s.width l r)
  leftAction := s.flip.regularAction A.rev
  rightAction := s.regularAction A
  hasUnitLiftL := ⟨s.flip.hasUnitLift A.rev _⟩
  hasUnitLiftR := ⟨s.hasUnitLift A _⟩
  act_act f g := by
    rw [s.reverse_act, s.reverse_act]
    change _ ≫ A.forward.act (s.rightWord _ g) = A.forward.act (s.rightWord _ g) ≫ _
    erw [← A.forward.act_seq, ← A.forward.act_seq, s.leftWord_rightWord]
  actL := s.actL A
  actR := s.flip.actL A.rev

  split_comm := by
    intro l r i j k t hl hr
    rw [s.reverse_split, s.reverse_split]
    have h := (Nat.add_comm ..).trans hl
    dsimp only [regularAction]
    monoidal_diagram_light +full [A.forward.coassoc j (s.width i k) t (s.width l k) (s.width i r)
      (s.prefixEq k h) (s.suffixEq i hr) (s.suffixEq l hr) (s.prefixEq r h)]

def along {A B : BarAlgebra} (f : A ⟶ B) :
    (s.regular A).HomOver (s.regular B) (BarAlgebra.reverse.map f) f where
  app l r := f.app (s.width l r)
  right _ := {
    act g := f.act (s.rightWord _ g)
    split _ _ _ := f.split _ _ _ }
  left _ := {
    act g := (BarAlgebra.reverse.map f).act (s.flip.rightWord _ g)
    split _ _ _ := (BarAlgebra.reverse.map f).split _ _ _ }

def reindex (t : MarkedLength) : s.regular A ⟶ t.regular A :=
  eqToHom (congrArg (fun r => r.regular A) (Subsingleton.elim s t))

lemma reindex_app (t : MarkedLength) (l r) :
    (s.reindex A t).app l r =
      eqToHom (congrArg A.obj ((s.length l r).trans (t.length l r).symm)) := by
  obtain rfl := Subsingleton.elim s t
  rw [reindex, eqToHom_refl, eqToHom_refl]
  rfl

end MarkedLength

/-- The regular bimodule. -/
abbrev regular := MarkedLength.plain.regular

namespace regular
variable (A : BarAlgebra)

/-- Its vertical algebra is A[1]. -/

abbrev along {A B : BarAlgebra} (f : A ⟶ B) :
    (regular A).HomOver (regular B) (BarAlgebra.reverse.map f) f :=
  MarkedLength.plain.along f

def swapMap : (regular A).swap ⟶ regular A.rev :=
  MarkedLength.plain.flip.reindex A.rev MarkedLength.plain

lemma swapMap_vert : (swapMap A).app 0 0 = 𝟙 (A.obj 1) := by
  erw [MarkedLength.reindex_app, eqToHom_refl]
  rfl

private lemma one_action (w : ActiveMap 1 1) : A.forward.act w = 𝟙 _ := by
  have e : w = .id _ := by
    refine ActiveMap.ext fun i h => ?_
    rcases i with _|(_|i)
    · rw [w.first, ActiveMap.first]
    · exact w.last.trans (ActiveMap.id 1).last.symm
    · omega
  rw [e, A.forward.act_id]

abbrev unitLift : ((regular A).rightAction 0).UnitLift :=
  MarkedLength.plain.hasUnitLift A 0

lemma unitLift_contract :
    (unitLift A).app 1 ≫ ((regular A).rightAction 0).act (.contract 1) = 𝟙 (A.obj 1) :=
  (A.forward.act_seq _ _).symm.trans (one_action A _)

lemma legR : (regular A).legR = 𝟙 _ := by
  unfold Bimodule.legR ModuleAction.leg
  erw [← (unitLift A).ho_app 1, ← ho_comp, unitLift_contract, ho_id]

abbrev leftUnitLift : ((regular A).leftAction 0).UnitLift :=
  MarkedLength.plain.flip.hasUnitLift A.rev 0

lemma leftUnitLift_contract :
    (leftUnitLift A).app 1 ≫ ((regular A).leftAction 0).act (.contract 1) = 𝟙 (A.obj 1) :=
  (A.rev.forward.act_seq _ _).symm.trans (one_action A.rev _)

lemma legL : (regular A).legL = 𝟙 _ := by
  unfold Bimodule.legL ModuleAction.leg
  erw [← (leftUnitLift A).ho_app 1, ← ho_comp, leftUnitLift_contract, ho_id]

end regular

namespace ModuleAction.UnitLift

variable {A : BarAlgebra} {x : ℕ → BigradedDG.Morita.DGAlgebra} {P : ModuleAction A x}
  (v : P.UnitLift)
  (s : MarkedLength) (l : ℕ)

/-- Map from the regular arm. -/
def regularMap (r : ℕ) : A.obj (s.width l r) ⟶ x r :=
  v.app _ ≫ P.act (s.erase l r)

lemma regularMap_respectsAction :
    (s.regularAction A l).RespectsAction P (𝟙 _) (v.regularMap s l) where
  act f := by
    unfold regularMap
    change A.forward.act (s.rightWord l f) ≫ _ = _
    rw [← assoc, v.act, assoc, assoc, ← P.act_seq, ← P.act_seq]
    erw [s.joinTail_erase (.id l) f]
  split i j h := by
    unfold regularMap
    rw [BarAlgebra.Map.id_app, tensorHom_id, assoc,
      P.act_split (q := ActiveMap.id j) (s.suffixEq l h) h (s.erase_suffixCut l h).toSplits,
      A.forward.act_id, tensorHom_id, ← assoc, v.split, assoc, ← MonoidalCategory.comp_whiskerRight]
    rfl

end ModuleAction.UnitLift

end

end OAI.CategoryTheory.HorizontalBar
