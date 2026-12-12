import OAI.CategoryTheory.HorizontalBar.DiagonalRealization
import OAI.CategoryTheory.HorizontalBar.RegularBimodule

/-!
Realizing the universal bar composes bimodules. A resolution against the regular bimodule supplies
the unit comparison.
-/

/-!
## Graft resolving against the right regular

In simplicial degree n take M with n+1 extra letters on the right. This contracts onto M.
Here we give the simplicial bimodule, graft structure, and augmentation.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B : BarAlgebra}

namespace RegularResolution

open MarkedLength

variable {x : ℕ → BigradedDG.Morita.DGAlgebra} (P : ModuleAction B x)

def rightAction (n : ℕ) : ModuleAction B (fun r => x (plain.width n r)) where
  act g := P.act (plain.rightWord n g).toLastPreserving
  split _ _ h := P.split _ _ (plain.suffixEq n h)
  act_id _ := by rw [plain.rightWord_id]; exact P.act_id _
  act_seq g g' := by
    rw [←plain.rightWord_seq]
    exact P.act_seq _ _
  act_split h e s :=
    P.act_split (plain.suffixEq n h) (plain.suffixEq n e)
      (plain.suffixCut (.id n) ⟨s, h, e⟩).toSplits
  split_zero _ := P.split_zero _
  coassoc _ _ _ _ _ _ _ _ _ := P.coassoc ..
  weakEq _ _ _ := P.weakEq _ _ _

lemma hasUnitLift (n) (v : P.HasUnitLift) : (rightAction P n).HasUnitLift := by
  obtain ⟨v⟩ := v
  refine ⟨⟨fun r => B.forward.act (plain.insertPrefix n r) ≫ v.app _, ?_, ?_⟩⟩
  · intro i j g
    change _ = (_ ≫ _) ≫ P.act (plain.rightWord n g.toLastPreserving).toLastPreserving
    rw [assoc, ← v.act, ←assoc, ← B.forward.act_seq, ←assoc, ← B.forward.act_seq,
      plain.insertPrefix_rightWord]

  · intro k i j h
    change (_ ≫ _) ≫ P.split _ _ (plain.suffixEq n h) = _
    rw [assoc, v.split, ← assoc, B.forward.act_split (q := ActiveMap.id j)
      h (plain.suffixEq n h) (plain.insertPrefix_suffixCut n h).toSplits,
      B.forward.act_id, tensorHom_id, assoc, comp_whiskerRight]

lemma shift_respectsAction {n m} (f : SimplexMap n m) :
    (rightAction P n).RespectsAction (rightAction P m) (𝟙 _)
      (fun r => P.act (plain.joinTail f (.id r))) where
  act g := by
    change P.act (plain.joinTail (.id n) g) ≫ _ =
      _ ≫ P.act (plain.joinTail (.id m) g)
    rw [← P.act_seq, ← P.act_seq, plain.joinTail_seq, plain.joinTail_seq,
      SimplexMap.id_seq, SimplexMap.seq_id, LastPreserving.seq_id, LastPreserving.id_seq]
  split i j h := by
    change _ ≫ P.split _ _ (plain.suffixEq m h) =
      P.split _ _ (plain.suffixEq n h) ≫ _
    rw [P.act_split (p := plain.joinTail f (.id i)) (q := ActiveMap.id j)
      (plain.suffixEq n h) (plain.suffixEq m h)
      (plain.suffixCut f (SimplexMap.id_bisects h)).toSplits,
      B.forward.act_id, BarAlgebra.Map.id_app]

lemma close (n) :
    (rightAction P n).RespectsAction P (𝟙 _) (fun r => P.act (plain.erase n r)) where
  act g := by
    change P.act (plain.joinTail (.id n) g) ≫ _ = _
    rw [← P.act_seq, plain.joinTail_erase, P.act_seq]
  split i j h := by
    rw [P.act_split (q := ActiveMap.id j) (plain.suffixEq n h) h
      (plain.erase_suffixCut n h).toSplits,
      B.forward.act_id, BarAlgebra.Map.id_app]
    rfl

variable (M : Bimodule A B)

def term (n : ℕ) : Bimodule A B where
  obj l r := M.obj l (plain.width n r)
  leftAction _ := M.leftAction _
  rightAction l := rightAction (M.rightAction l) n
  hasUnitLiftL := M.left_hasUnitLift _
  hasUnitLiftR := RegularResolution.hasUnitLift _ _ M.hasUnitLiftR
  act_act _ _ := M.act_act _ _
  actL _ _ _ _ := M.actL _ _ _ _
  actR _ _ _ _ := M.actR _ _ _ _
  split_comm _ _ _ _ _ _ := M.split_comm _ _ _ _ _ _

def shift {n m} (f : SimplexMap n m) : term M n ⟶ term M m where
  app l r := (M.rightAction l).act (plain.joinTail f (.id r))
  left _ := M.swap.actL_respectsRight _
  right _ := shift_respectsAction _ f

def augment (n) : term M n ⟶ M where
  app l r := (M.rightAction l).act (plain.erase n r)
  left _ := M.swap.actL_respectsRight _
  right _ := close _ n

def diagram : SimplexOp ⥤ Bimodule A B :=
  simplicialObj (term M) (shift M)
    (fun n => Bimodule.HomOver.ext fun l r => by
      change (M.rightAction l).act _ = 𝟙 _
      rw [plain.joinTail_id, ModuleAction.act_id])
    (fun f g => Bimodule.HomOver.ext fun l r => by
      change (M.rightAction l).act _ = (M.rightAction l).act _ ≫ (M.rightAction l).act _
      rw [← ModuleAction.act_seq, plain.joinTail_seq, LastPreserving.seq_id])

lemma step {n m} (f : SimplexMap n m) (l r) :
    ((diagram M).map f.toHom).app l r = (M.rightAction l).act (plain.joinTail f (.id r)) := by
  unfold diagram
  rw [simplicialObj_map_toHom]
  rfl

def aug : diagram M ⟶ (Functor.const SimplexOp).obj M :=
  simplicialMap (augment M) fun f => by
    change _ = _ ≫ 𝟙 M
    rw [comp_id]
    apply Bimodule.HomOver.ext
    intro l r
    rw [Bimodule.comp_app, step]
    change _ ≫ (M.rightAction l).act (plain.erase _ _) = (M.rightAction l).act (plain.erase _ _)
    rw [← ModuleAction.act_seq, plain.joinTail_erase, LastPreserving.seq_id]

def barPresentation : BarPresentation M (HorizontalBar.regular B) (diagram M) where
  cut l r _ _ h := (M.rightAction l).split _ _ (plain.prefixEq r h)
  weakEq l _ _ _ _ := (M.rightAction l).weakEq _ _ _
  match_cut l r i t j a b ha hb h k := by
    change _ = _ ≫ _ ◁ₘ ((plain.flip.regularAction B.rev r).split j t hb ≫ (β_ _ _).hom)
    erw [plain.reverse_split, assoc, SymmetricCategory.symmetry, comp_id]
    erw [←assoc]
    exact (M.rightAction l).coassoc i t (plain.width j r) a (plain.width b r) ha
      (plain.prefixEq r ((Nat.add_comm ..).trans hb))
      (plain.prefixEq r h) (plain.prefixEq r k)
  move := by
    intro l r n m i j i' j' f p q s
    rw [step]
    change _ = _ ≫ (_ ⊗ₘ (plain.flip.regularAction B.rev r).act q)
    rw [plain.reverse_act]
    apply (M.rightAction l).act_split
    rw [plain.leftWord_simplexMap]
    exact (plain.prefixCut (.id r) s).toSplits
  actL f r _ _ h := M.actL f _ _ (plain.prefixEq r h)

  actR := by
    intro r r' n g l i j h
    change (M.rightAction l).act (plain.joinTail (.id n) g) ≫ _ = _
    erw [(M.rightAction l).act_split (p := .id i) (q := plain.rightWord j g)
      (plain.prefixEq r h) (plain.prefixEq r' h)
      (plain.prefixCut g.toSimplexMap (SimplexMap.id_bisects h)).toSplits,
      ModuleAction.act_id, id_tensorHom]
    rfl
  splitL l l' r i j e h := by
    monoidal_diagram_light +full [M.split_comm l l' i (plain.width j r) e (plain.prefixEq r h)]
  splitR := by
    intro n r l r₁ r₂ i j e h
    monoidal_diagram_light +full [
      (M.rightAction l).coassoc i (plain.width j r₁) r₂ (plain.width n r₁) (plain.width j r)
        (plain.prefixEq r₁ h) (plain.suffixEq j e) (plain.suffixEq n e) (plain.prefixEq r h)]

variable {M}
variable {A' B' : BarAlgebra} {M' : Bimodule A' B'} {a : A ⟶ A'} {b : B ⟶ B'}
  (u : M.HomOver M' a b)

def termOver (n) : (term M n).HomOver (term M' n) a b where
  app l r := u.app l (plain.width n r)
  left _ := u.left _
  right l := {
    act _ := (u.right l).act _
    split _ _ _ := (u.right l).split _ _ _ }

def diagramMapOver : DiagramMapOver (diagram M) (diagram M') a b :=
  simplicialMapOver (termOver u) (fun f l r => by rw [step, step]; exact (u.right l).act _)

lemma aug_diagramMapOver (n : SimplexOp) (l r) :
    ((aug M).app n).app l r ≫ u.app l r =
      ((diagramMapOver u).app n).app l r ≫ ((aug M').app n).app l r :=
  (u.right l).act _

lemma sends :
    (barPresentation M).PreservesCuts (barPresentation M') u (regular.along b)
      (diagramMapOver u) where
  cut l _ _ _ _ := (u.right l).split _ _ _

end RegularResolution

end

end OAI.CategoryTheory.HorizontalBar

/-! Sew via canonical bar and realization. -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal Realization
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor
local notation "ice" => Functor.const HorizontalBar.SimplexOp

variable [HasUniversalBars]
variable {A B C A' B' C' : BarAlgebra}
    {M : Bimodule A B} {N : Bimodule B.rev C} {Z : SimplicialBimodule A C}
    {M' : Bimodule A' B'} {N' : Bimodule B'.rev C'} {Z' : SimplicialBimodule A' C'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}

noncomputable def barTensor (M : Bimodule A B) (N : Bimodule B.rev C) : Bimodule A C :=
  realizeBimodule (bar M N)

namespace barTensor

variable (M N)

noncomputable def jointMap (l r : ℕ) :
    M.obj l 0 ⊗ N.obj 0 r ⟶ (barTensor M N).obj l r :=
  (bar.base M N l r).inv ≫ (includeBimoduleZero (bar M N)).app l r

lemma cut_jointMap (l r) :
    (bar.barPresentation M N).cut l r 0 0 rfl ≫ jointMap M N l r =
      (includeBimoduleZero (bar M N)).app l r :=
  (bar.base M N l r).hom_inv_id_assoc _

lemma split_first {l} (i j r) (h : i+j = l) :
    jointMap M N l r ≫ ((barTensor M N).leftAction r).split i j h =
      (M.leftAction 0).split i j h ▷ₘ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫
          jointMap M N i r ▷ₘ _ := by
  have := (bar.universal M N).iso_zero l r
  rw [← cancel_epi ((bar.barPresentation M N).cut l r 0 0 rfl)]
  monoidal_diagram_light +full [
    ← (bar.barPresentation M N).splitL i j r 0 0 h rfl,
    cut_jointMap, ((includeBimoduleZero (bar M N)).left r).split' i j h]

noncomputable def insertLeft (l : ℕ) :
    M.obj l 0 ⟶ (barTensor M N).obj l 0 :=
  HorizontalBar.inLeft _ _ ≫ jointMap M N l 0

noncomputable def insertRight (r : ℕ) :
    N.obj 0 r ⟶ (barTensor M N).obj 0 r :=
  HorizontalBar.inRight _ _ ≫ jointMap M N 0 r

noncomputable abbrev inLeft : M.vertex ⟶ (barTensor M N).vertex := insertLeft M N 0

noncomputable abbrev inRight : N.vertex ⟶ (barTensor M N).vertex := insertRight M N 0

lemma insertLeft_eq (l) :
    insertLeft M N l =
      bar.placeL M N l 0 ≫ (includeBimoduleZero (bar M N)).app l 0 := by
  rw [insertLeft, jointMap, bar.placeL, assoc]

lemma insertRight_eq (r) :
    insertRight M N r =
      bar.placeR M N 0 r ≫ (includeBimoduleZero (bar M N)).app 0 r := by
  rw [insertRight, jointMap, bar.placeR, assoc]

lemma leftRespectsAction :
    (M.leftAction 0).RespectsAction ((barTensor M N).leftAction 0) (𝟙 _) (insertLeft M N) := by
  rw [funext (insertLeft_eq M N)]
  exact (bar.placeL_respectsAction M N 0).comp ((includeBimoduleZero (bar M N)).left 0) (id_comp _)

lemma rightRespectsAction :
    (N.rightAction 0).RespectsAction ((barTensor M N).rightAction 0) (𝟙 _) (insertRight M N) := by
  rw [funext (insertRight_eq M N)]
  exact (bar.placeR_respectsAction M N 0).comp ((includeBimoduleZero (bar M N)).right 0) (id_comp _)

lemma legL :
    M.legL ≫ ho (barTensor.inLeft M N) = (barTensor M N).legL :=
  (leftRespectsAction M N).leg.trans
    ((congrArg (· ≫ _) (ho_id _)).trans (id_comp _))

lemma legR :
    N.legR ≫ ho (barTensor.inRight M N) = (barTensor M N).legR :=
  (rightRespectsAction M N).leg.trans
    ((congrArg (· ≫ _) (ho_id _)).trans (id_comp _))

variable {M N}
variable (u : M.HomOver M' a b)
    (v : N.HomOver N' (BarAlgebra.reverse.map b) c)

noncomputable def map : (barTensor M N).HomOver (barTensor M' N') a c :=
  over (bar.diagramMapOver u v)

lemma jointMap_map (l r) :
    jointMap M N l r ≫ (map u v).app l r =
      (u.app l 0 ⊗ₘ v.app 0 r) ≫ jointMap M' N' l r := by
  have := (bar.universal M N).iso_zero l r
  rw [← cancel_epi ((bar.barPresentation M N).cut l r 0 0 rfl),
    ← assoc, cut_jointMap, map, over_includeBimoduleZero, ←assoc _ (u.app _ _ ⊗ₘ _),
    ← (bar.preservesCuts u v).cut, assoc, cut_jointMap]

lemma insertLeft_map (l) :
    insertLeft M N l ≫ (map u v).app l 0 = u.app l 0 ≫ insertLeft M' N' l := by
  rw [insertLeft, insertLeft, assoc, jointMap_map, ←assoc, inLeft_to, assoc]

lemma insertRight_map (r) :
    insertRight M N r ≫ (map u v).app 0 r = v.app 0 r ≫ insertRight M' N' r := by
  rw [insertRight, insertRight, assoc, jointMap_map, ←assoc, inRight_to, assoc]

lemma inLeft_map :
    barTensor.inLeft M N ≫ (map u v).app 0 0 = u.app 0 0 ≫ barTensor.inLeft M' N' :=
  insertLeft_map u v 0

lemma inRight_map :
    barTensor.inRight M N ≫ (map u v).app 0 0 = v.app 0 0 ≫ barTensor.inRight M' N' :=
  insertRight_map u v 0

lemma map_weakEq (wb : WeakEq b) (wu : WeakEq (u.app 0 0)) (wv : WeakEq (v.app 0 0)) :
    WeakEq ((map u v).app 0 0) :=
  over_weakEq _ _ _ ((bar.preservesCuts u v).vertical_weakEq wb wu wv)

lemma map_comp
    {A'' B'' C'' : BarAlgebra} {M'' : Bimodule A'' B''} {N'' : Bimodule B''.rev C''}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {c' : C' ⟶ C''}
    {a'' : A ⟶ A''} {b'' : B ⟶ B''} {c'' : C ⟶ C''}
    (u' : M'.HomOver M'' a' b') (v' : N'.HomOver N'' (BarAlgebra.reverse.map b') c')
    (u'' : M.HomOver M'' a'' b'') (v'' : N.HomOver N'' (BarAlgebra.reverse.map b'') c'')

    (hu : ∀ l r, u.app l r ≫ u'.app l r = u''.app l r)
    (hv : ∀ l r, v.app l r ≫ v'.app l r = v''.app l r)
    (l r) :
    (map u v).app l r ≫ (map u' v').app l r = (map u'' v'').app l r :=
  (functor.map_comp ((bar.diagramMapOver u v).eval l r) ((bar.diagramMapOver u' v').eval l r)).symm.trans
    (congrArg functor.map (show _ = (bar.diagramMapOver u'' v'').eval l r from
      NatTrans.ext <| funext fun _ => bar.comp_diagramMapOver_app hu hv _ _ _))

end barTensor

namespace BarPresentation
variable (g : BarPresentation M N Z)

noncomputable def toBar : Z ⟶ bar M N :=
  ((bar.universal M N).lift g (𝟙 M) (𝟙 N)).toNat

lemma toBar_cut {n} (l r i j) (h : i+j = n) :
    ((toBar g).app (simplex n)).app l r ≫ (bar.barPresentation M N).cut l r i j h =
      g.cut l r i j h := by
  refine (((bar.universal M N).preservesCuts_lift g (𝟙 M) (𝟙 N)).cut l r i j h).trans ?_
  rw [Bimodule.id_app, Bimodule.id_app, id_tensorHom_id, comp_id]

lemma toBar_weakEq (n : HorizontalBar.SimplexOp) (l r) : WeakEq (((toBar g).app n).app l r) := by
  obtain ⟨⟨n⟩⟩ := n
  apply ((bar.barPresentation M N).weakEq l r n 0 rfl).left.mp
  erw [toBar_cut]
  exact g.weakEq _ _ _ _ _

noncomputable def comparison : realizeBimodule Z ⟶ barTensor M N :=
  (bimoduleFunctor A C).map (toBar g)

lemma comparison_weakEq : WeakEq (comparison g) :=
  homotopical_bimoduleFunctor A C (f := toBar g) fun n => toBar_weakEq g n 0 0

lemma leading_comparison (l r) :
    (includeBimoduleZero Z).app l r ≫ (comparison g).app l r =
      g.cut l r 0 0 rfl ≫ barTensor.jointMap M N l r := by
  refine (over_includeBimoduleZero (.ofNat (toBar g)) l r).trans ?_
  rw [←toBar_cut, assoc, barTensor.cut_jointMap]
  rfl

lemma PreservesCuts.natural {g : BarPresentation M N Z} {g' : BarPresentation M' N' Z'}
    {u : M.HomOver M' a b} {v : N.HomOver N' (BarAlgebra.reverse.map b) c}
    {w : DiagramMapOver Z Z' a c} (s : g.PreservesCuts g' u v w)
    (l r) :
    (comparison g).app l r ≫ (barTensor.map u v).app l r =
      (over w).app l r ≫ (comparison g').app l r := by
  change functor.map ((DiagramMapOver.ofNat (toBar g)).eval l r) ≫
    functor.map ((bar.diagramMapOver u v).eval l r) =
      functor.map (w.eval l r) ≫ functor.map ((DiagramMapOver.ofNat (toBar g')).eval l r)
  rw [←functor.map_comp, ←functor.map_comp]
  refine congrArg functor.map (NatTrans.ext <| funext ?_)
  rintro ⟨⟨n⟩⟩
  change ((toBar g).app (simplex n)).app l r ≫
    ((bar.diagramMapOver u v).app (simplex n)).app l r =
      (w.app (simplex n)).app l r ≫ ((toBar g').app (simplex n)).app l r
  refine (bar.universal M' N').ext fun i j h => ?_

  rw [assoc, assoc, (bar.preservesCuts u v).cut, toBar_cut, s.cut, ←assoc, toBar_cut]

end BarPresentation
end

namespace RegularResolution
open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal Realization Opposite
open scoped Whiskering DG.Ho
attribute [local irreducible] functor
local notation "ice" => Functor.const HorizontalBar.SimplexOp

section

open MarkedLength Simplicial

variable {n m : ℕ}

def contractionMap (t : SimplexMap 1 n) : LastPreserving (n+1) (n+1) where
  cut i := if i ≤ n ∧ t i = 0 then i else n+1
  mono := by
    intro i j h; dsimp
    by_cases e : j ≤ n ∧ t j = 0
    · have e' : i ≤ n ∧ t i = 0 :=
        ⟨h.trans e.1, Nat.eq_zero_of_le_zero ((t.mono h).trans e.2.le)⟩
      simpa [e, e'] using h
    · rw [ite_eq_right e]
      split <;> omega
  le _ := by split <;> omega
  top i h := by rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  last := by rw [ite_eq_right (by omega)]

lemma contractionMap_cut (t : SimplexMap 1 n) (i) (hi : i ≤ n) :
    contractionMap t i = if t i = 0 then i else n+1 := by
  change (if i ≤ n ∧ _ then _ else _) = _
  simp only [hi, true_and]

private lemma lastPreserving_ext {k} {p q : LastPreserving k (n+1)} (h : ∀ i, i ≤ n → p i = q i) :
    p = q :=
  LastPreserving.ext fun i hi => by
    rcases hi.eq_or_lt with e|e
    · subst i; rw [p.last, q.last]
    · exact h i (Nat.le_of_lt_succ e)

lemma graphClass_contractionMap (t : SimplexMap 1 n) (f : SimplexMap n m) :
    (contractionMap t).seq (plain.joinTail f (.id 0)) =
      (plain.joinTail f (.id 0)).seq (contractionMap (t.seq f)) := by
  refine lastPreserving_ext fun i hi => ?_
  have h : plain.joinTail f (.id 0) i = f i := plain.first _ _ i hi
  change contractionMap t (plain.joinTail f (.id 0) i) =
    plain.joinTail f (.id 0) (contractionMap (t.seq f) i)
  rw [h, contractionMap_cut _ _ (f.le i), contractionMap_cut _ _ hi, SimplexMap.seq_apply]
  split
  · exact h.symm
  · exact (plain.joinTail f (.id 0)).last.symm

lemma contractionMap_zero (i : SimplexCategory) :
    contractionMap (SimplexMap.ofToHom (constantEndpoint i 0).op) = .id _ :=
  lastPreserving_ext fun k h => by
    rw [contractionMap_cut _ _ h]
    exact (SimplexMap.id_at (Nat.le_succ_of_le h)).symm

lemma contractionMap_one (i : SimplexCategory) :
    contractionMap (SimplexMap.ofToHom (constantEndpoint i 1).op) =
      (plain.erase i.len 0).seq (.empty _) :=
  lastPreserving_ext fun k h => by
    rw [contractionMap_cut _ _ h]
    rfl

end

variable {A B : BarAlgebra} (M : Bimodule A B)

lemma row_move (l) {i j : HorizontalBar.SimplexOp} (f : i ⟶ j) :
    (row (diagram M) l 0).map f =
      (M.rightAction l).act (MarkedLength.plain.joinTail (SimplexMap.ofToHom f) (.id 0)) := by
  rw [← SimplexMap.toHom_of f, SimplexMap.of_toHom]
  exact step M _ _ _

noncomputable def retraction (l) : (ice).obj (M.obj l 0) ⟶ row (diagram M) l 0 where
  app i := (M.rightAction l).act (.empty (i.unop.len+1))
  naturality _ _ f := by
    change 𝟙 _ ≫ _ = _
    erw [id_comp, row_move, ←ModuleAction.act_seq, LastPreserving.eq_empty ((LastPreserving.empty _).seq _)]; rfl

noncomputable def contraction (l) :
    IntervalHomotopy (row (diagram M) l 0) (row (diagram M) l 0) where
  atTime t := (M.rightAction l).act (contractionMap (SimplexMap.ofToHom t.op))
  nat g t := by
    erw [row_move, ←ModuleAction.act_seq, ←ModuleAction.act_seq, graphClass_contractionMap, op_comp,
        SimplexMap.of_comp]

lemma fold (l) :
    DeformationRetract ((DiagramMapOver.ofNat (RegularResolution.aug M)).eval l 0) := by
  refine ⟨retraction M l, NatTrans.ext (funext fun i => ?_), contraction M l, 1, 0,
    NatTrans.ext (funext fun i => ?_), NatTrans.ext (funext fun i => ?_)⟩
  · change (M.rightAction l).act (.empty _) ≫
      (M.rightAction l).act (MarkedLength.plain.erase i.unop.len 0) = 𝟙 _
    erw [←ModuleAction.act_seq, LastPreserving.eq_empty ((LastPreserving.empty _).seq _),
      ←LastPreserving.eq_empty (.id 0), ModuleAction.act_id]
  · change (M.rightAction l).act (contractionMap (SimplexMap.ofToHom
          (constantEndpoint i.unop 1).op)) =
      (M.rightAction l).act _ ≫ (M.rightAction l).act _
    rw [contractionMap_one, ModuleAction.act_seq]
  · change (M.rightAction l).act (contractionMap (SimplexMap.ofToHom
          (constantEndpoint i.unop 0).op)) = 𝟙 _
    rw [contractionMap_zero, ModuleAction.act_id]

noncomputable def collapse : realizeBimodule (diagram M) ⟶ M :=
  (bimoduleFunctor A B).map (RegularResolution.aug M) ≫ (base A B).app M

lemma weakEq_collapse : WeakEq (collapse M) :=
  (calibrated.deformationRetract (fold M 0)).comp (.iso (constantOut.app _))

lemma weakEq_collapse_app (l) : WeakEq ((collapse M).app l 0) :=
  (calibrated.deformationRetract (fold M l)).comp (.iso (constantOut.app _))

noncomputable def inject (l) : M.obj l 1 ⟶ (realizeBimodule (diagram M)).obj l 0 :=
  (includeBimoduleZero (diagram M)).app l 0

lemma inject_collapse (l) :
    inject M l ≫ (collapse M).app l 0 = (M.rightAction l).act (.contract 1) := by
  refine (includeZero_inducedMap (X := M.obj l 0)
      ((DiagramMapOver.ofNat (RegularResolution.aug M)).eval l 0)).trans ?_
  exact congrArg (M.rightAction l).act (LastPreserving.eq_contract (n := 1) _)

noncomputable def sectionZero (l) : M.obj l 0 ⟶ (realizeBimodule (diagram M)).obj l 0 :=
  (M.rightAction l).act (.empty 1) ≫ inject M l

lemma section_collapse (l) :
    sectionZero M l ≫ (collapse M).app l 0 = 𝟙 _ := by
  rw [sectionZero, assoc, inject_collapse, ←ModuleAction.act_seq, LastPreserving.eq_contract
      ((LastPreserving.empty _).seq _),
    ← LastPreserving.eq_contract (.id 0), ModuleAction.act_id]

lemma weakEq_section (l) : WeakEq (sectionZero M l) := by
  rw [←(weakEq_collapse_app M l).left, section_collapse]; exact .iso _

section
variable {M} {A' B' : BarAlgebra} {M' : Bimodule A' B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (u : M.HomOver M' a b)

noncomputable def induced :
    (realizeBimodule (diagram M)).HomOver (realizeBimodule (diagram M')) a b :=
  over (diagramMapOver u)

lemma inject_natural (l) :
    inject M l ≫ (induced u).app l 0 = u.app l 1 ≫ inject M' l :=
  over_includeBimoduleZero (diagramMapOver u) l 0

lemma section_natural (l) :
    sectionZero M l ≫ (induced u).app l 0 = u.app l 0 ≫ sectionZero M' l := by
  rw [sectionZero, sectionZero, assoc, inject_natural, ←assoc, (u.right l).act, assoc]

private lemma descend_natural {x y : SimplicialAlgebra} {X Y : BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ Y)
    (d : x ⟶ (ice).obj X) (e : y ⟶ (ice).obj Y)
    (g : x ⟶ y)
    (h : ∀ i, d.app i ≫ f = g.app i ≫ e.app i) :
    (functor.map d ≫ constantOut.app _) ≫ f =
      functor.map g ≫ functor.map e ≫ constantOut.app _ := by
  have k : d ≫ (ice).map f = g ≫ e := NatTrans.ext (funext h)
  rw [assoc, ←assoc (functor.map g), ←functor.map_comp, ←k, functor.map_comp, assoc]
  exact congrArg (_ ≫ ·) (constantOut.naturality f).symm

lemma collapse_natural (l) :
    (collapse M).app l 0 ≫ u.app l 0 =
      (induced u).app l 0 ≫ (collapse M').app l 0 :=
  descend_natural (u.app l 0)
    ((DiagramMapOver.ofNat (RegularResolution.aug M)).eval l 0)
      ((DiagramMapOver.ofNat (RegularResolution.aug M')).eval l 0)
    ((diagramMapOver u).eval l 0) fun i => aug_diagramMapOver u i l 0

end

variable [HasUniversalBars]

noncomputable def comparison :
    realizeBimodule (diagram M) ⟶ barTensor M (regular B) :=
  (barPresentation M).comparison

lemma weakEq_comparison : WeakEq (comparison M) :=
  (barPresentation M).comparison_weakEq

lemma inject_comparison (l) :
    inject M l ≫ (comparison M).app l 0 =
      (M.rightAction l).split 0 1 rfl ≫ barTensor.jointMap M (regular B) l 0 :=
  (barPresentation M).leading_comparison l 0

lemma section_comparison (l) :
    sectionZero M l ≫ (comparison M).app l 0 = barTensor.insertLeft M (regular B) l := by
  rw [sectionZero, assoc, inject_comparison, ←assoc, ModuleAction.act_empty_split]; rfl

lemma weakEq_one : WeakEq (barTensor.inLeft M (regular B)) := by
  rw [barTensor.inLeft, ← section_comparison]
  exact (weakEq_section M 0).comp (weakEq_comparison M)

lemma comparison_natural {M} {A' B' : BarAlgebra} {M' : Bimodule A' B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (u : M.HomOver M' a b) (l) :
    (comparison M).app l 0 ≫ (barTensor.map u (regular.along b)).app l 0 =
      (induced u).app l 0 ≫ (comparison M').app l 0 :=
  (sends u).natural l 0

end RegularResolution

end

end OAI.CategoryTheory.HorizontalBar
