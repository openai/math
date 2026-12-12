import OAI.CategoryTheory.BigradedDG.HorizontalTruncation
import OAI.CategoryTheory.HorizontalBar.Cotensor

/-!
The cuts of the strict cotensor are weak equivalences. The outer actions make the cotensor into a
universal bar presentation.
-/

/-! ## Cutting the cup is a weak equivalence -/

namespace OAI.CategoryTheory.HorizontalBar.Cotensor

noncomputable section

open _root_.CategoryTheory MonoidalCategory DG
open scoped Whiskering

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG BigradedDG.HorizontalTruncation

variable {A : BarAlgebra} {x : ℕ → Morita.DGAlgebra} {i j k l m n : ℕ}

/-! ## Sections -/

variable {X : ModuleAction A x} (V : X.UnitLift)

def sectionSplit (i j : ℕ) (h : i+j = n) : (x i).complex ⊗ (A.obj j).complex ⟶ (x n).complex :=
  multiplyTensor (X.act (start (by omega)).toLastPreserving) (A.forward.act (last (by omega)) ≫
      V.app n)

lemma sectionSplit_ret (i j : ℕ) (h : i+j = n) :
    sectionSplit V i j h ≫ ch (X.split i j h) = 𝟙 _ := by
  apply DFunLike.ext
  intro z
  apply multiplyTensor_section (X.act (start (by omega)).toLastPreserving)
    (A.forward.act (last (by omega)) ≫ V.app n) (X.split i j h)
    (A.unitIso.inv ≫ A.forward.act (empty i) ≫ V.app i)
    (A.unitIso.inv ≫ A.forward.act (empty j))
  · rw [X.act_split (p := .id i) (q := empty j) rfl h,
      X.act_id, X.split_zero]
    · monoidal_diagram
    · exact ⟨fun _ _ => rfl,
        fun t _ => show min (i+t) i = i + min t 0 by omega⟩
  · rw [Category.assoc, V.split, ← Category.assoc,
      A.forward.act_split (p := empty i) (q := .id j) (Nat.zero_add j) h,
      A.forward.act_id, A.forward.zero_split]
    · monoidal_diagram
    · exact ⟨fun t ht => show min (t-(n-j)) j = min t 0 by omega,
        fun t _ => show min (i+t-(n-j)) j = 0 + min t j by omega⟩

lemma sectionSplit_factor {t : ℕ} (h : i+j = n) (e : k+l = n) (g : k+t = i) :
    ∃ u, sectionSplit V i j h ≫ ch (X.split k l e) = ch (X.split k t g) ▷ₘ _ ≫ u := by
  let pad := A.forward.act (start (show t ≤ l by omega))
  refine ⟨multiplyTensor (X.act (.id k) ⊗ₘ pad)
    ((A.forward.act (last (by omega)) ≫ V.app n) ≫ X.split k l e), ?_⟩
  apply DFunLike.ext
  intro z
  refine multiplyTensor_factor (X.act (start (by omega)).toLastPreserving)
    (A.forward.act (last (by omega)) ≫ V.app n) (X.split k l e)
    (X.split k t g) (X.act (.id k) ⊗ₘ pad) ?_ z
  exact X.act_split g e
    ⟨fun a ha => show min a i = min a k by omega,
     fun a ha => show min (k+a) i = k + min a t by omega⟩

open CutIndex
variable (Y : LeftAction A) {p q r : CutIndex n}

def sec (h : p.i < q.i) :
    ((matchingDiagram X Y n).edge h).complex ⟶ ((matchingDiagram X Y n).obj q).complex :=
  (α_ _ _ _).inv ≫ sectionSplit V _ _ (early h) ▷ₘ (Y.obj q.j).complex

private lemma ch_hi (X : ModuleAction A x) (Y : LeftAction A) (h : p.i < q.i) :
    ch ((matchingDiagram X Y n).hi h) =
      ch (X.split _ _ (early h)) ▷ₘ (Y.obj q.j).complex ≫
      (α_ (x p.i).complex (A.obj (gap p q)).complex (Y.obj q.j).complex).hom := rfl

lemma sec_ret (h : p.i < q.i) :
    sec V Y h ≫ ch ((matchingDiagram X Y n).hi h) = 𝟙 _ := by
  rw [sec, ch_hi, Category.assoc, ← Category.assoc (_ ▷ₘ _),
    ← comp_whiskerRight, sectionSplit_ret, id_whiskerRight, Category.id_comp,
    CategoryTheory.Iso.inv_hom_id]

private lemma sec_fac (h : p.i < q.i) (k : q.i < r.i) :
    ∃ t, sec V Y k ≫ ch ((matchingDiagram X Y n).hi (h.trans k)) =
      ch ((α_ _ _ _).inv ≫ X.split _ _ (early h) ▷ₘ _ ▷ₘ _) ≫ t := by
  obtain ⟨u, hu⟩ := sectionSplit_factor V (early k) (early (h.trans k)) (early h)
  refine ⟨u ▷ₘ _ ≫
    (α_ (x p.i).complex (A.obj (gap p r)).complex (Y.obj r.j).complex).hom, ?_⟩
  rw [sec, ch_hi, Category.assoc, ← Category.assoc (_ ▷ₘ _),
    ← comp_whiskerRight, hu, comp_whiskerRight, Category.assoc,
    ← Category.assoc]
  rfl

lemma hi_weakEq (X : ModuleAction A x) (Y : LeftAction A) (h : p.i < q.i) :
    WeakEq ((matchingDiagram X Y n).hi h) :=
  .comp ((X.weakEq _ _ (early h)).whiskerRight _) (.iso (α_ _ _ _).hom)

def triangularSection (n : ℕ) : (matchingDiagram X Y n).TriangularSection where
  sec h := sec V Y h
  ret h := sec_ret V Y h
  weakEq h := hi_weakEq X Y h
  triangular {p q r} h k _ _ _ hxy hxz := by
    have e : gap p q + gap q r = gap p r := by unfold gap; omega
    refine (matchingDiagram X Y n).triple h k
      ((α_ _ _ _).inv ≫ _ ◁ₘ Y.split _ _ (late k) ≫ (α_ _ _ _).inv)
      ((α_ _ _ _).inv ≫ (_ ◁ₘ A.forward.split _ _ e ≫ (α_ _ _ _).inv) ▷ₘ _)
      ((α_ _ _ _).inv ≫ X.split _ _ (early h) ▷ₘ _ ▷ₘ _)
      ?_ ?_ ?_ (sec_fac V Y h k) hxy hxz
    · dsimp only [matchingDiagram]
      monoidal_diagram [Y.coassoc _ _ _ _ _ e (late k) (late (h.trans k)) (late h)]
    · dsimp only [matchingDiagram]
      monoidal_diagram
    · dsimp only [matchingDiagram]
      monoidal_diagram [X.coassoc _ _ _ _ _ (early h) e (early k) (early (h.trans k))]

theorem weakEq_first (vac : X.HasUnitLift) (n : ℕ) : WeakEq (cut X Y 0 n (Nat.zero_add n)) := by
  obtain ⟨V⟩ := vac
  exact (triangularSection V Y n).weakEq_first

theorem weakEq_cut (vac : X.HasUnitLift) (hY : Y.Segal) (i j : ℕ) (h : i+j = n) :
    WeakEq (cut X Y i j h) := by
  apply (WeakEq.left (.comp
    ((X.weakEq _ _ (Nat.zero_add i)).whiskerRight _) (.iso (α_ _ _ _).hom))).mp
  rw [compatibility X Y 0 i j i n (Nat.zero_add i) h h (Nat.zero_add n)]
  exact .comp (weakEq_first Y vac n) ((hY i j h).whiskerLeft _)

end

end OAI.CategoryTheory.HorizontalBar.Cotensor

/-! ## Exterior actions and graft -/

namespace OAI.CategoryTheory.HorizontalBar.Cotensor

noncomputable section

open _root_.CategoryTheory MonoidalCategory DG
open scoped Whiskering

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

variable {A B C : BarAlgebra} {l l' m n : ℕ}

/-- Extensionality for the zero cut. -/
private lemma extZero {x : ℕ → BigradedDG.Morita.DGAlgebra} {X : ModuleAction B x}
    {Y : LeftAction B} {Z : BigradedDG.Morita.DGAlgebra}
    {f g : Z ⟶ limitObj X Y 0}
    (h : f ≫ cut X Y 0 0 rfl = g ≫ cut X Y 0 0 rfl) :
    f = g :=
  limitObj_ext X Y fun _ _ e => by obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e; exact h

lemma cut_zero_iso {x : ℕ → BigradedDG.Morita.DGAlgebra} (X : ModuleAction B x) (Y : LeftAction B) :
    IsIso (cut X Y 0 0 rfl) := by
  obtain ⟨f, g⟩ := (matchingDiagram X Y 0).lift (𝟭 _)
    (Z := x 0 ⊗ Y.obj 0)
    (fun p => eqToHom (by
      rcases p with ⟨i, j, h⟩
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      rfl))
    (fun {p q} h => by have := q.sum; omega)
  have e : f ≫ cut X Y 0 0 rfl = 𝟙 _ := g ⟨0, 0, rfl⟩
  exact ⟨⟨f, extZero (by rw [Category.assoc, e, Category.comp_id, Category.id_comp]), e⟩⟩

/-! ## Left action -/

variable (M : Bimodule A B) (Y : LeftAction B)

def actL (n : ℕ) (f : LastPreserving l l') :
    limitObj (M.rightAction l) Y n ⟶ limitObj (M.rightAction l') Y n :=
  lift _ _ (fun i j h => cut _ _ i j h ≫ (M.leftAction i).act f ▷ₘ _) (by
    intro i t j a b ha hb h e
    monoidal_diagram_light [M.actL f i t ha, compatibility (M.rightAction l) Y i t j a b ha hb h e])

lemma actL_cut (f : LastPreserving l l') (i j : ℕ) (h : i+j = n) :
    actL M Y n f ≫ cut _ _ i j h = cut _ _ i j h ≫ (M.leftAction i).act f ▷ₘ _ :=
  lift_cut ..

def splitL (n l₁ l₂ : ℕ) (e : l₁+l₂ = l) :
    limitObj (M.rightAction l) Y n ⟶ limitObj (M.rightAction l₁) Y n ⊗ A.obj l₂ :=
  liftT _ _
    (fun i j h =>
      cut _ _ i j h ≫ (M.leftAction i).split l₁ l₂ e ▷ₘ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv)
    (by
      intro i t j a b ha hb h g
      monoidal_diagram_light [M.split_comm l₁ l₂ i t e ha, compatibility (M.rightAction l) Y i t j a b ha hb h g])

lemma splitL_cut (l₁ l₂ : ℕ) (e : l₁+l₂ = l) (i j : ℕ) (h : i+j = n) :
    splitL M Y n l₁ l₂ e ≫ cut _ _ i j h ▷ₘ _ =
      cut _ _ i j h ≫ (M.leftAction i).split l₁ l₂ e ▷ₘ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv :=
  liftT_cut ..

set_option maxHeartbeats 800000 in
def left (n : ℕ) : ModuleAction A (fun l => limitObj (M.rightAction l) Y n) where
  act := actL M Y n
  split := splitL M Y n
  act_id l := limitObj_ext _ _ fun _ _ _ => by
    rw [actL_cut, ModuleAction.act_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  act_seq f g := limitObj_ext _ _ fun i j h => by
    monoidal_diagram_light [actL_cut, (M.leftAction i).act_seq f g]
  act_split {_ _ _ _ _ _ f p q} e d s :=
    limitObj_ext_t _ _ fun i j h => by
      monoidal_diagram_light [actL_cut, splitL_cut, (M.leftAction i).act_split (f := f) (p := p) (q := q) e d s]
  split_zero l := limitObj_ext_t _ _ fun i j h => by
    monoidal_diagram_light [splitL_cut, (M.leftAction i).split_zero l]
  coassoc a b c x y ax by' h e :=
    limitObj_ext_t _ _ fun i j _ => by
      monoidal_diagram_light [splitL_cut, (M.leftAction i).coassoc a b c x y ax by' h e]
  weakEq {l} l₁ l₂ e := by
    apply ((weakEq_first Y (M.right_hasUnitLift l₁) n).whiskerRight _).left.mp
    rw [splitL_cut]
    exact (weakEq_first Y (M.right_hasUnitLift l) n).comp
      (((M.leftAction 0).weakEq _ _ e).whiskerRight _ |>.comp (.iso _))

lemma move_left (f : SimplexMap n m) (g : Y.fixLast → f m = n) :
    (left M Y n).RespectsAction (left M Y m) (𝟙 _) (fun l => move (M.rightAction l) Y f g) where
  act {l l'} t := limitObj_ext _ _ (fun i j h => by
    obtain ⟨i', j', p, q, s⟩ := bisect f h
    dsimp only [left]
    monoidal_diagram_light [actL_cut,
      move_cut (M.rightAction l) Y g p s, move_cut (M.rightAction l') Y g p s, M.act_act t p])
  split {l} l₁ l₂ e := limitObj_ext_t _ _ (fun i j h => by
    obtain ⟨i', j', p, q, s⟩ := bisect f h
    dsimp only [left]
    rw [BarAlgebra.Map.id_app]
    monoidal_diagram_light [splitL_cut,
      move_cut (M.rightAction l) Y g p s, move_cut (M.rightAction l₁) Y g p s, M.actR p l₁ l₂ e])

lemma hasUnitLift_left (n : ℕ) : (left M Y n).HasUnitLift := by
  apply (move_left M Y (LastPreserving.empty n).toSimplexMap (fun _ => rfl)).hasUnitLift
  let c (l : ℕ) := cut (M.rightAction l) Y 0 0 rfl
  have iso (l : ℕ) : IsIso (c l) := cut_zero_iso _ _
  have m :
      (M.leftAction 0).RespectsAction (left M Y 0) (𝟙 _) (fun l => inLeft _ _ ≫ inv (c l)) := by
    constructor
    · intro l l' f
      apply (cancel_mono (c l')).mp
      dsimp only [left, c, inLeft]
      monoidal_diagram_light [actL_cut, IsIso.inv_hom_id (c l'), IsIso.inv_hom_id (c l)]
    · intro l l₁ l₂ e
      rw [BarAlgebra.Map.id_app]
      apply (cancel_mono (c l₁ ▷ₘ _)).mp
      dsimp only [left, c, inLeft]
      monoidal_diagram_light [splitL_cut, IsIso.inv_hom_id (c l), IsIso.inv_hom_id (c l₁)]
  exact m.hasUnitLift M.hasUnitLiftL

/-! ## Against a second bimodule -/

variable (N : Bimodule B.rev C) {r r' : ℕ}

private lemma sw {a b : ℕ} (h : a+b = n) : b+a = n := (Nat.add_comm ..).trans h

def leftAction (r : ℕ) : LeftAction B where
  fixLast := False
  obj j := N.obj j r
  split i j h := (N.leftAction r).split j i (sw h) ≫ (β_ _ _).hom
  zero_split j := by rw [ModuleAction.split_zero]; monoidal_diagram_light +full
  coassoc i j k a b hi hj h e := by
    have flip : B.forward.split i j hi = B.rev.forward.split j i (sw hi) ≫ (β_ _ _).hom :=
      B.rev.backward_split _ _ _ _
    monoidal_diagram_light [flip, (N.leftAction r).coassoc k j i b a (sw hj) (sw hi) (sw e) (sw h)]
  act f e _ := (N.leftAction r).act ⟨f.rev, f.rev_last.mpr e⟩
  act_id n := by
    rw [← (N.leftAction r).act_id n]
    exact congrArg _ (LastPreserving.ext_simplexMap (SimplexMap.rev_id n))
  act_seq f g _ _ _ _ _ _ := by
    rw [← (N.leftAction r).act_seq]
    exact congrArg _ (LastPreserving.ext_simplexMap (SimplexMap.rev_seq f g))
  act_split {_ _ _ _ _ _ f} p q s e _ e' _ := by
    have flip : B.forward.act p = B.rev.forward.act p.rev := B.rev.backward_act p
    rw [← Category.assoc, (N.leftAction r).act_split (f := ⟨f.rev, f.rev_last.mpr e⟩)
      (p := ⟨q.rev, q.rev_last.mpr e'⟩) (q := p.rev)
      s.rev.src s.rev.tgt s.rev.toSplits, flip]
    monoidal_diagram_light

abbrev component (n l r : ℕ) := limitObj (M.rightAction l) (leftAction N r) n

abbrev componentCut (l r i j : ℕ) (h : i+j = n) :
    component M N n l r ⟶ M.obj l i ⊗ N.obj j r :=
  cut (M.rightAction l) (leftAction N r) i j h

lemma cut_weakEquiv (l r i j : ℕ) (h : i+j = n) :
    WeakEq (componentCut M N l r i j h) :=
  weakEq_cut (leftAction N r) (M.right_hasUnitLift l)
    (fun _ _ h => ((N.leftAction r).weakEq _ _ (sw h)).comp (.iso (β_ _ _).hom)) i j h

lemma component_compatibility (l r i t j a b : ℕ) (ha : i+t = a) (hb : j+t = b)
    (h : a+j = n) (e : i+b = n) :
    componentCut M N l r a j h ≫ (M.rightAction l).split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom =
      componentCut M N l r i b e ≫ _ ◁ₘ ((N.leftAction r).split j t hb ≫ (β_ _ _).hom) :=
  compatibility _ (leftAction N r) i t j a b ha (sw hb) h e

def transition (f : SimplexMap n m) (l r : ℕ) :
    component M N n l r ⟶ component M N m l r :=
  move _ (leftAction N r) f False.elim

lemma transition_cut (l r : ℕ) {f : SimplexMap n m} {i j i' j' : ℕ}
    {p : LastPreserving i i'} {q : LastPreserving j j'} (s : f.Twins p q) :
    transition M N f l r ≫ componentCut M N l r i' j' s.tgt =
      componentCut M N l r i j s.src ≫ ((M.rightAction l).act p ⊗ₘ (N.leftAction r).act q) := by
  refine (move_cut _ (leftAction N r) False.elim p s).trans ?_
  have eq : (⟨q.rev.rev,q.rev.rev_last.mpr s.first⟩ : LastPreserving j j') = q :=
    LastPreserving.ext_simplexMap q.rev_rev
  nth_rw 1 [show (leftAction N r).act q.rev s.first (fun h => s.finish.mp (False.elim h)) =
    (N.leftAction r).act q from congrArg _ eq]

/-! ## Right action -/

private lemma leftAction_split (r i j : ℕ) (h : i+j = n) :
    (leftAction N r).split i j h = (N.leftAction r).split j i (sw h) ≫ (β_ _ _).hom := rfl

def actR (n l : ℕ) (f : LastPreserving r r') : component M N n l r ⟶ component M N n l r' :=
  lift _ _ (fun i j h => componentCut M N l r i j h ≫ _ ◁ₘ (N.rightAction j).act f) (by
    intro i t j a b ha hb h e
    rw [leftAction_split]
    monoidal_diagram_light [N.actR f j t (sw hb), component_compatibility M N l r i t j a b ha (sw hb) h e])

lemma actR_cut (l : ℕ) (f : LastPreserving r r') (i j : ℕ) (h : i+j = n) :
    actR M N n l f ≫ componentCut M N l r' i j h =
      componentCut M N l r i j h ≫ _ ◁ₘ (N.rightAction j).act f := lift_cut ..

def splitR (n l r₁ r₂ : ℕ) (e : r₁+r₂ = r) :
    component M N n l r ⟶ component M N n l r₁ ⊗ C.obj r₂ :=
  liftT _ _
    (fun i j h => componentCut M N l r i j h ≫ _ ◁ₘ (N.rightAction j).split r₁ r₂ e ≫
        (α_ _ _ _).inv)
    (by
      intro i t j a b ha hb h g
      rw [leftAction_split]
      monoidal_diagram_light [component_compatibility M N l r i t j a b ha (sw hb) h g, N.split_comm j t r₁ r₂ (sw hb) e])

lemma splitR_cut (l r₁ r₂ : ℕ) (e : r₁+r₂ = r) (i j : ℕ) (h : i+j = n) :
    splitR M N n l r₁ r₂ e ≫ componentCut M N l r₁ i j h ▷ₘ _ =
      componentCut M N l r i j h ≫ _ ◁ₘ (N.rightAction j).split r₁ r₂ e ≫ (α_ _ _ _).inv :=
        liftT_cut ..

set_option maxHeartbeats 800000 in
def right (n l : ℕ) : ModuleAction C (component M N n l) where
  act := actR M N n l
  split := splitR M N n l
  act_id r := limitObj_ext _ _ fun _ j _ => by
    monoidal_diagram_light [actR_cut, (N.rightAction j).act_id r]
  act_seq f g := limitObj_ext _ _ fun _ j _ => by
    monoidal_diagram_light [actR_cut, (N.rightAction j).act_seq f g]
  act_split {_ _ _ _ _ _ f p q} e d s :=
    limitObj_ext_t _ _ fun _ j _ => by
      monoidal_diagram_light [actR_cut, splitR_cut, (N.rightAction j).act_split (f := f) (p := p) (q := q) e d s]
  split_zero r := limitObj_ext_t _ _ fun _ j _ => by
    monoidal_diagram_light [splitR_cut, (N.rightAction j).split_zero r]
  coassoc a b c x y ax by' h e :=
    limitObj_ext_t _ _ fun _ j _ => by
      monoidal_diagram_light [splitR_cut, (N.rightAction j).coassoc a b c x y ax by' h e]
  weakEq {r} r₁ r₂ e := by
    apply ((cut_weakEquiv M N l r₁ n 0 rfl).whiskerRight _).left.mp
    rw [splitR_cut]
    exact (cut_weakEquiv M N l r n 0 rfl).comp (((N.rightAction 0).weakEq _ _ e).whiskerLeft
        _ |>.comp (.iso _))

lemma transition_right (f : SimplexMap n m) (l : ℕ) :
    (right M N n l).RespectsAction (right M N m l) (𝟙 _) (transition M N f l) where
  act {r r'} t := limitObj_ext _ _ (fun i j h => by
    obtain ⟨i', j', p, q, s⟩ := f.twins h
    dsimp only [right]
    monoidal_diagram_light [actR_cut,
      transition_cut M N l r s, transition_cut M N l r' s, N.act_act q t])
  split {r} r₁ r₂ e := limitObj_ext_t _ _ (fun i j h => by
    obtain ⟨i', j', p, q, s⟩ := f.twins h
    dsimp only [right]
    rw [BarAlgebra.Map.id_app]
    monoidal_diagram_light [splitR_cut,
      transition_cut M N l r s, transition_cut M N l r₁ s, N.actL q r₁ r₂ e])

lemma hasUnitLift_right (n l : ℕ) : (right M N n l).HasUnitLift := by
  apply (transition_right M N (LastPreserving.empty n).toSimplexMap l).hasUnitLift
  let c (r : ℕ) := componentCut M N l r 0 0 rfl
  have iso (r : ℕ) : IsIso (c r) := cut_zero_iso _ _
  have m :
      (N.rightAction 0).RespectsAction (right M N 0 l) (𝟙 _) (fun r => inRight _ _ ≫
          inv (c r)) := by
    constructor
    · intro r r' f
      apply (cancel_mono (c r')).mp
      dsimp only [right, inRight]
      monoidal_diagram_light [actR_cut, IsIso.inv_hom_id (c r'), IsIso.inv_hom_id (c r)]
    · intro r u v e
      rw [BarAlgebra.Map.id_app]
      apply (cancel_mono (c u ▷ₘ _)).mp
      dsimp only [right, inRight]
      monoidal_diagram_light [splitR_cut, IsIso.inv_hom_id (c r), IsIso.inv_hom_id (c u)]
  exact m.hasUnitLift N.hasUnitLiftR

set_option maxHeartbeats 800000 in
def bimodule (n : ℕ) : Bimodule A C where
  obj := component M N n
  leftAction r := left M (leftAction N r) n
  rightAction := right M N n
  hasUnitLiftL := hasUnitLift_left ..
  hasUnitLiftR := hasUnitLift_right ..
  act_act _ _ := limitObj_ext _ _ fun _ _ _ => by
    dsimp only [left, right]
    monoidal_diagram_light [actL_cut, actR_cut]
  actL _ _ _ _ := limitObj_ext_t _ _ fun _ _ _ => by
    dsimp only [left, right]
    monoidal_diagram_light [actL_cut, splitR_cut]
  actR _ _ _ _ := limitObj_ext_t _ _ fun _ _ _ => by
    dsimp only [left, right]
    monoidal_diagram_light [splitL_cut, actR_cut]
  split_comm _ _ _ _ _ _ := limitObj_ext_t _ _ fun _ _ _ => by
    dsimp only [left, right]
    monoidal_diagram_light [splitL_cut, splitR_cut]

def bar : SimplexCategoryᵒᵖ ⥤ Bimodule A C :=
  simplicialObj (bimodule M N)
    (fun f => ⟨transition M N f, fun r => move_left M (leftAction N r) f False.elim,
          transition_right M N f⟩)
    (fun n => Bimodule.HomOver.ext fun l r => move_id (M.rightAction l)
        (leftAction N r) n False.elim)
    (fun f g => Bimodule.HomOver.ext fun l r => move_seq (M.rightAction l)
        (leftAction N r) f g False.elim False.elim False.elim)

def barPresentation : BarPresentation M N (bar M N) where
  cut := componentCut M N
  weakEq := cut_weakEquiv M N
  match_cut := component_compatibility M N
  move l r {_ _ _ _ _ _ _ _ _} s := by
    unfold bar
    rw [simplicialObj_map_toHom]
    exact transition_cut M N l r s
  actL f r := actL_cut M (leftAction N r) f
  actR f l := actR_cut M N l f
  splitL l₁ l₂ r i j hl := splitL_cut M (leftAction N r) l₁ l₂ hl i j
  splitR l r₁ r₂ i j hr := splitR_cut M N l r₁ r₂ hr i j

lemma barPresentation_universal : (barPresentation M N).Universal := by
  intro F _ n l r Z c w
  exact universal (M.rightAction l) (leftAction N r) F c
    (fun i t j a b ha hb => w i t j a b ha (sw hb))

end

end OAI.CategoryTheory.HorizontalBar.Cotensor
