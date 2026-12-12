import OAI.CategoryTheory.HorizontalBar.CotensorBar

/-!
Cotensor with the regular action of the new algebra gives a restriction model and a lift through its
projection.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

namespace Cotensor
open _root_.CategoryTheory MonoidalCategory DG
open scoped Whiskering

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Restriction

variable {A B C D E : BarAlgebra} (M : Bimodule A B) (f : C ⟶ B) {l m n : ℕ}

def leftAction : LeftAction B where
  fixLast := True
  obj := C.obj
  split i j h := C.forward.split i j h ≫ f.app i ▷ₘ _
  zero_split j := by
    rw [SegalData.zero_split]
    monoidal_diagram_light [BarAlgebra.Map.unitIso_app f]
  coassoc i j k a b p q h e := by
    monoidal_diagram_light [f.split i j p, C.forward.coassoc i j k a b p q h e]
  act g e h := C.forward.act ⟨⟨g, h trivial⟩, e⟩
  act_id := C.forward.act_id
  act_seq g t _ _ e h e' h' :=
    C.forward.act_seq ⟨⟨g, h trivial⟩, e⟩ ⟨⟨t, h' trivial⟩, e'⟩
  act_split {_ _ _ _ _ _ g} p q s e h e' h' := by
    have a := C.forward.act_split (f := ⟨⟨g, h trivial⟩, e⟩) (p := p)
      (q := ⟨⟨q, h' trivial⟩, e'⟩) s.src s.tgt s.toSplits
    monoidal_diagram_light [a, f.act p]

abbrev component (l n : ℕ) := limitObj (M.rightAction l) (Restriction.leftAction f) n

abbrev cut (l i j : ℕ) (h : i+j = n) : Restriction.component M f l n ⟶ M.obj l i ⊗ C.obj j :=
  Cotensor.cut (M.rightAction l) (Restriction.leftAction f) i j h

lemma leftAction_split (i j : ℕ) (h : i+j = n) :
    (Restriction.leftAction f).split i j h = C.forward.split i j h ≫ f.app i ▷ₘ _ := rfl

lemma cut_compatibility (l i t j a b : ℕ) (ha : i+t = a) (hb : t+j = b)
    (h : a+j = n) (e : i+b = n) :
    Restriction.cut M f l a j h ≫ (M.rightAction l).split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom =
      Restriction.cut M f l i b e ≫ _ ◁ₘ (C.forward.split t j hb ≫ f.app t ▷ₘ _) :=
  compatibility _ (Restriction.leftAction f) i t j a b ha hb h e

def step (l : ℕ) (g : LastPreserving n m) :
    Restriction.component M f l n ⟶ Restriction.component M f l m :=
  move _ (Restriction.leftAction f) g.toSimplexMap (fun _ => g.last)

lemma step_cut (l : ℕ) {g : LastPreserving n m} {i j i' j' : ℕ}
    (p : LastPreserving i i') (q : ActiveMap j j')
    (s : g.Bisects p.toSimplexMap q.toSimplexMap) :
    step M f l g ≫ Restriction.cut M f l i' j' s.tgt =
      Restriction.cut M f l i j s.src ≫ ((M.rightAction l).act p ⊗ₘ C.forward.act q) :=
  move_cut _ (Restriction.leftAction f) (fun _ => g.last) p s

private lemma add_assoc_of_eq {i j k m : ℕ} (e : m+k = n) (h : i+j = m) :
    i+(j+k)=n := by omega

def split (l m k : ℕ) (e : m+k = n) :
    Restriction.component M f l n ⟶ Restriction.component M f l m ⊗ C.obj k :=
  liftT _ _
    (fun i j h =>
      Restriction.cut M f l i (j+k) (add_assoc_of_eq e h) ≫ _ ◁ₘ C.forward.split j k rfl ≫ (α_ _ _ _).inv)
    (by
      intro i t j a b ha hb h g
      have p : t+(j+k)=b+k := by omega
      rw [Restriction.leftAction_split]
      monoidal_diagram_light [
        cut_compatibility M f l i t (j+k) a (b+k) ha p (add_assoc_of_eq e h) (add_assoc_of_eq e g),
        C.forward.coassoc t j k b (j+k) hb rfl rfl p])

lemma split_cut (l m k i j b : ℕ) (e : m+k = n) (h : i+j = m) (p : j+k = b) :
    split M f l m k e ≫ Restriction.cut M f l i j h ▷ₘ _ =
      Restriction.cut M f l i b (by omega) ≫ _ ◁ₘ C.forward.split j k p ≫ (α_ _ _ _).inv := by
  subst b
  exact liftT_cut ..

lemma split_cut' (l m k i j : ℕ) (e : m+k = n) (h : i+j = m) :
    split M f l m k e ≫ Restriction.cut M f l i j h ▷ₘ _ =
      Restriction.cut M f l i (j+k) (add_assoc_of_eq e h) ≫ _ ◁ₘ C.forward.split j k rfl ≫
        (α_ _ _ _).inv :=
  split_cut M f l m k i j _ e h rfl

lemma step_split (l : ℕ) {g : LastPreserving n m} {a b c d : ℕ}
    (p : LastPreserving a c) (q : ActiveMap b d)
    (s : g.Bisects p.toSimplexMap q.toSimplexMap) :
    step M f l g ≫ split M f l c d s.tgt =
      split M f l a b s.src ≫ (step M f l p ⊗ₘ C.forward.act q) :=
  limitObj_ext_t _ _ fun i j h => by
    obtain ⟨u, v, x, y, z⟩ := bisect_lastPreserving p h
    obtain ⟨r, s', t⟩ := s.rotate z
    let w : ActiveMap (v+b) (j+d) := ⟨⟨r,s'.finish.mp g.last⟩,s'.first⟩
    have law := C.forward.act_split (f := w) (p := y) (q := q) t.src t.tgt t.toSplits
    monoidal_diagram_light [split_cut', step_cut M f l x w s', step_cut M f l x y z, law]

def rightAction (l : ℕ) : ModuleAction C (Restriction.component M f l) where
  act := step M f l
  split := split M f l
  act_id n := move_id _ (Restriction.leftAction f) n _
  act_seq g h := move_seq _ (Restriction.leftAction f) g.toSimplexMap h.toSimplexMap _ _ _
  act_split {_ _ _ _ _ _ g p q} h e s := step_split M f l p q ⟨s, h, e⟩
  split_zero n := limitObj_ext_t _ _ fun _ j _ => by
    monoidal_diagram_light [split_cut', C.forward.split_zero j]
  coassoc r s t a b p q h e := limitObj_ext_t _ _ fun i j g => by
    have k : (j+s)+t=j+b := by omega
    monoidal_diagram_light [split_cut M f l a t i (j+s) (j+b) h (add_assoc_of_eq p g) k, split_cut',
      C.forward.coassoc j s t (j+s) b rfl q k rfl]
  weakEq m k e := by
    apply ((weakEq_first (Restriction.leftAction f) (M.right_hasUnitLift l) m).whiskerRight
        _).left.mp
    erw [split_cut M f l m k 0 m _ e _ e]
    exact (weakEq_first (Restriction.leftAction f) (M.right_hasUnitLift l) _).comp
      (((C.forward.weakEq _ _ e).whiskerLeft _).comp (.iso _))

section

variable (v : (M.rightAction l).UnitLift)

def unitMap (n : ℕ) : C.obj n ⟶ Restriction.component M f l n :=
  lift _ _
    (fun i j h => C.forward.split i j h ≫ (f.app i ≫ v.app i) ▷ₘ _)
    (by
      intro i t j a b ha hb h e
      rw [Restriction.leftAction_split]
      monoidal_diagram_light [v.split i t ha, f.split i t ha, C.forward.coassoc i t j a b ha hb h e])

lemma unitMap_cut (i j : ℕ) (h : i+j = n) :
    unitMap M f v n ≫ Restriction.cut M f l i j h =
      C.forward.split i j h ≫ (f.app i ≫ v.app i) ▷ₘ _ := lift_cut ..

lemma rightAction_hasUnitLift : (rightAction M f l).HasUnitLift := by
  obtain ⟨v⟩ := M.right_hasUnitLift l
  refine ⟨unitMap M f v, ?_, ?_⟩
  · intro n m g
    refine limitObj_ext _ _ fun i j h => ?_
    obtain ⟨a, b, t, q, s⟩ := bisect_lastPreserving g.toLastPreserving h
    let p : ActiveMap a i := ⟨t,s.start.mp g.first⟩
    dsimp only [rightAction]
    monoidal_diagram_light [unitMap_cut, step_cut M f l p.toLastPreserving q s,
      C.forward.act_split (f := g) (p := p) (q := q) s.src h s.toSplits, f.act p, v.act p]
  · intro n m k e
    refine limitObj_ext_t _ _ fun i j h => ?_
    dsimp only [rightAction]
    monoidal_diagram_light [split_cut', unitMap_cut,
      C.forward.coassoc i j k m (j+k) h rfl e (add_assoc_of_eq e h)]

end

def restriction : Bimodule A C where
  obj := Restriction.component M f
  leftAction := left M (Restriction.leftAction f)
  rightAction := rightAction M f
  hasUnitLiftL := hasUnitLift_left ..
  hasUnitLiftR := rightAction_hasUnitLift ..
  act_act p q := (move_left M (Restriction.leftAction f) q.toSimplexMap (fun _ => q.last)).act p
  actR p := (move_left M (Restriction.leftAction f) p.toSimplexMap (fun _ => p.last)).split'
  actL _ _ _ _ := limitObj_ext_t _ _ fun _ _ _ => by
    dsimp only [left, rightAction]
    monoidal_diagram_light [actL_cut, split_cut']
  split_comm _ _ _ _ _ _ := limitObj_ext_t _ _ fun _ _ _ => by
    dsimp only [left, rightAction]
    monoidal_diagram_light [splitL_cut, split_cut']

def proj (l n : ℕ) : Restriction.component M f l n ⟶ M.obj l n :=
  Restriction.cut M f l n 0 rfl ≫ _ ◁ₘ C.unitIso.hom ≫ (ρ_ _).hom

def projection : (restriction M f).HomOver M (𝟙 _) f where
  app := proj M f
  left n := {
    act := fun g => by
      dsimp only [restriction, left, proj]
      monoidal_diagram_light [actL_cut]
    split := fun i j h => by
      dsimp only [restriction, left, proj]
      rw [BarAlgebra.Map.id_app]
      monoidal_diagram_light [splitL_cut] }
  right l := {
    act := fun {n m} g => by
      dsimp only [restriction, rightAction, proj]
      obtain ⟨p, q, s⟩ := g.parts_exact (show n+0 = n from rfl) (show m+0 = m from rfl) g.last
      obtain rfl : g.toSimplexMap = p := SimplexMap.ext s.fst
      obtain rfl : SimplexMap.id 0 = q :=
        SimplexMap.ext fun t ht => by rw [SimplexMap.id_at ht]; have := q.le t; omega
      monoidal_diagram_light [step_cut M f l g (.id 0) s, C.forward.act_id 0]
    split := fun {n} i j h => by
      dsimp only [restriction, rightAction, proj]
      monoidal_diagram_light [split_cut M f l i j i 0 j h rfl (Nat.zero_add j),
        cut_compatibility M f l i j 0 n j h rfl rfl h,
        C.forward.zero_split j, C.forward.split_zero j, C.unitIso.inv_hom_id] }

lemma proj_vert_iso (l : ℕ) : IsIso (proj M f l 0) := by
  have : IsIso (Restriction.cut M f l 0 0 rfl) := cut_zero_iso _ _
  unfold proj; infer_instance

variable {X : Bimodule D E} {a : D ⟶ A} {b : E ⟶ C} (u : X.HomOver M a (b ≫ f))

def descend (l n : ℕ) : X.obj l n ⟶ Restriction.component M f l n :=
  lift _ _
    (fun i j h => (X.rightAction l).split i j h ≫ (u.app l i ⊗ₘ b.app j))
    (by
      intro i t j r s hr hs h e
      rw [Restriction.leftAction_split]
      monoidal_diagram_light [(u.right l).split i t hr, b.split t j hs,
        BarAlgebra.Map.comp_app b f t, (X.rightAction l).coassoc i t j r s hr hs h e])

lemma descend_cut (l i j : ℕ) (h : i+j = n) :
    descend M f u l n ≫ Restriction.cut M f l i j h =
      (X.rightAction l).split i j h ≫ (u.app l i ⊗ₘ b.app j) := lift_cut ..

set_option maxHeartbeats 800000 in
def transfer : X.HomOver (restriction M f) a b where
  app := descend M f u
  left n := {
    act := fun g => limitObj_ext _ _ fun i j h => by
      dsimp only [restriction, left]
      monoidal_diagram_light [actL_cut, descend_cut, X.actL g i j h, (u.left i).act g]
    split := fun r s e => limitObj_ext_t _ _ fun i j h => by
      dsimp only [restriction, left]
      monoidal_diagram_light [splitL_cut, descend_cut, (u.left i).split r s e, X.split_comm r s i j e h] }
  right l := {
    act := fun g => limitObj_ext _ _ fun i j h => by
      obtain ⟨r, s, p, q, t⟩ := bisect_lastPreserving g h
      dsimp only [restriction, rightAction]
      monoidal_diagram_light [step_cut M f l p q t, descend_cut,
        (X.rightAction l).act_split (f := g) (p := p) (q := q) t.src h t.toSplits,
        (u.right l).act p, b.act q]
    split := fun m k e => limitObj_ext_t _ _ fun i j h => by
      dsimp only [restriction, rightAction]
      monoidal_diagram_light [split_cut', descend_cut, b.split j k rfl,
        (X.rightAction l).coassoc i j k m (j+k) h rfl e (add_assoc_of_eq e h)] }

lemma transfer_proj (l n : ℕ) :
    (transfer M f u).app l n ≫ proj M f l n = u.app l n := by
  dsimp only [transfer, proj]
  monoidal_diagram_light [descend_cut, (X.rightAction l).split_zero n, BarAlgebra.Map.unitIso_app b, C.unitIso.inv_hom_id]

def rightRestrictionModel : RightRestrictionModel M f where
  bimodule := restriction M f
  proj := projection M f
  vertex_weakEq := by
    have := proj_vert_iso M f 0
    exact WeakEq.iso (proj M f 0 0)
  lifts _ _ _ g := ⟨transfer M f g, transfer_proj M f g⟩

end Restriction
end Cotensor

theorem hasUniversalBars : HasUniversalBars where
  exists_universalBar M N := ⟨Cotensor.bar M N, Cotensor.barPresentation M N, Cotensor.barPresentation_universal M N⟩
  nonempty_rightRestriction M f := ⟨Cotensor.Restriction.rightRestrictionModel M f⟩

end

end OAI.CategoryTheory.HorizontalBar
