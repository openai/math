import OAI.CategoryTheory.DG.DGGrothendieck
import OAI.CategoryTheory.DG.DGModule.DerivedExtension

/-!
Products indexed by arrows into a chosen fiber coinduce a module to the total DG category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Induction between `DGGrothendieck` constructions is pointwise. -/

namespace DGGrothendieck
open Descent DGModule Limits

variable {I : Type} [SmallCategory I]
variable {X Y : I ⥤ DG.DGCat} {i j k : I}

structure Coinduction (N : DGModule (X.obj k)) where
  M : DGModule (DGGrothendieck X)
  leg {i : I} {a : i ⟶ k} {x y} : ObjEq (X.map a) x y → (M.C ⟨i, x⟩ ⟶ N.C y)
  sep {i : I} {x}
      {z : (i ⟶ k) → (X.obj k).Obj} (h : ∀ a, ObjEq (X.map a) x (z a)) {v w} :
      (∀ a, leg (h a) v = leg (h a) w) → v = w
  fill {i : I} {x} {z : (i ⟶ k) → (X.obj k).Obj}
      (h : ∀ a, ObjEq (X.map a) x (z a))
      {T : Cochain} (d : (a : i ⟶ k) → T ⟶ N.C (z a)) :
      ∃ g : T ⟶ M.C ⟨i, x⟩, ∀ a t, leg (h a) (g t) = d a t
  act {i j : I} {a : i ⟶ j} {b : j ⟶ k} {x y y' z z'}
      (h : ObjEq (X.map a) x y) (l : ObjEq (X.map b) y z)
      (l' : ObjEq (X.map b) y' z')
      (f : homComplex (X.obj j) y y') (v) :
      leg l' ((M.act _ _).e (incl X h y' f) v) =
        (N.act _ _).e (mapHom l l' f) (leg (comp_objEq X h l) v)

namespace CoinducedModule
variable (N : DGModule (X.obj k))

abbrev targetIndex (s : TotalObj X) (a : s.1 ⟶ k) :=
  N.C ((X.map a).obj s.2)

def prod (s : TotalObj X) : Cochain := ∏ᶜ targetIndex N s

def leg {a : i ⟶ k} {x y} (h : ObjEq (X.map a) x y) :
    prod N ⟨i, x⟩ ⟶ N.C y :=
  h ▸ Pi.π _ a

theorem leg_congr {a b : i ⟶ k} (e : a = b) {x y}
    (h : ObjEq (X.map a) x y) (l : ObjEq (X.map b) x y) :
    leg N h = leg N l := by cases e; rfl

theorem sep {x : (X.obj i).Obj} {v w : prod N ⟨i, x⟩}
    (h : ∀ a : i ⟶ k, leg N (refl (X.map a) x) v = leg N (refl (X.map a) x) w) :
    v = w :=
  Chains.limit_ext (limit.isLimit (Discrete.functor (targetIndex N ⟨i, x⟩))) (fun a => h a.as)

def components {a : i ⟶ j} {b : j ⟶ k} {x y y' z z'}
    (h : ObjEq (X.map a) x y) (l : ObjEq (X.map b) y z)
    (l' : ObjEq (X.map b) y' z') :
    Pairing (homComplex (X.obj j) y y') (prod N ⟨i, x⟩) (N.C z') :=
  ((N.act z z').arg₁ (mapHom l l')).arg₂ (leg N (comp_objEq X h l))

def part (s t : TotalObj X) (b : t.1 ⟶ k) :
    Pairing (homSum X s t) (prod N s) (targetIndex N t b) :=
  pairDesc₁ (W := homSummand X s t) fun a =>
    CoinducedModule.components N (refl (X.map a) _) (refl (X.map b) _) (refl (X.map b) _)

section
variable {A B : Cochain} {J : Type} {T : J → Cochain} (p : ∀ j, Pairing A B (T j))

def pairProd : Pairing A B (∏ᶜ T) :=
  (product _ _).post (Pi.lift (f := T) fun j => Tensor.lift (p j))

theorem pairProd_π (j : J) (a : A) (b : B) :
    Pi.π T j ((pairProd p).e a b) = (p j).e a b :=
  DFunLike.congr_fun (Pi.lift_comp_π (f := T) (fun j => Tensor.lift (p j)) j)
    (Chains.tmul a b)

end

def action (s t : TotalObj X) : Pairing (homSum X s t) (prod N s) (prod N t) :=
  pairProd (T := targetIndex N t) (part N s t)

theorem on_atom {a : i ⟶ j} {b : j ⟶ k} {x y y' z z'}
    (h : ObjEq (X.map a) x y) (l : ObjEq (X.map b) y z)
    (l' : ObjEq (X.map b) y' z')
    (f : homComplex (X.obj j) y y') (v) :
    leg N l' ((CoinducedModule.action N _ _).e (incl X h y' f) v) =
      (N.act _ _).e (mapHom l l' f) (leg N (comp_objEq X h l) v) := by
  cases h; cases l; cases l'
  refine (pairProd_π (part N ⟨i, x⟩ ⟨j, y'⟩) b (incl X (refl (X.map a) x) y' f) v).trans ?_
  exact pairDesc₁_e (W := homSummand X ⟨i, x⟩ ⟨j, y'⟩)
    (fun a => CoinducedModule.components N (refl (X.map a) x) (refl (X.map b) _) (refl (X.map b) y')) a f v

theorem unit (s : TotalObj X) (v) : (CoinducedModule.action N s s).e (identity X s) v = v := by
  apply sep
  intro c
  rw [identity, on_atom N _ (refl (X.map c) _), mapHom_unit, N.unit]
  rw [leg_congr N (Category.id_comp _) _ (refl (X.map c) _)]

theorem assoc (s t u : TotalObj X) (f : homSum X s t) (g : homSum X t u) (v : prod N s) :
    (CoinducedModule.action N t u).e g ((CoinducedModule.action N s t).e f v) =
      (CoinducedModule.action N s u).e ((DGGrothendieck.compose X s t u).e g f) v := by
  induction f using ind_homSum with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | atom a f =>
    induction g using ind_homSum with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | atom b g =>
      apply sep
      intro c
      rw [compose_incl X _ _ (refl _ _), on_atom N _ (refl (X.map c) _),
        on_atom N _ (comp_objEq X (refl (X.map b) _) (refl (X.map c) _)),
        on_atom N _ (refl (X.map c) _)]
      rw [mapHom_compose _ (refl (X.map c) _), mapHom_then (X.map_comp b c).symm, N.assoc']
      rw [leg_congr N (Category.assoc a b c) _
        (comp_objEq X (refl (X.map a) _) (comp_objEq X (refl (X.map b) _) (refl (X.map c) _)))]

def module : DGModule (DGGrothendieck X) where
  C := prod N
  act := CoinducedModule.action N
  unit := unit N
  assoc' := fun _ _ _ => CoinducedModule.assoc ..

end CoinducedModule

def coinduction (N : DGModule (X.obj k)) : Coinduction N where
  M := CoinducedModule.module N
  leg := CoinducedModule.leg N
  act := CoinducedModule.on_atom N
  sep := by
    intro i x z h
    have e : z = (fun a => (X.map a).obj x) := funext fun a => (h a).symm
    subst z
    intro v w p
    exact CoinducedModule.sep N p
  fill := by
    intro i x z h
    have e : z = (fun a => (X.map a).obj x) := funext fun a => (h a).symm
    subst z
    intro T d
    exact ⟨Pi.lift (f := CoinducedModule.targetIndex N ⟨i, x⟩) d,
      fun a t => DFunLike.congr_fun (Pi.lift_comp_π (f := CoinducedModule.targetIndex N ⟨i, x⟩) d a) t⟩

namespace Coinduction
variable {N : DGModule (X.obj k)} (n : Coinduction N)

theorem leg_congr {a b : i ⟶ k} (e : a = b) {x y}
    (h : ObjEq (X.map a) x y) (l : ObjEq (X.map b) x y) :
    n.leg h = n.leg l := by cases e; rfl

theorem ext {s : TotalObj X} {v w : n.M.C s}
    (p : ∀ a : s.1 ⟶ k, n.leg (refl (X.map a) s.2) v = n.leg (refl (X.map a) s.2) w) :
    v = w :=
  n.sep _ p

def proj : restrict (fiberIncl X k) n.M ⟶ N where
  app x := n.leg (id_objEq X x)
  linear := by
    intro x y f v
    change n.leg (id_objEq X y) ((n.M.act _ _).e (incl X (id_objEq X x) y f) v) = _
    rw [n.act _ (id_objEq X x), mapHom_id (X.map_id _),
      n.leg_congr (Category.id_comp _) _ (id_objEq X x)]

theorem proj_transition {a : i ⟶ k} {x y} (h : ObjEq (X.map a) x y) (v) :
    n.proj.app y ((n.M.act _ _).e (transition X h) v) = n.leg h v := by
  change n.leg (id_objEq X y) _ = _
  rw [transition, n.act _ (id_objEq X y), mapHom_unit, N.unit, n.leg_congr (Category.comp_id _) _ h]

end Coinduction

/-- Act by a closed degree-zero arrow. -/
def moduleAction {A : DG.DGCat} (M : DGModule A) {x y} {f : homComplex A x y} (hf : Closed f) :
    M.C x ⟶ M.C y where
  map := (M.act _ _).e f
  preservesDegree := @fun i m h => zero_add i ▸ (M.act _ _).deg hf.1 h
  comm m := by
    rw [(M.act x y).diff hf.1, show (homComplex A x y).d f = 0 from hf.2]
    simp

namespace Coinduction
variable {N : DGModule (X.obj k)} (n : Coinduction N)
variable {M : DGModule (DGGrothendieck X)}

def send (g : M ⟶ n.M) : restrict (fiberIncl X k) M ⟶ N :=
  (pull (fiberIncl X k)).map g ≫ n.proj

theorem send_leg (g : M ⟶ n.M) {a : i ⟶ k} {x y} (h : ObjEq (X.map a) x y) (m) :
    n.leg h (g.app ⟨i, x⟩ m) = (n.send g).app y ((M.act _ _).e (transition X h) m) := by
  rw [← n.proj_transition, ← g.linear]
  rfl

theorem injective : Function.Injective (n.send (M := M)) := by
  intro f g e
  apply hom_ext
  rintro ⟨i, x⟩ m
  apply n.ext
  intro a
  rw [send_leg, send_leg, e]

theorem surjective : Function.Surjective (n.send (M := M)) := by
  intro p
  choose g hg using fun s : TotalObj X => n.fill (fun a => refl (X.map a) s.2) (T := M.C s)
    (fun a => moduleAction M (transition_closed X (refl (X.map a) s.2)) ≫ p.app _)
  have gg {i : I} {a : i ⟶ k} {x y} (h : ObjEq (X.map a) x y) (m) :
      n.leg h (g ⟨i, x⟩ m) = p.app y ((M.act _ _).e (transition X h) m) := by
    cases h; exact hg _ a m
  have lin {s t} (f : homComplex (DGGrothendieck X) s t) (m) :
      g t ((M.act _ _).e f m) = (n.M.act _ _).e f (g s m) := by
    induction f using ind_homSum with
    | zero => simp
    | add _ _ h l => simp [h,l]
    | atom a f =>
      apply n.ext
      intro b
      rw [gg, n.act _ (refl (X.map b) _), gg]
      rw [← p.linear]
      congr 1
      rw [M.assoc']
      change (M.act _ _).e ((DGGrothendieck.compose X _ _ _).e (transition X _) (incl X _ _ f)) m =
        (M.act _ _).e ((fiberIncl X k).map _ _ _) ((M.act _ _).e (transition X _) m)
      rw [M.assoc']
      congr 1
      simp only [transition, compose_incl X _ _ (refl (X.map b) _), compose_unit]
      congr 1
      exact (transition_fiberIncl X _ _).symm
  refine ⟨⟨g, lin⟩, hom_ext fun x m => ?_⟩
  change n.leg (id_objEq X x) (g _ m) = _
  rw [gg, transition_idObjEq, M.unit]

theorem sends_pre {L : DGModule (DGGrothendieck X)} (g : L ⟶ M) (f : M ⟶ n.M) :
    n.send (g ≫ f) = (pull (fiberIncl X k)).map g ≫ n.send f := rfl

theorem transfer {P : DGModule (X.obj k)} (m : Coinduction P)
    (p : N ⟶ P) (hp : TrivialFibration p)
    (q : n.M ⟶ m.M) (hq : m.send q = n.proj ≫ p) :
    TrivialFibration q := by
  have fac {i : I} {a : i ⟶ k} {x y} (h : ObjEq (X.map a) x y) (v) :
      m.leg h (q.app ⟨i, x⟩ v) = p.app y (n.leg h v) := by
    rw [m.send_leg, hq, ← n.proj_transition]
    rfl
  apply trivialFib_ev.mpr
  rintro ⟨i, x⟩
  rw [← show (cof Cochain).rlp =
      trivialFib Cochain from MorphismProperty.IsWeakFactorizationSystem.rlp]
  intro S T f hf
  constructor
  intro g k' sq
  have get (a : i ⟶ k) :
      ∃ l : T ⟶ N.C ((X.map a).obj x),
        f ≫ l = g ≫ n.leg (refl (X.map a) x) ∧
        l ≫ (ev _).map p = k' ≫ m.leg (refl (X.map a) x) := by
    have w : CommSq (g ≫ n.leg (refl (X.map a) x)) f ((ev _).map p)
          (k' ≫ m.leg (refl (X.map a) x)) := by
      constructor
      rw [← Category.assoc f, ← sq.w]
      exact CochainMap.eq_of_apply_eq fun v => (fac _ (g v)).symm
    have := hf _ ((trivialFib_ev.mp hp) ((X.map a).obj x))
    exact ⟨w.lift, w.fac_left, w.fac_right⟩
  choose l hl hl' using get
  obtain ⟨d, hd⟩ := n.fill (fun a => refl (X.map a) x) l
  refine ⟨⟨⟨d, CochainMap.eq_of_apply_eq (fun v => n.ext fun a => ?_),
    CochainMap.eq_of_apply_eq fun v => m.ext fun a => ?_⟩⟩⟩
  · exact (hd a (f v)).trans (Chains.app_eq v (hl a))
  · refine (fac _ (d v)).trans ?_
    rw [hd a]
    exact Chains.app_eq v (hl' a)

end Coinduction

theorem fiberIncl_hp (k : I) {M : DGModule (DGGrothendieck X)} (h : ProjectivelyCofibrant M) :
    ProjectivelyCofibrant (restrict (fiberIncl X k) M) := by
  intro N P p hp f
  let n := coinduction N
  let m := coinduction P
  obtain ⟨q, hq⟩ := m.surjective (n.proj ≫ p)
  obtain ⟨g, rfl⟩ := m.surjective f
  obtain ⟨t, ht⟩ := h q (n.transfer m p hp q hq) g
  refine ⟨n.send t, ?_⟩
  rw [← ht, m.sends_pre, hq]
  rfl

variable (p : X ⟶ Y)

def Coinduction.changeBase {N : DGModule (Y.obj k)} (n : Coinduction N) :
    Coinduction (restrict (p.app k) N) where
  M := restrict (map p) n.M
  leg h := n.leg (over p h)
  sep h := n.sep (fun a => over p (h a))
  fill h := n.fill (fun a => over p (h a))
  act := by
    intro i j a b x y y' z z' h l l' f v
    change n.leg (over p l') ((n.M.act _ _).e ((map p).map _ _ (incl X h y' f)) v) =
      (N.act _ _).e ((p.app k).map _ _ (mapHom l l' f))
        (n.leg (over p (comp_objEq X h l)) v)
    rw [map_incl, over_nat]
    exact n.act (over p h) (over p l) (over p l') _ _

theorem swapped {A B : DG.DGCat} {f g : A ⟶ B} (e : f = g)
    (M : DGModule B) (x : A.Obj) (v : M.C (f.obj x)) :
    HEq ((restrictCast e M).app x v) v := by cases e; rfl

def atLeg (k : I) {M : DGModule (DGGrothendieck X)} {Q : DGModule (DGGrothendieck Y)}
    (u : M ⟶ restrict (map p) Q) :
    restrict (fiberIncl X k) M ⟶ restrict (p.app k) (restrict (fiberIncl Y k) Q) :=
  (pull (fiberIncl X k)).map u ≫ restrictCast (map_fiberIncl p k) Q

theorem atLeg_value (k : I) {M : DGModule (DGGrothendieck X)} {Q : DGModule (DGGrothendieck Y)}
    (u : M ⟶ restrict (map p) Q) (x) (m) :
    (atLeg p k u).app x m = u.app ⟨k, x⟩ m :=
  eq_of_heq (swapped _ Q x _)

theorem atLeg_rep (k : I) (M : DGModule (DGGrothendieck X)) (N : DGModule (Y.obj k)) :
    Function.Bijective (fun f : _ ⟶ N =>
      atLeg p k ((pushPullAdj (map p)).unit.app M) ≫ (pull (p.app k)).map f) := by
  let n := coinduction N
  apply (Function.Bijective.of_comp_iff _
    (show Function.Bijective (n.send (M := (push (map p)).obj M))
      from ⟨n.injective, n.surjective⟩)).mp
  let m := n.changeBase p
  let adj := pushPullAdj (map p)
  have h : Function.Bijective (fun f => m.send (adj.homEquiv M n.M f)) :=
    Function.Bijective.comp ⟨m.injective, m.surjective⟩ (adj.homEquiv M n.M).bijective
  refine (congrArg Function.Bijective ?_).mp h
  funext f
  rw [Adjunction.homEquiv_unit]
  exact hom_ext fun x v => congrArg ((n.send f).app ((p.app k).obj x))
    (atLeg_value p k (adj.unit.app M) x v).symm

theorem fiberIncl_BC (k : I) : BeckChevalley (fiberIncl X k) (p.app k) (map p) (fiberIncl Y k) := by
  apply BeckChevalley.of_projCof ⟨map_fiberIncl p k⟩
  intro M h
  rw [square_ho]
  exact ProjectivelyCofibrant.universalArrow_of _ (fiberIncl_hp k h) _ (atLeg_rep p k M)

end DGGrothendieck

end

end OAI.CategoryTheory.DG
