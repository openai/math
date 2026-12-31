module

public import OAI.NumberTheory.Langlands.DG.Rotor
public import OAI.NumberTheory.Langlands.DG.Restrict
import OAI.NumberTheory.Langlands.DG.Fibration
import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Milnor tower on increasing unions of shapes

Degreewise limit on hom complexes and object gluing.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

/-- Increasing union of shapes with embeddings. -/
structure SweepUnion (K : Shape) where
  part : ℕ → Shape
  leg (i) : (part i).Hom K
  step (i) : (part i).Hom (part (i+1))
  comp (i) : (leg (i+1)).comp (step i) = leg i
  mono (i) : (leg i).Mono
  hit {x y} (a : K.edge x y) : ∃ i x' y', ∃ b : (part i).edge x' y',
    (leg i).obj x' = x ∧ (leg i).obj y' = y ∧ (leg i).map b ≍ a
  marks {x y} (a : K.edge x y) : K.marked a → ∃ i x' y', ∃ b : (part i).edge x' y',
    (leg i).obj x' = x ∧ (leg i).obj y' = y ∧ (leg i).map b ≍ a ∧ (part i).marked b

namespace SweepUnion

variable {K : Shape} (S : SweepUnion K) {D : DGCat}

/-- Tower by restriction. -/
def rotor (D : DGCat) : Rotor (K ⤇ D) where
  cat i := S.part i ⤇ D
  d i := (S.step i).pull D
  r i := (S.leg i).pull D
  comp i := by rw [← Shape.Hom.comp_pull,S.comp]

private lemma hit_obj (x : K.Obj) : ∃ i y, (S.leg i).obj y = x := by
  obtain ⟨i,y,_,_,e,_⟩ := S.hit (K.point x)
  exact ⟨_,_,e⟩

private lemma combine {A : Type} {α : ℕ → Type}
    (leg : ∀ i, α i → A) (step : ∀ i, α i → α (i+1))
    (comp : ∀ i a, leg (i+1) (step i a) = leg i a)
    (mono : ∀ i, Function.Injective (leg i))
    (hit : ∀ x, ∃ i y, leg i y = x)
    (β : A → Type*) (f : ∀ i y, β (leg i y))
    (coh : ∀ i y, f (i+1) (step i y) ≍ f i y) :
    ∃ g : ∀ x, β x, ∀ i y, g (leg i y) = f i y := by
  have up {i j} (le : i ≤ j) (y) : ∃ z, leg j z = leg i y ∧ f j z ≍ f i y := by
    induction j,le using Nat.le_induction with
    | base => exact ⟨_,rfl,.rfl⟩
    | succ j _ ih =>
      obtain ⟨z,e,t⟩ := ih
      exact ⟨_,(comp j z).trans e,(coh j z).trans t⟩
  have unique {i j y z} (e : leg i y = leg j z) : f i y ≍ f j z := by
    obtain ⟨a,r,t⟩ := up (le_max_left i j) y
    obtain ⟨b,s,u⟩ := up (le_max_right i j) z
    cases mono _ (r.trans (e.trans s.symm))
    exact t.symm.trans u
  have ex (x) : ∃ b : β x, ∀ i y, leg i y = x → f i y ≍ b := by
    obtain ⟨i,y,rfl⟩ := hit x
    exact ⟨f i y,fun _ _ => unique⟩
  choose g e using ex
  exact ⟨g,fun i y => (eq_of_heq (e _ i y rfl)).symm⟩

private structure Edge (K : Shape) where
  x : K.Obj
  y : K.Obj
  a : K.edge x y

private abbrev move {L : Shape} (r : K.Hom L) (a : Edge K) : Edge L :=
  ⟨_,_,r.map a.a⟩

private lemma mono_edge (i) : Function.Injective (move (S.leg i)) := by
  rintro ⟨x,y,a⟩ ⟨x',y',a'⟩ e
  obtain rfl := (S.mono i).1 (congrArg Edge.x e)
  obtain rfl := (S.mono i).1 (congrArg Edge.y e)
  cases (S.mono i).2 x y (show (S.leg i).map a = (S.leg i).map a' from (Edge.mk.inj e).2.2 |> eq_of_heq)
  rfl

private lemma hit_edge (a : Edge K) : ∃ i b, move (S.leg i) b = a := by
  obtain ⟨x,y,a⟩ := a
  obtain ⟨i,_,_,b,rfl,rfl,e⟩ := S.hit a
  exact ⟨i,⟨_,_,b⟩,by cases e; rfl⟩

private lemma comp_edge (i) (a) :
    move (S.leg (i+1)) (move (S.step i) a) = move (S.leg i) a :=
  congrArg (fun r => move r a) (S.comp i)

private lemma later (a : Edge K) :
    ∃ i, ∀ j ≥ i, ∃ b, move (S.leg j) b = a := by
  obtain ⟨i,b,rfl⟩ := S.hit_edge a
  use i
  intro j le
  induction j,le using Nat.le_induction with
  | base => exact ⟨_,rfl⟩
  | succ j _ ih =>
    obtain ⟨c,e⟩ := ih
    exact ⟨_,(S.comp_edge j c).trans e⟩

private lemma hit_pair {x y} (a b : K.edge x y) :
    ∃ i x' y', ∃ c d : (S.part i).edge x' y',
      (S.leg i).obj x' = x ∧ (S.leg i).obj y' = y ∧
      (S.leg i).map c ≍ a ∧ (S.leg i).map d ≍ b := by
  obtain ⟨i,h⟩ := S.later ⟨_,_,a⟩
  obtain ⟨j,k⟩ := S.later ⟨_,_,b⟩
  obtain ⟨⟨x',y',c⟩,e⟩ := h _ (le_max_left i j)
  obtain ⟨⟨_,_,d⟩,f⟩ := k _ (le_max_right i j)
  obtain ⟨rfl,rfl,p⟩ := Edge.mk.inj e
  obtain ⟨r,s,q⟩ := Edge.mk.inj f
  cases (S.mono _).1 r
  cases (S.mono _).1 s
  exact ⟨_,_,_,_,_,rfl,rfl,p,q⟩

open Shape

private lemma glueCo (f g : K.Obj → D.Obj) {n}
    {F G : ∀ i, (S.part i).Obj → D.Obj}
    (ef : ∀ i, f ∘ (S.leg i).obj = F i) (eg : ∀ i, g ∘ (S.leg i).obj = G i)
    (p : ∀ i, (S.part i).Co D (F i) (G i)) (deg : ∀ i, Deg n (p i))
    (coh : ∀ i x y (a : (S.part i).edge x y),
      val (p (i+1)) ((S.step i).map a) ≍ val (p i) a) :
    ∃ t : K.Co D f g, Deg n t ∧
      ∀ i x y (a : (S.part i).edge x y), val t ((S.leg i).map a) ≍ val (p i) a := by
  cases (show (fun i => f ∘ (S.leg i).obj) = F from funext ef)
  cases (show (fun i => g ∘ (S.leg i).obj) = G from funext eg)
  obtain ⟨w,k⟩ := combine _ _ S.comp_edge S.mono_edge S.hit_edge
    (fun a => D.hom (f a.x) (g a.y)) (fun i a => val (p i) a.a) (fun i a => coh i _ _ _)
  let z x y (a : K.edge x y) : D.hom (f x) (g y) := w ⟨_,_,a⟩
  have rule (i x y) (a : (S.part i).edge x y) :
      z _ _ ((S.leg i).map a) = val (p i) a := k i ⟨_,_,a⟩
  let u (x y) : K.edge x y →ₗ[ℚ] D.hom (f x) (g y) := {
    toFun := z x y
    map_add' a b := by
      obtain ⟨_,_,_,_,_,rfl,rfl,r,s⟩ := S.hit_pair a b
      rw [← eq_of_heq r,← eq_of_heq s,← map_add,rule,rule,rule,map_add]
    map_smul' r a := by
      obtain ⟨_,_,_,_,rfl,rfl,e⟩ := S.hit a
      rw [← eq_of_heq e,← map_smul,rule,rule,map_smul]
      rfl }
  have d (x y) : OfDeg n (u x y) := by
    intro i a da
    obtain ⟨j,x',y',a',rfl,rfl,e⟩ := S.hit a
    cases e
    change Deg _ (z _ _ _)
    rw [rule]
    exact (deg j).val ((S.leg j).map.deg_of ((S.mono j).2 x' y') da)
  exact ⟨mkCo (fun {x y} => u x y) n d, deg_co.mpr (fun {x y} => d x y),
    fun i x y a => heq_of_eq (rule i x y a)⟩

private def IsInv {x y : D.Obj} (a : D.hom x y) : Prop :=
  ∃ b : D.Z x y, b.1 = a ∧ IsIso (D.π b)

private lemma check_MC {f : K.Obj → D.Obj} (t : K.Co D f f) (X : Diag K D)
    (o : f = X.ob) (e : ∀ x y (a : K.edge x y), val t a ≍ X.on a) :
    Equation t ∧ (∀ x, val t (K.point x) = 0) ∧
    (∀ x y (a : K.edge x y), K.marked a → IsInv (val t a)) := by
  subst f
  have : t = X.tau := ext_co (fun _ _ a => eq_of_heq (e _ _ a))
  subst t
  exact ⟨X.eqn,X.point,fun _ _ a => X.mark a⟩

private lemma eq_local {f : K.Obj → D.Obj} (t : K.Co D f f)
    (eq : ∀ i, Equation (coBoth (S.leg i).raw (Strict.id D) t)) :
    Equation t := by
  let z := (K.Co D _ _).d t + conv t t
  change z = 0
  apply ext_co
  intro x y a
  obtain ⟨i,_,_,b,rfl,rfl,e⟩ := S.hit a
  cases e
  have zero : coBoth (S.leg i).raw (Strict.id D) z = 0 := by
    have d := (bothMap (S.leg i).raw (Strict.id D)).d t
    unfold z
    rw [map_add,both_conv]
    exact (congrArg (· + _) d.symm).trans (eq i)
  have w := val_both (S.leg i).raw (Strict.id D) z b
  rw [zero,map_zero,LinearMap.zero_apply] at w
  rw [map_zero]
  exact w.symm

private lemma glue_obj (U : ∀ i, Diag (S.part i) D)
    (p : ∀ i, ((S.step i).pull D).obj (U (i+1)) = U i) :
    ∃ X, ∀ i, ((S.leg i).pull D).obj X = U i := by
  obtain ⟨f,h⟩ := combine (fun i => (S.leg i).obj) (fun i => (S.step i).obj)
    (fun i x => congrArg (fun r => r.obj x) (S.comp i))
    (fun i => (S.mono i).1) S.hit_obj (fun _ => D.Obj) (fun i => (U i).ob)
    (fun i x => heq_of_eq (congrArg (fun X => X.ob x) (p i)))
  have ofeq (i) : f ∘ (S.leg i).obj = (U i).ob := funext (h i)
  obtain ⟨t,deg,e⟩ := S.glueCo f f ofeq ofeq (fun i => (U i).tau)
    (fun i => (U i).deg) (by
      intro i x y a
      have w := (S.step i).pull_on (U (i+1)) a
      rw [← p i]
      exact heq_of_eq w.symm)
  have check (i) := check_MC (coBoth (S.leg i).raw (Strict.id D) t) (U i)
    (ofeq i) (fun x y a => (heq_of_eq (val_both ..)).trans (e i x y a))
  have point (x) : val t (K.point x) = 0 := by
    obtain ⟨i,x,rfl⟩ := S.hit_obj x
    have v := (check i).2.1 x
    rw [val_both,PreShape.Hom.map_point] at v
    exact v
  have mark (x y) (a : K.edge x y) (m : K.marked a) : IsInv (val t a) := by
    obtain ⟨i,_,_,b,rfl,rfl,e',mb⟩ := S.marks a m
    cases e'
    have v := (check i).2.2 _ _ b mb
    rw [val_both] at v
    exact v
  let X : Diag K D := ⟨f,t,deg,S.eq_local t (fun i => (check i).1),point,fun a => mark _ _ a⟩
  refine ⟨X,fun i => Diag.ext (ofeq i) ?_⟩
  intro x y a
  exact (heq_of_eq ((S.leg i).pull_on X a)).trans (e i x y a)

open Diag

private lemma eval_congr {X Y X' Y' : Diag K D} (ex : X = X') (ey : Y = Y')
    {a : (K ⤇ D).hom X Y} {a' : (K ⤇ D).hom X' Y'}
    (e : a ≍ a') {i j} (z : K.edge i j) : eval a z ≍ eval a' z := by
  subst X' Y'; cases e; rfl

lemma step_mono (i) : (S.step i).Mono := by
  have h : ((S.leg (i+1)).comp (S.step i)).Mono := by rw [S.comp]; exact S.mono i
  constructor
  · exact fun x y e => h.1 (congrArg (S.leg (i+1)).obj e)
  · exact fun x y a b e => h.2 x y (congrArg (S.leg (i+1)).map e)

/-- An increasing union yields a Milnor tower in any target. -/
theorem valid (D : DGCat) : (S.rotor D).Valid where
  fib i := (S.step i).pull_fib (S.step_mono i) D
  obj := S.glue_obj
  sep a b h := by
    apply hom_ext
    intro x y z
    obtain ⟨i,_,_,c,rfl,rfl,e⟩ := S.hit z
    cases e
    exact ((S.leg i).eval_pull a c).symm.trans
      ((congrArg (fun t => eval t c) (h i)).trans ((S.leg i).eval_pull b c))
  detect a h := by
    apply isIso_of_atV
    intro x
    obtain ⟨i,x,rfl⟩ := S.hit_obj x
    have : IsIso (((S.leg i).pull D).h.map a) := h i
    rw [← atV_pull]
    change IsIso ((vert D x).h.map _)
    infer_instance
  glue {X Y n} a deg coh := by
    obtain ⟨t,d,e⟩ := S.glueCo X.ob Y.ob (fun _ => rfl) (fun _ => rfl)
      (fun i => co (a i)) (fun i => deg_co_iff.mpr (deg i)) (fun i x y z =>
        (heq_of_eq ((S.step i).eval_pull (a (i+1)) z).symm).trans
          (eval_congr ((S.rotor D).eq i X) ((S.rotor D).eq i Y) (coh i) z))
    let f : (K ⤇ D).hom X Y := co.symm t
    have cf : co f = t := co.apply_symm_apply _
    refine ⟨f,deg_co_iff.mp (by rwa [cf]), fun i => hom_ext ?_⟩
    intro x y z
    refine ((S.leg i).eval_pull f z).trans ?_
    change val (co f) _ = _
    rw [cf]
    exact eq_of_heq (e i x y z)

end SweepUnion
end OAI.NumberTheory.Langlands.DG
