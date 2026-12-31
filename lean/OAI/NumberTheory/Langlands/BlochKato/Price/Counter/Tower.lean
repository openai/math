module

public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Tower of probes

Per level n, coupons have a family of values downstairs. Site arrows
operate levelwise.
-/

@[expose] public section

noncomputable section

/-!
## Pointwise countable power of a site
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace Shelf

variable {O : Type} [CommRing O] (S : Site O)

def point {U V : Type} [AddCommMonoid U] [AddCommMonoid V]
    [Module O U] [Module O V] :
    (ℕ → U →ₗ[O] V) →ₗ[O] (ℕ → U) →ₗ[O] (ℕ → V) where
  toFun f := {
    toFun := fun x i => f i (x i)
    map_add' := fun _ _ => funext fun _ => map_add ..
    map_smul' := fun _ _ => funext fun _ => map_smul ..
  }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

abbrev draft : Draft O where
  R := ℕ → S.R
  Obj x := ∀ i, S.Obj (x i)
  obj_zero _ := S.obj_zero
  idem h := funext fun i => S.idem (h i)
  obj_add h k e f i := S.obj_add (h i) (k i) (congrFun e i) (congrFun f i)
  units x y := by
    choose z obj u v using fun i => S.units (x i) (y i)
    exact ⟨z, obj, ⟨funext fun i => (u i).1, funext fun i => (u i).2⟩,
      funext fun i => (v i).1, funext fun i => (v i).2⟩
  e _ := S.e
  t := point.comp (point fun _ => S.t)
  tt a b x y := funext fun i => S.tt (a i) (b i) (x i) (y i)
  obj_e _ := S.obj_e
  obj_t h k i := S.obj_t (h i) (k i)
  te := funext fun _ => S.te

lemma between {U T : Type} [Mul U] [Mul T] (v : U → ℕ → T)
    (mul : ∀ x y i, v (x*y) i = v x i * v y i)
    {F G f g : T → S.R} (h : Between F G f g) :
    Between (fun x i => F (v x i)) (fun x i => G (v x i))
      (fun x i => f (v x i)) (fun x i => g (v x i)) := by
  constructor <;> intro x y <;> funext i <;> rw [mul]
  · exact h.fr ..
  · exact h.fl ..
  · exact h.gr ..
  · exact h.gl ..
  · exact h.fg ..
  · exact h.gf ..

def tri (f : S.R →ₗ[O] S.R →ₗ[O] S.R →ₗ[O] S.R) :
    (ℕ → S.R) →ₗ[O] (ℕ → S.R) →ₗ[O] (ℕ → S.R) →ₗ[O] (ℕ → S.R) :=
  (LinearMap.llcomp O _ _ _ point).comp (point.comp (point fun _ => f))

local notation "V" => (ℕ → S.R)

abbrev site : Site O where
  toDraft := draft S
  L := point fun _ => S.L
  Linv := point fun _ => S.Linv
  Rho := point fun _ => S.Rho
  Rinv := point fun _ => S.Rinv
  B := point.comp (point fun _ => S.B)
  A := tri S S.A
  Ainv := tri S S.Ainv
  left := between S id (fun _ _ _ => rfl) S.left
  right := between S id (fun _ _ _ => rfl) S.right
  braid := between S (fun (x : V × V) i => (x.1 i, x.2 i)) (fun _ _ _ => rfl) S.braid
  assoc := between S (fun (x : V × V × V) i => (x.1 i, x.2.1 i, x.2.2 i)) (fun _ _ _ => rfl) S.assoc
  pentagon h k l m := funext fun i => S.pentagon (h i) (k i) (l i) (m i)
  hexagon h k l := funext fun i => S.hexagon (h i) (k i) (l i)
  triangle h k := funext fun i => S.triangle (h i) (k i)
  Le := funext fun _ => S.Le
  Re := funext fun _ => S.Re
  Be := funext fun _ => S.Be
  Ae := funext fun _ => S.Ae

def const : S.Hom (site S) where
  map := LinearMap.pi (fun _ => LinearMap.id)
  mul _ _ := rfl
  obj h _ := h
  t _ _ := rfl
  e := rfl
  L _ := rfl
  Rho _ := rfl
  B _ _ := rfl
  A _ _ _ := rfl

def frame (u : S.Frame) : (site S).Frame where
  c j _ := u.c j
  r j _ := u.r j
  ce j := funext fun _ => u.ce j
  er j := funext fun _ => u.er j
  rc i j := by
    split
    · exact funext fun _ => (u.rc i j).trans (ite_eq_left ‹_›)
    · exact funext fun _ => (u.rc i j).trans (ite_eq_right ‹_›)
  cr j _ := u.cr j
  c0 := funext fun _ => u.c0
  r0 := funext fun _ => u.r0

end Shelf

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Pre-room of probes, one family per level
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace Tower
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s) (A : ℕ → Type)

abbrev Pack := (n : ℕ) → A n → C.V

local notation "V" => Pack C A

def event (i) :
    (Shelf.site (C.S i)).R →ₛₗ[algebraMap O K] Module.End K V where
  toFun a := {
    toFun := fun x n j => C.act i (a n) (x n j)
    map_add' := fun _ _ => funext fun _ => funext fun _ => map_add ..
    map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul ..
  }
  map_add' a b := LinearMap.ext fun x => funext fun n => funext fun j =>
    DFunLike.congr_fun (map_add (C.act i) (a n) (b n)) (x n j)
  map_smul' r a := LinearMap.ext fun x => funext fun n => funext fun j =>
    DFunLike.congr_fun (C.act i |>.map_smulₛₗ r (a n)) (x n j)

def cross : V →ₗ[K] V →ₗ[K] V where
  toFun x := {
    toFun := fun y n j => C.t (x n j) (y n j)
    map_add' := fun _ _ => funext fun _ => funext fun _ => map_add ..
    map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul ..
  }
  map_add' x y := LinearMap.ext fun z => funext fun n => funext fun j =>
    DFunLike.congr_fun (map_add C.t (x n j) (y n j)) (z n j)
  map_smul' r x := LinearMap.ext fun z => funext fun n => funext fun j =>
    DFunLike.congr_fun (map_smul C.t r (x n j)) (z n j)

abbrev base : Base O K s where
  S i := Shelf.site (C.S i)
  «V» := V
  act := event C A
  law i a b := LinearMap.ext fun x => funext fun n => funext fun j =>
    (C.act_act i (a n) (b n) (x n j)).symm
  commute h a b := LinearMap.ext fun x => funext fun n => funext fun j =>
    C.act_comm h (a n) (b n) (x n j)
  u _ _ := C.u
  t := cross C A

local notation "B" => base C A

lemma act (i a x n j) : (B).act i a x n j = C.act i (a n) (x n j) := rfl
lemma t (x y n j) : (B).t x y n j = C.t (x n j) (y n j) := rfl

lemma op (p a x n j) :
    (B).op p a x n j = C.op p (fun i => a i n) (x n j) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p h ih =>
    rw [(B).op_insert h, Module.End.mul_apply, act, ih, C.op_insert h]
    rfl

lemma scope {p} {x} (h : (B).On p x) (n j) :
    C.On p (x n j) :=
  fun _ _ => congrFun (congrFun (h _ ‹_›) n) j

def atLevel (n : ℕ) (a : (B).Maps) : C.toBase.Maps := fun i => a i n

variable [Finite s] [∀ n, Finite (A n)]

lemma valid : (B).Valid where
  localize x := by
    let := Fintype.ofFinite s
    exact ⟨Finset.univ, fun i h => (h (Finset.mem_univ i)).elim⟩
  support i x := by
    choose a h e using fun n => C.seat C.valid.support i (x n)
    exact ⟨a, h, funext fun n => funext (e n)⟩
  eu i := funext fun _ => funext fun _ => C.valid.eu i
  nat i a b x y := funext fun n => funext fun j =>
    C.valid.nat i (a n) (b n) (x n j) (y n j)
  left p a x hx := by
    funext n j
    rw [op, op, t]
    exact C.valid.left p (atLevel C A n a) (scope C A hx n j)
  right p a x hx := by
    funext n j
    rw [op, op, t]
    exact C.valid.right p (atLevel C A n a) (scope C A hx n j)
  braid p a b x y hx hy := by
    funext n j
    rw [op, t, t, op, op]
    exact C.valid.braid p (atLevel C A n a) (atLevel C A n b)
      (scope C A hx n j) (scope C A hy n j)
  assoc p a b c x y z hx hy hz := by
    funext n j
    rw [op, t, t, t, t, op, op, op]
    exact C.valid.assoc p (atLevel C A n a) (atLevel C A n b) (atLevel C A n c)
      (scope C A hx n j) (scope C A hy n j) (scope C A hz n j)

abbrev pre : Pre O K s where
  toBase := B
  valid := valid C A
  frame i := Shelf.frame _ (C.frame i)

def hom : C.Hom (pre C A) where
  incl := subset_rfl
  site _ := Shelf.const _
  map := LinearMap.pi (fun _ => LinearMap.pi (fun _ => LinearMap.id))
  u := rfl
  outside {i} h := (h i.property).elim
  act _ _ _ := rfl
  t _ _ := rfl

end Tower

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
