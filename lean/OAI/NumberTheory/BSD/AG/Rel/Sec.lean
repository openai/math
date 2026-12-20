module
public import OAI.NumberTheory.BSD.AG.Rel.Section
public import OAI.NumberTheory.BSD.AG.VB.Basic

/-!
# Relative section bundles on the auxiliary powers

For line `L` on `Y ×ₛ X`, package the direct image along the projection to
`Y`, when this is a vector bundle and commutes with fibers. No cohomology
is mentioned in the interface: we ask that a VB and universal evaluation
map yield exactly the section spaces on k fibers. When possible, choose
one. This supplies k-linear maps to spaces of actual functions, and
bundle morphisms for evaluation even along variable coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


section Fiber

variable {E F G : VB X.sp}

/-- The common model fiber over k. Indeed all `E.Fiber (X.point x)`
are definitionally equal, at least up to instance transparency. -/
abbrev Fib (E : VB X.sp) := E.ι → k

@[implicit_reducible] def fib (h : E ⟶ᵥ F) (x : X.K) : Fib E →ₗ[k] Fib F :=
  h.fiber (X.point x)

@[simp] theorem fib_id (E : VB X.sp) (x : X.K) :
    fib E.id x = LinearMap.id := rfl

theorem fib_comp (g : F ⟶ᵥ G) (h : E ⟶ᵥ F) (x : X.K) :
    fib (g.comp h) x = (fib g x).comp (fib h x) := rfl

@[simp] theorem fib_comp_apply (g : F ⟶ᵥ G) (h : E ⟶ᵥ F) (x : X.K) (v : Fib E) :
    fib (g.comp h) x v = fib g x (fib h x v) := rfl

@[simp] theorem fib_zero (x : X.K) : fib (0 : E ⟶ᵥ F) x = 0 := rfl
@[simp] theorem fib_add (g h : E ⟶ᵥ F) (x : X.K) :
    fib (g+h) x = fib g x + fib h x := rfl
@[simp] theorem fib_neg (g : E ⟶ᵥ F) (x : X.K) :
    fib (-g) x = -fib g x := rfl
@[simp] theorem fib_sub (g h : E ⟶ᵥ F) (x : X.K) :
    fib (g-h) x = fib g x - fib h x := rfl
@[simp] theorem fib_smul (a : k) (g : E ⟶ᵥ F) (x : X.K) :
    fib (a • g) x = a • fib g x := rfl
theorem fib_pull (g : E ⟶ᵥ F) (f : Map Y X) (y : Y.K) :
    fib (g.pull f.hom) y = fib g (f y) := rfl

@[simp] theorem fib_pull_apply (g : E ⟶ᵥ F) (f : Map Y X) (y : Y.K) (v : Fib E) :
    fib (g.pull f.hom) y v = fib g (f y) v := rfl

theorem rank_eq_finrank (E : VB X.sp) : E.rank = Module.finrank k (Fib E) :=
  (Module.finrank_fintype_fun_eq_card ..).symm

end Fiber

/-- Restrict to the fiber above y. -/
@[implicit_reducible] def fiber (L : Line (Y ×ₛ X).sp) (y : Y.K) : Line X.sp :=
  L.pull ((Map.const y).pair .id).hom

/-- Restrict to a fixed second input. -/
@[implicit_reducible] def atPt' (L : Line (Y ×ₛ X).sp) (x : X.K) : Line Y.sp :=
  L.pull (Map.id.pair (.const x)).hom

@[implicit_reducible] def atPt (L : Line (Y ×ₛ X).sp) (t : X.T) : Line Y.sp :=
  atPt' L (X.pt t)

structure SecData (L : Line (Y ×ₛ X).sp) where
  E : VB Y.sp
  map : E.pull Map.fst.hom ⟶ᵥ L.vb

variable {L : Line (Y ×ₛ X).sp}

instance : Nonempty (SecData L) := ⟨VB.triv _ Unit, 0⟩

def SecData.row (D : SecData L) (y : Y.K) :
    Fib D.E →ₗ[k] (X.K → k) where
  toFun v x := fib D.map (y,x) v ()
  map_add' v w := funext fun x => congrFun (map_add (fib D.map (y,x)) v w) ()
  map_smul' a v := funext fun x => congrFun (map_smul (fib D.map (y,x)) a v) ()

def SecData.Valid (D : SecData L) : Prop :=
  ∀ y, Function.Injective (D.row y) ∧ LinearMap.range (D.row y) = Γ' (fiber L y)

@[irreducible]
def secData (L : Line (Y ×ₛ X).sp) : SecData L :=
  Classical.epsilon SecData.Valid

/-- We can form a bundle and universal evaluation giving the expected
section spaces on k-fibers. -/
def IsSec (L : Line (Y ×ₛ X).sp) : Prop :=
  ∃ D : SecData L, D.Valid

theorem IsSec.valid (h : IsSec L) : (secData L).Valid := by
  unfold secData
  exact Classical.epsilon_spec h

@[implicit_reducible] def sec (L : Line (Y ×ₛ X).sp) : VB Y.sp :=
  (secData L).E

@[implicit_reducible] def secMap (L : Line (Y ×ₛ X).sp) :
    (sec L).pull Map.fst.hom ⟶ᵥ L.vb :=
  (secData L).map

def secRow' (L : Line (Y ×ₛ X).sp) (y : Y.K) :
    Fib (sec L) →ₗ[k] (X.K → k) :=
  (secData L).row y

def secRow (L : Line (Y ×ₛ X).sp) (y : Y.K) :
    Fib (sec L) →ₗ[k] (X.T → k) where
  toFun v t := secRow' L y v (X.pt t)
  map_add' v w := funext fun t => congrFun (map_add (secRow' L y) v w) (X.pt t)
  map_smul' a v := funext fun t => congrFun (map_smul (secRow' L y) a v) (X.pt t)

theorem secRow_apply (y : Y.K) (v : Fib (sec L)) (t : X.T) :
    secRow L y v t = secRow' L y v (X.pt t) := rfl

@[simp] theorem fib_secMap (p : (Y ×ₛ X).K) (v : Fib (sec L)) (i : Unit) :
    fib (secMap L) p v i = secRow' L p.1 v p.2 := rfl

variable {Z : Shape}

/-- Evaluation at variable y and x. -/
def secAlong (L : Line (Y ×ₛ X).sp) (f : Map Z Y) (g : Map Z X) :
    (sec L).pull f.hom ⟶ᵥ (L.pull (f.pair g).hom).vb :=
  (secMap L).pull (f.pair g).hom

@[simp] theorem fib_secAlong (f : Map Z Y) (g : Map Z X) (z : Z.K)
    (v : Fib (sec L)) (i : Unit) :
    fib (secAlong L f g) z v i = secRow' L (f z) v (g z) := rfl

def secGet' (L : Line (Y ×ₛ X).sp) (x : X.K) :
    sec L ⟶ᵥ (atPt' L x).vb :=
  secAlong L .id (.const x)

def secGet (L : Line (Y ×ₛ X).sp) (t : X.T) :
    sec L ⟶ᵥ (atPt L t).vb :=
  secGet' L (X.pt t)

@[simp] theorem fib_secGet' (x : X.K) (y : Y.K) (v : Fib (sec L)) (i : Unit) :
    fib (secGet' L x) y v i = secRow' L y v x := by
  change secRow' L y v (Map.const x y) = _
  rw [Map.const_apply]

@[simp] theorem fib_secGet (t : X.T) (y : Y.K) (v : Fib (sec L)) (i : Unit) :
    fib (secGet L t) y v i = secRow L y v t :=
  fib_secGet' (X.pt t) y v i

namespace IsSec

theorem inj' (h : IsSec L) (y : Y.K) : Function.Injective (secRow' L y) :=
  (h.valid y).1

theorem range' (h : IsSec L) (y : Y.K) :
    LinearMap.range (secRow' L y) = Γ' (fiber L y) := (h.valid y).2

theorem mem' (h : IsSec L) (y : Y.K) (v : Fib (sec L)) :
    secRow' L y v ∈ Γ' (fiber L y) := by
  rw [← h.range' y]; exact ⟨v,rfl⟩

theorem mem (h : IsSec L) (y : Y.K) (v : Fib (sec L)) :
    secRow L y v ∈ Γ (fiber L y) :=
  Γ.restrict (h.mem' y v)

theorem range (h : IsSec L) (y : Y.K) :
    LinearMap.range (secRow L y) = Γ (fiber L y) := by
  ext f
  constructor
  · rintro ⟨v,rfl⟩; exact h.mem y v
  · rw [mem_Γ_iff, ← h.range' y]
    rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩

def equiv' (h : IsSec L) (y : Y.K) : Fib (sec L) ≃ₗ[k] Γ' (fiber L y) :=
  LinearEquiv.ofInjective _ (h.inj' y) |>.trans (.ofEq _ _ (h.range' y))

@[simp] theorem equiv'_apply (h : IsSec L) (y : Y.K) (v : Fib (sec L)) :
    (h.equiv' y v).val = secRow' L y v := rfl

variable [Basic] [Good X]

theorem inj (h : IsSec L) (y : Y.K) : Function.Injective (secRow L y) :=
  fun _ _ e => h.inj' y (Γ'_ext (h.mem' _ _) (h.mem' _ _) (congrFun e))

def equiv (h : IsSec L) (y : Y.K) : Fib (sec L) ≃ₗ[k] Γ (fiber L y) :=
  LinearEquiv.ofInjective _ (h.inj y) |>.trans (.ofEq _ _ (h.range y))

@[simp] theorem equiv_apply (h : IsSec L) (y : Y.K) (v : Fib (sec L)) :
    (h.equiv y v).val = secRow L y v := rfl

theorem rank (h : IsSec L) (y : Y.K) :
    (sec L).rank = Module.finrank k (Γ (fiber L y)) :=
  (rank_eq_finrank _).trans (h.equiv y).finrank_eq

end IsSec

end OAI.NumberTheory.BSD.C11.AuxGeom
