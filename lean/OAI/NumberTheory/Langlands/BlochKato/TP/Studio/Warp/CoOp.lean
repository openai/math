module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Put

/-!
# Compatible operators

Operators on all levels of a coefficient tower, at fixed cost. They induce morphisms
of diagrams of complexes, in particular of section and cohomology towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Warp

open DC Fabric
open scoped LiftChain

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (X Y Z : Warp R D)
  {K L : Set D} {r s d e : D} {m n : ℕ}

def downOp (h : m ≤ n) (K) : (X.F n).Op (X.F m) K 0 :=
  (X.goes h).carries.op K

theorem restrict_downOp (h : m ≤ n) (i : (X.F m).Covers K L) :
    (X.downOp h K).restrict i = X.downOp h L :=
  Carries.restrict_op ..

theorem downOp_diag (h : m ≤ n) (K d) :
    (X.downOp h K).diag d = (X.slot K d).down h := rfl

structure CoOp (X Y : Warp R D) (K : Set D) (r : D) where
  op (n : ℕ) : (X.F n).Op (Y.F n) K r
  down {m n : ℕ} (h : m ≤ n) : (Y.downOp h K).putL (op n) = (op m).putR (X.downOp h K)

lemma square_iff (a : (X.F m).Op (Y.F m) K r) (b : (X.F n).Op (Y.F n) K r)
    (h : m ≤ n) :
    (Y.downOp h K).putL b = a.putR (X.downOp h K) ↔
      ∀ (d e : D) (k : d+r ≤ e) x,
      ((Y.slot K e).down h).f ((b.map k).f x) =
        (a.map k).f (((X.slot K d).down h).f x) := by
  constructor
  · intro he d e k x
    have := congrArg (fun f => f.map k) he
    rw [Op.putL_map, Op.putR_map] at this
    exact congrArg (fun f => f.f x) this
  · intro he
    apply Op.ext
    intro d e k
    rw [Op.putL_map, Op.putR_map]
    exact Hom.ext_apply (he d e k)

namespace CoOp

def id (K) : X.CoOp X K 0 where
  op n := Op.id (X.F n) K
  down _ := by rw [Op.putR_zeroFee (Op.id ..), Op.id_putL, ← Op.putR_zeroFee, Op.putR_id]

variable {X Y Z}

instance : Zero (X.CoOp Y K r) :=
  ⟨⟨fun _ => 0, by simp⟩⟩

@[ext (iff := false)] theorem ext {a b : X.CoOp Y K r}
    (h : ∀ n, a.op n = b.op n) : a = b := by
  cases a; cases b; congr; exact funext h

def pay (a : X.CoOp Y K r) (h : r ≤ s) : X.CoOp Y K s where
  op n := (a.op n).pay h
  down _ := by rw [Op.putL_pay, Op.pay_putR, a.down]

def comp (b : Y.CoOp Z K s) (a : X.CoOp Y K r) : X.CoOp Z K (r+s) where
  op n := (b.op n).comp (a.op n)
  down _ := by rw [Op.putL_comp, b.down, Op.putR_comp, a.down, Op.comp_putR]

def map (a : X.CoOp Y K r) (k : d+r ≤ e) : X.slot K d ⟶l Y.slot K e where
  f n := (a.op n).map k
  down_f h := (square_iff _ _ _ _ h).mp (a.down h) _ _ k

/-- Restriction of operators, compatible with down even if source warp's levels
have no restriction from K to L. -/
def restrict (a : X.CoOp Y K r) (i : ∀ n, (Y.F n).Covers K L) : X.CoOp Y L r where
  op n := (a.op n).restrict (i n)
  down {m n} h := by
    have he := congrArg (fun f => f.restrict (i m)) (a.down h)
    rw [Op.restrict_putL _ _ _ (i n), restrict_downOp] at he
    rw [he]
    apply Op.ext_rf
    intro d e k x
    simp only [Op.restrict_rf_apply, Op.putR_map, downOp_diag,
      Hom.comp_f, LinearMap.comp_apply]
    change _ = ((a.op m |>.restrict (i m)).map k).f (((X.F m).rf _ _).f (((X.w d).down h).f x))
    rw [Op.restrict_rf_apply]
    rfl

abbrev cut (a : X.CoOp Y K r) (h : K ⊆ L) : X.CoOp Y L r :=
  a.restrict (fun n => (Y.F n).covers_subset h)

theorem pre (a : X.CoOp Y K r) {t} (h : t ≤ d) (k : d+r ≤ e) :
    (a.map k).comp (X.up K h) = a.map ((add_le_add_left h _).trans k) :=
  LiftChain.Hom.ext (funext fun n => (a.op n).pre h k)

theorem post (a : X.CoOp Y K r) {t} (k : d+r ≤ e) (h : e ≤ t) :
    (Y.up K h).comp (a.map k) = a.map (k.trans h) :=
  LiftChain.Hom.ext (funext fun n => (a.op n).post k h)

theorem comp_map (b : Y.CoOp Z K s) (a : X.CoOp Y K r) {t} (h : d+r ≤ e) (k : e+s ≤ t) :
    (b.comp a).map ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) =
      (b.map k).comp (a.map h) :=
  LiftChain.Hom.ext (funext fun n => (b.op n).comp_map (a.op n) h k)

theorem restrict_map (a : X.CoOp Y K r) (i : ∀ n, (Y.F n).Covers K L)
    (j : ∀ n, (X.F n).Covers K L) (k : d+r ≤ e) :
    ((a.restrict i).map k).comp (X.to fun n => (j n).to d) =
      (Y.to fun n => (i n).to e).comp (a.map k) :=
  LiftChain.Hom.ext (funext fun n => (a.op n).restrict_map (i n) (j n) k)

theorem cut_res (a : X.CoOp Y K r) (h : K ⊆ L) (k : d+r ≤ e) :
    ((a.cut h).map k).comp (X.res h d) = (Y.res h e).comp (a.map k) :=
  LiftChain.Hom.ext (funext fun n => (a.op n).cut_res h k)

def putL (b : Y.CoOp Z K 0) (a : X.CoOp Y K r) : X.CoOp Z K r :=
  (b.comp a).pay (add_zero _).le

def putR (b : Y.CoOp Z K r) (a : X.CoOp Y K 0) : X.CoOp Z K r :=
  (b.comp a).pay (zero_add _).le

@[simp] theorem id_op (n) :
    (id X K).op n = Op.id (X.F n) K := rfl

@[simp] theorem zero_op (n) :
    (0 : X.CoOp Y K r).op n = 0 := rfl

@[simp] theorem comp_op (b : Y.CoOp Z K s) (a : X.CoOp Y K r) (n) :
    (b.comp a).op n = (b.op n).comp (a.op n) := rfl

@[simp] theorem putL_op (b : Y.CoOp Z K 0) (a : X.CoOp Y K r) (n) :
    (b.putL a).op n = (b.op n).putL (a.op n) := rfl

@[simp] theorem putR_op (b : Y.CoOp Z K r) (a : X.CoOp Y K 0) (n) :
    (b.putR a).op n = (b.op n).putR (a.op n) := rfl

@[simp] theorem pay_op (a : X.CoOp Y K r) (h : r ≤ s) (n) :
    (a.pay h).op n = (a.op n).pay h := rfl

@[simp] theorem restrict_op (a : X.CoOp Y K r) (i : ∀ n, (Y.F n).Covers K L) (n) :
    (a.restrict i).op n = (a.op n).restrict (i n) := rfl

theorem cut_op (a : X.CoOp Y K r) (h : K ⊆ L) (n) :
    (a.cut h).op n = (a.op n).cut h := rfl

@[simp] theorem map_f (a : X.CoOp Y K r) (k : d+r ≤ e) (n) :
    (a.map k).f n = (a.op n).map k := rfl

end CoOp
end Studio.Warp
end OAI.NumberTheory.Langlands.BlochKato.TP
