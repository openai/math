module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ultra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Transferring modules

`T.Obj X` is a `T.target.R`-module when each `X i` is a `(src i).R`-module.

To ensure smooth typeclass inference with different action instances
(such as products), the instance is actually somewhat more general:
given abelian groups with any actions, it needs only `ActsAdd`, a Prop
class asserting the given actions preserve addition. This is inferred
automatically in the module case.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

/-- The action preserves addition. -/
class ActsAdd (E : Point) (X : Type) [MulAction E.M X] [AddCommGroup X] : Prop where
  map_add (m : E.M) (x y : X) : m • (x + y) = m • x + m • y

namespace ActsAdd

-- Delay unification of actions until after instance synthesis for the
-- distributing action, to support defeq instances like products.
class Same (E : Point) (X : Type) (a b : MulAction E.M X) : Prop where
  equal : a = b

instance (E : Point) (X : Type) (a : MulAction E.M X) : Same E X a a := ⟨rfl⟩

instance (E : Point) (X : Type) (a : MulAction E.M X) [AddCommGroup X]
    [b : DistribMulAction E.M X] [h : Same E X a b.toMulAction] :
    @ActsAdd E X a _ := by
  have he := h.equal
  subst a
  exact ⟨smul_add⟩

variable (E : Point) {X : Type} [MulAction E.M X] [AddCommGroup X] [ActsAdd E X]

theorem map_zero (m : E.M) : m • (0 : X) = 0 := by
  have h := map_add m (0:X) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem map_neg (m : E.M) (x : X) : m • -x = -(m • x) := by
  apply add_right_cancel (b := m • x)
  rw [← map_add, neg_add_cancel, map_zero, neg_add_cancel]

end ActsAdd

namespace Transfer

open Filter
open scoped Topology

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
variable {κ : I → Cardinal.{0}} (T : Transfer src u s κ)
section
variable {X : I → Type} [∀ i, MulAction (src i).M (X i)]
variable [∀ i, Nonempty (X i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, ActsAdd (src i) (X i)]

section additive

local instance : Zero (T.Obj X) := ⟨T.val (fun _ => 0)⟩
local instance : Add (T.Obj X) := ⟨T.map₂ (fun _ p => p.1 + p.2)⟩
local instance : Neg (T.Obj X) := ⟨T.map (fun _ x => -x)⟩

omit [∀ i, Nonempty (X i)] in
theorem eqAdd :
    ∀ᶠ i in u, (src i).Equivar (fun p : X i × X i => p.1 + p.2) :=
  Eventually.of_forall fun _ m p => (ActsAdd.map_add m p.1 p.2).symm

theorem rep_zero :
    ∀ᶠ ω in T.env, T.rep (0 : T.Obj X) ω = 0 :=
  T.rep_val (Eventually.of_forall fun _ => ActsAdd.map_zero _)

theorem rep_add (x y : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (x + y) ω = T.rep x ω + T.rep y ω :=
  T.rep_map₂ eqAdd x y

theorem rep_neg (x : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (-x) ω = -T.rep x ω :=
  T.rep_map (Eventually.of_forall fun _ m x => (ActsAdd.map_neg _ m x).symm) x

instance : AddCommGroup (T.Obj X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := by
    apply T.ext
    filter_upwards [T.rep_add x y, T.rep_add y x] with _ a b
    rw [a, b, add_comm]
  add_assoc x y z := by
    apply T.ext
    filter_upwards [T.rep_add (x+y) z, T.rep_add x (y+z), T.rep_add x y, T.rep_add y z]
      with _ a b c d
    rw [a, b, c, d, add_assoc]
  zero_add x := by
    apply T.ext
    filter_upwards [T.rep_add 0 x, T.rep_zero (X := X)] with _ a b
    rw [a, b, zero_add]
  add_zero x := by
    apply T.ext
    filter_upwards [T.rep_add x 0, T.rep_zero (X := X)] with _ a b
    rw [a, b, add_zero]
  neg_add_cancel x := by
    apply T.ext
    filter_upwards [T.rep_add (-x) x, T.rep_neg x, T.rep_zero (X := X)] with _ a b c
    rw [a, b, c, neg_add_cancel]

end additive

instance : DistribMulAction T.target.M (T.Obj X) where
  smul_zero := T.smul_val (Eventually.of_forall fun _ => ActsAdd.map_zero _)
  smul_add := T.smul_map₂ eqAdd

instance : Module T.target.R (T.Obj X) := T.target.module _

theorem rep_sub (x y : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (x - y) ω = T.rep x ω - T.rep y ω := by
  filter_upwards [T.rep_add x (-y), T.rep_neg y] with _ a b
  rw [sub_eq_add_neg, sub_eq_add_neg, a, b]

end
variable {X Y : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Module (src i).R (Y i)]

theorem set_zero : T.set (fun i => ({0} : Set (X i))) = {0} :=
  T.set_singleton_of T.rep_zero

theorem tendsto_length (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)] :
    Tendsto (fun i => s i * (src i).length (X i)) u
      (𝓝 (T.target.length (T.Obj X))) := by
  unfold length
  rw [← T.set_zero (X := X), ← T.set_univ]
  exact T.tendsto_h (Eventually.of_forall fun _ => stable_univ)
    (Eventually.of_forall fun i => by rintro m _ rfl; exact smul_zero m)

theorem linearStable (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    ∀ᶠ i in u, (src i).Equivar (f i) :=
  Eventually.of_forall fun i => (src i).equivar_linearMap _

/-- Lift linear maps. -/
def lin (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.Obj X →ₗ[T.target.R] T.Obj Y :=
  let g : T.Obj X →+ T.Obj Y := {
    toFun := T.map (fun i => f i)
    map_zero' := by
      apply T.map_eq (linearStable f)
      filter_upwards [T.rep_zero (X := X), T.rep_zero (X := Y)] with _ hx hy
      rw [hx, hy, map_zero]
    map_add' := fun x y => by
      apply T.map_eq (linearStable f)
      filter_upwards [T.rep_map (linearStable f) x, T.rep_map (linearStable f) y, T.rep_add x y,
        T.rep_add (T.map (fun i => f i) x) (T.map (fun i => f i) y)] with _ a b c d
      rw [c, d, a, b, map_add]
  }
  Equivar.linear (f := g) (T.equivar_map (linearStable f))

theorem rep_lin (f : ∀ i, X i →ₗ[(src i).R] Y i) (x : T.Obj X) :
    ∀ᶠ ω in T.env, T.rep (T.lin f x) ω = f (T.idx ω) (T.rep x ω) :=
  T.rep_map (linearStable f) x

/-- Split transferred pair of modules. -/
def splitLinear :
    T.Obj (fun i => X i × Y i) ≃ₗ[T.target.R] T.Obj X × T.Obj Y :=
  let f := T.lin (fun i => LinearMap.fst (src i).R (X i) (Y i))
  let g := T.lin (fun i => LinearMap.snd (src i).R (X i) (Y i))
  { f.prod g, T.splitEquiv with }

theorem submoduleStable (A : ∀ i, Submodule (src i).R (X i)) :
    ∀ᶠ i in u, (src i).Stable (A i : Set (X i)) :=
  Eventually.of_forall fun i => (src i).stable_submodule _

/-- Transfer of submodules. -/
def submodule (A : ∀ i, Submodule (src i).R (X i)) :
    Submodule T.target.R (T.Obj X) :=
  Stable.submodule (A := T.set fun i => (A i : Set (X i)))
    (by exact T.stable_set (submoduleStable A))
    (T.mem_set.mpr (T.rep_zero.mono fun ω e => e.symm ▸ (A _).zero_mem))
    (by
      intro x hx y hy
      rw [mem_set] at hx hy ⊢
      filter_upwards [T.rep_sub x y, hx, hy] with _ h a b
      rw [h]
      exact (A _).sub_mem a b)

theorem mem_submodule {A : ∀ i, Submodule (src i).R (X i)} {x : T.Obj X} :
    x ∈ T.submodule A ↔ ∀ᶠ ω in T.env, T.rep x ω ∈ A (T.idx ω) := Iff.rfl

theorem coe_submodule (A : ∀ i, Submodule (src i).R (X i)) :
    (T.submodule A : Set (T.Obj X)) = T.set (fun i => (A i : Set (X i))) := rfl

variable {A B : ∀ i, Submodule (src i).R (X i)}

theorem submodule_mono (h : ∀ᶠ i in u, A i ≤ B i) :
    T.submodule A ≤ T.submodule B :=
  T.set_mono (A := fun i => (A i : Set (X i))) (B := fun i => (B i : Set (X i))) h

theorem submodule_le_iff :
    T.submodule A ≤ T.submodule B ↔
      Tendsto (fun i => s i * (src i).h (A i : Set (X i)) (B i)) u (𝓝 0) :=
  T.set_subset_iff_tendsto (submoduleStable A) (submoduleStable B)

theorem submodule_top :
    T.submodule (fun i => (⊤ : Submodule (src i).R (X i))) = ⊤ :=
  SetLike.coe_injective T.set_univ

theorem submodule_bot :
    T.submodule (fun i => (⊥ : Submodule (src i).R (X i))) = ⊥ :=
  SetLike.coe_injective T.set_zero

theorem submodule_inf (A B : ∀ i, Submodule (src i).R (X i)) :
    T.submodule (fun i => A i ⊓ B i) = T.submodule A ⊓ T.submodule B :=
  SetLike.coe_injective (T.set_inter (fun i => (A i : Set (X i))) (fun i => (B i : Set (X i))))

theorem submodule_comap (B : ∀ i, Submodule (src i).R (Y i))
    (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.submodule (fun i => (B i).comap (f i)) = (T.submodule B).comap (T.lin f) :=
  SetLike.coe_injective (T.set_preimage (linearStable f) (fun i => (B i : Set (Y i))))

theorem submodule_map (A : ∀ i, Submodule (src i).R (X i))
    (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.submodule (fun i => (A i).map (f i)) = (T.submodule A).map (T.lin f) :=
  SetLike.coe_injective (T.set_image (linearStable f) (submoduleStable A))

theorem submodule_range (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.submodule (fun i => (f i).range) = (T.lin f).range :=
  SetLike.coe_injective (T.set_range (linearStable f))

theorem submodule_ker (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.submodule (fun i => (f i).ker) = (T.lin f).ker := by
  have h := T.submodule_comap (fun _ => ⊥) f
  rw [submodule_bot] at h
  exact h

theorem submodule_sup (A B : ∀ i, Submodule (src i).R (X i)) :
    T.submodule (fun i => A i ⊔ B i) = T.submodule A ⊔ T.submodule B := by
  let f := fun i => (A i).mkQ
  have hk : (fun i => (f i).ker) = A := funext fun i => (A i).ker_mkQ
  have hs : (fun i => ((B i).map (f i)).comap (f i)) = fun i => A i ⊔ B i :=
    funext fun i => Submodule.comap_map_mkQ _ _
  rw [← hs, T.submodule_comap _ f, T.submodule_map _ f, Submodule.comap_map_eq,
    ← T.submodule_ker f, hk, sup_comm]

theorem tendsto_submodule_length (A : ∀ i, Submodule (src i).R (X i)) :
    Tendsto (fun i => s i * (src i).length (A i)) u
      (𝓝 (T.target.length (T.submodule A))) := by
  simp only [length_submodule]
  rw [coe_submodule, ← T.set_zero (X := X)]
  exact T.tendsto_h (submoduleStable A)
    (Eventually.of_forall fun i => by rintro m _ rfl; exact smul_zero m)

end Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
