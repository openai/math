module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

/-- A raw demand. -/
structure ProbeRequest (L : Series u) (X : ι → Type) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  P : Raw L Y
  f : ∀ i, X i → Y i

attribute [instance] ProbeRequest.fin ProbeRequest.grp

namespace ProbeRequest

def semantics (A : ∀ i, Env (X i)) (p : ProbeRequest L X)
    (W : World L) (x : W.Val X) : Prop :=
  W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w))

abbrev join (p q : ProbeRequest L X) : ProbeRequest L X :=
  ⟨_, p.P.prod q.P, fun i x => (p.f i x, q.f i x)⟩

abbrev empty (L : Series u) (X : ι → Type) : ProbeRequest L X :=
  ⟨(fun _ => Unit), Raw.tap 0, fun _ _ => ()⟩

end ProbeRequest

@[no_expose] def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  ↥(Set.range (ProbeRequest.semantics (L := L) A))

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

@[no_expose] def World.Sees (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  R.1 W x

namespace Read

@[no_expose] def mk (A : ∀ i, Env (X i)) (p : ProbeRequest L X) : Read L A :=
  ⟨_,p,rfl⟩

@[no_expose] def rep (R : Read L A) : ProbeRequest L X :=
  R.2.choose

@[simp] theorem mk_rep (R : Read L A) : mk A R.rep = R :=
  Subtype.ext R.2.choose_spec

@[elab_as_elim, cases_eliminator] theorem ind {M : Read L A → Prop}
    (R : Read L A) (mk : ∀ p, M (mk A p)) : M R := by
  rw [← mk_rep R]
  apply mk

end Read

@[simp] theorem World.sees_mk :
    W.Sees (Read.mk A p) x ↔ W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w)) :=
  Iff.rfl

theorem World.Sees.assigns (hx : W.Sees R x) : W.Assigns A x := by
  cases R
  exact (sees_mk.mp hx).1

theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S := by
  apply Subtype.ext
  funext W x
  change W.Sees R x = W.Sees S x
  exact propext ⟨fun hx => (h W x hx.assigns).mp hx,
    fun hx => (h W x hx.assigns).mpr hx⟩

variable [Costs]

theorem World.sees_join :
    W.Sees (Read.mk A (p.join q)) x ↔
      W.Sees (Read.mk A p) x ∧ W.Sees (Read.mk A q) x := by
  simp only [sees_mk, ProbeRequest.join]
  rw [supplies_prod (x := fun i w => p.f i (x i w)) (y := fun i w => q.f i (x i w))]
  exact (and_and_and_comm.trans (and_congr_left' (iff_of_eq (and_self _)))).symm

theorem World.sees_join_rep :
    W.Sees (Read.mk A (R.rep.join S.rep)) x ↔ W.Sees R x ∧ W.Sees S x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]

theorem World.sees_empty :
    W.Sees (Read.mk A (ProbeRequest.empty L X)) x ↔ W.Assigns A x := by
  rw [sees_mk, and_iff_left (supplies_const _ _ (fun _ => ()))]

namespace Read

@[no_expose] instance : SemilatticeSup (Read L A) where
  le R S := ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x
  le_refl _ _ _ := id
  le_trans _ _ _ h k W x hx := h W x (k W x hx)
  le_antisymm _ _ h k := ext fun W x _ => ⟨k W x, h W x⟩
  sup R S := mk A (R.rep.join S.rep)
  le_sup_left _ _ _ _ hx := (World.sees_join_rep.mp hx).1
  le_sup_right _ _ _ _ hx := (World.sees_join_rep.mp hx).2
  sup_le _ _ _ h k W x hx := World.sees_join_rep.mpr ⟨h W x hx, k W x hx⟩

end Read

@[no_expose] instance : OrderBot (Read L A) where
  bot := Read.mk A (ProbeRequest.empty L X)
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns

theorem Read.le_iff :
    R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x :=
  Iff.rfl

namespace World

theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x :=
  Read.le_iff.mp h W x hx

theorem Sees.congr (hx : W.Sees R x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Sees R x' := by
  cases R
  obtain ⟨ha,hs⟩ := sees_mk.mp hx
  exact sees_mk.mpr ⟨ha.congr h, hs.congr (h.mono fun _ hi => by rw [hi])⟩

theorem sees_const (W : World L) (R : Read L A) (f : ∀ i, X i) :
    W.Sees R (fun i _ => f i) := by
  cases R
  exact sees_mk.mpr ⟨assigns_const .., supplies_const ..⟩

@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x :=
  sees_empty

@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  sees_join_rep

theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert]
    exact and_left_comm

end World

theorem Read.mk_empty : mk A (ProbeRequest.empty L X) = ⊥ := by rfl

theorem Read.mk_join : mk A (p.join q) = mk A p ⊔ mk A q :=
  ext fun _ _ _ => World.sees_join.trans World.sees_sup.symm

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
