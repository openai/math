module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.ArrayExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Act.Invariant
public import Mathlib.Order.Filter.Finite

/-!
# Tail actions on arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

variable {X V : C} {ι : Type} [Fintype ι]
variable {A : Act σ X} {B : Act σ V} {s t : Set I}

/-- A coordinate array for the action. -/
structure Rows.Aligns (r : Rows ι X V) (A : Act σ X) (B : Act σ V) (s : Set I) : Prop where
  diag : ∀ᶠ z in σ.scalars s, r.Matches r (A z) (B z)

namespace Rows.Aligns

variable {r : Rows ι X V}

theorem mono (h : r.Aligns A B t) (e : s ⊆ t) : r.Aligns A B s :=
  ⟨h.diag.filter_mono (Supports.scalars_mono e)⟩

theorem empty (h : r.Aligns A B s) : r.Aligns A B ∅ := h.mono (Set.empty_subset _)

theorem often (h : r.Aligns A B s) : ∀ᶠ b in fresh I, r.Aligns A B b.s :=
  (Supports.fresh_scalars h.empty.diag).mono fun b h => ⟨by simpa using h⟩

theorem π (h : r.Aligns A B s) (i) : A.Eqv B s (r.π i) :=
  ⟨h.diag.mono fun _ e => e.π i⟩

theorem ι' (h : r.Aligns A B s) (i) : B.Eqv A s (r.ι' i) :=
  ⟨h.diag.mono fun _ e => (e.ι' i).symm⟩

theorem of_π (h : ∀ i, A.Eqv B s (r.π i)) : r.Aligns A B s :=
  ⟨(eventually_all.mpr fun i => (h i).eqn).mono fun _ e => ⟨e⟩⟩

theorem cut (h : r.Aligns A B s) {T : Subobject V} (k : B.Inv s T) :
    A.Inv s (r.cut T) :=
  ⟨(h.diag.and k.maps).mono fun _ e => e.1.maps e.2⟩

theorem vanish (h : r.Aligns A B s) (k : ℕ) :
    A.Inv s (r.vanish k) :=
  ⟨h.diag.mono fun _ e => e.vanish k⟩

theorem part (h : r.Aligns A B s) {S : Subobject X} (k : A.Inv s S) (i) :
    B.Inv s (r.part i S) :=
  ⟨(h.diag.and k.maps).mono fun _ e => e.1.part e.2 i⟩

theorem sub (h : r.Aligns A B s) {T : Subobject V} (k : B.Inv s T) :
    (r.sub T).Aligns (A.sub (r.cut T)) (B.sub T) s :=
  of_π fun i => (h.π i).restrict (h.cut k) k (r.cut_π ..)

theorem quot (h : r.Aligns A B s) {T : Subobject V} (k : B.Inv s T) :
    (r.quot T).Aligns (A.quot (r.cut T)) (B.quot T) s :=
  of_π fun i => (h.π i).quot (h.cut k) k (r.cut_π ..)

/-- Equivariant coordinates on the support ring. -/
def lift (h : r.Aligns A B s) (a : A.Valid s) (b : B.Valid s) : Rows ι a.obj b.obj where
  π i := (h.π i).hom a b
  ι' i := (h.ι' i).hom b a
  ι_π i := RObj.hom_ext (r.ι_π i)
  ι_π_ne e := RObj.hom_ext (r.ι_π_ne e)
  total := by
    apply RObj.hom_ext
    rw [RObj.sum_hom]
    exact r.total

end Rows.Aligns

theorem Rows.Refines.aligns {κ μ : Type} [Fintype κ] [Fintype μ]
    {W : C} {D : Act σ W}
    {r : Rows ι X V} {t : Rows μ X W} {q : Rows κ V W}
    (h : r.Refines t q) (ht : t.Aligns A D s) (hq : q.Aligns B D s) :
    r.Aligns A B s :=
  ⟨(ht.diag.and hq.diag).mono fun _ e => h.matches e.1 e.2⟩

namespace Act

/-- Diagonal action on the array. -/
@[instance_reducible]
def array (A : Act σ X) (c : Tray C) : Act σ (c.obj X) := A.map c.toFunctor

abbrev pow (A : Act σ X) (ι : Type) [Fintype ι] := A.array (.of ι)

theorem align_array (A : Act σ X) (c : Tray C) (s) :
    (c.rows X).Aligns (A.array c) A s :=
  ⟨Eventually.of_forall fun _ => c.uniform _⟩

theorem align_pow (A : Act σ X) (ι : Type) [Fintype ι] (s) :
    (Rows.standard ι X).Aligns (A.pow ι) A s :=
  A.align_array (.of ι) s

theorem Valid.array (h : A.Valid s) (c : Tray C) :
    (A.array c).Valid s :=
  h.map c.toFunctor

theorem Valid.pow (h : A.Valid s) (ι : Type) [Fintype ι] :
    (A.pow ι).Valid s :=
  h.array _

theorem Eqv.array {f : X ⟶ V} (h : A.Eqv B s f) (c : Tray C) :
    (A.array c).Eqv (B.array c) s (c.map f) :=
  h.map c.toFunctor

end Act

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
