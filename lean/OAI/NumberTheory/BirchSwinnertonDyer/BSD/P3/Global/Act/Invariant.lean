module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade

/-!
# Invariant cuts and induced actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

namespace Act

variable {X Y : C}

/-- Cut invariant under the action on a tail covering s. -/
structure Inv (A : Act σ X) (s : Set I) (S : Subobject X) : Prop where
  maps : ∀ᶠ r in σ.scalars s, MapsTo (A r) S S

variable {A : Act σ X} {B : Act σ Y} {s t : Set I} {f : X ⟶ Y}
variable {S T : Subobject X} {U : Subobject Y}

namespace Inv

theorem mono (h : A.Inv t S) (e : s ⊆ t) : A.Inv s S :=
  ⟨h.maps.filter_mono (Supports.scalars_mono e)⟩

theorem empty (h : A.Inv s S) : A.Inv ∅ S := h.mono (Set.empty_subset _)

theorem here (h : A.Inv s S) {r : R} (hr : r ∈ σ.R s) : MapsTo (A r) S S :=
  Supports.scalars_here h.maps hr

theorem more (h : A.Inv s S) : ∀ᶠ b in fresh I, A.Inv (s ∪ b.s) S :=
  (Supports.fresh_scalars h.maps).mono fun _ h => ⟨h⟩

theorem often (h : A.Inv s S) : ∀ᶠ b in fresh I, A.Inv b.s S :=
  h.more.mono fun _ e => e.mono Set.subset_union_right

theorem bot : A.Inv s ⊥ := ⟨Eventually.of_forall fun _ => .bot ..⟩

theorem top : A.Inv s ⊤ := ⟨Eventually.of_forall fun _ => .top ..⟩

theorem sup (h : A.Inv s S) (k : A.Inv s T) : A.Inv s (S ⊔ T) :=
  ⟨(h.maps.and k.maps).mono fun _ h => h.1.sup h.2⟩

theorem inf (h : A.Inv s S) (k : A.Inv s T) : A.Inv s (S ⊓ T) :=
  ⟨(h.maps.and k.maps).mono fun _ h => h.1.inf h.2⟩

theorem push (h : A.Inv s S) (e : A.Eqv B s f) : B.Inv s (S.push f) :=
  ⟨(h.maps.and e.eqn).mono fun _ h => h.1.sq_push h.2⟩

theorem pull (h : B.Inv s U) (e : A.Eqv B s f) : A.Inv s (U.pull f) :=
  ⟨(h.maps.and e.eqn).mono fun _ h => h.1.sq_pull h.2.symm⟩

end Inv

theorem Eqv.image (h : A.Eqv B s f) : B.Inv s (imageSubobject f) :=
  Subobject.push_top f ▸ Inv.top.push h

theorem Eqv.kernel (h : A.Eqv B s f) : A.Inv s (kernelSubobject f) :=
  Subobject.pull_bot f ▸ Inv.bot.pull h

open scoped Classical

/-- Restricted action (when invariant). -/
def sub (A : Act σ X) (S : Subobject X) : Act σ (S : C) :=
  ⟨fun r => if h : MapsTo (A r) S S then h.restrict else 0⟩

/-- Quotient action (when invariant). -/
def quot (A : Act σ X) (S : Subobject X) : Act σ S.quot :=
  ⟨fun r => if h : MapsTo (A r) S S then h.quot else 0⟩

theorem Inv.arrow (h : A.Inv s S) : (A.sub S).Eqv A s S.arrow := by
  constructor
  filter_upwards [h.maps] with r e
  change (if _ : MapsTo (A r) S S then _ else _) ≫ _ = _
  rw [_root_.dite_eq_left e, e.restrict_arrow]

theorem Inv.proj (h : A.Inv s S) : A.Eqv (A.quot S) s S.proj := by
  constructor
  filter_upwards [h.maps] with r e
  change _ = _ ≫ (if _ : MapsTo (A r) S S then _ else _)
  rw [_root_.dite_eq_left e, e.proj_quot]

theorem Valid.sub (a : A.Valid s) (h : A.Inv s S) : (A.sub S).Valid s :=
  h.arrow.valid_src a

theorem Valid.quot (a : A.Valid s) (h : A.Inv s S) : (A.quot S).Valid s :=
  h.proj.valid_tgt a

theorem Eqv.restrict (e : A.Eqv B s f) (h : A.Inv s S) (k : B.Inv s U) (hf : MapsTo f S U) :
    (A.sub S).Eqv (B.sub U) s hf.restrict := by
  apply k.arrow.cancel_right
  rw [hf.restrict_arrow]
  exact h.arrow.comp e

theorem Eqv.quot (e : A.Eqv B s f) (h : A.Inv s S) (k : B.Inv s U) (hf : MapsTo f S U) :
    (A.quot S).Eqv (B.quot U) s hf.quot := by
  apply h.proj.cancel_left
  rw [hf.proj_quot]
  exact e.comp k.proj

theorem Inv.ofLE (h : A.Inv s S) (k : A.Inv s T) (e : S ≤ T) :
    (A.sub S).Eqv (A.sub T) s (Subobject.ofLE _ _ e) := by
  rw [← MapsTo.restrict_of_le]
  exact (A.eqv_id _).restrict h k _

theorem Inv.quotOfLE (h : A.Inv s S) (k : A.Inv s T) (e : S ≤ T) :
    (A.quot S).Eqv (A.quot T) s (Subobject.quotOfLE e) :=
  (A.eqv_id _).quot h k (.of_le e)

/-- Induced action on graded objects. -/
@[instance_reducible]
def grade (A : Act σ X) (S T : Subobject X) : Act σ (S.grade T) :=
  (A.quot S).sub (T.push S.proj)

theorem Inv.gradeι (h : A.Inv s S) (k : A.Inv s T) :
    (A.grade S T).Eqv (A.quot S) s (S.gradeι T) :=
  (k.push h.proj).arrow

theorem Inv.gradeπ (h : A.Inv s S) (k : A.Inv s T) :
    (A.sub T).Eqv (A.grade S T) s (S.gradeπ T) := by
  apply (h.gradeι k).cancel_right
  rw [Subobject.gradeπ_gradeι]
  exact k.arrow.comp h.proj

theorem Valid.grade (a : A.Valid s) (h : A.Inv s S) (k : A.Inv s T) :
    (A.grade S T).Valid s :=
  (a.quot h).sub (k.push h.proj)

end Act

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
