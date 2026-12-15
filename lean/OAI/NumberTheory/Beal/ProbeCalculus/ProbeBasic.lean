module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  ofPred ::
  pred : ∀ W : World L, W.Val X → Prop
  repr : ∃ p : Raw L X, pred = fun W x => W.Typed I x ∧ W.Supplies p x

def World.Has (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  P.pred W x

variable {P Q : Probe L I X}

namespace Probe

/-- Project raw probe to probe on sector I. -/
def mk (I : Sector) (P : Raw L X) : Probe L I X :=
  ⟨_,P,rfl⟩

theorem ext (h : ∀ (W : World L) (x : W.Val X), W.Has P x ↔ W.Has Q x) : P = Q := by
  have he : P.pred = Q.pred := by funext W x; exact propext (h W x)
  cases P; cases Q; cases he; rfl

instance : PartialOrder (Probe L I X) where
  le P Q := ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k W x := (h W x) ∘ (k W x)
  le_antisymm _ _ h k := ext fun W x => ⟨k W x, h W x⟩

def rep (P : Probe L I X) : Raw L X := P.repr.choose

@[simp] theorem mk_rep (P : Probe L I X) : mk I P.rep = P := by
  refine ext fun W x => ?_
  unfold World.Has
  exact iff_of_eq (congrFun (congrFun P.repr.choose_spec W) x).symm

theorem mk_surjective : Function.Surjective (mk I : Raw L X → _) :=
  fun P => ⟨_,mk_rep P⟩

end Probe

theorem Probe.le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x :=
  Iff.rfl

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x :=
  Probe.le_iff.mp h W x hx

theorem has_mk {P : Raw L X} :
    W.Has (Probe.mk I P) x ↔ W.Typed I x ∧ W.Supplies P x := Iff.rfl

theorem has_iff : W.Has P x ↔ W.Typed I x ∧ W.Supplies P.rep x := by
  rw [← has_mk, Probe.mk_rep]

theorem Has.typed (hx : W.Has P x) : W.Typed I x :=
  (has_iff.mp hx).1

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Has P x' := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.congr h, hx.2.congr h⟩

variable [Costs]

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) :
    W.Has P (fun i _ => f i) :=
  has_iff.mpr ⟨typed_const .., supplies_const ..⟩

@[simp] theorem has_zero : W.Has P 0 :=
  W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x + x') := by
  rw [has_iff] at hx hx' ⊢
  exact ⟨hx.1.add hx'.1, hx.2.add hx'.2⟩

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.neg, hx.2.neg⟩

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) := by
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end World

theorem Probe.mk_le_mk [Costs] {P Q : Raw L X} :
    Probe.mk I P ≤ Probe.mk I Q ↔
      ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
        (Γ : Ctx L C) (x : ∀ i, C i → X i),
        Γ.Typed I x → Γ.Supplies Q x → Γ.Supplies P x := by
  simp only [Probe.le_iff, World.has_mk]
  constructor
  · intro h C _ _ Γ x hx hq
    exact World.generic_supplies.mp
      (h _ _ ⟨World.generic_typed hx, World.generic_supplies.mpr hq⟩).2
  · rintro h W x ⟨hx,hq⟩
    exact ⟨hx,hx.1,(hx.2.and hq.2).mono fun _ hc => h _ _ _ hc.1 hc.2⟩

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
