module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Rooms

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

abbrev Lens (E : EC.Env) := Read E (Feed E)

/-- A word of lenses. -/
abbrev Session (E : EC.Env) := ℕˢ ⟶ᵢ Lens E

/-- Normalize reading to fixed output type (same partition). -/
@[internal] def lens (X : Read E B) : Lens E :=
  ★(fun x => Function.invFun X (X x))

private theorem lens_aux {A B : Type} [Nonempty A] (X : A → B) :
    Same (fun x => Function.invFun X (X x)) X := by
  refine ⟨fun _ _ e => congrArg _ e,fun u v e => ?_⟩
  rw [← Function.invFun_eq (f:=X) ⟨u,rfl⟩,← Function.invFun_eq (f:=X) ⟨v,rfl⟩]
  exact congrArg X e

theorem lens_same (X : Read E B) : hSame (lens X) X := by
  standardize; exact lens_aux X

theorem lens_h (X : Read E B) : hH (lens X) = hH X := by
  have h := lens_same X; standardize with h; exact h.H_eq

structure Quick (x : Lens E) : Prop where
  brief : Briefly x
  short : hH x ≤ Q 936

theorem lens_quick {X : Read E B} (b : Named X) (h : hH X ≤ Q 936) :
    Quick (lens X) := ⟨by brief, by rwa [lens_h]⟩

/-- Session of Quick readings (on leaves at depth d). -/
def Swift (d : ℕˢ) (u : Session E) : Prop := ∀ j < 2^d, Quick (u j)

@[internal] def dimmer (E : EC.Env) := lens (nilRead (Feed E))

theorem dimmer_quick : Quick (dimmer E) :=
  lens_quick (by brief) (by
    have : hH (nilRead (Feed E)) = 0 := by standardize; exact H_of_subsingleton _
    trop)

/-- Catalogue capturing all Quick readings. -/
structure Menu (E : EC.Env) where
  pred : IPred (Lens E)
  get {x} : Quick x → x ∈ pred
  name {x} : x ∈ pred → Broad x
  small {x} : x ∈ pred → hH x ≤ Q 936
  light : info (ISub pred) ≤ Q 30000000

theorem menu (E : EC.Env) : Nonempty (Menu E) := by
  obtain ⟨p,light,get,b⟩ := lists.capture (X:=Lens E) (by brief)
  change Broad p at b
  let r : IPred (Lens E) := ★[q:=Q 936](fun x => p x ∧ H x ≤ q)
  have rr (x : Lens E) : x ∈ r ↔ x ∈ p ∧ hH x ≤ Q 936 := by standardize; rfl
  have g x (h : Quick x) : x ∈ r := (rr _).mpr ⟨get _ h.brief,h.short⟩
  refine ⟨⟨r,g _,?_,fun h => ((rr _).mp h).2,?_⟩⟩
  · intro x hx
    let subVal : ISub p ⟶ᵢ Lens E := ★(Subtype.val)
    obtain ⟨y,rfl⟩ : ∃ y : ISub p, x = subVal y := by
      have h := ((rr _).mp hx).1
      standardize with h; exact ⟨⟨x,h⟩,rfl⟩
    have : Broad y := broad_info (by brief) (by trop [info_nonneg (ISub p)]) _
    brief

  · refine le_trans ?_ light
    have n := g _ dimmer_quick
    have ne : Nonempty (ISub r) := by standardize with n; exact ⟨⟨_,n⟩⟩
    standardize with ne
    refine Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr ?_)
    exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.1⟩)
      fun _ _ h => Subtype.ext (congrArg (fun y : Subtype p => y.val) h)

abbrev Menu.Index (m : Menu E) := ISub m.pred

instance (m : Menu E) : Nonempty m.Index := by
  have h := m.get dimmer_quick
  standardize with h; exact ⟨⟨_,h⟩⟩
