module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HighProof.HighProof

/-!
# High tests for vectors

These apply particularly well in many-variable coherence diagrams.
To extend an equality on high sections, use `Pt.eq_high` one
variable at a time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [Finite J]
variable [Finite K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

namespace Pt

/-- Expressions in one variable following the rays. -/
structure Flow (r : RayData I A T) (s : RayData J B U) (f : Pt X → Pt Y) : Prop where
  mono : Monotone f
  follows : ∃ τ : TMap T U, τ.Rays r s ∧ ∀ x, (f x).deg = τ x.deg

theorem Flow.id (r : RayData I A T) : Flow r r (fun x : Pt X => x) :=
  ⟨monotone_id, TMap.id T, TMap.Rays.id _, fun _ => rfl⟩

theorem Flow.trans {f : Pt X → Pt Y} {g : Pt Y → Pt Z}
    (hf : Flow r s f) (hg : Flow s t g) : Flow r t (fun x => g (f x)) := by
  obtain ⟨τ,hτ,ef⟩ := hf.follows
  obtain ⟨σ,hσ,eg⟩ := hg.follows
  exact ⟨hg.mono.comp hf.mono, τ.trans σ, hτ.trans hσ, fun x => by simp [eg, ef]⟩

theorem flow_ap {X' : Sh I T C} (r : RayData I A T) (f : X ⟶ X') :
    Flow r r (Pt.ap f) :=
  ⟨Pt.ap_mono _, TMap.id T, TMap.Rays.id _, fun _ => rfl⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.flow {X' : Sh I T C} {d : T} (f : Sat X X' d)
    (r : RayData I A T) : Flow r r f.pt :=
  ⟨f.pt_mono, TMap.translate d, TMap.Rays.translate _ _, fun _ => rfl⟩

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]


theorem Flow.ge_of_high {g : Pt X → Pt Y} (hg : Flow r s g) (hY : s.IsWeak Y)
    {x : Pt X} {a : Pt Y} (deg : a.deg ≤ (g x).deg)
    (high : ∀ᶠ d in r.high, ∀ h : x.deg ≤ d, a ≤ g (x.raise h)) :
    a ≤ g x := by
  exact HighProof.ge_high hg.mono hg.follows hY deg high

theorem le_high (hY : s.IsWeak Y) {f g : Pt X → Pt Y}
    (hf : Flow r s f) (hg : Flow r s g) (x : Pt X)
    (deg : (f x).deg ≤ (g x).deg)
    (high : ∀ᶠ d in r.high, ∀ v, f ⟨d,v⟩ ≤ g ⟨d,v⟩) :
    f x ≤ g x := by
  apply hg.ge_of_high hY deg
  filter_upwards [high] with d hd using
    fun h => (hf.mono (Pt.le_raise x h)).trans (hd _)

theorem eq_high (hY : s.IsWeak Y) {f g : Pt X → Pt Y}
    (hf : Flow r s f) (hg : Flow r s g) (x : Pt X)
    (deg : (f x).deg = (g x).deg)
    (high : ∀ᶠ d in r.high, ∀ v, f ⟨d,v⟩ = g ⟨d,v⟩) :
    f x = g x :=
  eq_of_le (le_high hY hf hg x deg.le (high.mono fun _ h v => (h v).le)) deg

end Pt

variable [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem Txn.flow {F : C ⥤ D} [Vec.Push F] {τ : TMap T U}
    (S : Txn F τ X Y) (rays : τ.Rays r s) :
    Pt.Flow r s S.pt :=
  ⟨S.pt_mono, τ, rays, fun _ => rfl⟩

variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V}

theorem Stack.flow_left (S : Stack μ τ X Y Z)
    (x : Pt X) (rays : (τ.left x.deg).Rays s t) :
    Pt.Flow s t (S.pt x) :=
  ⟨fun _ _ h => S.pt_mono le_rfl h, τ.left x.deg, rays, fun _ => rfl⟩

theorem Stack.flow_right (S : Stack μ τ X Y Z)
    (y : Pt Y) (rays : (τ.right y.deg).Rays r t) :
    Pt.Flow r t (fun x => S.pt x y) :=
  ⟨fun _ _ h => S.pt_mono h le_rfl, τ.right y.deg, rays, fun _ => rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
