module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh

/-!
# Interlock: naturality standard for central tower operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd

open OAI.NumberTheory.BirchSwinnertonDyer
open P2 QSlot _root_.CategoryTheory CategoryTheory Limits
open scoped ERankMetric

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {ps : List (Cut T)}

section basic
variable {C : Type*} [Category* C] [Abelian C] {X : T ⥤ C}

/-- Naturality even with respect to Sat arrows between different live regular slots. -/
def Interlock (a : TowerEnd X ps) : Prop :=
  ∀ ⦃qs rs⦄ (_ : Regular X qs) (_ : Regular X rs)
    (l : Live X ps qs) (r : Live X ps rs)
    ⦃d : T⦄ (f : Sat (QSlot X qs) (QSlot X rs) d),
    f.prepend (slot qs l a) = f.append (slot rs r a)

namespace Interlock

variable {a b : TowerEnd X ps}

attribute [-simp] End.one_def End.mul_def

lemma iff :
    Interlock a ↔ ∀ ⦃qs rs⦄ (_ : Regular X qs) (_ : Regular X rs)
      (l : Live X ps qs) (r : Live X ps rs)
      ⦃d : T⦄ (f : Sat (QSlot X qs) (QSlot X rs) d)
      (x y : T) (e : x + d ≤ y),
      (TowerEnd.app qs l x a).coeHom ≫ f.app x y e =
        f.app x y e ≫ (TowerEnd.app rs r y a).coeHom :=
  ⟨fun h _ _ u v l r _ f x y e => congrArg (fun z => z.app x y e) (h u v l r f),
   fun h _ _ u v l r _ f => Sat.ext (h u v l r f)⟩

lemma zero : Interlock (0 : TowerEnd X ps) := by simp [iff]
lemma one : Interlock (1 : TowerEnd X ps) := by simp [iff]

lemma mul (h : Interlock a) (k : Interlock b) : Interlock (a * b) := by
  apply iff.mpr
  intro qs rs u v l r d f x y e
  rw [map_mul, map_mul, End.coeHom_mul, End.coeHom_mul, Category.assoc,
    iff.mp h u v l r f, ← Category.assoc, iff.mp k u v l r f, Category.assoc]

lemma add (h : Interlock a) (k : Interlock b) : Interlock (a + b) := by
  apply iff.mpr
  intro qs rs u v l r d f x y e
  simp [iff.mp h u v l r f, iff.mp k u v l r f]

lemma neg (h : Interlock a) : Interlock (-a) := by
  apply iff.mpr
  intro qs rs u v l r d f x y e
  simp [iff.mp h u v l r f]

lemma natural (h : Interlock a) {qs rs}
    (u : Regular X qs) (v : Regular X rs) (l : Live X ps qs) (r : Live X ps rs)
    (f : QSlot X qs ⟶ QSlot X rs) :
    slot qs l a ≫ f = f ≫ slot rs r a := by
  ext x
  have e := iff.mp h u v l r (Sat.ofNat f) x x (by simp)
  rw [Sat.ofNat_app, show homOfLE (le_refl x) = 𝟙 x from rfl, CategoryTheory.Functor.map_id, Category.comp_id] at e
  exact e

lemma central_slot (h : Interlock a) {qs} (u : Regular X qs)
    (l : Live X ps qs) (g : End (QSlot X qs)) : Commute (slot qs l a) g :=
  (h.natural u u l l g).symm

lemma central (h : Interlock a) (reg : ∀ n, Regular X (level ps n))
    (b : TowerEnd X ps) : Commute a b :=
  TowerEnd.ext fun n => (h.central_slot (reg n) (.level X ps n) (atLevel n b)).eq

lemma commSat (h : Interlock a) (reg : ∀ n, Regular X (level ps n)) {d} (f : Sat X X d) :
    CommSat a f := by
  apply CommSat.of_levels
  exact fun n => (h (reg n) (reg n) _ _ _).symm

lemma restrict (h : Interlock a) {us} (hu : ∀ qs, Live X us qs → Live X ps qs) :
    Interlock (restrict hu a) :=
  fun _ _ u v l r => h u v (hu _ l) (hu _ r)

lemma widen (h : Interlock a) {us} (hu : ps ⊆ us) :
    Interlock (widen hu a) := h.restrict _

lemma comm (h : Interlock a) {ds us}
    (joint : ∀ qs, Live X us qs ↔ Live X ps qs ∧ Live X ds qs)
    (reg : ∀ n, Regular X (level us n)) (b : TowerEnd X ds) :
    Comm a b :=
  fun qs l r =>
    ((h.restrict (fun _ h => ((joint _).mp h).1)).central reg
      (TowerEnd.restrict (fun _ h => ((joint _).mp h).2) b)).map
      (slot qs ((joint qs).mpr ⟨l, r⟩))

end Interlock

def interlocks (X : T ⥤ C) (ps : List (Cut T)) : Subring (TowerEnd X ps) where
  carrier := {a | Interlock a}
  zero_mem' := .zero
  one_mem' := .one
  add_mem' := Interlock.add
  mul_mem' := Interlock.mul
  neg_mem' := Interlock.neg

end basic

variable {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {M : Type*} [Category* M] [Preadditive M]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {P : Obj M ⥤ A} {r : RayData I W T} {X : Sh I T (Obj M)} [P.Additive]

namespace Setting
variable (S : Setting r P X)
include S


private lemma interlock_iff (a : TowerEnd X ps) :
    Interlock a ↔ ∀ ⦃qs rs⦄ (_ : Regular X qs) (_ : Regular X rs)
      (l : Live X ps qs) (k : Live X ps rs)
      ⦃d : T⦄ (f : Sat (QSlot X qs) (QSlot X rs) d) (t : T),
      (probe P qs l t a).coeHom ≫ P.map (f.Γ.app t _ le_rfl) =
        P.map (f.Γ.app t _ le_rfl) ≫ (probe P rs k (t+d) a).coeHom := by
  constructor
  · intro h qs rs u v l k d f t
    have e := congrArg (fun g => P.map (g.Γ.app t _ le_rfl)) (h u v l k f)
    rw [Sat.Γ_append, Sat.Γ_prepend, Sat.append_app, Sat.prepend_app, P.map_comp, P.map_comp] at e
    exact e
  · intro h qs rs u v l k d f
    have := S.full
    apply S.measures.sat_ext (S.mat u) (S.mat v)
    filter_upwards with t
    rw [Sat.Γ_append, Sat.Γ_prepend, Sat.append_app, Sat.prepend_app, P.map_comp, P.map_comp]
    exact h u v l k f t

lemma isClosed_interlock (ps : List (Cut T)) :
    letI := rank P X ps
    IsClosed {a : TowerEnd X ps | Interlock a} := by
  let := rank P X ps
  simp_rw [S.interlock_iff, _root_.Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  rename_i qs rs u v l k d f t
  exact isClosed_eq
    ((ERankMetric.lipschitzWith_post _).continuous.comp (S.continuous_probe u l t))
    ((ERankMetric.lipschitzWith_pre _).continuous.comp (S.continuous_probe v k (t+d)))

end Setting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd
