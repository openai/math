module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat
public import Mathlib.Algebra.Ring.Subring.Defs

/-! # Acting by small motions

Here we restrict a motion ring to a subring defined by allowable fees.
This subring admits definition-by-action whenever the source diagram is monic.
In particular, given transfer into a context where the fees eventually act
invertibly on a slot tower, we obtain a tower action by this ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

namespace TowerEnd.Simulates

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
  [Preadditive C] [HasCokernels C] {F : T ⥤ C} {ps : List (Cut T)} {a b : TowerEnd F ps} {d : T}

lemma id (F : T ⥤ C) (ps) : Simulates (1 : TowerEnd F ps) (Sat.id F) where
  nonneg := le_rfl
  eq qs h := by
    ext
    simp

lemma add {f g : Sat F F d} (ha : Simulates a f) (hb : Simulates b g) :
    Simulates (a+b) (f+g) where
  nonneg := ha.nonneg
  eq qs h := by
    have q : (f+g).qslot qs = f.qslot qs + g.qslot qs := by
      ext x y i
      rw [← cancel_epi ((QSlot.π F qs).app x),Sat.add_app,Preadditive.comp_add,
        Sat.π_qslot,Sat.π_qslot,Sat.π_qslot,Sat.add_app,Preadditive.add_comp]
    rw [q,ha.eq qs h,hb.eq qs h]
    ext
    simp
    rw [← Preadditive.add_comp]
    rfl

end TowerEnd.Simulates


namespace Motion

/-- Allowable nonnegative fees. -/
structure Fees (T : Type*) [AddCommGroup T] [Preorder T] where
  allows : T → Prop
  zero : allows 0
  add {d e} : allows d → allows e → allows (d+e)
  nonneg {d} : allows d → 0 ≤ d

namespace Fees

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [IsDirectedOrder T] [Category* C] [Preadditive C]
variable (S : Fees T) {F : T ⥤ C} {d e : T}

def ring (F : T ⥤ C) : Subring (Motion F F) where
  carrier := {x | ∃ d, S.allows d ∧ x.Admits d}
  zero_mem' := ⟨0,S.zero,.zero⟩
  one_mem' := ⟨0,S.zero,.one⟩
  neg_mem' := by
    rintro _ ⟨_,h,x⟩
    exact ⟨_,h,x.neg⟩
  add_mem' := by
    rintro _ _ ⟨_,h,x⟩ ⟨_,k,y⟩
    exact ⟨_,S.add h k,(x.mono (le_add_of_nonneg_right (S.nonneg k))).add
      (y.mono (le_add_of_nonneg_left (S.nonneg h)))⟩

  mul_mem' := by
    rintro _ _ ⟨_,h,x⟩ ⟨_,k,y⟩
    exact ⟨_,S.add h k,x.mul y⟩

lemma mem_ring (x : Motion F F) :
    x ∈ S.ring F ↔ ∃ d, S.allows d ∧ x.Admits d := .rfl

def ofSat (h : S.allows d) (f : Sat F F d) : S.ring F :=
  ⟨f.motion,_,h,admits_motion f⟩

@[simp] lemma coe_ofSat (h : S.allows d) (f : Sat F F d) :
    (S.ofSat h f : Motion F F) = f.motion := rfl

lemma exists_ofSat (x : S.ring F) : ∃ d, ∃ h, ∃ f : Sat F F d, S.ofSat h f = x := by
  obtain ⟨d,h,f,hf⟩ := x.2
  exact ⟨d,h,f,Subtype.ext hf⟩

lemma ofSat_id : S.ofSat S.zero (Sat.id F) = 1 := rfl

lemma ofSat_comp (h : S.allows d) (k : S.allows e) (f : Sat F F d) (g : Sat F F e) :
    S.ofSat (S.add h k) (f.comp g) = S.ofSat k g * S.ofSat h f := rfl

lemma ofSat_add (h : S.allows d) (f g : Sat F F d) :
    S.ofSat h (f+g) = S.ofSat h f + S.ofSat h g :=
  Subtype.ext (motion_add ..)

lemma ofSat_relax (h : S.allows d) (k : S.allows e) (hle : d ≤ e) (f : Sat F F d) :
    S.ofSat k (f.relax hle) = S.ofSat h f :=
  Subtype.ext (Sat.relax_motion ..)


/-- Definition by allowed representatives. -/
lemma exists_action [Sat.Monic F] {R : Type*} [Ring R]
    (f : ∀ d, S.allows d → Sat F F d → R)
    (relax : ∀ d e hd he (h : d ≤ e) x, f e he (x.relax h) = f d hd x)
    (add : ∀ d hd x y, f d hd (x+y) = f d hd x + f d hd y)
    (id : f _ S.zero (Sat.id _) = 1)
    (comp : ∀ d e hd he (x : Sat F F d) (y : Sat F F e),
      f _ (S.add hd he) (x.comp y) = f e he y * f d hd x) :
    ∃ φ : S.ring F →+* R, ∀ d hd (x : Sat F F d), φ (S.ofSat hd x) = f d hd x := by
  have ex (z : S.ring F) : ∃ a, ∀ d hd x, S.ofSat hd x = z → a = f d hd x := by
    obtain ⟨d,hd,x,rfl⟩ := S.exists_ofSat z
    refine ⟨f d hd x,fun e he y h => ?_⟩
    rw [← relax _ _ hd (S.add hd he) (le_add_of_nonneg_right (S.nonneg he)),
      ← relax _ _ he (S.add hd he) (le_add_of_nonneg_left (S.nonneg hd))]
    refine congrArg _ (Sat.motion_injective ?_)
    rw [Sat.relax_motion,Sat.relax_motion]
    exact congrArg Subtype.val h.symm
  choose g hg using ex
  have h d hd (x : Sat F F d) : g (S.ofSat hd x) = f d hd x :=
    hg _ _ _ x rfl

  have ga x y : g (x+y) = g x + g y := by
    obtain ⟨d,hd,x,rfl⟩ := S.exists_ofSat x
    obtain ⟨e,he,y,rfl⟩ := S.exists_ofSat y
    rw [← S.ofSat_relax hd (S.add hd he) (le_add_of_nonneg_right (S.nonneg he)),
      ← S.ofSat_relax he (S.add hd he) (le_add_of_nonneg_left (S.nonneg hd)),
      ← ofSat_add,h,h,h,add]
  refine ⟨{ toFun := g, map_add' := ga, map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, h⟩
  · rw [← ofSat_id,h,id]
  · intro x y
    obtain ⟨d,hd,x,rfl⟩ := S.exists_ofSat x
    obtain ⟨e,he,y,rfl⟩ := S.exists_ofSat y
    rw [← ofSat_comp,h,h,h,comp]

  · simpa using (ga 0 0).symm

section Transfer

open TowerEnd

variable {U D : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* D] [Preadditive D] [HasCokernels D]
  {τ : T → U} {G : U ⥤ D} (Φ : Sat.Transfer τ F G) (ps : List (Cut U))

structure SlotAction (φ : S.ring F →+* TowerEnd G ps) : Prop where
  fees {d : T} : S.allows d → IsoFee G ps (τ d)
  simulates {d : T} (hd : S.allows d) (x : Sat F F d) :
    Simulates (φ (S.ofSat hd x)) (Φ.app x)

lemma exists_slotAction [Sat.Monic F] (h : ∀ d, S.allows d → IsoFee G ps (τ d)) :
    ∃ φ, S.SlotAction Φ ps φ := by
  have ex d (hd : S.allows d) (x : Sat F F d) :=
    Simulates.exists_of_iso ps (Φ.app x) (Φ.zero_le.trans (Φ.mono (S.nonneg hd))) (h d hd)
  choose f hf using ex
  refine (S.exists_action f ?_ ?_ ?_ ?_).imp (fun φ e =>
    ⟨fun hd => h _ hd,fun hd x => by rw [e]; apply hf⟩)
  · intro d e hd he le x
    refine (hf e he _).unique ?_ (h e he).reg
    rw [Φ.app_relax]
    exact (hf d hd x).relax _
  · intro d hd x y
    refine (hf d hd _).unique ?_ (h d hd).reg
    rw [Φ.app_add]
    exact (hf d hd x).add (hf d hd y)

  · refine (hf 0 S.zero _).unique ?_ (h 0 S.zero).reg
    rw [Φ.app_id]
    exact (Simulates.id G ps).relax _
  · intro d e hd he x y
    refine (hf _ (S.add hd he) _).unique ?_ (h _ (S.add hd he)).reg
    rw [Φ.app_comp]
    exact ((hf d hd x).comp (hf e he y)).relax _

namespace SlotAction

variable {S Φ ps} {φ : S.ring F →+* TowerEnd G ps} (h : S.SlotAction Φ ps φ)
include h

lemma unique {ψ} (k : S.SlotAction Φ ps ψ) : φ = ψ := by
  ext x : 1
  obtain ⟨d,hd,x,rfl⟩ := S.exists_ofSat x
  exact (h.simulates hd x).unique (k.simulates hd x) (h.fees hd).reg


lemma commSat {e : U} (g : Sat G G e) (x : S.ring F)
    (hc : ∀ d, S.allows d → ∀ f : Sat F F d, f.motion = x.val →
      (Φ.app f).comp g = (g.comp (Φ.app f)).relax (add_comm _ _).le) :
    CommSat (φ x) g := by
  obtain ⟨d,hd,f,rfl⟩ := S.exists_ofSat x
  exact (h.simulates hd f).commSat (h.fees hd).reg (hc d hd f rfl)

/-- Commutation with an operator transferred to the same axis. -/
lemma commSat_app [Sat.Monic F] (ha : ∀ a b, τ (a+b) ≤ τ a + τ b)
    (g : Sat F F e) (x : S.ring F) (hc : Commute x.val g.motion) :
    CommSat (φ x) (Φ.app g) := by
  refine h.commSat _ _ ?_
  intro d hd f hfx
  have fg : f.comp g = (g.comp f).relax (add_comm _ _).le :=
    Sat.motion_injective (by simp only [Sat.relax_motion,motion_comp',hfx]; exact hc.symm)
  have := congrArg Φ.app fg
  rw [Φ.app_comp, Φ.app_relax, Φ.app_comp] at this
  exact congrArg (fun f => f.relax (ha d e)) this

lemma comm {qs} (a : TowerEnd G qs)
    (hc : ∀ d, S.allows d → ∀ f : Sat F F d, CommSat a (Φ.app f))
    (x : S.ring F) : Comm (φ x) a := by
  obtain ⟨d,hd,f,rfl⟩ := S.exists_ofSat x
  exact (h.simulates hd f).comm_of_commSat (h.fees hd).reg (hc d hd f)

end SlotAction
end Transfer
end Fees
end Motion
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
