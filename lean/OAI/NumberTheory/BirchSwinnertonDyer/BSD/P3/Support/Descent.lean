module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Local
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
## Descent of PP systems

A similar criterion by wiring maps transports PP systems onto quotients and
restrictions onto subobjects, as long as kernel / image (respectively) are
good relations. We also give explicit graph descent, including after post-
composition by a back inclusion. The latter lets us descend standards after
canceling a scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P3.Support

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z : C} {I J : Type} [Finite I] [Finite J]

instance (f : X ⟶ Y) [Mono f] : Mono (powerMap I f) := by
  constructor
  intro _ a b e
  apply biproduct.hom_ext
  intro i
  rw [← cancel_mono f]
  simpa using congrArg (· ≫ biproduct.π _ i) e

instance (f : X ⟶ Y) [Epi f] : Epi (powerMap I f) := by
  constructor
  intro _ a b e
  apply biproduct.hom_ext'
  intro i
  rw [← cancel_epi f]
  simpa using congrArg (biproduct.ι _ i ≫ ·) e

lemma powerMap_zero : powerMap I (0 : X ⟶ Y) = 0 := by ext; simp

lemma powerMap_exact (f : X ⟶ Y) (g : Y ⟶ Z) (he : imageSubobject f = kernelSubobject g) :
    imageSubobject (powerMap I f) = kernelSubobject (powerMap I g) := by
  apply le_antisymm
  · rw [Subobject.image_le_kernel_iff, ← powerMap_comp,
      Subobject.image_le_kernel_iff.mp he.le, powerMap_zero]
  · let A := kernelSubobject (powerMap I g)
    let B := imageSubobject (powerMap I f)
    have ha : A.arrow ≫ powerMap I g = 0 := Subobject.le_kernel_iff.mp le_rfl
    have hi (i : I) : imageSubobject (A.arrow ≫ biproduct.π _ i) ≤ imageSubobject f := by
      rw [he, Subobject.image_le_kernel_iff]
      simpa using congrArg (· ≫ biproduct.π _ i) ha
    change A ≤ B
    rw [← Subobject.pull_proj_bot B, Subobject.pull_bot, Subobject.le_kernel_iff]
    let := Fintype.ofFinite I
    rw [← Category.id_comp B.proj, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, ← Subobject.image_le_kernel_iff, ← Subobject.pull_bot,
        Subobject.pull_proj_bot,
        ← Category.assoc A.arrow (biproduct.π _ i), Subobject.image_comp]
    apply (Subobject.push_mono _ (hi i)).trans
    rw [← Subobject.image_comp, ← ι_powerMap, Subobject.image_comp]
    exact Subobject.push_le_image ..

/-- Wiring instructions: zero, or signed coordinate. -/
abbrev Wiring (I J : Type) := J → Option (Bool × I)

namespace Wiring

def read (X : C) : Option (Bool × I) → (Power X I ⟶ X)
  | none => 0
  | some (false,i) => biproduct.π _ i
  | some (true,i) => -biproduct.π _ i

def run (w : Wiring I J) (X : C) : Power X I ⟶ Power X J :=
  biproduct.lift (fun j => read X (w j))

variable (w : Wiring I J)

@[reassoc (attr := simp)]
lemma run_π (j : J) : w.run X ≫ biproduct.π _ j = read X (w j) := biproduct.lift_π ..

lemma wired (X : C) : Wired (w.run X) := by
  intro j
  rw [run_π]
  match w j with
  | none => left; rfl
  | some (false,i) => exact .inr (.inl ⟨i,rfl⟩)
  | some (true,i) => exact .inr (.inr ⟨i,rfl⟩)

@[reassoc]
lemma nat (f : X ⟶ Y) : powerMap I f ≫ w.run Y = w.run X ≫ powerMap J f := by
  apply biproduct.hom_ext
  intro j
  simp
  match w j with
  | none => simp [read]
  | some (false,i) => simp [read]
  | some (true,i) => simp [read]

end Wiring

lemma Wired.exists_wiring {f : Power X I ⟶ Power X J} (h : Wired f) :
    ∃ w : Wiring I J, w.run X = f := by
  have h' (j : J) : ∃ a, f ≫ biproduct.π _ j = Wiring.read X a := by
    rcases h j with e|⟨i,e⟩|⟨i,e⟩
    · exact ⟨none,e⟩
    · exact ⟨some (false,i),e⟩
    · exact ⟨some (true,i),e⟩
  choose w hw using h'
  refine ⟨w,?_⟩
  apply biproduct.hom_ext
  intro j
  rw [hw,Wiring.run_π]

variable [SubobjectComplete C]
namespace LocalPP

/-- Restrict to a subobject whose image is good, if subrelations are closed. -/
def restrict (P : LocalPP Y) (f : X ⟶ Y) [Mono f]
    (hc : ∀ {I : Type} [Finite I] (R : Subobject (Power X I)), P.Closed (R.push (powerMap I f)))
    (hg : ∀ {I : Type} [Finite I], P.Good (imageSubobject (powerMap I f))) :
    PPSystem X :=
  PPSystem.ofWiring (fun {I} _ R => P.Good (R.push (powerMap I f)))
    (by
      intro I _ S h
      rw [sSup_eq_iSup', Subobject.push_iSup]
      exact P.good_iSup fun i => h i.1 i.2)
    (by
      intro I _ S h
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [sInf_empty,Subobject.push_top]
        exact hg
      have := hS.coe_sort
      rw [sInf_eq_iInf', Subobject.push_iInf]
      exact P.good_iInf (fun _ => hc _) (fun i => h i.1 i.2))
    (by
      intro I J _ _ a ha R h
      obtain ⟨w,rfl⟩ := ha.exists_wiring
      rw [← Subobject.push_comp, ← Wiring.nat, Subobject.push_comp]
      exact P.wire _ (w.wired _) h)

end LocalPP

namespace PPSystem

lemma wired_entries (P : PPSystem X) {a : Power X I ⟶ Power X J} (ha : Wired a)
    (i : I) (j : J) : P.Admits (biproduct.components a i j) := by
  classical
  rcases ha j with h|⟨k,h⟩|⟨k,h⟩
  · simp [biproduct.components, h]
  · rw [biproduct.components,h,biproduct.ι_π]; split <;> simp
  · rw [biproduct.components,h,Preadditive.comp_neg,biproduct.ι_π]
    apply Admits.neg; split <;> simp

lemma powerMap_entries (P : PPSystem X) {f : X ⟶ X} (h : P.Admits f)
    (i j : I) : P.Admits (biproduct.components (powerMap I f) i j) := by
  classical
  by_cases e : i = j <;> simp [biproduct.components,e,h]

def GoodKernel (P : PPSystem X) (f : X ⟶ Y) : Prop :=
  ∀ {I : Type} [Finite I], P.Good (kernelSubobject (powerMap I f))

lemma goodKernel_of_exact (P : PPSystem X) {f : X ⟶ Y} {m : X ⟶ X}
    (hm : P.Admits m) (he : imageSubobject m = kernelSubobject f) :
    P.GoodKernel f := fun {I} _ => by
  rw [← powerMap_exact _ _ he]
  exact good_image _ (P.powerMap_entries hm)

/-- PP system on a quotient with good kernel. -/
def descend (P : PPSystem X) (f : X ⟶ Y) [Epi f] (hk : P.GoodKernel f) :
    PPSystem Y :=
  PPSystem.ofWiring (fun {I} _ R => P.Good (R.pull (powerMap I f)))
    (by
      intro I _ S h
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [sSup_empty,Subobject.pull_bot]
        exact hk
      have := hS.coe_sort
      rw [sSup_eq_iSup', Subobject.pull_iSup]
      exact good_iSup fun i => h i.1 i.2)
    (by
      intro I _ S h
      rw [sInf_eq_iInf', Subobject.pull_iInf]
      exact good_iInf fun i => h i.1 i.2)
    (by
      intro I J _ _ a ha R h
      obtain ⟨w,rfl⟩ := ha.exists_wiring
      rw [← Subobject.push_pull_of_epi (powerMap I f) R, ← Subobject.push_comp,
        Wiring.nat, Subobject.push_comp, Subobject.pull_push]
      exact Good.sup hk (h.push _ (P.wired_entries (w.wired _))))

/-- A PP quotient comparison. -/
def Descends (P : PPSystem X) (Q : PPSystem Y) (f : X ⟶ Y) : Prop :=
  ∀ {I : Type} [Finite I] (R : Subobject (Power Y I)), Q.Good R ↔ P.Good (R.pull (powerMap I f))

lemma descends_descend (P : PPSystem X) (f : X ⟶ Y) [Epi f] (hk : P.GoodKernel f) :
    P.Descends (P.descend f hk) f := fun _ => .rfl

namespace Descends

variable {P : PPSystem X} {Q : PPSystem Y} {Q' : PPSystem Z}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (h : P.Descends Q f) (k : Q.Descends Q' g) : P.Descends Q' (f ≫ g) :=
  fun R => by rw [k R, h, powerMap_comp, Subobject.pull_comp]

lemma of_comp (h : P.Descends Q f) (k : P.Descends Q' (f ≫ g)) : Q.Descends Q' g :=
  fun R => by rw [k R, h, powerMap_comp, Subobject.pull_comp]

lemma kernel (h : P.Descends Q f) : P.GoodKernel f :=
  fun {I} _ => by rw [← Subobject.pull_bot, ← h]; exact Q.good_bot

lemma push (h : P.Descends Q f) {R : Subobject (Power X I)} (hR : P.Good R) :
    Q.Good (R.push (powerMap I f)) := by
  rw [h, Subobject.pull_push]
  exact Good.sup h.kernel hR

lemma graph (h : P.Descends Q f) [Epi f] {a : X ⟶ X} {b : Y ⟶ Y}
    (ha : P.Admits a) (he : a ≫ f = f ≫ b) : Q.Admits b := by
  have t := h.push ha
  rw [graphRel_naturality f he] at t
  exact t

/-- Admit after descending and canceling a back-inclusion. -/
lemma cancel (h : P.Descends Q f) {b : Y ⟶ Y} (i : Y ⟶ X) [Mono i]
    (hi : P.Admits (f ≫ i)) (hb : P.Admits (f ≫ b ≫ i)) :
    Q.Admits b := by
  let m := biproduct.lift (fun j : Bool =>
    if j then biproduct.π (fun _ => X) true ≫ f ≫ i else biproduct.π _ false)
  have e : (graphRel b).pull (powerMap Bool f) = (graphRel (f ≫ b ≫ i)).pull m := by
    apply eq_of_forall_le_iff
    intro S
    rw [← Subobject.push_arrow_top S]
    simp only [← Subobject.push_le_iff_le_pull, Subobject.push_top,
      ← Subobject.image_comp, image_le_graphRel]
    rw [← cancel_mono i]
    simp [m]
  rw [Admits,h,e]
  refine hb.pull m ?_
  rintro (_|_) (_|_) <;> simp [biproduct.components,m,hi]

end Descends
end PPSystem
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
