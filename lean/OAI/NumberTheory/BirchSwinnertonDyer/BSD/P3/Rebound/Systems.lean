module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsToMore


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2

variable {R : Realization} {X Y Z : Raw R.A}

/-- Family of solution spaces, at all prime powers. -/
abbrev Family (X : Raw R.A) :=
  (p : Nat.Primes) → (n : ℕ) → Subobject ((R.eye p n).obj X)

abbrev push (f : X ⟶ Y) (U : Family X) : Family Y :=
  fun p n => (U p n).push ((R.eye p n).map f)

abbrev pull (f : X ⟶ Y) (V : Family Y) : Family X :=
  fun p n => (V p n).pull ((R.eye p n).map f)

abbrev ker (f : X ⟶ Y) : Family X :=
  fun p n => kernelSubobject ((R.eye p n).map f)

abbrev range (f : X ⟶ Y) : Family Y :=
  fun p n => imageSubobject ((R.eye p n).map f)

/-- Solution is the image of the kernel of a fixed matrix. -/
def PP (U : Family X) : Prop :=
  ∃ Y Z : Raw R.A, ∃ f : Y ⟶ Z, ∃ g : Y ⟶ X, U = push g (ker f)

/-- Comes from an integral idempotent. -/
def Split (U : Family X) : Prop :=
  ∃ e : X ⟶ X, e ≫ e = e ∧ range e = U

variable {U : Family X} {V : Family Y}

/-! ## Formation rules -/

theorem pp_ker (f : X ⟶ Y) : PP (ker f) := by
  exact ⟨_,_,f,𝟙 X, by funext p n; simp [push]⟩

theorem PP.push (h : PP U) (f : X ⟶ Y) : PP (push f U) := by
  obtain ⟨_,_,g,a,rfl⟩ := h
  refine ⟨_,_,g,a ≫ f, ?_⟩
  funext p n
  simp [Rebound.push, Subobject.push_comp]

theorem ker_zero (X : Raw R.A) : ker (0 : X ⟶ X) = ⊤ := by
  funext p n
  change kernelSubobject _ = ⊤
  simp

theorem pp_top (X : Raw R.A) : PP (⊤ : Family X) :=
  ker_zero X ▸ pp_ker _

theorem pp_range (f : X ⟶ Y) : PP (range f) := by
  have : range f = push f ⊤ := by funext p n; exact (Subobject.push_top _).symm
  rw [this]
  exact (pp_top _).push _

theorem Split.pp (h : Split U) : PP U :=
  let ⟨_,_,he⟩ := h
  he ▸ pp_range _

section
open FM
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [HasBinaryBiproducts C] [Abelian D] (F : C ⥤ D) [F.Additive] {A B M : C}

private theorem pair_exists (x : El (F.obj A)) (y : El (F.obj B)) :
    ∃ z : El (F.obj (A ⊞ B)), ap (F.map biprod.fst) z = x ∧ ap (F.map biprod.snd) z = y :=
  ⟨ap (F.map biprod.inl) x + ap (F.map biprod.inr) y,
    by simp [← ap_comp, ← F.map_comp], by simp [← ap_comp, ← F.map_comp]⟩

private theorem lift_zero (i : M ⟶ A) (j : M ⟶ B) (x : El (F.obj M)) :
    ap (F.map (biprod.lift i j)) x = 0 ↔
      ap (F.map i) x = 0 ∧ ap (F.map j) x = 0 := by
  constructor
  · intro h
    constructor
    · rw [← biprod.lift_fst i j, F.map_comp, ap_comp, h, map_zero]
    · rw [← biprod.lift_snd i j, F.map_comp, ap_comp, h, map_zero]
  rintro ⟨h,k⟩
  rw [← Category.comp_id (biprod.lift i j), ← biprod.total,
    Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  simp [h,k]

private theorem gel {A' B' : C} (f : A ⟶ A') (g : B ⟶ B')
    (a : A ⟶ M) (b : B ⟶ M) :
    kernelSubobject (F.map f) ⊓
      ((kernelSubobject (F.map g)).push (F.map b)).pull (F.map a) =
    (kernelSubobject (F.map (biprod.lift (biprod.fst ≫ f)
      (biprod.lift (biprod.snd ≫ g) (biprod.snd ≫ b - biprod.fst ≫ a))))).push
        (F.map biprod.fst) := by
  refine FM.ext_iff.mpr (fun x => ?_)
  simp only [mem_inf, mem_pull, mem_push, mem_kernelSubobject,
    lift_zero, F.map_sub, F.map_comp, ap_sub, ap_comp, sub_eq_zero]
  constructor
  · rintro ⟨h,y,k,t⟩
    obtain ⟨z,rfl,rfl⟩ := pair_exists F x y
    exact ⟨z,⟨h,k,t⟩,rfl⟩
  · rintro ⟨z,⟨h,k,t⟩,rfl⟩
    exact ⟨h,_,k,t⟩
end

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem ker_lift (f : X ⟶ Y) (g : X ⟶ Z) :
    ker (biprod.lift f g) = ker f ⊓ ker g := by
  funext p n
  refine FM.ext_iff.mpr (fun x => ?_)
  simp [ker, lift_zero]

private theorem pp_gel (f : X ⟶ Z) (a : X ⟶ Y) (h : PP V) :
    PP (ker f ⊓ pull a V) :=
  let ⟨_,_,g,b,e⟩ := h
  e.symm ▸ ⟨_,_,_,_,funext fun p => funext fun n => gel (R.eye p n) f g a b⟩

theorem PP.pull (h : PP V) (a : X ⟶ Y) : PP (pull a V) := by
  simpa [ker_zero] using pp_gel (0 : X ⟶ X) a h

theorem PP.inf {U' : Family X} (h : PP U) (h' : PP U') : PP (U ⊓ U') := by
  obtain ⟨_,_,f,a,rfl⟩ := h
  have : Rebound.push a (ker f ⊓ Rebound.pull a U') = Rebound.push a (ker f) ⊓ U' :=
    funext fun _ => funext fun _ => Subobject.push_inf_pull ..
  exact this ▸ (pp_gel f a h').push a

theorem pp_inf {ι : Type*} {Us : ι → Family X}
    (h : ∀ i, PP (Us i)) (s : Finset ι) : PP (s.inf Us) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty]; exact pp_top _
  | insert i s _ ih => rw [Finset.inf_insert]; exact (h i).inf ih

/-! ## Generation (for spectators) -/

def Maps (f : X ⟶ Y) (U : Family X) (V : Family Y) : Prop :=
  ∀ p n, Subobject.MapsTo ((R.eye p n).map f) (U p n) (V p n)

/-- Identity is a sum of right-after-left composites through `V`. -/
def Bounces (U : Family X) (V : Family Y) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l : I → (X ⟶ Y)) (r : I → (Y ⟶ X)),
    (∑ i, l i ≫ r i) = 𝟙 X ∧
    (∀ i, Maps (l i) U V) ∧
    (∀ i, Maps (r i) V U)

theorem bounces_iso (e : X ≅ Y) (h : push e.inv V = U) : Bounces U V := by
  subst U
  refine ⟨Unit, inferInstance, fun _ => e.hom, fun _ => e.inv, by simp,
    fun _ p n => ?_, fun _ _ _ => .push ..⟩
  rw [Subobject.MapsTo, push, ← Subobject.push_comp, ← (R.eye p n).map_comp,
    e.inv_hom_id, (R.eye p n).map_id, Subobject.push_id]

namespace Bounces

open FM
variable {I : Type} [Fintype I] {l : I → (X ⟶ Y)} {r : I → (Y ⟶ X)}
    (total : (∑ i, l i ≫ r i) = 𝟙 X)
    (left : ∀ i, Maps (l i) U V) (right : ∀ i, Maps (r i) V U)
    (p : Nat.Primes) (n : ℕ)

include total in
private theorem sum_ap (x) :
    ∑ i, ap ((R.eye p n).map (r i)) (ap ((R.eye p n).map (l i)) x) = x := by
  simp only [← ap_comp, ← (R.eye p n).map_comp, ← ap_sum, ← (R.eye p n).map_sum, total,
    (R.eye p n).map_id, ap_id]

include total left right in
theorem pull_eq : Finset.univ.inf (fun i => pull (l i) V) = U := by
  funext p n
  refine FM.ext_iff.mpr fun x => ?_
  simp only [Finset.inf_apply, mem_finset_inf, Finset.mem_univ, true_implies, pull, mem_pull]
  constructor
  · intro k
    rw [← sum_ap total p n x]
    exact (U p n).sum_mem fun i _ => (right i p n).mem (k i)
  · exact fun h i => (left i p n).mem h

theorem pp (gen : Bounces U V) (h : PP V) : PP U := by
  obtain ⟨_,_,_,_,t,a,b⟩ := gen
  exact pull_eq t a b ▸ pp_inf (fun i => h.pull _) _

private def sandwich (l : I → (X ⟶ Y)) (r : I → (Y ⟶ X)) (f : Y ⟶ Y) :=
  ∑ i, l i ≫ f ≫ r i

private theorem ap_sandwich (f : Y ⟶ Y) (x) :
    ap ((R.eye p n).map (sandwich l r f)) x =
      ∑ i, ap ((R.eye p n).map (r i))
        (ap ((R.eye p n).map f) (ap ((R.eye p n).map (l i)) x)) := by
  simp [sandwich, ap_sum]

theorem split (gen : Bounces U V) (h : Split V) : Split U := by
  obtain ⟨I,_,l,r,t,a,b⟩ := gen
  obtain ⟨f,idf,rfl⟩ := h
  let g := sandwich l r f
  have into (p n) (x) : ap ((R.eye p n).map g) x ∈ U p n := by
    rw [ap_sandwich]
    refine (U p n).sum_mem fun i _ => (b i p n).mem ?_
    exact (mem_imageSubobject ..).mpr ⟨_,rfl⟩
  have fixed (p n) (x) (hx : x ∈ U p n) : ap ((R.eye p n).map g) x = x := by
    rw [ap_sandwich]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_ap t p n x)
    obtain ⟨_,e⟩ := (mem_imageSubobject ..).mp ((a i p n).mem hx)
    rw [← e, ← ap_comp _ ((R.eye p n).map f), ← (R.eye p n).map_comp, idf]
  refine ⟨g, R.joint_eye ⟨2,Nat.prime_two⟩ _ _ (fun n => ?_), funext fun p =>
    funext fun n => FM.ext_iff.mpr (fun x => ?_)⟩
  · refine ap_ext (fun x => ?_)
    rw [CategoryTheory.Functor.map_comp, ap_comp]
    exact fixed _ _ _ (into ..)
  · rw [range, mem_imageSubobject]
    exact ⟨by rintro ⟨_,rfl⟩; exact into .., fun h => ⟨x,fixed p n x h⟩⟩

end Bounces

/-! ## Change of finite coefficients

To extend a solution system to finite coefficients, just evaluate any
presentation. This works since solutions pass through coefficient maps.
In particular this holds for any prime-power level change within our
family. For arbitrary finite coefficients this naturality characterizes
the extension inside the ambient variables: take a cyclic primary
decomposition, test on projections and assemble with inclusions.
-/

abbrev solution (M : ModuleCat ℤ) (f : Y ⟶ Z) (g : Y ⟶ X) :=
  (kernelSubobject ((R.eval.obj M).map f)).push ((R.eval.obj M).map g)

theorem solution_natural {M N : ModuleCat ℤ} (a : M ⟶ N)
    (f : Y ⟶ Z) (g : Y ⟶ X) :
    Subobject.MapsTo ((R.eval.map a).app X) (solution M f g) (solution N f g) := by
  refine Subobject.MapsTo.sq_push ?_ ((R.eval.map a).naturality g).symm
  simp only [← Subobject.pull_bot]
  exact (Subobject.MapsTo.bot ((R.eval.map a).app Z) ⊥).sq_pull ((R.eval.map a).naturality f)

theorem PP.natural (h : PP U)
    {p q : Nat.Primes} {m n : ℕ}
    (a : CoeffMod.cyc (p.val ^ m) ⟶ CoeffMod.cyc (q.val ^ n)) :
    Subobject.MapsTo ((R.eval.map a).app X) (U p m) (U q n) :=
  let ⟨_,_,f,g,e⟩ := h
  e.symm ▸ solution_natural a f g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound
