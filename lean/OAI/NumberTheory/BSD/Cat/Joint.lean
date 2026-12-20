module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Joint monomorphisms and epimorphisms in a stage

Results included:

* `JointMono.ext` and `JointEpi.ext`: universal properties.
* `JointMono.of_ker`, `JointEpi.of_range`: compare families of arrows.
* Binary composition.
* For finite families: pointwise criterion (`apply_eq_zero`),
  `pi_injective`, `descPi_surjective`.
* Characterizations by lattice operations.

Note that with infinitely many arrows, arbitrary meets/joins need not exist,
and if they exist they need not compute literal intersection/span. Thus in
this generality we have only one-way implications from elementwise criteria.
-/

@[expose] public section

open Function
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C : Stage} {X Y Z : C.Obj}

/-- Joint monomorphism, expressed as a vanishing criterion for cuts. -/
def JointMono {ι : Type*} {A : ι → C.Obj} (f : ∀ i, X ⟶ₒ A i) : Prop :=
  ∀ U : X.Cut, (∀ i, U ≤ (f i).ker) → U = ⊥

/-- Joint epimorphism, expressed as a spanning criterion for cuts. -/
def JointEpi {ι : Type*} {A : ι → C.Obj} (f : ∀ i, A i ⟶ₒ X) : Prop :=
  ∀ U : X.Cut, (∀ i, (f i).range ≤ U) → U = ⊤

section

variable {ι κ : Type*} {A : ι → C.Obj} {B : κ → C.Obj}

namespace JointMono

variable {f : ∀ i, X ⟶ₒ A i}

lemma of_apply (h : ∀ x, (∀ i, f i x = 0) → x = 0) : JointMono f :=
  fun _ hU => bot_unique fun x hx => Cut.mem_bot.mpr
    (h x fun i => Hom.mem_ker.mp (hU i hx))

lemma of_injective (i : ι) (hi : Injective (f i)) : JointMono f :=
  of_apply fun _ h => hi ((h i).trans (map_zero _).symm)

lemma of_ker (hf : JointMono f) {g : ∀ j, X ⟶ₒ B j}
    (h : ∀ i, ∃ j, (g j).ker ≤ (f i).ker) : JointMono g :=
  fun _ hu => hf _ fun i =>
    let ⟨j, hj⟩ := h i
    (hu j).trans hj

lemma ext (hf : JointMono f) {g k : Y ⟶ₒ X}
    (h : ∀ i, (f i).comp g = (f i).comp k) : g = k := by
  have he : (g - k).range = ⊥ := by
    apply hf
    intro i x hx
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
    rw [Hom.mem_ker, Hom.sub_apply, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (h i) y
  apply DFunLike.ext
  intro y
  have hy := (g - k).range_mem y
  rwa [he, Cut.mem_bot, Hom.sub_apply, sub_eq_zero] at hy

lemma eq_zero (hf : JointMono f) {g : Y ⟶ₒ X}
    (h : ∀ i, (f i).comp g = 0) : g = 0 :=
  hf.ext fun i => by rw [h]; ext; simp

lemma of_eq_zero (h : ∀ {Y : C.Obj} (g : Y ⟶ₒ X), (∀ i, (f i).comp g = 0) → g = 0) :
    JointMono f := by
  intro U hu
  have e : U.incl = 0 :=
    h _ fun i => DFunLike.ext _ _ fun x => Hom.mem_ker.mp (hu i (U.incl_mem x))
  exact bot_unique fun x hx => Cut.mem_bot.mpr (DFunLike.congr_fun e (⟨x, hx⟩ : U.sub))

lemma of_ext (h : ∀ {Y : C.Obj} (g k : Y ⟶ₒ X),
    (∀ i, (f i).comp g = (f i).comp k) → g = k) : JointMono f :=
  of_eq_zero fun g hg => h g 0 fun i => by rw [hg]; ext; simp

lemma precomp (hf : JointMono f) {g : Y ⟶ₒ X} (hg : Injective g) :
    JointMono (fun i => (f i).comp g) :=
  of_ext fun a b h =>
    have e : g.comp a = g.comp b := hf.ext h
    DFunLike.ext _ _ fun x => hg (DFunLike.congr_fun e x)

lemma postcomp (hf : JointMono f) {D : ι → C.Obj} {g : ∀ i, A i ⟶ₒ D i}
    (hg : ∀ i, Injective (g i)) : JointMono (fun i => (g i).comp (f i)) :=
  hf.of_ker fun i => ⟨i, fun _ hx => Hom.mem_ker.mpr
    (hg i ((Hom.mem_ker.mp hx).trans (map_zero _).symm))⟩

lemma comp {g : ∀ j, X ⟶ₒ B j} {k : ι → (Y ⟶ₒ X)}
    (hg : JointMono g) (hk : JointMono k) :
    JointMono (fun ij : ι × κ => (g ij.2).comp (k ij.1)) :=
  of_ext fun _ _ h => hk.ext fun i => hg.ext fun j => h (i, j)

lemma iInf_ker [C.Full] (hf : JointMono f) :
    ⨅ i, (f i).ker = ⊥ :=
  hf _ fun i => iInf_le _ i

lemma of_iInf_ker [C.Full] (h : ⨅ i, (f i).ker = ⊥) : JointMono f :=
  fun _ hu => bot_unique ((le_iInf hu).trans h.le)

lemma inf_ker [Fintype ι] (hf : JointMono f) :
    Finset.univ.inf (fun i => (f i).ker) = ⊥ :=
  hf _ fun i => Finset.inf_le (Finset.mem_univ i)

lemma of_inf_ker [Fintype ι] (h : Finset.univ.inf (fun i => (f i).ker) = ⊥) :
    JointMono f := by
  intro u hu
  apply bot_unique
  rw [← h]
  exact Finset.le_inf fun i _ => hu i

lemma apply_eq_zero [Finite ι] (hf : JointMono f) {x : X}
    (h : ∀ i, f i x = 0) : x = 0 := by
  classical
  cases nonempty_fintype ι
  rw [← Cut.mem_bot, ← hf.inf_ker]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Cut.mem_inf]
    exact ⟨Hom.mem_ker.mpr (h i), ih⟩

lemma apply_ext [Finite ι] (hf : JointMono f) {x y : X}
    (h : ∀ i, f i x = f i y) : x = y :=
  sub_eq_zero.mp (hf.apply_eq_zero fun i => by rw [map_sub, h, sub_self])

end JointMono

namespace JointEpi

variable {f : ∀ i, A i ⟶ₒ X}

lemma of_surjective (i : ι) (hi : Surjective (f i)) : JointEpi f :=
  fun _ hu => top_unique ((Hom.range_eq_top.mpr hi).ge.trans (hu i))

lemma of_range (hf : JointEpi f) {g : ∀ j, B j ⟶ₒ X}
    (h : ∀ i, ∃ j, (f i).range ≤ (g j).range) : JointEpi g :=
  fun _ hu => hf _ fun i =>
    let ⟨j, hj⟩ := h i
    hj.trans (hu j)

lemma ext (hf : JointEpi f) {g k : X ⟶ₒ Y}
    (h : ∀ i, g.comp (f i) = k.comp (f i)) : g = k := by
  have he : (g - k).ker = ⊤ := by
    apply hf
    intro i x hx
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
    rw [Hom.mem_ker, Hom.sub_apply, sub_eq_zero]
    exact DFunLike.congr_fun (h i) y
  apply DFunLike.ext
  intro x
  rw [← sub_eq_zero, ← Hom.sub_apply, ← Hom.mem_ker, he]
  exact Cut.mem_top

lemma eq_zero (hf : JointEpi f) {g : X ⟶ₒ Y}
    (h : ∀ i, g.comp (f i) = 0) : g = 0 :=
  hf.ext fun i => by rw [h]; ext; simp

lemma of_eq_zero (h : ∀ {Y : C.Obj} (g : X ⟶ₒ Y), (∀ i, g.comp (f i) = 0) → g = 0) :
    JointEpi f := by
  intro U hu
  have e : U.proj = 0 :=
    h _ fun i => DFunLike.ext _ _ fun x =>
      (U.proj_eq_zero _).mpr (hu i ((f i).range_mem x))
  exact top_unique fun x _ => (U.proj_eq_zero _).mp (DFunLike.congr_fun e x)

lemma of_ext (h : ∀ {Y : C.Obj} (g k : X ⟶ₒ Y),
    (∀ i, g.comp (f i) = k.comp (f i)) → g = k) : JointEpi f :=
  of_eq_zero fun g hg => h g 0 fun i => by rw [hg]; ext; simp

lemma postcomp (hf : JointEpi f) {g : X ⟶ₒ Y} (hg : Surjective g) :
    JointEpi (fun i => g.comp (f i)) := by
  refine of_ext fun a b h => ?_
  have e : a.comp g = b.comp g := hf.ext h
  apply DFunLike.ext
  intro y
  obtain ⟨x, rfl⟩ := hg y
  exact DFunLike.congr_fun e x

lemma precomp (hf : JointEpi f) {D : ι → C.Obj} {g : ∀ i, D i ⟶ₒ A i}
    (hg : ∀ i, Surjective (g i)) : JointEpi (fun i => (f i).comp (g i)) := by
  refine hf.of_range fun i => ⟨i, ?_⟩
  intro _ h
  obtain ⟨x, rfl⟩ := Hom.mem_range.mp h
  obtain ⟨y, rfl⟩ := hg i x
  exact Hom.mem_range.mpr ⟨y, rfl⟩

lemma comp {g : κ → (X ⟶ₒ Y)}
    (hg : JointEpi g) (hf : JointEpi f) :
    JointEpi (fun ij : ι × κ => (g ij.2).comp (f ij.1)) :=
  of_ext fun _ _ h => hg.ext fun j => hf.ext fun i => h (i, j)

lemma iSup_range [C.Full] (hf : JointEpi f) :
    ⨆ i, (f i).range = ⊤ :=
  hf _ fun i => le_iSup (fun i => (f i).range) i

lemma of_iSup_range [C.Full] (h : ⨆ i, (f i).range = ⊤) : JointEpi f :=
  fun _ hu => top_unique (h.ge.trans (iSup_le hu))

lemma sup_range [Fintype ι] (hf : JointEpi f) :
    Finset.univ.sup (fun i => (f i).range) = ⊤ :=
  hf _ fun i => Finset.le_sup (f := fun i => (f i).range) (Finset.mem_univ i)

lemma of_sup_range [Fintype ι] (h : Finset.univ.sup (fun i => (f i).range) = ⊤) :
    JointEpi f := by
  intro u hu
  apply top_unique
  rw [← h]
  exact Finset.sup_le fun i _ => hu i

/-- Sufficient even for infinite families. -/
lemma of_span (h : AddSubgroup.closure (⋃ i, Set.range (f i)) = ⊤) :
    JointEpi f := by
  intro U hu
  have hU : ⊤ ≤ U.sg := by
    rw [← h, AddSubgroup.closure_le]
    exact Set.iUnion_subset fun i _ h => hu i (Hom.mem_range.mpr h)
  exact top_unique fun x _ => hU (by simp)

lemma induction [Finite ι] (hf : JointEpi f) (P : X → Prop)
    (zero : P 0) (add : ∀ {x y}, P x → P y → P (x + y))
    (step : ∀ i x, P (f i x)) (x : X) : P x := by
  classical
  cases nonempty_fintype ι
  have hx : x ∈ Finset.univ.sup (fun i => (f i).range) := by
    rw [hf.sup_range]
    exact Cut.mem_top
  generalize (Finset.univ : Finset ι) = s at hx
  induction s using Finset.induction_on generalizing x with
  | empty => rw [Finset.sup_empty, Cut.mem_bot] at hx; exact hx.symm ▸ zero
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Cut.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := Hom.mem_range.mp hu
    exact add (step i y) (ih v hv)

lemma span_eq_top [Finite ι] (hf : JointEpi f) :
    AddSubgroup.closure (⋃ i, Set.range (f i)) = ⊤ := by
  apply top_unique
  intro x _
  exact hf.induction (· ∈ AddSubgroup.closure (⋃ i, Set.range (f i))) (zero_mem _) add_mem
    (fun i y => AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)) x

end JointEpi

end

variable {ι : Type} [Finite ι] {A : ι → C.Obj}

lemma JointMono.pi_injective {f : ∀ i, X ⟶ₒ A i}
    (hf : JointMono f) : Injective (Hom.pi f) :=
  fun _ _ h => hf.apply_ext fun i => congrArg (eval A i) h

lemma JointMono.of_pi {f : ∀ i, X ⟶ₒ A i}
    (h : Injective (Hom.pi f)) : JointMono f :=
  of_apply fun _ hx => h (by rw [map_zero]; exact funext hx)

lemma JointEpi.descPi_surjective {f : ∀ i, A i ⟶ₒ X}
    (hf : JointEpi f) : Surjective (Hom.descPi f) := by
  classical
  refine Hom.range_eq_top.mp (hf _ ?_)
  intro i _ hx
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨single A i y, by simp⟩

lemma JointEpi.of_descPi {f : ∀ i, A i ⟶ₒ X}
    (h : Surjective (Hom.descPi f)) : JointEpi f := by
  cases nonempty_fintype ι
  intro U hu
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := h x
  rw [Hom.descPi_apply]
  exact U.sg.sum_mem (fun i _ => hu i ((f i).range_mem _))

lemma jointMono_eval (A : ι → C.Obj) : JointMono (eval A) :=
  JointMono.of_apply fun _ h => funext h

lemma jointEpi_single [DecidableEq ι] (A : ι → C.Obj) : JointEpi (single A) := by
  apply JointEpi.of_descPi
  cases nonempty_fintype ι
  intro x
  exact ⟨x, by rw [Hom.descPi_apply]; exact sum_single x⟩

end OAI.NumberTheory.ShaFiniteness.Stage
