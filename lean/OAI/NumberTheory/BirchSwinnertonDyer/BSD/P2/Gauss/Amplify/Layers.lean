module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Amplify

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C]

structure Seed (X : C) where
  wt : ℕ
  P : C
  part : C
  arrow : P ⟶ X
  toPart : P ⟶ part
  [epi : Epi toPart]

attribute [instance] Seed.epi

structure Book (X : C) where
  I : Type
  [fin : Fintype I]
  gen : I → Seed X
  total : ∑ i, len (gen i).part = len X
  final_mk : ∃ i, Epi (gen i).arrow
  desc (i : I) (F : C ⥤ C) [PreservesFiniteColimits F]
    {Z : C} (k : F.obj (gen i).P ⟶ Z)
    (hk : ∀ j, (gen j).wt < (gen i).wt →
      ∀ u, u ≫ (gen i).arrow = (gen j).arrow → F.map u ≫ k = 0) :
    ∃ l, F.map (gen i).toPart ≫ l = k

attribute [instance] Book.fin

variable {X Y : C}

def unit (X : C) : Book X where
  I := Unit
  gen _ := ⟨0, X, X, 𝟙 _, 𝟙 _⟩
  total := by simp
  final_mk := ⟨(), by dsimp; infer_instance⟩
  desc i F _ Z k _ := ⟨k, by simp⟩

section Tensor

variable [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]

def Seed.prod (a : Seed X) (b : Seed Y) : Seed (X ⊗ Y) :=
  ⟨a.wt + b.wt, _, _, a.arrow ⊗ₘ b.arrow, a.toPart ⊗ₘ b.toPart⟩

attribute [local instance] comp_preservesFiniteColimits in
def Book.prod (a : Book X) (b : Book Y) : Book (X ⊗ Y) where
  I := a.I × b.I
  gen i := (a.gen i.1).prod (b.gen i.2)
  total := by
    simp [Fintype.sum_prod_type, Seed.prod, len_tensor_obj,
      ← Finset.mul_sum, b.total, ← Finset.sum_mul, a.total]
  final_mk := by
    obtain ⟨i,_⟩ := a.final_mk
    obtain ⟨j,_⟩ := b.final_mk
    exact ⟨(i,j), by dsimp [Seed.prod]; infer_instance⟩
  desc := by
    rintro ⟨i,j⟩ F _ Z k hk
    dsimp only [Seed.prod] at *
    change F.obj ((a.gen i).P ⊗ (b.gen j).P) ⟶ Z at k
    obtain ⟨l,hl⟩ := a.desc i (tensorRight (b.gen j).P ⋙ F) k
      (fun i' h u e => hk (i',j) (by simpa) (u ▷ _) (by
        rw [tensorHom_def, tensorHom_def, ← comp_whiskerRight_assoc, e]))
    change F.obj ((a.gen i).part ⊗ (b.gen j).P) ⟶ Z at l
    change F.map ((a.gen i).toPart ▷ _) ≫ l = k at hl
    obtain ⟨m,hm⟩ := b.desc j (tensorLeft (a.gen i).part ⋙ F) l (by
      intro j' h u e
      change F.map (_ ◁ u) ≫ l = 0
      rw [← cancel_epi (F.map ((a.gen i).toPart ▷ (b.gen j').P)), comp_zero,
        ← Functor.map_comp_assoc, ← whisker_exchange, Functor.map_comp,
        Category.assoc, hl]
      exact hk (i,j') (by simpa) _ (by
        rw [tensorHom_def', tensorHom_def', ← whiskerLeft_comp_assoc, e]))
    change F.obj ((a.gen i).part ⊗ (b.gen j).part) ⟶ Z at m
    change F.map (_ ◁ (b.gen j).toPart) ≫ m = l at hm
    refine ⟨m, ?_⟩
    rw [tensorHom_def, F.map_comp, Category.assoc, hm, hl]

end Tensor

namespace Book

variable (a : Book X)

abbrev Low (n : ℕ) := {i : a.I // (a.gen i).wt < n}

def span (n : ℕ) :=
  biproduct.desc (fun i : a.Low n => (a.gen i).arrow)

abbrev stage (n : ℕ) := image (a.span n)

def entry {n : ℕ} (i : a.Low n) : (a.gen i).P ⟶ a.stage n :=
  biproduct.ι (fun j : a.Low n => (a.gen j).P) i ≫ factorThruImage _

theorem entry_ι {n : ℕ} (i : a.Low n) :
    a.entry i ≫ image.ι _ = (a.gen i).arrow := by
  rw [entry, Category.assoc, image.fac, span, biproduct.ι_desc]

theorem entry_ext {n : ℕ} {f g : a.stage n ⟶ Y}
    (e : ∀ i, a.entry i ≫ f = a.entry i ≫ g) : f = g := by
  rw [← cancel_epi (factorThruImage _)]
  exact biproduct.hom_ext' _ _ fun i => by simpa [entry] using e i

theorem step (n : ℕ) : ∃ f : a.stage n ⟶ a.stage (n+1), f ≫ image.ι _ = image.ι _ := by
  let f := biproduct.desc (fun i : a.Low n =>
    a.entry (n := n+1) ⟨i, i.property.trans (Nat.lt_succ_self n)⟩)
  have sq : CommSq f (factorThruImage (a.span n)) (image.ι (a.span (n+1))) (image.ι _) := by
    constructor
    rw [image.fac]
    apply biproduct.hom_ext'
    intro i
    dsimp only [f]
    rw [biproduct.ι_desc_assoc, entry_ι]
    simp [span]
  exact ⟨_, sq.fac_right⟩

abbrev Stamp (n : ℕ) := {i : a.I // (a.gen i).wt = n}

abbrev page (n : ℕ) := ⨁ (fun i : a.Stamp n => (a.gen i).part)

private theorem comparison (n : ℕ) (f : a.stage n ⟶ a.stage (n+1))
    (hf : f ≫ image.ι _ = image.ι _) :
    ∃ g : a.page n ⟶ cokernel f, Epi g := by
  let k (i : a.Low (n+1)) := a.entry i ≫ cokernel.π f
  have kz (i : a.Low (n+1)) (h : (a.gen i).wt < n) : k i = 0 := by
    have e : a.entry i = a.entry ⟨i,h⟩ ≫ f := by
      rw [← cancel_mono (image.ι _), Category.assoc, hf, entry_ι, entry_ι]
    simp [k, e]
  have fact (i : a.Low (n+1)) : ∃ l, (a.gen i).toPart ≫ l = k i := by
    apply a.desc i (𝟭 C) (k i)
    intro j hj u hu
    have e : u ≫ a.entry i = a.entry ⟨j, hj.trans i.property⟩ := by
      rw [← cancel_mono (image.ι _), Category.assoc, entry_ι, entry_ι, hu]
    change u ≫ a.entry i ≫ _ = _
    rw [← Category.assoc, e]
    exact kz _ (hj.trans_le (Nat.lt_succ_iff.mp i.property))
  choose out ho using fact
  let rest (i : a.Stamp n) : a.Low (n+1) := ⟨i,by rw [i.property]; omega⟩
  refine ⟨biproduct.desc (fun i => out (rest i)), ⟨?_⟩⟩
  intro Z g h e
  rw [← cancel_epi (cokernel.π f)]
  apply a.entry_ext
  intro i
  rw [← Category.assoc, ← Category.assoc]
  change k i ≫ g = k i ≫ h
  rcases (Nat.lt_succ_iff.mp i.property).lt_or_eq with lt|eq
  · simp [kz i lt]
  · have e' : out i ≫ g = out i ≫ h := by
      simpa using congrArg (biproduct.ι _ (⟨i,eq⟩ : a.Stamp n) ≫ ·) e
    rw [← ho, Category.assoc, Category.assoc, e']

variable {N : ℕ}

theorem total_pages (hN : ∀ i, (a.gen i).wt < N) (s : a.I → ℝ) :
    ∑ n ∈ Finset.range N, ∑ i : a.Stamp n, s i = ∑ i, s i := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i _ => Finset.mem_range.mpr (hN i)) s]
  exact Finset.sum_congr rfl (fun n _ => (Finset.sum_subtype _ (by simp) s).symm)

private theorem start : len (a.stage 0) = 0 := by
  have e : 𝟙 (a.stage 0) = 0 := a.entry_ext (fun i => by have := i.property; omega)
  rw [← rk_id, e, rk_zero]

private theorem finish (hN : ∀ i, (a.gen i).wt < N) : len (a.stage N) = len X := by
  obtain ⟨i,_⟩ := a.final_mk
  have := epi_of_epi_fac (a.entry_ι (n := N) ⟨i,hN i⟩)
  exact le_antisymm (len_le_of_mono (image.ι _)) (len_le_of_epi (image.ι _))

theorem onto_page (hN : ∀ i, (a.gen i).wt < N) {n : ℕ} (hn : n < N) :
    ∃ g : a.stage (n+1) ⟶ a.page n, Epi g := by
  choose f hf using a.step
  have _ (n) : Mono (f n) := mono_of_mono_fac (hf n)
  choose g hg using fun n => a.comparison n (f n) (hf n)
  have bounds : ∀ m ∈ Finset.range N, len (cokernel (f m)) ≤ len (a.page m) :=
    fun m _ => len_le_of_epi (g m)
  have eq : ∑ m ∈ Finset.range N, len (cokernel (f m)) =
      ∑ m ∈ Finset.range N, len (a.page m) := by
    simp only [len_cokernel, rk_of_mono, page, len_biproduct]
    rw [Finset.sum_range_sub (fun m => len (a.stage m)),
      a.start, sub_zero, a.finish hN,
      a.total_pages hN (fun i => len (a.gen i).part), a.total]
  have := isIso_of_epi_of_len_le (g n)
    ((Finset.sum_eq_sum_iff_of_le bounds).mp eq n (Finset.mem_range.mpr hn)).ge
  exact ⟨cokernel.π _ ≫ inv (g n), inferInstance⟩

end Book

variable {A B : C} (u : B ⟶ X) [Mono u] (v : B ⟶ A) [Epi v]

def basicSeeds (n : ℕ) : Option Bool → Seed X
  | none => ⟨0, _, _, kernel.ι v ≫ u, 𝟙 _⟩
  | some true => ⟨1, _, _, u, v⟩
  | some false => ⟨n, _, _, 𝟙 _, cokernel.π u⟩

def basicBook {n : ℕ} (hn : 1 < n) : Book X where
  I := Option Bool
  gen := basicSeeds u v n
  total := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [basicSeeds, len_kernel, len_cokernel, rk_of_epi, rk_of_mono]
    abel
  final_mk := ⟨some false, by dsimp [basicSeeds]; infer_instance⟩
  desc := by
    intro i F _ Z k hk
    have : F.PreservesZeroMorphisms := by infer_instance
    rcases i with _|(_|_)
    · exact ⟨k, by simp [basicSeeds]⟩
    · obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc'
        (isColimitCoforkMapOfIsColimit' F (cokernel.condition u) (cokernelIsCokernel u))
        k (hk (some true) hn u (Category.comp_id _))
      exact ⟨l,hl⟩
    · obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc'
        (isColimitCoforkMapOfIsColimit' F (kernel.condition v)
          (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)))
        k (hk none (by simp [basicSeeds]) _ rfl)
      exact ⟨l,hl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Amplify
