module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]
open FM

variable {A B X : C} {n p : ℕ}

lemma ap_nsmul₀ (n : ℕ) (f : A ⟶ B) (x : El A) :
    ap (n • f) x = n • ap f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ap_add, ih, succ_nsmul]

lemma tf_iff_injective : TF p A ↔ Function.Injective (fun x : El A ↦ p • x) := by
  unfold TF
  rw [FM.mono_iff_injective]
  simp only [Function.Injective, ap_nsmul₀, ap_id]

lemma TF.inj (h : TF p A) {x y : El A} (e : p • x = p • y) : x = y :=
  tf_iff_injective.mp h e

lemma TF.cancel (h : TF p A) {f g : X ⟶ A} (e : p • f = p • g) : f = g := by
  have := h.mono
  rwa [← cancel_mono (p • 𝟙 A), comp_nsmul, comp_id, comp_nsmul, comp_id]

lemma TF.exists_divide (h : TF p B) {f : A ⟶ B} (hf : f ≫ mk p B = 0) :
    ∃ g : A ⟶ B, p • g = f := by
  have := h.mono
  exact ⟨_, by
    simpa only [comp_nsmul, comp_id] using Abelian.monoLift_comp (p • 𝟙 B) f hf⟩

lemma ap_mk_iff (n : ℕ) (x : El A) :
    ap (mk n A) x = 0 ↔ ∃ y, n • y = x := by
  change ap (cokernel.π (n • 𝟙 A)) x = 0 ↔ _
  simp only [cokernel_iff, ap_nsmul₀, ap_id]

lemma comp_mk_iff (n : ℕ) (f : A ⟶ B) :
    f ≫ mk n B = 0 ↔ ∀ x, ∃ y, n • y = ap f x := by
  rw [ap_ext_iff]; simp only [ap_comp, ap_zero, ap_mk_iff]

namespace Red

lemma ap_map (n : ℕ) (f : A ⟶ B) (x : El A) :
    ap (map n f) (ap (mk n A) x) = ap (mk n B) (ap f x) := by
  rw [← ap_comp, mk_map, ap_comp]

lemma mono_map_iff (n : ℕ) (f : A ⟶ B) :
    Mono (map n f) ↔ ∀ x y, n • y = ap f x → ∃ z, n • z = x := by
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero,
    (surjective_ap (mk n A)).forall]
  simp only [ap_map, ap_mk_iff, forall_exists_index]

lemma mono_map_pow {f : A ⟶ B} (h : Mono (map p f)) (t : TF p B) (n : ℕ) :
    Mono (map (p ^ n) f) := by
  rw [mono_map_iff] at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    intro x y e
    rw [mul_smul] at e
    obtain ⟨z, rfl⟩ := h _ _ e
    rw [map_nsmul] at e
    obtain ⟨w, rfl⟩ := ih _ _ (t.inj e)
    exact ⟨w, mul_smul ..⟩

end Red

lemma tf_iff_zero : TF p A ↔ ∀ x : El A, p • x = 0 → x = 0 := by
  unfold TF
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  simp only [ap_nsmul₀, ap_id]

lemma tf_cokernel {f : A ⟶ B} (h : Mono (Red.map p f)) (t : TF p B) :
    TF p (cokernel f) := by
  rw [tf_iff_zero, (surjective_ap (cokernel.π f)).forall]
  intro x e
  rw [← map_nsmul, cokernel_iff] at e
  obtain ⟨y, ey⟩ := e
  obtain ⟨z, rfl⟩ := (Red.mono_map_iff _ _).mp h _ _ ey.symm
  rw [map_nsmul] at ey
  exact (cokernel_iff ..).mpr ⟨z, t.inj ey⟩

lemma mono_red_map_of_tf_cokernel (f : A ⟶ B) [Mono f] (h : TF p (cokernel f)) :
    Mono (Red.map p f) := by
  rw [Red.mono_map_iff]
  intro x y e
  have hy : ap (cokernel.π f) y = 0 := h.inj (by
    rw [← map_nsmul, e, smul_zero]
    exact (cokernel_iff ..).mpr ⟨x, rfl⟩)
  obtain ⟨z, rfl⟩ := (cokernel_iff ..).mp hy
  exact ⟨z, injective_ap f (by rw [map_nsmul, e])⟩

lemma comp_mk_cokernel (n : ℕ) (f : A ⟶ B) (g : X ⟶ B) :
    g ≫ cokernel.π f ≫ mk n (cokernel f) = 0 →
    g ≫ mk n B ≫ cokernel.π (Red.map n f) = 0 := by
  let q := cokernel.π (Red.map n f)
  let d := cokernel.desc f (mk n B ≫ q) (by
    rw [← assoc, ← Red.mk_map, assoc]
    unfold q; rw [cokernel.condition, comp_zero])
  have hd : cokernel.π f ≫ d = mk n B ≫ q := cokernel.π_desc ..
  have hn : n • d = 0 := by
    rw [← cancel_epi (cokernel.π f), comp_nsmul, hd, ← nsmul_comp, nsmul_mk, zero_comp, comp_zero]
  intro e
  simpa [hd] using (e =≫ Red.desc n d hn)

variable [HasLimitsOfShape ℕᵒᵖ C]

lemma separated_of_eq_zero
    (h : ∀ {X} (f : X ⟶ A), (∀ n : ℕ, f ≫ mk (p ^ n) A = 0) → f = 0) :
    Separated p A :=
  separated_of_hom_ext fun e ↦ sub_eq_zero.mp <|
    h _ (fun n ↦ by rw [sub_comp, e, sub_self])

lemma separated_cokernel (f : A ⟶ B) (a : Complete p A) (b : Separated p B)
    (m : ∀ n : ℕ, Mono (Red.map (p ^ n) f)) : Separated p (cokernel f) := by
  apply separated_of_eq_zero
  intro X z hz
  obtain ⟨T, e, he, y, hy⟩ := surjective_up_to_refinements_of_epi (cokernel.π f) z
  have h (n : ℕ) : ∃ r : T ⟶ Red (p ^ n) A, r ≫ Red.map (p ^ n) f = y ≫ mk (p ^ n) B :=
    ⟨_, Abelian.monoLift_comp _ _ (by
      rw [assoc]; apply comp_mk_cokernel
      rw [← assoc, ← hy, assoc, hz, comp_zero])⟩
  choose r hr using h
  have hr' {i j} (hij : i ≤ j) :
      r j ≫ Red.restrict (pow_dvd_pow _ hij) A = r i := by
    rw [← cancel_mono (Red.map (p ^ i) f), assoc, ← Red.map_restrict, ← assoc,
      hr, hr, assoc, Red.mk_restrict]
  have hx : a.lift r hr' ≫ f = y := by
    apply b.hom_ext; intro n
    rw [assoc, ← Red.mk_map, ← assoc, Complete.lift_mk, hr]
  rw [← cancel_epi e, hy, ← hx, assoc, cokernel.condition, comp_zero, comp_zero]

lemma mono_of_mono_red_pow (f : A ⟶ B) (a : Separated p A)
    (m : ∀ n : ℕ, Mono (Red.map (p ^ n) f)) : Mono f :=
  ⟨fun g h e ↦ a.hom_ext (fun n ↦ by
    rw [← cancel_mono (Red.map (p ^ n) f), assoc, assoc, Red.mk_map,
      ← assoc, e, assoc])⟩

lemma isIso_of_red_pow (f : A ⟶ B) (a : Complete p A) (b : Separated p B)
    (m : ∀ n : ℕ, IsIso (Red.map (p ^ n) f)) : IsIso f := by
  have := mono_of_mono_red_pow f a.separated (fun _ ↦ by infer_instance)
  let r (n : ℕ) := mk (p ^ n) B ≫ inv (Red.map (p ^ n) f)
  have hr {i j} (hij : i ≤ j) :
      r j ≫ Red.restrict (pow_dvd_pow _ hij) A = r i := by
    unfold r
    rw [← cancel_mono (Red.map (p ^ i) f), assoc, assoc, ← Red.map_restrict,
      IsIso.inv_hom_id_assoc, Red.mk_restrict, assoc, IsIso.inv_hom_id, comp_id]
  have hg : a.lift r hr ≫ f = 𝟙 B := by
    apply b.hom_ext; intro n
    rw [assoc, ← Red.mk_map, ← assoc, Complete.lift_mk]
    simp [r]
  exact ⟨_, by rw [← cancel_mono f, assoc, hg, id_comp, comp_id], hg⟩

section
omit [HasLimitsOfShape ℕᵒᵖ C]

lemma comp_mk_mul {m n : ℕ} {f : A ⟶ B} {g : B ⟶ X}
    (h : f ≫ mk m B = 0) (k : g ≫ mk n X = 0) :
    (f ≫ g) ≫ mk (m*n) X = 0 := by
  rw [comp_mk_iff] at *
  intro x
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := k y
  exact ⟨z, by rw [mul_smul, hz, ← map_nsmul, hy, ap_comp]⟩

def iter (f : A ⟶ A) (n : ℕ) : A ⟶ A :=
  let x : End A := f
  x ^ n

section
omit [Abelian C]

@[simp] lemma iter_zero (f : A ⟶ A) : iter f 0 = 𝟙 A :=
  let x : End A := f; pow_zero x

@[simp] lemma iter_one (f : A ⟶ A) : iter f 1 = f :=
  let x : End A := f; pow_one x

lemma iter_add (f : A ⟶ A) (m n : ℕ) :
    iter f (m+n) = iter f m ≫ iter f n := by
  rw [add_comm]
  let x : End A := f
  exact pow_add x n m

lemma iter_succ (f : A ⟶ A) (n : ℕ) :
    iter f (n+1) = iter f n ≫ f := by rw [iter_add, iter_one]

lemma iter_mul (f : A ⟶ A) (m n : ℕ) :
    iter f (m*n) = iter (iter f m) n :=
  let x : End A := f; pow_mul x m n

end

lemma iter_comp_mk (f : A ⟶ A) (h : f ≫ mk p A = 0) (n : ℕ) :
    iter f n ≫ mk (p ^ n) A = 0 := by
  induction n with
  | zero => rw [pow_zero, iter_zero, id_comp, ← one_smul ℕ (mk 1 A), nsmul_mk]
  | succ n ih =>
    rw [iter_succ, pow_succ]
    exact comp_mk_mul ih h

lemma Red.map_iter (n : ℕ) (f : A ⟶ A) (k : ℕ) :
    Red.map n (iter f k) = iter (Red.map n f) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iter_succ, iter_succ, Red.map_comp, ih]

end

lemma Complete.iso_one_sub (h : Complete p A) (f : A ⟶ A) (k : ℕ)
    (hf : iter f k ≫ mk p A = 0) : IsIso (𝟙 A - f) := by
  apply isIso_of_red_pow _ h h.separated
  intro n
  have nil : iter (Red.map (p ^ n) f) (k * n) = 0 := by
    rw [← Red.map_iter, ← cancel_epi (mk (p ^ n) A), Red.mk_map, iter_mul,
      iter_comp_mk _ hf, comp_zero]
  have eq : Red.map (p ^ n) (𝟙 A - f) = 𝟙 _ - Red.map (p ^ n) f := by
    rw [← cancel_epi (mk (p ^ n) A), Red.mk_map, sub_comp, id_comp, comp_sub, comp_id,
      Red.mk_map]
  rw [eq]
  let x : End (Red (p ^ n) A) := Red.map _ f
  have hx : IsNilpotent x := ⟨_, nil⟩
  exact (isUnit_iff_isIso _).mp hx.isUnit_one_sub

lemma Complete.iso_of_mk (h : Complete p A) (f : A ⟶ A)
    (hf : f ≫ mk p A = mk p A) : IsIso f := by
  simpa using h.iso_one_sub (𝟙 A - f) 1 (by rw [iter_one, sub_comp, id_comp, hf, sub_self])

universe w

lemma separated_of_jointly_mono {I : Sort w} {Y : I → C} (f : ∀ i, A ⟶ Y i)
    (h : ∀ i, Separated p (Y i))
    (mono : ∀ {X : C} (g : X ⟶ A), (∀ i, g ≫ f i = 0) → g = 0) :
    Separated p A :=
  separated_of_eq_zero fun g hg ↦ mono g fun i ↦ (h i).hom_ext fun n ↦ by
    rw [assoc, ← Red.mk_map, ← assoc, hg, zero_comp, zero_comp]

lemma Separated.jointly_mono (h : Separated p A) {I : Sort w} {Y : I → C}
    (f : ∀ i, A ⟶ Y i) (t : ∀ i, TF p (Y i))
    (first : ∀ {X : C} (g : X ⟶ A), (∀ i, g ≫ f i = 0) → g ≫ mk p A = 0)
    (g : X ⟶ A) (hg : ∀ i, g ≫ f i = 0) : g = 0 := by
  apply h.hom_ext
  intro n
  rw [zero_comp]
  induction n generalizing X with
  | zero =>
    rw [pow_zero, ← one_smul ℕ (mk 1 A), nsmul_mk, comp_zero]
  | succ n ih =>
    obtain ⟨T, e, he, y, hy⟩ := comp_mk_eq_zero (first g hg)
    have h' (i) : y ≫ f i = 0 := (t i).cancel (by
      rw [← nsmul_comp, ← hy, assoc, hg, comp_zero, smul_zero])
    rw [← cancel_epi e, comp_zero, ← assoc, hy, pow_succ']
    rw [comp_mk_iff]
    intro x
    obtain ⟨z, hz⟩ := (comp_mk_iff ..).mp (ih y h') x
    exact ⟨z, by rw [mul_smul, hz, ap_nsmul₀]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
