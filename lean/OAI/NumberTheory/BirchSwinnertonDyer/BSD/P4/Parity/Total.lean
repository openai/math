module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Parity products

Calculus on the two groups `∏ᶜ X_n` (per parity).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits

abbrev Idx (i : ZMod 2) := { n : ℤ // (n : ZMod 2) = i }

variable {C : Type*} [Category* C] [HasProducts.{0} C]
  {X Y Z : ℤ → C} {i j : ZMod 2} {n m : ℤ}

/-- Total product in one parity. -/
def tot (X : ℤ → C) (i : ZMod 2) := ∏ᶜ fun n : Idx i => X n.1

namespace tot

variable {W : C}

/-- Use `π X n rfl` for canonical parity, or `π X (i := i) n h`. -/
def π (X : ℤ → C) (n : ℤ) (hn : (n : ZMod 2) = i) : tot X i ⟶ X n :=
  Pi.π (fun n : Idx i => X n.1) ⟨n, hn⟩

@[ext (iff := false)]
lemma ext {f g : W ⟶ tot X i} (h : ∀ n hn, f ≫ π X n hn = g ≫ π X n hn) : f = g :=
  Pi.hom_ext _ _ fun n ↦ h n.1 n.2

def lift (f : ∀ n : ℤ, (n : ZMod 2) = i → (W ⟶ X n)) : W ⟶ tot X i :=
  Pi.lift fun n : Idx i => f n.1 n.2

@[reassoc (attr := simp)]
lemma lift_π (f : ∀ n : ℤ, (n : ZMod 2) = i → (W ⟶ X n)) (n hn) :
    lift f ≫ π X n hn = f n hn :=
  Pi.lift_comp_π (fun n : Idx i => f n.1 n.2) _

def map (f : ∀ n, X n ⟶ Y n) (i : ZMod 2) : tot X i ⟶ tot Y i :=
  lift fun n h => π X n h ≫ f n

@[reassoc (attr := simp)]
lemma map_π (f : ∀ n, X n ⟶ Y n) (i : ZMod 2) (n hn) :
    map f i ≫ π Y n hn = π X n hn ≫ f n := lift_π ..

lemma map_comp (f : ∀ n, X n ⟶ Y n) (g : ∀ n, Y n ⟶ Z n) (i : ZMod 2) :
    map (fun n => f n ≫ g n) i = map f i ≫ map g i := by
  ext; simp

@[simp]
lemma map_id (X : ℤ → C) (i) : map (fun n => 𝟙 (X n)) i = 𝟙 _ := by ext; simp

lemma isIso_map (f : ∀ n, X n ⟶ Y n) (i) (hf : ∀ n, IsIso (f n)) : IsIso (map f i) :=
  ⟨map (fun n ↦ inv (f n)) i, by rw [← map_comp]; simp, by rw [← map_comp]; simp⟩

lemma prev (hm : (m : ZMod 2) = j) (h : i + 1 = j) :
    ((m-1 : ℤ) : ZMod 2) = i := by
  simp [hm, ← h]

/-- Totalize maps `X_n ⟶ Y_{n+1}`. -/
def shift (f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m)) (i j : ZMod 2) (h : i+1=j) :
    tot X i ⟶ tot Y j :=
  lift fun m hm => π X (m-1) (prev hm h) ≫ f _ _ (sub_add_cancel ..)

@[reassoc (attr := simp)]
lemma shift_π (f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m)) (i j h m hm) :
    shift f i j h ≫ π Y m hm =
      π X (m-1) (prev hm h) ≫ f _ _ (sub_add_cancel ..) := lift_π ..

@[reassoc]
lemma shift_π' (f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m)) {h : i+1=j}
    (n) {hm : (m : ZMod 2) = j} (e : n+1=m) :
    shift f i j h ≫ π Y m hm =
      π X n (by rw [← prev hm h, ← e]; simp) ≫ f n m e := by
  obtain rfl : n = m-1 := by omega
  exact shift_π ..

section
variable [HasZeroMorphisms C]

def ι (X : ℤ → C) (n : ℤ) (_ : (n : ZMod 2) = i) : X n ⟶ tot X i :=
  lift fun m _ => if e : n = m then eqToHom (congrArg X e) else 0

@[reassoc (attr := simp)]
lemma ι_π (X : ℤ → C) (n : ℤ) (hn : (n : ZMod 2) = i) :
    ι X n hn ≫ π X n hn = 𝟙 _ := by simp [ι]

@[reassoc]
lemma ι_π_ne (X : ℤ → C) (e : n ≠ m) (hn : (n : ZMod 2) = i) (hm) :
    ι X n hn ≫ π X m hm = 0 := by simp [ι,e]

@[reassoc (attr := simp)]
lemma ι_map (f : ∀ n, X n ⟶ Y n) (n : ℤ) (hn : (n : ZMod 2) = i) :
    ι X n hn ≫ map f i = f n ≫ ι Y n hn := by
  ext m hm
  by_cases e : n = m
  · subst m; simp
  · simp [ι_π_ne_assoc _ e, ι_π_ne _ e]

@[reassoc]
lemma ι_shift (f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m))
    {h : i+1=j} {hn : (n : ZMod 2) = i} (m) (e : n+1=m) :
    ι X n hn ≫ shift f i j h =
      f n m e ≫ ι Y m (by simp [← e, hn, h]) := by
  ext k hk
  by_cases eq : m = k
  · subst k; rw [Category.assoc, shift_π' _ n e]; simp
  · simp [ι_π_ne _ eq, ι_π_ne_assoc _ (show n ≠ k-1 from by omega)]

lemma isZero (i : ZMod 2) (h : ∀ n : ℤ, (n : ZMod 2) = i → IsZero (X n)) :
    IsZero (tot X i) :=
  (IsZero.iff_id_eq_zero _).mpr (ext fun n hn ↦ (h n hn).eq_of_tgt ..)

lemma isIso_π (n : ℤ) (hn : (n : ZMod 2) = i)
    (h : ∀ m : ℤ, (m : ZMod 2) = i → m ≠ n → IsZero (X m)) :
    IsIso (π X n hn) :=
  ⟨ι X n hn, by
    ext m hm
    by_cases e : m = n
    · subst m; simp
    · exact (h m hm e).eq_of_tgt .., ι_π ..⟩

lemma isIso_ι (n : ℤ) (hn : (n : ZMod 2) = i)
    (h : ∀ m : ℤ, (m : ZMod 2) = i → m ≠ n → IsZero (X m)) :
    IsIso (ι X n hn) :=
  have := isIso_π n hn h
  by rw [IsIso.eq_inv_of_inv_hom_id (ι_π X n hn)]; infer_instance

end

/-- Reindex a total product by `n → n+1`. -/
def reindex (X : ℤ → C) (i j : ZMod 2) (h : i+1=j) :
    tot X j ≅ tot (fun n ↦ X (n+1)) i where
  hom := lift fun n hn ↦ π X _ (by simp [hn,h])
  inv := shift (fun _ _ e => eqToHom (congrArg X e)) i j h
  hom_inv_id := by
    ext n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
    rw [Category.assoc, shift_π' _ m rfl]
    simp
  inv_hom_id := by
    ext n hn
    rw [Category.assoc,lift_π,shift_π' _ n rfl]
    simp

@[reassoc (attr := simp)]
lemma reindex_hom_π (X : ℤ → C) (i j : ZMod 2) (h : i+1=j) (n hn) :
    (reindex X i j h).hom ≫ π _ n hn = π X (n+1) (by simp [hn,h]) := by simp [reindex]

@[reassoc]
lemma shift_reindex_hom (f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m)) (i j h) :
    shift f i j h ≫ (reindex Y i j h).hom =
      map (Y := fun n => Y (n+1)) (fun n => f n _ rfl) i := by
  ext n hn; rw [Category.assoc,reindex_hom_π,shift_π' _ n rfl,map_π]

@[reassoc]
lemma reindex_naturality (f : ∀ n, X n ⟶ Y n) (i j h) :
    map f j ≫ (reindex Y i j h).hom =
      (reindex X i j h).hom ≫ map (fun n ↦ f (n+1)) i := by
  ext; simp

private abbrev diagram (X : ℤ → C) (i : ZMod 2) :=
  Discrete.functor (fun n : Idx i ↦ X n.1)

private abbrev nat (f : ∀ n, X n ⟶ Y n) (i : ZMod 2) :
    diagram X i ⟶ diagram Y i :=
  Discrete.natTrans fun n ↦ f n.as.1

private lemma map_eq (f : ∀ n, X n ⟶ Y n) (i) :
    map f i = lim.map (nat f i) := by
  ext n hn
  rw [map_π]
  exact (limMap_π (nat f i) ⟨⟨n,hn⟩⟩).symm

variable [Abelian C]

lemma mono_map (f : ∀ n, X n ⟶ Y n) (hf : ∀ n, Mono (f n)) (i) : Mono (map f i) := by
  rw [map_eq]
  have : Mono (nat f i) := (NatTrans.mono_iff_mono_app _).mpr fun _ ↦ hf _
  exact inferInstanceAs (Mono (lim.map (nat f i)))

variable [HasExactLimitsOfShape (Discrete (Idx i)) C]

lemma epi_map (f : ∀ n, X n ⟶ Y n) (hf : ∀ n, Epi (f n)) : Epi (map f i) := by
  rw [map_eq]
  have : Epi (nat f i) := (NatTrans.epi_iff_epi_app _).mpr fun _ ↦ hf _
  exact inferInstanceAs (Epi (lim.map (nat f i)))

lemma exact_map {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n}
    (e : ∀ n, ExactPair (f n) (g n)) :
    ExactPair (map f i) (map g i) := by
  rw [map_eq, map_eq]
  have : ExactPair (nat f i) (nat g i) := .of_app fun _ ↦ e _
  exact this.map lim

lemma ses_map {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n}
    (e : ∀ n, IsSES (f n) (g n)) :
    IsSES (map f i) (map g i) := by
  rw [map_eq, map_eq]
  have : IsSES (nat f i) (nat g i) := .of_app fun _ ↦ e _
  exact this.map lim

lemma exact_shift_right {f : ∀ n, X n ⟶ Y n}
    {g : ∀ n m : ℤ, n+1=m → (Y n ⟶ Z m)} {h : i+1=j}
    (e : ∀ n, ExactPair (f n) (g n _ rfl)) :
    ExactPair (map f i) (shift g i j h) := by
  rw [← exactPair_comp_mono_iff (reindex Z i j h).hom, shift_reindex_hom]
  exact exact_map e

lemma ses_shift_right {f : ∀ n, X n ⟶ Y n}
    {g : ∀ n m : ℤ, n+1=m → (Y n ⟶ Z m)} {h : i+1=j}
    (e : ∀ n, IsSES (f n) (g n _ rfl)) :
    IsSES (map f i) (shift g i j h) := by
  let e' := ses_map (Z := fun n ↦ Z (n+1)) (i := i) e
  rw [←shift_reindex_hom _ i j h] at e'
  exact e'.of_iso (.refl _) (.refl _) (reindex Z i j h).symm (by simp) (by simp)

lemma exact_shift_left {f : ∀ n m : ℤ, n+1=m → (X n ⟶ Y m)}
    {g : ∀ n, Y n ⟶ Z n} {h : i+1=j}
    (e : ∀ n, ExactPair (f n _ rfl) (g (n+1))) :
    ExactPair (shift f i j h) (map g j) := by
  rw [exactPair_iff (𝟙 _) (reindex Y i j h).hom (reindex Z i j h).hom
    ((Category.id_comp _).trans (shift_reindex_hom _ _ _ _).symm)
    (reindex_naturality _ _ _ _).symm]
  exact exact_map e

end tot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
