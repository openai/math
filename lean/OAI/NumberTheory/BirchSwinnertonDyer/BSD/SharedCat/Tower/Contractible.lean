module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Contractible towers

These are the towers with invertible Milnor difference. Equivalently cokernel
of this difference and limit both vanish. Here we give solution, exact-sequence, and
completeness criteria.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower
open _root_.CategoryTheory CategoryTheory Limits Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableLimits C]
variable (X : ℕᵒᵖ ⥤ C)

@[expose] def Contractible : Prop := IsIso (delta X)

lemma contractible_iff :
    Contractible X ↔ Acyclic X ∧ IsZero (limit X) := by
  have key (ha : Acyclic X) : IsIso (delta X) ↔ IsZero (limit X) :=
    (ShortComplex.ShortExact.mk' (exact_inc_delta X)
      (inferInstanceAs (Mono (inc X))) ha).isIso_g_iff
  constructor
  · intro (h : IsIso (delta X))
    have ha : Epi (delta X) := inferInstance
    exact ⟨ha,(key ha).mp h⟩
  · exact fun ⟨ha,hz⟩ => (key ha).mpr hz

variable {X}

lemma Contractible.acyclic (h : Contractible X) : Acyclic X :=
  ((contractible_iff X).mp h).1

lemma Contractible.isZero (h : Contractible X) : IsZero (limit X) :=
  ((contractible_iff X).mp h).2

variable [CountableAB4Star C] in
/-- If B acyclic and 0→A→B→C→0 exact, then A is contractible iff
B and C have the same limit. -/
lemma contractible_iff_isIso_lim {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (h : S.ShortExact) (hb : Acyclic S.X₂) :
    Contractible S.X₁ ↔ IsIso (limMap S.g) := by
  rw [contractible_iff]
  constructor
  · exact fun ⟨ha,hz⟩ => (shortExact_lim h ha).isIso_g_iff.mpr hz
  · intro hg
    have ha := (acyclic_iff_epi_lim h hb).mpr inferInstance
    exact ⟨ha,(shortExact_lim h ha).isIso_g_iff.mp hg⟩

section
omit [HasCountableLimits C]
variable {J : Type*} [Category J]

lemma shortExact_of_app {S : ShortComplex (J ⥤ C)}
    (h : ∀ i : J, (S.map ((evaluation J C).obj i)).ShortExact) : S.ShortExact := by
  have : ∀ i, Mono (S.f.app i) := fun i => (h i).mono_f
  have : ∀ i, Epi (S.g.app i) := fun i => (h i).epi_g
  refine ShortComplex.ShortExact.mk' ?_
    (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  ext i
  have hi := (ShortComplex.exact_iff_isZero_homology _).mp (h i).exact
  exact (hi.of_iso (S.mapHomologyIso ((evaluation J C).obj i)).symm).eq_of_src _ _

end

private lemma delta_const_epi (A : C) :
    Acyclic ((Functor.const ℕᵒᵖ).obj A) := by
  let K := (Functor.const ℕᵒᵖ).obj A
  let p (n) : prod K ⟶ A := π K n
  let y : ℕ → (prod K ⟶ A) :=
    Nat.rec 0 fun n r => r - p n
  let s : prod K ⟶ prod K := Pi.lift (fun n => y n)
  have h : s ≫ delta K = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, delta_π, Category.id_comp, Preadditive.comp_sub]
    dsimp only [s]
    rw [Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    change y n - (y n - p n) ≫ 𝟙 A = p n
    rw [Category.comp_id, sub_sub_cancel]
  have : Epi (s ≫ delta K) := by rw [h]; infer_instance
  exact epi_of_epi s _

variable [CountableAB4Star C] in
/-- A filtered-object formulation. Here `p` is the cone of projections from
the ambient to the quotients by the subobjects X. -/
lemma contractible_iff_isLimit {Q : ℕᵒᵖ ⥤ C} (p : Cone Q)
    (i : X ⟶ (Functor.const ℕᵒᵖ).obj p.pt)
    (h : ∀ n : ℕ, ∃ z : i.app (op n) ≫ p.π.app (op n) = 0,
      (ShortComplex.mk _ _ z).ShortExact) :
    Contractible X ↔ Nonempty (IsLimit p) := by
  let S := ShortComplex.mk i p.π (by
    ext j
    exact (h j.unop).choose)
  have hs : S.ShortExact := shortExact_of_app (fun j => (h j.unop).choose_spec)
  have : CategoryTheory.IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  rw [Cone.isLimit_iff_isIso_limMap_π]
  exact contractible_iff_isIso_lim hs (delta_const_epi _)

abbrev Inputs (X : ℕᵒᵖ ⥤ C) (B : C) :=
  (n : ℕ) → B ⟶ X.obj (op n)

variable {B : C}

@[expose] def Solves (x y : Inputs X B) : Prop :=
  ∀ n, y n - y (n+1) ≫ step X n = x n

lemma solves_iff (x y : Inputs X B) :
    Solves x y ↔ Pi.lift y ≫ delta X = Pi.lift x := by
  constructor
  · intro h
    apply Pi.hom_ext; intro n
    rw [Category.assoc, delta_π, Preadditive.comp_sub,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π, h n]
  · intro h n
    apply_fun (· ≫ π X n) at h
    rw [Category.assoc, delta_π, Preadditive.comp_sub,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π] at h
    exact h

lemma Contractible.solution (h : Contractible X) (x : Inputs X B) :
    ∃! y, Solves x y := by
  have : IsIso (delta X) := h
  let s := Pi.lift x ≫ inv (delta X)
  let y := fun n => s ≫ π X n
  have ys : Pi.lift y = s := Pi.hom_ext _ _ fun n => Pi.lift_comp_π y n
  refine ⟨y,(solves_iff x y).mpr ?_, ?_⟩
  · rw [ys]; simp [s]
  · intro z hz
    have zs : Pi.lift z = s := (IsIso.eq_comp_inv _).mpr ((solves_iff ..).mp hz)
    funext n
    rw [← Pi.lift_comp_π z n, zs]

lemma contractible_of_solution
    (h : ∀ {B} (x : Inputs X B), ∃! y, Solves x y) :
    Contractible X := by
  obtain ⟨y,hy⟩ := (h (π X)).exists
  have right : Pi.lift y ≫ delta X = 𝟙 _ := by
    rw [(solves_iff ..).mp hy]
    apply Pi.hom_ext; intro n; rw [Category.id_comp]; exact Pi.lift_comp_π (π X) n
  refine ⟨Pi.lift y, ?_, right⟩
  let x : Inputs X (prod X) := fun n => delta X ≫ π X n
  have h₀ : Solves x (π X) := fun n => (delta_π X n).symm
  have h₁ : Solves x (fun n => delta X ≫ y n) := by
    intro n
    rw [Category.assoc, ← Preadditive.comp_sub, hy]
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
  exact congrFun ((h x).unique h₁ h₀) n

variable {Y : ℕᵒᵖ ⥤ C}

abbrev map (f : X ⟶ Y) (x : Inputs X B) : Inputs Y B :=
  fun n => x n ≫ f.app (op n)

omit [HasCountableLimits C] in
lemma Solves.map {x y : Inputs X B} (h : Solves x y) (f : X ⟶ Y) :
    Solves (map f x) (map f y) := by
  intro n
  simp only [Tower.map, step]
  rw [Category.assoc, ← f.naturality, ← Category.assoc, ← Preadditive.sub_comp, h]

section

variable {I : Type*} {Z : I → ℕᵒᵖ ⥤ C}

lemma contractible_of_fan (p : ∀ i, X ⟶ Z i)
    (hp : ∀ n : ℕ, Nonempty (IsLimit (Fan.mk _ (fun i => (p i).app (op n)))))
    (hZ : ∀ i, Contractible (Z i)) : Contractible X := by
  apply contractible_of_solution
  intro B x
  choose y hy using fun i => ((hZ i).solution (map (p i) x)).exists
  let s : Inputs X B := fun n => (hp n).some.lift (Fan.mk B (fun i => y i n))
  have hs (n : ℕ) (i : I) : s n ≫ (p i).app (op n) = y i n :=
    (hp n).some.fac _ ⟨i⟩
  have hs' : Solves x s := by
    intro n
    apply (hp n).some.hom_ext
    rintro ⟨i⟩
    change _ ≫ (p i).app _ = _
    rw [Preadditive.sub_comp, Category.assoc, step, (p i).naturality,
      ← Category.assoc, hs, hs]
    exact hy i n
  refine ⟨s,hs',fun t ht => ?_⟩
  funext n
  apply (hp n).some.hom_ext
  rintro ⟨i⟩
  exact congrFun (((hZ i).solution _).unique (Solves.map ht (p i)) (hs'.map (p i))) n

end

lemma Contractible.of_epi_eventually_mono [CountableAB4Star C]
    (h : Contractible X) (f : X ⟶ Y)
    (hf : ∀ n : ℕ, Epi (f.app (op n)))
    (N : ℕ) (hm : ∀ n ≥ N, Mono (f.app (op n))) :
    Contractible Y := by
  have : ∀ i, Epi (f.app i) := fun i => hf i.unop
  have := NatTrans.epi_of_epi_app f
  refine (contractible_iff Y).mpr ⟨h.acyclic.of_epi f, ?_⟩
  have hk : Monotone (N + ·) := monotone_const.add monotone_id
  have := hk.final_functor_iff.mpr (fun j => ⟨j, Nat.le_add_left _ _⟩)
  let k := hk.functor.op
  let g := Functor.whiskerLeft k f
  have : ∀ i, IsIso (g.app i) := by
    rintro ⟨n⟩
    have := hm _ (Nat.le_add_right N n)
    exact isIso_of_mono_of_epi (f.app (op (N+n)))
  have := NatIso.isIso_of_isIso_app g
  exact h.isZero.of_iso (((Functor.Initial.limIso k).app Y).symm ≪≫
    (lim.mapIso (asIso g)).symm ≪≫ (Functor.Initial.limIso k).app X)

/-- Neumann series on a contractible tower. -/
lemma Contractible.isIso_id_sub (h : Contractible X)
    (f : ∀ n : ℕ, X.obj (op n) ⟶ X.obj (op (n+1)))
    (hf : ∀ n, step X n ≫ f n = f (n+1) ≫ step X (n+1)) :
    IsIso (𝟙 _ - f 0 ≫ step X 0) := by
  let g : X ⟶ X := NatTrans.ofOpSequence
    (fun n => 𝟙 _ - f n ≫ step X n) (fun n => by
      change step X n ≫ _ = _ ≫ step X n
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
        ← Category.assoc, hf])
  have gf (n : ℕ) : g.app (op n) ≫ f n = f n ≫ g.app (op (n+1)) := by
    change (𝟙 _ - f n ≫ step X n) ≫ f n = f n ≫ (𝟙 _ - _)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, hf]
  let x : Inputs X (X.obj (op 0)) :=
    Nat.rec (𝟙 _) fun n a => a ≫ f n
  have gx (n) : g.app (op 0) ≫ x n = map g x n := by
    unfold map
    induction n with
    | zero => change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp
    | succ n ih =>
      rw [show x (n+1) = x n ≫ f n from rfl,
        ← Category.assoc, ih, Category.assoc, gf, Category.assoc]
  have hx : Solves (map g x) x := by
    intro n
    change x n - (x n ≫ f n) ≫ _ = x n ≫ (𝟙 _ - _)
    rw [Category.assoc, Preadditive.comp_sub, Category.comp_id]
  obtain ⟨y,hy⟩ := (h.solution x).exists
  have hy' : Solves (map g x) (fun n => g.app (op 0) ≫ y n) := by
    intro n
    rw [Category.assoc, ← Preadditive.comp_sub, hy, gx]
  exact ⟨y 0, congrFun ((h.solution _).unique hy' hx) 0,
    congrFun ((h.solution _).unique (hy.map g) hx) 0⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower
