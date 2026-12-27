module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (p : Option ℕ) (X : C)

/-- Integer for transition n → n + 1. -/
def mult (p : Option ℕ) (n : ℕ) : ℕ := p.getD (n + 1)

@[simp] theorem mult_some (q n : ℕ) : mult (some q) n = q := rfl

@[simp] theorem mult_none (n : ℕ) : mult none n = n + 1 := rfl

/-- Integer for transition n → n + k. -/
def block (n k : ℕ) : ℕ :=
  match p with
  | some q => q ^ k
  | none => (n + 1).ascFactorial k

@[simp] lemma block_zero (n) : block p n 0 = 1 := by cases p <;> simp [block]

lemma block_succ (n k) :
    block p n (k + 1) = block p n k * mult p (n + k) := by
  cases p
  · simp [block, Nat.ascFactorial_succ, Nat.add_right_comm, Nat.mul_comm]
  · exact pow_succ _ _

private theorem exists_quotient (d : ℕ) : ∃ b : ℕ → ℕ,
    (∀ n, mult p d * b n = block p n (d + 1)) ∧
    ∀ n, mult p n * b (n + 1) = b n * mult p (n + (d + 1)) := by
  cases p with
  | some q =>
    exact ⟨fun _ ↦ q ^ d, fun _ ↦ (pow_succ' _ _).symm, fun _ ↦ Nat.mul_comm _ _⟩
  | none =>
    simp only [block, mult_none]
    have h (n : ℕ) : d + 1 ∣ (n + 1).ascFactorial (d + 1) :=
      dvd_trans (dvd_mul_right ..) (Nat.factorial_dvd_ascFactorial ..)
    choose b hb using h
    refine ⟨b, fun n ↦ (hb n).symm, fun n ↦ ?_⟩
    apply Nat.mul_left_cancel (Nat.succ_pos d)
    rw [mul_left_comm _ (n + 1), ← mul_assoc (d + 1), ← hb, ← hb]
    simpa only [Nat.add_right_comm n 1, mul_comm] using Nat.succ_ascFactorial (n + 1) (d + 1)

/-- Objects in which `p` is already invertible. -/
def IsLocal : Prop := ∀ n, IsIso (mult p n • 𝟙 X)

theorem isLocal_none_iff : IsLocal none X ↔ ∀ n : ℕ, 0 < n → IsIso (n • 𝟙 X) := by
  constructor
  · rintro h (_ | n) hn
    · exact False.elim (lt_irrefl _ hn)
    · exact h n
  · exact fun h n ↦ h (n + 1) n.succ_pos

theorem isLocal_some_iff (q : ℕ) : IsLocal (some q) X ↔ IsIso (q • 𝟙 X) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- The telescope of `X`. -/
@[reducible] def tower : ℕ ⥤ C :=
  { Functor.ofSequence (X := fun _ ↦ X) (fun n ↦ mult p n • 𝟙 X) with obj := fun _ ↦ X }

@[simp] theorem tower_obj (n) : (tower p X).obj n = X := rfl

@[simp] theorem tower_succ (n) :
    (tower p X).map (homOfLE (Nat.le_add_right n 1)) = mult p n • 𝟙 X :=
  Functor.ofSequence_map_homOfLE_succ _ _

/-- Telescope, functorially. -/
def towerFunctor : C ⥤ ℕ ⥤ C where
  obj := tower p
  map f := NatTrans.ofSequence (fun _ ↦ f) (by
    intro n
    rw [tower_succ, tower_succ, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.id_comp, Category.comp_id])
  map_id _ := NatTrans.ext (by rfl)
  map_comp _ _ := NatTrans.ext (by rfl)

universe w w'

instance : PreservesLimitsOfSize.{w', w} (towerFunctor p (C := C)) :=
  preservesLimits_of_evaluation _ fun _ ↦
    inferInstanceAs (PreservesLimitsOfSize.{w', w} (𝟭 C))

instance : PreservesColimitsOfSize.{w', w} (towerFunctor p (C := C)) :=
  preservesColimits_of_evaluation _ fun _ ↦
    inferInstanceAs (PreservesColimitsOfSize.{w', w} (𝟭 C))

variable [HasColimitsOfShape ℕ C]

/-- Localization at p. -/
def functor : C ⥤ C := towerFunctor p ⋙ colim

instance : PreservesColimitsOfSize.{w', w} (functor p (C := C)) := by
  unfold functor
  infer_instance

instance [HasExactColimitsOfShape ℕ C] : PreservesFiniteLimits (functor p (C := C)) := by
  unfold functor
  infer_instance

abbrev obj := (functor p).obj X

/-- Stage n insertion. -/
def ι_n (n : ℕ) : X ⟶ obj p X := colimit.ι (tower p X) n

/-- Unit of localization. -/
abbrev ι := ι_n p X 0

theorem ι_n_succ (n) : mult p n • ι_n p X (n + 1) = ι_n p X n := by
  have h := colimit.w (tower p X) (homOfLE (Nat.le_add_right n 1))
  rw [tower_succ, Preadditive.nsmul_comp, Category.id_comp] at h
  exact h

theorem ι_n_add (n k) : block p n k • ι_n p X (n + k) = ι_n p X n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [block_succ, mul_smul, ← Nat.add_assoc, ι_n_succ, ih]

theorem ι_n_zero (n) : block p 0 n • ι_n p X n = ι p X :=
  by simpa only [Nat.zero_add] using ι_n_add p X 0 n

variable {X} {Y : C}

@[reassoc (attr := simp)]
theorem ι_n_map (n) (f : X ⟶ Y) :
    ι_n p X n ≫ (functor p).map f = f ≫ ι_n p Y n :=
  colimit.ι_map ((towerFunctor p).map f) n

@[reassoc]
theorem ι_map (f : X ⟶ Y) : ι p X ≫ (functor p).map f = f ≫ ι p Y :=
  ι_n_map p 0 f

variable {p}

theorem hom_ext_stage {f g : obj p X ⟶ Y}
    (h : ∀ n, ι_n p X n ≫ f = ι_n p X n ≫ g) : f = g :=
  colimit.hom_ext (F := tower p X) h

instance : (functor p (C := C)).Additive where
  map_add := hom_ext_stage fun n ↦ by
    rw [Preadditive.comp_add, ι_n_map, ι_n_map, ι_n_map, Preadditive.add_comp]

section
variable (f : ℕ → (X ⟶ Y)) (h : ∀ n, mult p n • f (n + 1) = f n)

def stageCocone : Cocone (tower p X) :=
  ⟨Y, NatTrans.ofSequence f (by
    intro n
    change (tower p X).map (homOfLE (Nat.le_add_right n 1)) ≫ f (n + 1) = f n ≫ 𝟙 Y
    rw [tower_succ, Preadditive.nsmul_comp, Category.id_comp, h, Category.comp_id])⟩

/-- Descend from stage data. -/
def descStage : obj p X ⟶ Y :=
  colimit.desc (tower p X) (stageCocone f h)

@[reassoc (attr := simp)]
theorem ι_n_descStage (n) : ι_n p X n ≫ descStage f h = f n :=
  colimit.ι_desc (stageCocone f h) n

end

theorem isLocal_obj (p) (X : C) : IsLocal p (obj p X) := by
  intro d
  obtain ⟨b, hb, hb'⟩ := exists_quotient p d
  let f (n : ℕ) := b n • ι_n p X (n + (d + 1))
  have hf (n) : mult p n • f (n + 1) = f n := by
    dsimp only [f]
    rw [← mul_smul, hb', mul_smul, Nat.add_right_comm n 1, ι_n_succ]
  have hs : mult p d • descStage f hf = 𝟙 _ := hom_ext_stage fun n ↦ by
    rw [Preadditive.comp_nsmul, ι_n_descStage, Category.comp_id]
    dsimp only [f]
    rw [← mul_smul, hb, ι_n_add]
  refine ⟨descStage f hf, ?_, ?_⟩
  · rw [Preadditive.nsmul_comp, Category.id_comp, hs]
  · rw [Preadditive.comp_nsmul, Category.comp_id, hs]

theorem hom_ext_of_mono (hY : ∀ n, Mono (mult p n • 𝟙 Y))
    {f g : obj p X ⟶ Y} (h : ι p X ≫ f = ι p X ≫ g) : f = g :=
  hom_ext_stage fun n ↦ by
    induction n with
    | zero => exact h
    | succ n ih =>
      have := hY n
      rw [← cancel_mono (mult p n • 𝟙 Y)]
      simp only [Preadditive.comp_nsmul, Category.comp_id, ← Preadditive.nsmul_comp, ι_n_succ]
      exact ih

theorem hom_ext (hY : IsLocal p Y)
    {f g : obj p X ⟶ Y} (h : ι p X ≫ f = ι p X ≫ g) : f = g :=
  hom_ext_of_mono (fun n ↦ have := hY n; inferInstance) h

theorem exists_desc (hY : IsLocal p Y) (f : X ⟶ Y) :
    ∃ g : obj p X ⟶ Y, ι p X ≫ g = f := by
  let step (n : ℕ) : Y ⟶ Y := have := hY n; inv (mult p n • 𝟙 Y)
  let g : ℕ → (X ⟶ Y) := Nat.rec f (fun n a ↦ a ≫ step n)
  have hg (n) : mult p n • g (n + 1) = g n := by
    have := hY n
    calc
      _ = g (n + 1) ≫ (mult p n • 𝟙 Y) := by rw [Preadditive.comp_nsmul, Category.comp_id]
      _ = _ := by
        change (g n ≫ inv _) ≫ _ = _
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨descStage g hg, ι_n_descStage g hg 0⟩

/-- Descend to a local target. -/
def desc (hY : IsLocal p Y) (f : X ⟶ Y) : obj p X ⟶ Y :=
  (exists_desc hY f).choose

@[reassoc (attr := simp)]
theorem ι_desc (hY : IsLocal p Y) (f : X ⟶ Y) :
    ι p X ≫ desc hY f = f :=
  (exists_desc hY f).choose_spec

theorem IsLocal.isIso_ι (hX : IsLocal p X) : IsIso (ι p X) := by
  refine ⟨desc hX (𝟙 _), ι_desc .., hom_ext (isLocal_obj _ _) ?_⟩
  simp

def η (p) : 𝟭 C ⟶ functor p where
  app X := ι p X
  naturality _ _ f := (ι_map p f).symm

@[simp] theorem η_app (p) (X : C) : (η p).app X = ι p X := rfl

theorem map_ι (p) (X : C) : (functor p).map (ι p X) = ι p (obj p X) :=
  hom_ext (isLocal_obj _ _) (ι_map p _)

instance : IsIso ((functor p).map (ι p X)) := by
  rw [map_ι]
  exact (isLocal_obj p X).isIso_ι

omit [HasColimitsOfShape ℕ C] in
theorem IsLocal.of_iso (hX : IsLocal p X) (e : X ≅ Y) : IsLocal p Y := by
  intro n
  have := hX n
  have : mult p n • 𝟙 Y = e.inv ≫ (mult p n • 𝟙 X) ≫ e.hom := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.inv_hom_id]
  rw [this]
  infer_instance

theorem isLocal_iff : IsLocal p X ↔ IsIso (ι p X) :=
  ⟨IsLocal.isIso_ι, fun _ ↦ (isLocal_obj _ _).of_iso (asIso (ι p X)).symm⟩

/-- Constant diagram to telescope, by cumulative multiplier. -/
def base (p) (X : C) : (Functor.const ℕ).obj X ⟶ tower p X :=
  NatTrans.ofSequence (fun n ↦ block p 0 n • 𝟙 X) (by
    intro n
    change 𝟙 X ≫ _ = (block p 0 n • 𝟙 X) ≫ _
    rw [tower_succ, block_succ, Nat.zero_add, Category.id_comp, mul_smul,
      Preadditive.nsmul_comp, Category.id_comp])

omit [HasColimitsOfShape ℕ C] in
@[simp] theorem base_app (n) : (base p X).app n = block p 0 n • 𝟙 X := rfl

theorem mono_ι [HasExactColimitsOfShape ℕ C]
    (h : ∀ n, Mono (mult p n • 𝟙 X)) : Mono (ι p X) := by
  have : Mono (base p X) := by
    have hb (n) : Mono (block p 0 n • 𝟙 X) := by
      induction n with
      | zero => rw [block_zero, one_smul]; infer_instance
      | succ n ih =>
        rw [block_succ, mul_smul, ← Category.id_comp (mult p _ • 𝟙 X),
          ← Preadditive.nsmul_comp]
        exact mono_comp _ _
    have ha (n) : Mono ((base p X).app n) := hb n
    exact NatTrans.mono_of_mono_app _
  let : IsConnected ℕ := IsFiltered.isConnected _
  apply colim.map_mono' (base p X) (isColimitConstCocone _ _) (colimit.isColimit _)
  intro n
  change 𝟙 X ≫ ι p X = (block p 0 n • 𝟙 X) ≫ ι_n p X n
  rw [Category.id_comp, Preadditive.nsmul_comp, Category.id_comp, ι_n_zero]

omit [HasColimitsOfShape ℕ C] in
theorem IsLocal.isIso_block (h : IsLocal p X) (n k) : IsIso (block p n k • 𝟙 X) := by
  induction k with
  | zero => rw [block_zero, one_smul]; infer_instance
  | succ k ih =>
    rw [block_succ, mul_smul, ← Category.id_comp (mult p _ • 𝟙 X), ← Preadditive.nsmul_comp]
    have := h (n + k)
    infer_instance

theorem isZero_of_killed (n k) (h : block p n k • 𝟙 X = 0) : IsZero (obj p X) := by
  have := (isLocal_obj p X).isIso_block n k
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (block p n k • 𝟙 (obj p X)), Category.id_comp,
    zero_comp, ← (functor p).map_id, ← Functor.map_nsmul, h, Functor.map_zero]

@[simp] theorem block_some (q n k : ℕ) : block (some q) n k = q ^ k := rfl

@[simp] theorem block_none_zero (k : ℕ) : block none 0 k = k.factorial :=
  Nat.one_ascFactorial k

theorem block_one (p) (n) : block p n 1 = mult p n := by
  simp [block_succ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac
