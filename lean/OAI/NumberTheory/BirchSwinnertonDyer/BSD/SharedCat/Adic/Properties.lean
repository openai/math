module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
open CategoryTheory Category Limits Preadditive Opposite

variable {C : Type u} [Category.{v} C] [Abelian C]

universe w w'
variable {A B X : C} {p : ℕ}

section

variable {I : Type w} [HasLimitsOfShape (Discrete I) C]
  [HasExactLimitsOfShape (Discrete I) C]

lemma epi_piMap {F G : I → C} (f : ∀ i, F i ⟶ G i) [hf : ∀ i, Epi (f i)] :
    Epi (Limits.Pi.map f) := by
  let t : Discrete.functor F ⟶ Discrete.functor G :=
    Discrete.natTrans (fun i ↦ f i.as)
  have : ∀ i, Epi (t.app i) := fun i ↦ hf i.as
  have : Epi t := NatTrans.epi_of_epi_app t
  exact inferInstanceAs (Epi (lim.map t))

lemma simultaneous_lift {F G : I → C} (f : ∀ i, F i ⟶ G i)
    [∀ i, Epi (f i)] (y : ∀ i, X ⟶ G i) :
    ∃ (T : C) (e : T ⟶ X) (_ : Epi e) (x : ∀ i, T ⟶ F i),
      ∀ i, e ≫ y i = x i ≫ f i := by
  have := epi_piMap f
  obtain ⟨T, e, he, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (Limits.Pi.map f) (Pi.lift y)
  refine ⟨T, e, he, fun i ↦ x ≫ Pi.π F i, fun i ↦ ?_⟩
  simpa [Pi.lift_π] using (hx =≫ Pi.π G i)

end

lemma comp_mk_eq_zero {n : ℕ} {f : X ⟶ A} (h : f ≫ mk n A = 0) :
    ∃ (T : C) (e : T ⟶ X) (_ : Epi e) (x : T ⟶ A), e ≫ f = n • x := by
  obtain ⟨T, e, he, x, hx⟩ :=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
      (isColimit n A) f).mp h
  rw [comp_nsmul, comp_id] at hx
  exact ⟨T, e, he, x, hx⟩

lemma nsmul_comp_mk (n : ℕ) (f : X ⟶ A) :
    (n • f) ≫ mk n A = 0 := by
  rw [nsmul_comp, ← comp_nsmul, nsmul_mk, comp_zero]

/-- Truncated adic sum. -/
def trunc (p : ℕ) (d : ℕ → (X ⟶ A)) : ℕ → (X ⟶ A)
  | 0 => 0
  | n+1 => trunc p d n + (p ^ n) • d n

lemma trunc_eq (p : ℕ) (d : ℕ → (X ⟶ A)) (m n : ℕ) :
    trunc p d (m + n) = trunc p d m + (p ^ m) • trunc p (fun i ↦ d (m+i)) n := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [← add_assoc, trunc, ih, trunc, smul_add, pow_add, mul_smul, add_assoc]

lemma trunc_mk (p : ℕ) (d : ℕ → (X ⟶ A)) {m n : ℕ} (h : m ≤ n) :
    trunc p d n ≫ mk (p ^ m) A = trunc p d m ≫ mk (p ^ m) A := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [trunc_eq, add_comp, nsmul_comp_mk, add_zero]

variable [HasLimitsOfShape ℕᵒᵖ C]

namespace Hat

/-- Adic sum in the completion. -/
def series (p : ℕ) (d : ℕ → (X ⟶ A)) : X ⟶ Hat p A :=
  lift (fun n ↦ trunc p d n ≫ mk (p ^ n) A) (fun h ↦ by
    rw [assoc, Red.mk_restrict, trunc_mk _ _ h])

@[reassoc] lemma series_π (p : ℕ) (d : ℕ → (X ⟶ A)) (n : ℕ) :
    series p d ≫ π p A n = trunc p d n ≫ mk (p ^ n) A := by
  simp [series]

lemma series_trunc (p : ℕ) (d : ℕ → (X ⟶ A)) (m : ℕ) :
    series p d = (trunc p d m ≫ ι p A) + (p ^ m) • series p (fun i ↦ d (m + i)) := by
  apply hom_ext
  intro n
  rw [series_π, ← trunc_mk _ _ (Nat.le_add_left n m), trunc_eq, add_comp, nsmul_comp,
    add_comp, assoc, ι_π, nsmul_comp, series_π]

variable [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- Locally, every element of completion comes from an adic series. -/
lemma expansion (z : X ⟶ Hat p A) :
    ∃ (T : C) (e : T ⟶ X) (_ : Epi e) (d : ℕ → (T ⟶ A)), e ≫ z = series p d := by
  obtain ⟨T, e, he, y, hy⟩ :=
    simultaneous_lift (fun n : ℕ ↦ mk (p ^ n) A) (fun n ↦ z ≫ π p A n)
  let x : ℕ → (T ⟶ A)
    | 0 => 0
    | n+1 => y (n+1)
  have hx (n : ℕ) : x n ≫ mk (p ^ n) A = e ≫ z ≫ π p A n := by
    rw [hy]
    cases n with
    | zero =>
      have h : mk (p ^ 0) A = 0 := by
        rw [pow_zero, ← one_smul ℕ (mk 1 A), nsmul_mk]
      rw [h, comp_zero, comp_zero]
    | succ _ => rfl
  have hdiff (n : ℕ) : (x (n+1) - x n) ≫ mk (p ^ n) A = 0 := by
    rw [sub_comp, hx n, ← Red.mk_restrict (pow_dvd_pow p (Nat.le_add_right n 1)), ← assoc,
      hx (n+1), assoc, assoc, π_restrict _ _ (Nat.le_add_right n 1), sub_self]
  choose U f hf a ha using fun n ↦ comp_mk_eq_zero (hdiff n)
  obtain ⟨V, g, hg, b, hb⟩ := simultaneous_lift f (fun _ ↦ 𝟙 T)
  simp only [comp_id] at hb
  let d := fun n ↦ b n ≫ a n
  have htr (n : ℕ) : trunc p d n = g ≫ x n := by
    induction n with
    | zero => exact (comp_zero).symm
    | succ n ih =>
      rw [trunc, ih]
      have hd : (p ^ n) • d n = g ≫ (x (n+1) - x n) := by
        rw [hb n, assoc, ha, comp_nsmul]
      rw [hd, comp_sub, add_sub_cancel]
  refine ⟨V, g ≫ e, inferInstance, d, hom_ext (fun n ↦ ?_)⟩
  rw [assoc, assoc, series_π, htr, assoc, hx]

@[reassoc]
lemma π_map_ι (p : ℕ) (A : C) (n : ℕ) :
    π p A n ≫ Red.map _ (ι p A) = mk (p ^ n) (Hat p A) := by
  obtain ⟨T, e, he, d, h⟩ := expansion (𝟙 (Hat p A))
  rw [comp_id] at h
  rw [← cancel_epi e, h, series_π_assoc, Red.mk_map, series_trunc _ _ n, add_comp,
    nsmul_comp_mk, add_zero, assoc]

def redIso (p : ℕ) (A : C) (n : ℕ) :
    Red (p ^ n) (Hat p A) ≅ Red (p ^ n) A where
  hom := Red.desc _ (π p A n) (by
    rw [← comp_id (π p A n), ← comp_nsmul, Red.nsmul_id, comp_zero])
  inv := Red.map _ (ι p A)
  hom_inv_id := by
    rw [← cancel_epi (mk (p ^ n) (Hat p A)), Red.mk_desc_assoc, π_map_ι, comp_id]
  inv_hom_id := by
    rw [← cancel_epi (mk (p ^ n) A), Red.mk_map_assoc, Red.mk_desc, ι_π, comp_id]

@[reassoc]
lemma mk_redIso (p : ℕ) (A : C) (n : ℕ) :
    mk (p ^ n) (Hat p A) ≫ (redIso p A n).hom = π p A n :=
  by simp [redIso]

lemma iso_map_ι (p : ℕ) (A : C) (n : ℕ) :
    IsIso (Red.map (p ^ n) (ι p A)) :=
  (redIso p A n).isIso_inv

end Hat

lemma Separated.hat_ext
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    (h : Separated p B) {f g : Hat p A ⟶ B} (e : ι p A ≫ f = ι p A ≫ g) :
    f = g := by
  apply h.hom_ext; intro n
  rw [← Red.mk_map, ← Red.mk_map, ← Hat.π_map_ι, assoc, assoc, ← Red.map_comp,
    ← Red.map_comp, e]

lemma Separated.of_isLimit {J : Type w} [Category.{w'} J] {F : J ⥤ C}
    {c : Cone F} (hc : IsLimit c) (h : ∀ j, Separated p (F.obj j)) :
    Separated p c.pt := by
  constructor
  intro X f g e
  apply hc.hom_ext
  intro j
  have := (h j).mono
  rw [← cancel_mono (ι p (F.obj j)), assoc, assoc, ← Hat.ι_map, ← assoc, e, assoc]

lemma separated_of_killed (n : ℕ) (h : (p ^ n) • 𝟙 A = 0) : Separated p A :=
  mono_of_mono_fac (show ι p A ≫ Hat.π p A n ≫ Red.desc _ _ h = 𝟙 A by simp)

lemma Hat.separated (p : ℕ) (A : C) : Separated p (Hat p A) :=
  Separated.of_isLimit (limit.isLimit (tower p A))
    fun j ↦ separated_of_killed j.unop (Red.nsmul_id _ _)

variable [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

lemma complete_of_retraction (f : Hat p A ⟶ A) (h : ι p A ≫ f = 𝟙 A) :
    Complete p A := by
  refine ⟨f, h, (Hat.separated p A).hat_ext ?_⟩
  rw [← assoc, h, id_comp, comp_id]

lemma complete_of_killed (n : ℕ) (h : (p ^ n) • 𝟙 A = 0) : Complete p A :=
  complete_of_retraction (Hat.π p A n ≫ Red.desc _ _ h) (by simp)

lemma Complete.of_isLimit {J : Type w} [Category.{w'} J] {F : J ⥤ C}
    {c : Cone F} (hc : IsLimit c) (h : ∀ j, Complete p (F.obj j)) :
    Complete p c.pt := by
  let proj (j : J) : c.pt ⟶ F.obj j := c.π.app j
  let d : Cone F := {
    pt := Hat p c.pt
    π := {
      app := fun j ↦ (h j).desc (proj j)
      naturality := by
        intro i j f
        change 𝟙 _ ≫ (h j).desc (proj j) = (h i).desc (proj i) ≫ F.map f
        rw [id_comp]
        exact (h j).separated.hat_ext (by simp; exact (c.w f).symm)
    }
  }
  exact complete_of_retraction (hc.lift d) (hc.hom_ext (fun j ↦ by
    rw [assoc, hc.fac, id_comp]
    exact (h j).ι_desc _))

lemma Hat.complete (p : ℕ) (A : C) : Complete p (Hat p A) :=
  Complete.of_isLimit (limit.isLimit (tower p A))
    fun j ↦ complete_of_killed j.unop (Red.nsmul_id _ _)

lemma Complete.of_retract (h : Complete p B) (i : A ⟶ B) (r : B ⟶ A)
    (e : i ≫ r = 𝟙 A) : Complete p A :=
  complete_of_retraction (h.desc i ≫ r) (by simpa)

namespace Hat

lemma epi_map (p : ℕ) (f : A ⟶ B) [Epi f] : Epi (map p f) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro T z
  obtain ⟨U, e, he, d, hd⟩ := expansion z
  obtain ⟨V, g, hg, a, ha⟩ := simultaneous_lift (fun _ ↦ f) d
  have ht (n : ℕ) : g ≫ trunc p d n = trunc p a n ≫ f := by
    induction n with
    | zero => simp [trunc]
    | succ n ih =>
      rw [trunc, trunc, comp_add, ih, comp_nsmul, ha, add_comp, nsmul_comp]
  refine ⟨V, g ≫ e, inferInstance, series p a, ?_⟩
  rw [assoc, hd]
  apply hom_ext; intro n
  rw [assoc, series_π, assoc, map_π, series_π_assoc, Red.mk_map, ← assoc, ht, assoc]

end Hat

lemma Complete.of_epi (h : Complete p A) (h' : Separated p B) (f : A ⟶ B) [Epi f] :
    Complete p B := by
  have := h.isIso
  have := h'.mono
  have := Hat.epi_map p f
  have := epi_of_epi_fac (Hat.ι_map p f).symm
  exact isIso_of_mono_of_epi (ι p B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
