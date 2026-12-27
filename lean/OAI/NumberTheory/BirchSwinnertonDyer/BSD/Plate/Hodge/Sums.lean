module
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Maps

/-!
# Finite direct sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

open Filter
theorem Bounded.eventually_w_bot (h : H.Bounded) :
    ∀ᶠ i in atBot, H.W i = ⊥ := by
  obtain ⟨i, hi⟩ := h.w_bot
  exact eventually_atBot.mpr ⟨i, fun _ hij ↦ le_bot_iff.mp ((h.w_mono hij).trans_eq hi)⟩

theorem Bounded.eventually_w_top (h : H.Bounded) :
    ∀ᶠ i in atTop, H.W i = ⊤ := by
  obtain ⟨i, hi⟩ := h.w_top
  exact eventually_atTop.mpr ⟨i, fun _ hij ↦ top_le_iff.mp (hi ▸ (h.w_mono hij))⟩

theorem Bounded.eventually_f_bot (h : H.Bounded) :
    ∀ᶠ i in atTop, H.F i = ⊥ := by
  obtain ⟨i, hi⟩ := h.f_bot
  exact eventually_atTop.mpr ⟨i, fun _ hij ↦ le_bot_iff.mp ((h.f_anti hij).trans_eq hi)⟩

theorem Bounded.eventually_f_top (h : H.Bounded) :
    ∀ᶠ i in atBot, H.F i = ⊤ := by
  obtain ⟨i, hi⟩ := h.f_top
  exact eventually_atBot.mpr ⟨i, fun _ hij ↦ top_le_iff.mp (hi ▸ (h.f_anti hij))⟩

theorem Bounded.eventually_g_bot (h : H.Bounded) :
    ∀ᶠ i in atTop, H.G i = ⊥ := by
  obtain ⟨i, hi⟩ := h.g_bot
  exact eventually_atTop.mpr ⟨i, fun _ hij ↦ le_bot_iff.mp ((h.g_anti hij).trans_eq hi)⟩

theorem Bounded.eventually_g_top (h : H.Bounded) :
    ∀ᶠ i in atBot, H.G i = ⊤ := by
  obtain ⟨i, hi⟩ := h.g_top
  exact eventually_atBot.mpr ⟨i, fun _ hij ↦ top_le_iff.mp (hi ▸ (h.g_anti hij))⟩

theorem Regular.prod (h : H.Regular) (k : K.Regular) : (H.prod K).Regular where
  w_mono _ _ l := Submodule.prod_mono (h.w_mono l) (k.w_mono l)
  f_anti _ _ l := Submodule.prod_mono (h.f_anti l) (k.f_anti l)
  g_anti _ _ l := Submodule.prod_mono (h.g_anti l) (k.g_anti l)

theorem Bounded.prod (h : H.Bounded) (k : K.Bounded) : (H.prod K).Bounded where
  toRegular := h.toRegular.prod k.toRegular
  w_bot := (h.eventually_w_bot.and k.eventually_w_bot).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]
  w_top := (h.eventually_w_top.and k.eventually_w_top).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]
  f_bot := (h.eventually_f_bot.and k.eventually_f_bot).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]
  f_top := (h.eventually_f_top.and k.eventually_f_top).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]
  g_bot := (h.eventually_g_bot.and k.eventually_g_bot).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]
  g_top := (h.eventually_g_top.and k.eventually_g_top).exists.imp fun _ ⟨a,b⟩ ↦ by
    simp [Hodge.prod,a,b]

theorem Opp.prod (h : H.Opp) (k : K.Opp) : (H.prod K).Opp := by
  intro n p
  simp only [Hodge.prod, Submodule.prod_inf_prod, Submodule.prod_sup_prod]
  exact Submodule.prod_mono (h n p) (k n p)

theorem Sep.prod (h : H.Sep) (k : K.Sep) : (H.prod K).Sep := by
  intro n p
  simp only [Hodge.prod, Submodule.prod_inf_prod, Submodule.prod_sup_prod]
  exact Submodule.prod_mono (h n p) (k n p)

theorem Half.prod (h : H.Half) (k : K.Half) : (H.prod K).Half :=
  ⟨h.toBounded.prod k.toBounded, h.opp.prod k.opp⟩

theorem Good.prod (h : H.Good) (k : K.Good) : (H.prod K).Good :=
  ⟨h.toHalf.prod k.toHalf, h.sep.prod k.sep⟩

theorem filtered_fst (H : Hodge V) (K : Hodge X) :
    (H.prod K).Filtered H (LinearMap.fst ..) := by constructor <;> exact fun _ _ h => h.1

theorem filtered_snd (H : Hodge V) (K : Hodge X) :
    (H.prod K).Filtered K (LinearMap.snd ..) := by constructor <;> exact fun _ _ h => h.2

theorem Filtered.prod {f g} (h : H.Filtered K f) (k : H.Filtered L g) :
    H.Filtered (K.prod L) (f.prod g) where
  w i _ a := ⟨h.w i a, k.w i a⟩
  f i _ a := ⟨h.f i a, k.f i a⟩
  g i _ a := ⟨h.g i a, k.g i a⟩

theorem filtered_inl (H : Hodge V) (K : Hodge X) :
    H.Filtered (H.prod K) (LinearMap.inl ..) :=
  H.filtered_id.prod (H.filtered_zero K)

theorem filtered_inr (H : Hodge V) (K : Hodge X) :
    K.Filtered (H.prod K) (LinearMap.inr ..) :=
  (K.filtered_zero H).prod K.filtered_id

theorem Filtered.prodMap {f g} (h : H.Filtered L f) (k : K.Filtered M g) :
    (H.prod K).Filtered (L.prod M) (f.prodMap g) :=
  (h.comp (H.filtered_fst K)).prod (k.comp (H.filtered_snd K))

variable {ι : Type} {A : ι → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module ℂ (A j)]
  {D : ∀ j, Hodge (A j)}

private theorem inf_pi (S T : ∀ j, Submodule ℂ (A j)) :
    Submodule.pi Set.univ S ⊓ Submodule.pi Set.univ T =
      Submodule.pi Set.univ (fun j ↦ S j ⊓ T j) := by
  ext; simp [Submodule.mem_pi, forall_and]

private theorem sup_pi (S T : ∀ j, Submodule ℂ (A j)) :
    Submodule.pi Set.univ S ⊔ Submodule.pi Set.univ T =
      Submodule.pi Set.univ (fun j ↦ S j ⊔ T j) := by
  refine le_antisymm (sup_le (Submodule.pi_mono (fun _ _ => le_sup_left))
    (Submodule.pi_mono (fun _ _ => le_sup_right))) ?_
  rintro x hx
  choose y hy z hz e using fun j => Submodule.mem_sup.mp (hx j trivial)
  exact Submodule.mem_sup.mpr ⟨y, fun j _ => hy j, z, fun j _ => hz j, funext e⟩

theorem Regular.pi (h : ∀ j, (D j).Regular) : (pi D).Regular where
  w_mono _ _ l := Submodule.pi_mono fun j _ ↦ (h j).w_mono l
  f_anti _ _ l := Submodule.pi_mono fun j _ ↦ (h j).f_anti l
  g_anti _ _ l := Submodule.pi_mono fun j _ ↦ (h j).g_anti l

theorem Bounded.pi [Finite ι] (h : ∀ j, (D j).Bounded) : (pi D).Bounded where
  toRegular := Regular.pi fun j => (h j).toRegular
  w_bot := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_w_bot).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩
  w_top := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_w_top).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩
  f_bot := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_f_bot).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩
  f_top := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_f_top).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩
  g_bot := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_g_bot).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩
  g_top := by
    obtain ⟨i, hi⟩ := (eventually_all.mpr fun j => (h j).eventually_g_top).exists
    exact ⟨i, by simp [Hodge.pi, hi]⟩

theorem Opp.pi (h : ∀ j, (D j).Opp) : (pi D).Opp := by
  intro n p
  simp only [Hodge.pi, inf_pi, sup_pi]
  exact Submodule.pi_mono (fun j _ ↦ h j n p)

theorem Sep.pi (h : ∀ j, (D j).Sep) : (pi D).Sep := by
  intro n p
  simp only [Hodge.pi, inf_pi, sup_pi]
  exact Submodule.pi_mono (fun j _ ↦ h j n p)

theorem Half.pi [Finite ι] (h : ∀ j, (D j).Half) : (pi D).Half :=
  ⟨Bounded.pi fun j => (h j).toBounded, Opp.pi fun j => (h j).opp⟩

theorem Good.pi [Finite ι] (h : ∀ j, (D j).Good) : (pi D).Good :=
  ⟨Half.pi fun j => (h j).toHalf, Sep.pi fun j => (h j).sep⟩

theorem filtered_proj (D : ∀ j, Hodge (A j)) (j) :
    (pi D).Filtered (D j) (LinearMap.proj j) := by
  constructor <;> exact fun _ _ h => h j trivial

theorem Filtered.pi {f : ∀ j, V →ₗ[ℂ] A j} (h : ∀ j, H.Filtered (D j) (f j)) :
    H.Filtered (pi D) (LinearMap.pi f) where
  w i _ a j _ := (h j).w i a
  f i _ a j _ := (h j).f i a
  g i _ a j _ := (h j).g i a

theorem filtered_single [DecidableEq ι] (D : ∀ j, Hodge (A j)) (j) :
    (D j).Filtered (pi D) (LinearMap.single ℂ A j) := by
  constructor
  all_goals
    intro i x hx k _
    by_cases e : k = j
    · subst k; simpa
    · simp [e]

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
