module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ErrorRate
public import Mathlib.CategoryTheory.Quotient.Preadditive


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
namespace Rank

variable {I J K : Type} {R : Type*} [Ring R]
  {L : Plot R} {b : Budget I} {S : I → Subring R}
  {X Y Z : VP L b S} (r : Rank R) (ρ : ErrorRate I)

def Tiny (f : X ⟶ Y) : Prop := ρ.Small (fun i => ENNReal.ofReal (r.vp f i))

namespace Tiny

variable {r ρ} {f g : X ⟶ Y}

lemma of_le (hg : r.Tiny ρ g) (h : ∀ i, r.vp f i ≤ r.vp g i) :
    r.Tiny ρ f :=
  ErrorRate.Small.of_le hg (fun i => ENNReal.ofReal_le_ofReal (h i))

lemma zero : r.Tiny ρ (0 : X ⟶ Y) := by
  simpa only [Tiny, vp, VP.Hom.raw_zero, raw_zero, ENNReal.ofReal_zero] using! ρ.zero

lemma neg (hf : r.Tiny ρ f) : r.Tiny ρ (-f) := hf.of_le (by simp [vp])

lemma add (hf : r.Tiny ρ f) (hg : r.Tiny ρ g) : r.Tiny ρ (f+g) :=
  (ErrorRate.Small.add hf hg).of_le <| by
    intro i
    refine le_trans ?_ ENNReal.ofReal_add_le
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [vp, VP.Hom.raw_add]
    exact r.raw_add_le ..

lemma sub (hf : r.Tiny ρ f) (hg : r.Tiny ρ g) : r.Tiny ρ (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma comp_left (hf : r.Tiny ρ f) (k : Z ⟶ X) : r.Tiny ρ (k ≫ f) :=
  ErrorRate.Small.of_le hf <| by
    intro i
    refine ENNReal.ofReal_le_ofReal ?_
    rw [vp, VP.Hom.raw_comp]
    exact r.raw_comp_le_right ..

lemma comp_right (hf : r.Tiny ρ f) (k : Y ⟶ Z) : r.Tiny ρ (f ≫ k) :=
  ErrorRate.Small.of_le hf <| by
    intro i
    refine ENNReal.ofReal_le_ofReal ?_
    rw [vp, VP.Hom.raw_comp]
    exact r.raw_comp_le_left ..

end Tiny

def rel : HomRel (VP L b S) := fun _ _ f g => r.Tiny ρ (f-g)

instance : Congruence (r.rel (L := L) (b := b) (S := S) ρ) where
  equivalence := by
    unfold rel
    intro _ _
    constructor
    · intro f
      simp [Tiny.zero]
    · intro f g h
      rw [← neg_sub]
      exact h.neg
    · intro f g k h h'
      simpa using h.add h'
  comp_left := by
    unfold rel
    intros _ _ _ _ _ _ h
    rw [← Preadditive.comp_sub]
    exact h.comp_left _
  comp_right := by
    unfold rel
    intros _ _ _ _ _ _ h
    rw [← Preadditive.sub_comp]
    exact h.comp_right _

lemma add_rel (f f' g g' : X ⟶ Y) (h : r.rel ρ f f') (k : r.rel ρ g g') :
    r.rel ρ (f+g) (f'+g') := by
  unfold rel
  rw [add_sub_add_comm]
  exact Tiny.add h k

instance :
    Preadditive (CategoryTheory.Quotient (r.rel (L := L) (b := b) (S := S) ρ)) :=
  Quotient.preadditive _ (fun _ _ => r.add_rel ρ)

/-- Near-rank quotient, not idempotent completed. -/
abbrev Near (L : Plot R) (b : Budget I) (S : I → Subring R) :=
  CategoryTheory.Quotient (r.rel (L := L) (b := b) (S := S) ρ)

@[instance_reducible]
def Q : VP L b S ⥤ r.Near ρ L b S :=
  { Quotient.functor (r.rel (L := L) (b := b) (S := S) ρ) with obj := fun X => ⟨X⟩ }

instance : (r.Q (L := L) (b := b) (S := S) ρ).Additive :=
  Quotient.functor_additive _ (fun _ _ => r.add_rel ρ)
instance : (r.Q (L := L) (b := b) (S := S) ρ).Full := Quotient.full_functor _
instance : (r.Q (L := L) (b := b) (S := S) ρ).EssSurj := Quotient.essSurj_functor _

lemma map_eq_iff (f g : X ⟶ Y) :
    (r.Q ρ).map f = (r.Q ρ).map g ↔ r.Tiny ρ (f-g) :=
  Quotient.functor_map_eq_iff _ _ _

lemma map_eq_zero_iff (f : X ⟶ Y) :
    (r.Q ρ).map f = 0 ↔ r.Tiny ρ f := by
  rw [← (r.Q ρ).map_zero, map_eq_iff, sub_zero]

section lift

variable {D : Type*} [Category* D] [Preadditive D] (F : VP L b S ⥤ D) [F.Additive]
    (h : ∀ ⦃X Y⦄ (f : X ⟶ Y), r.Tiny ρ f → F.map f = 0)

include h

/-- Descend an additive functor. -/
@[instance_reducible]
def lift : r.Near ρ L b S ⥤ D :=
  { CategoryTheory.Quotient.lift (r.rel ρ) F (by
    intro X Y f g hf
    rw [← sub_eq_zero, ← F.map_sub]
    exact h _ hf) with obj := fun X => F.obj X.as }

instance : (r.lift ρ F h).Additive where
  map_add := by rintro _ _ ⟨_⟩ ⟨_⟩; exact F.map_add

end lift

variable (s : J → I) {c : Budget J} (le : (b.comp s).Le c)
  {T : J → Subring R} (hs : ∀ j, S (s j) ≤ T j) {τ} (hr : ρ.pull s ≤ τ)

include hr

/-- Reindex. -/
@[instance_reducible]
def pull : r.Near ρ L b S ⥤ r.Near τ L c T :=
  { r.lift ρ (VP.pull (L := L) s le hs ⋙ r.Q τ) (fun _ _ f hf =>
    (r.map_eq_zero_iff τ ((VP.pull s le hs).map f)).mpr (ErrorRate.Small.reindex hf s hr)) with
    obj := fun X => (r.Q τ).obj ((VP.pull s le hs).obj X.as) }

instance : (r.pull (L := L) ρ s le hs hr).Additive where
  map_add := by rintro _ _ ⟨_⟩ ⟨_⟩; rfl

lemma pull_map (f : X ⟶ Y) :
    (r.pull ρ s le hs hr).map ((r.Q ρ).map f) = (r.Q τ).map ((VP.pull s le hs).map f) := rfl

lemma pull_comp_map {d : Budget K} {W : K → Subring R} (t : K → J) (le' : (c.comp t).Le d)
    (hs' : ∀ k, T (t k) ≤ W k) {σ} (hr' : τ.pull t ≤ σ)
    (hr'' : ρ.pull (fun k => s (t k)) ≤ σ)
    {X Y : r.Near ρ L b S} (f : X ⟶ Y) :
    (r.pull τ t le' hs' hr').map ((r.pull ρ s le hs hr).map f) =
      (r.pull ρ (fun k => s (t k)) (le.then le') (fun k => (hs _).trans (hs' k)) hr'').map f := by
  obtain ⟨f⟩ := f
  rfl

omit hr

lemma pull_id_map {X Y : r.Near ρ L b S} (f : X ⟶ Y) :
    (r.pull ρ (fun i => i) .rfl (fun _ => le_rfl) (ErrorRate.pull_id.le)).map f = f := by
  obtain ⟨f⟩ := f
  rfl

open Limits

instance [HasFiniteBiproducts (VP L b S)] :
    HasFiniteBiproducts (r.Near ρ L b S) :=
  ⟨fun _ => ⟨fun f => HasBiproduct.mk
    ⟨_, isBilimitOfPreserves (r.Q ρ) (biproduct.isBilimit (fun i => (f i).as))⟩⟩⟩

instance [HasFiniteBiproducts (VP L b S)] :
    HasBinaryBiproducts (r.Near ρ L b S) := hasBinaryBiproducts_of_finite_biproducts _

end Rank

/-! ## Repetition -/

open Filter Topology BSD.Bound
open scoped ENNReal

variable {I : Type}

namespace Budget

variable (b : Budget I)

lemma tendsto_radius (i : I) : Tendsto (fun j => b.radius (i,j)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (scale_pos (b.T i))

lemma error_tendsto {f : I × ℕ → ℝ≥0∞} (hf : b.error.Small f) (i : I) :
    Tendsto (fun j => f (i,j)) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, -, h⟩ := (b.error_small_iff f).mp hf
  have t : Tendsto (fun j => Real.exp (-δ * b.radius (i,j))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((b.tendsto_radius i).const_mul_atTop_of_neg (neg_neg_of_pos hδ))
  have u := ENNReal.tendsto_ofReal t
  rw [ENNReal.ofReal_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds u (Eventually.of_forall fun _ => bot_le)
    (((b.tendsto_radius i).eventually (eventually_ge_atTop (C * b.u i))).mono (fun j => h (i,j)))

lemma error_repeat {f : I → ℝ≥0∞} (hf : b.error.Small (fun z => f z.1)) (i : I) :
    f i = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (b.error_tendsto hf i)

end Budget

variable {R : Type*} [Ring R] {L : Plot R} (b : Budget I) {S : I → Subring R}

/-- Repetition, before the quotient. -/
abbrev VP.expand :
    VP L b S ⥤ VP L b.bump (fun z => S z.1) :=
  VP.reparam Prod.fst b.le_bump

namespace Rank

variable (r : Rank R)

/-- Repetition to the small-error category (at decay rate). -/
@[instance_reducible]
def echo : VP L b S ⥤ r.Near b.error L b.bump (fun z => S z.1) :=
  { VP.expand (L := L) (S := S) b ⋙ r.Q b.error with
    obj := fun X => (r.Q b.error).obj ((VP.expand b).obj X) }

lemma echo_map {X Y : VP L b S} (f : X ⟶ Y) :
    (r.echo b).map f = (r.Q b.error).map ((VP.expand b).map f) := rfl

instance : (echo (L := L) (S := S) b r).Additive where map_add := rfl

instance : (echo (L := L) (S := S) b r).Faithful where
  map_injective {X Y f g} h := by
    rw [← sub_eq_zero] at h ⊢
    rw [← CategoryTheory.Functor.map_sub, echo_map, map_eq_zero_iff] at h
    apply (r.vp_eq_zero_iff _).mp
    intro i
    have e := b.error_repeat (f := fun i => ENNReal.ofReal (r.vp (f-g) i)) h i
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp e) (r.raw_nonneg _)

end Rank
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
