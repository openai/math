module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Codimensions and transport in the atlas

Some useful inequalities on subobjects in length categories.
In particular: if codims add on intersection, the same holds
for any enlargement of those cuts.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Slot

open P2 P2.Count P2.Primary Model


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

@[simp] lemma codim_top : codim (⊤ : Subobject X) = 0 := by
  simp [codim, size_top]

@[simp] lemma codim_bot : codim (⊥ : Subobject X) = len X := by simp [codim]

lemma codim_anti : Antitone (codim (X := X)) :=
  fun _ _ h => sub_le_sub_left (size_mono h) _

lemma codim_nonneg (U : Subobject X) : 0 ≤ codim U := (codim_top (X:=X)).ge.trans (codim_anti le_top)

lemma codim_le_len (U : Subobject X) : codim U ≤ len X := (codim_anti bot_le).trans codim_bot.le

lemma eq_of_codim {U V : Subobject X} (h : U ≤ V) (hr : codim U ≤ codim V) :
    U = V := eq_of_le_of_size_le h (by unfold codim at hr; linarith only [hr])

@[simp] lemma codim_eq_zero {U : Subobject X} : codim U = 0 ↔ U = ⊤ :=
  ⟨fun h => eq_of_codim le_top (by simp [h]), fun h => h ▸ codim_top⟩

lemma codim_mod (U V : Subobject X) :
    codim (U ⊓ V) + codim (U ⊔ V) = codim U + codim V := by
  unfold codim; linarith only [size_inf_add_size_sup U V]

lemma codim_inf_le (U V : Subobject X) : codim (U ⊓ V) ≤ codim U + codim V := by
  rw [← codim_mod]; exact le_add_of_nonneg_right (codim_nonneg _)

lemma codim_eq_dirDist (U : Subobject X) : codim U = dirDist ⊤ U := by
  simp [codim, dirDist, size_top]

lemma dirDist_of_le {U V : Subobject X} (h : U ≤ V) :
    dirDist V U = codim U - codim V := by
  rw [dirDist, inf_of_le_right h]; unfold codim; ring

lemma dirDist_eq_codim_sub (U V : Subobject X) :
    dirDist V U = codim U - codim (V ⊔ U) := by
  rw [dirDist_eq_size_sup_sub]; unfold codim; ring

lemma codim_pull_add (f : X ⟶ Y) (V : Subobject Y) :
    codim (V.pull f) + codim (Subobject.push f ⊤ ⊔ V) = codim V := by
  rw [codim_eq_dirDist, ← dirDist_push, dirDist_eq_codim_sub, sub_add_cancel]

lemma codim_pull_le (f : X ⟶ Y) (V : Subobject Y) :
    codim (V.pull f) ≤ codim V := by
  linarith only [codim_pull_add f V, codim_nonneg (Subobject.push f ⊤ ⊔ V)]

lemma pull_delta (f : X ⟶ Y) {U V : Subobject Y} (h : U ≤ V) :
    codim (U.pull f) - codim (V.pull f) ≤ codim U - codim V := by
  rw [← dirDist_of_le h, ← dirDist_of_le (Subobject.pull_mono f h)]
  exact dirDist_pull_le ..

section
variable [Length.Complete C] {ι : Type*}

lemma dirDist_biInf (s : Finset ι) (f g : ι → Subobject X) :
    dirDist (⨅ i ∈ s, f i) (⨅ i ∈ s, g i) ≤ ∑ i ∈ s, dirDist (f i) (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dirDist]
  | @insert i s hs ih =>
    rw [Finset.iInf_insert, Finset.iInf_insert, Finset.sum_insert hs]
    exact (dirDist_triangle _ (g i ⊓ _) _).trans <| add_le_add
      (dirDist_inf_right_le ..) ((dirDist_inf_left_le ..).trans ih)

lemma dirDist_biInf_right (s : Finset ι) (U : Subobject X) (g : ι → Subobject X) :
    dirDist U (⨅ i ∈ s, g i) ≤ ∑ i ∈ s, dirDist U (g i) :=
  (dirDist_mono (le_iInf₂ fun _ _ => (le_refl U)) le_rfl).trans
    (dirDist_biInf s (fun _ => U) g)

lemma codim_biInf_le (s : Finset ι) (g : ι → Subobject X) :
    codim (⨅ i ∈ s, g i) ≤ ∑ i ∈ s, codim (g i) := by
  simp_rw [codim_eq_dirDist]
  exact dirDist_biInf_right ..

lemma codim_biInf_delta (s : Finset ι) {f g : ι → Subobject X} (h : ∀ i ∈ s, f i ≤ g i) :
    codim (⨅ i ∈ s, f i) - codim (⨅ i ∈ s, g i) ≤
      ∑ i ∈ s, (codim (f i) - codim (g i)) := by
  rw [← dirDist_of_le (iInf₂_mono h)]
  exact (dirDist_biInf ..).trans_eq <| Finset.sum_congr rfl fun i hi => dirDist_of_le (h i hi)

lemma codim_biInf_enlarge {s : Finset ι} {f g : ι → Subobject X}
    (hr : codim (⨅ i ∈ s, f i) = ∑ i ∈ s, codim (f i)) (h : ∀ i ∈ s, f i ≤ g i) :
    codim (⨅ i ∈ s, g i) = ∑ i ∈ s, codim (g i) := by
  refine le_antisymm (codim_biInf_le ..) ?_
  have H := codim_biInf_delta s h
  rw [hr, Finset.sum_sub_distrib] at H
  linarith only [H]

lemma codim_iInf_le [Fintype ι] (g : ι → Subobject X) :
    codim (⨅ i, g i) ≤ ∑ i, codim (g i) := by
  simpa using codim_biInf_le Finset.univ g

lemma codim_iInf_enlarge [Fintype ι] {f g : ι → Subobject X}
    (hr : codim (⨅ i, f i) = ∑ i, codim (f i)) (h : ∀ i, f i ≤ g i) :
    codim (⨅ i, g i) = ∑ i, codim (g i) := by
  simpa using codim_biInf_enlarge (s := Finset.univ) (by simpa using hr)
    (fun i _ => h i)
end

end BSD.H.Slot

namespace BSD.H2

open P2 P2.Count P2.Primary SharedCat H.Slot
open _root_.CategoryTheory CategoryTheory Limits

namespace Cabinet

variable {σ : Scale} (C : Cabinet (CountCat σ))

/-- Split-exact source: exactness is automatic. -/
theorem exact : PreservesFiniteLimits C.inc ∧ PreservesFiniteColimits C.inc := by
  refine (C.inc.exact_tfae.out 1 4).mp (fun S hS => ?_)
  obtain ⟨r, hr⟩ := CountCat.split S.f
  have := hS.mono_f
  have h : S.f ≫ r = 𝟙 _ := by
    rw [← cancel_mono S.f, Category.assoc, hr, Category.id_comp]
  exact ((ShortComplex.Splitting.ofExactOfRetraction S hS.exact r h hS.epi_g).map
    C.inc).shortExact

instance : PreservesFiniteLimits C.inc := C.exact.1
instance : PreservesFiniteColimits C.inc := C.exact.2

end Cabinet

namespace Atlas

variable {σ : Scale} {V : Type*} {wt : V → ℝ}
  (A : Atlas (CountCat σ) wt) (v : V) {D : ℝ} {X Y : CountCat σ}

lemma codim_red (hD : 0 ≤ D) (U : A.gen.Cut X) :
    codim (A.red v D U) = D * codim U := by
  rw [codim, codim, A.len_loc v hD, A.size_red v hD, mul_sub]

lemma red_push_mono (hD : 0 ≤ D) (f : X ⟶ Y) [Mono f] (U : A.gen.Cut X) :
    A.red v D (A.gen.push f U) = (A.loc v D).push f (A.red v D U) := by
  symm
  refine eq_of_le_of_size_eq (A.push_le_red v hD ..) ?_
  simp only [Cabinet.push, A.size_red v hD, size_push_of_mono]

lemma red_fmap (hD : 0 ≤ D) (U : Subobject X) :
    A.red v D (U.fmap A.gen.inc) = U.fmap (A.loc v D).inc := by
  simp only [Subobject.fmap, ← Subobject.push_top]
  exact (A.red_push_mono v hD ..).trans (by rw [A.red_top v hD])

lemma ht_fmap (U : Subobject X) : A.ht (U.fmap A.gen.inc) = 0 := by
  rw [Subobject.fmap, ← Subobject.push_top]
  exact le_antisymm ((A.ht_push_le U.arrow ⊤).trans (A.ht_top _).le) zero_le

variable {ι : Type*}

lemma red_biInf (hD : 0 ≤ D) (I : Finset ι) (U : ι → A.gen.Cut X)
    (h : codim (⨅ i ∈ I, A.red v D (U i)) = ∑ i ∈ I, codim (A.red v D (U i))) :
    A.red v D (⨅ i ∈ I, U i) = ⨅ i ∈ I, A.red v D (U i) := by
  refine eq_of_codim (le_iInf₂ fun i hi => A.red_mono v hD <| iInf₂_le i hi) ?_
  rw [h]
  simp only [A.codim_red v hD, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (codim_biInf_le ..) hD

lemma red_iInf [Fintype ι] (hD : 0 ≤ D) (U : ι → A.gen.Cut X)
    (h : codim (⨅ i, A.red v D (U i)) = ∑ i, codim (A.red v D (U i))) :
    A.red v D (⨅ i, U i) = ⨅ i, A.red v D (U i) := by
  simpa using A.red_biInf v hD Finset.univ U (by simpa using h)

lemma red_pull_of_full (hD : 0 ≤ D) (f : X ⟶ Y) (B : A.gen.Cut Y)
    (h : codim ((A.loc v D).pull f (A.red v D B)) = codim (A.red v D B)) :
    A.red v D (A.gen.pull f B) = (A.loc v D).pull f (A.red v D B) := by
  refine eq_of_codim (A.red_le_pull v hD f B) ?_
  rw [h, A.codim_red v hD, A.codim_red v hD]
  exact mul_le_mul_of_nonneg_left (codim_pull_le ..) hD

end Atlas
end BSD.H2

namespace BSD.H.Slot

open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

lemma full_enlarge (f : X ⟶ Y) {U V : Subobject Y} (h : U ≤ V)
    (hU : codim (U.pull f) = codim U) :
    codim (V.pull f) = codim V :=
  le_antisymm (codim_pull_le ..) (by linarith only [hU, pull_delta f h])

end BSD.H.Slot

namespace BSD.H.Slot

open P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F}

lemma band_within (B : FreqBox) (p : Nat.Primes) :
    B.band ⊆ Set.Ico B.x (B.x + logPeriod p) :=
  Set.Ico_subset_Ico le_rfl <| by linarith [B.len_le, lt_logPeriod p]

lemma active_width_nonneg {B : FreqBox} {p : Nat.Primes} {u} (h : B.Active p u) : 0 ≤ u :=
  le_trans (mul_nonneg B.pos.le (logPeriod_pos p).le) h

lemma Pane.codim_eval (P : Pane A) (v) {D} (hD : 0 ≤ D)
    (c) {u} (B : FreqBox) (h : B.Active v.p u) (s) :
    codim (P.eval v D c u B s) = D * (s.units c * B.μ) := by
  have H := P.joint v hD c (active_width_nonneg h) ({()} : Finset Unit)
    (fun _ => B) (fun _ => s) ⟨⟨_, fun _ _ => band_within ..⟩, by simp⟩ (fun _ _ => h)
  simpa using H

lemma Pane.joint_univ (P : Pane A) (v) {D} (hD : 0 ≤ D) (c) {u} (hu : 0 ≤ u)
    {ι : Type} [Fintype ι] (B : ι → FreqBox) (s : ι → Shade F)
    (sep : Independent v.p Finset.univ B s) (act : ∀ i, (B i).Active v.p u) :
    codim (⨅ i, P.eval v D c u (B i) (s i)) =
      ∑ i, codim (P.eval v D c u (B i) (s i)) := by
  simp_rw [fun i => P.codim_eval v hD c _ (act i) (s i), ← Finset.mul_sum]
  simpa using P.joint v hD c hu _ B s sep (fun i _ => act i)

end BSD.H.Slot

end OAI.NumberTheory.BirchSwinnertonDyer
