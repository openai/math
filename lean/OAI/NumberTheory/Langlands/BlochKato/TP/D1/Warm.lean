module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Drop
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Warm and tepid widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

open DC Function

section
variable {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z} {i : ℤ}

lemma epi_short (h : DC.Short f g) (v : X.Van (i+1)) :
    Surjective (g.H i) :=
  DC.surj_of_van (h.exact_H_δ _ _ rfl) v

lemma mono_short (h : DC.Short f g) (v : X.Van i) :
    Injective (g.H i) :=
  DC.inj_of_van (h.exact_H _) v

lemma upper_short (h : DC.Short f g) (x : X.AtMost i) (y : Y.AtMost i) :
    Z.AtMost i :=
  fun j k => h.van_right _ (y _ k) (x _ (by omega))

end

namespace Woven

variable (w : Woven q c A)
include w

lemma upper₀ (I : Finset ℕ) (h : (q.bed c).Hot (I : Set ℕ)ᶜ d) :
    (A.slot ∅ d).AtMost I.card :=
  w.boost.upper (l:=.nil) trivial I (by simp) (by simpa)

lemma lower₀ (I : Finset ℕ) (h : (q.bed c).Cold I d) :
    (A.slot ∅ d).AtLeast I.card :=
  w.boost.lower (l:=.nil) trivial I (by simp) h

lemma wide_pure (h : (q.bed c).Hot Set.univ d) :
    (A.slot ∅ d).Pure 0 :=
  w.pos.slot ∅ d |>.pure (by simpa using w.upper₀ ∅ (d:=d) (by simpa))

end Woven

structure Off (A : Fabric R (Paint K)) (J L : Set (Paint K)) (d : Paint K) (i : ℤ) :
    Prop where
  sub : J ⊆ L
  upper : (A.slot L d).AtMost i
  epi : Surjective ((A.res sub d).H i)

variable {J L N : Set (Paint K)} {i : ℤ}

lemma Off.refl (h : (A.slot J d).AtMost i) : Off A J J d i := by
  refine ⟨le_rfl,h,?_⟩
  rw [show A.res (K:=J) le_rfl d = DC.id _ from by
    ext a; exact (A.to_res le_rfl d).map_self a, DC.id_H]
  exact fun a => ⟨a,rfl⟩

lemma Off.trans (h : Off A J L d i) (k : Off A L N d i) : Off A J N d i := by
  refine ⟨h.sub.trans k.sub,k.upper,?_⟩
  have t : (A.res k.sub d).comp (A.res h.sub d) = A.res (h.sub.trans k.sub) d := by
    ext a
    exact (A.to_res h.sub d).map_trans (A.to_res k.sub d) a
  rw [← t, Hom.comp_H]
  exact k.epi.comp h.epi

lemma Off.insert {m} (h : A.Monic J m)
    (now : (A.slot J d).AtMost i) (before : (A.slot J (d-m)).AtMost i) :
    Off A J (insert m J) d i :=
  ⟨Set.subset_insert .., upper_short (h.short d) before now,
    epi_short (h.short d) (before _ (by omega))⟩

namespace Boom

lemma overlay
    (monic : ∀ a ∈ b.cuts x, A.Monic J a)
    (f : ∀ e ∈ corners (b.cuts x) d, (A.slot J e).AtMost i) :
    Off A J (b.cuts x ∪ J) d i := by
  cases b with
  | nil => simpa using Off.refl (f d (mem_corners_self ..))
  | edge z B =>
    rw [cuts_edge,Set.singleton_union]
    exact .insert (monic _ (Set.mem_singleton _))
      (f d (mem_corners_self ..))
      (f _ (mem_one.mpr (.inr rfl)))

end Boom

namespace Woven

variable (w : Woven q c A)
include w

lemma boom_heat (h : b.Legal q x) (r : d.2 = 0) (I : Finset ℕ)
    (room : ∀ i ∉ I, c i + b.fee x i ≤ q.w d i) :
    Off A ∅ (b.cuts x) d I.card := by
  rw [← Set.union_empty (b.cuts x)]
  refine Boom.overlay (fun _ ha => w.reg h.tree.forest ha (Set.empty_subset _) (Set.notMem_empty _))
    (fun e he => w.upper₀ I (h.hot_rect r room he))

lemma boom_chill (h : b.Legal q x) (hy : y ∉ b.axes x) (r : d.2 = 0)
    (cold : q.w d y ≤ - c y) : (A.slot (b.cuts x) d).AtLeast 1 := by
  simpa using h.tree.lower w.boost w.ok (.unary r) {y} (by simpa) (by simpa)

lemma boom_tepid (h : b.Legal q x) (hy : y ∉ b.axes x) (r : d.2 = 0)
    (cold : q.w d y ≤ - c y)
    (room : ∀ i ≠ y, c i + b.fee x i ≤ q.w d i) :
    (A.slot (b.cuts x) d).Pure 1 ∧ Off A ∅ (b.cuts x) d 1 := by
  have u : Off A ∅ (b.cuts x) d 1 := by
    simpa using w.boom_heat h r {y} (by simpa)
  exact ⟨pure_iff.mpr ⟨w.boom_chill h hy r cold,u.upper⟩,u⟩

lemma boom_high (h : b.Legal q x) (r : d.2 = 0)
    (room : ∀ i, c i + b.fee x i ≤ q.w d i) :
    (A.slot (b.cuts x) d).Pure 0 := by
  apply (w.pos.slot _ _).pure
  simpa using (w.boom_heat h r ∅ (by simpa)).upper

lemma boom_null (h : b.Legal q x) (hy : y ∉ b.axes x) (r : d.2 = 0)
    (cold : q.w d y ≤ - c y)
    (room : ∀ i, c i + b.fee x i ≤ q.w d i) (i : ℤ) :
    (A.slot (b.cuts x) d).Van i := by
  rcases eq_or_ne i 0 with rfl|e
  · exact w.boom_chill h hy r cold _ (by decide)
  · exact w.boom_high h r room _ e

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
