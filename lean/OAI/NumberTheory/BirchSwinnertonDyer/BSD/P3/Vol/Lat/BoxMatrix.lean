module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxRapid


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable [P.Saturated] {I : Type*} {u : I → ℝ} {J : I → Type} {G : Grading u J}

namespace GoodBox

section

variable {X : I → Lat P} {Z : ∀ i, J i → Lat P} (hz : GoodBox G Z)

theorem exists_lift (F : ∀ i j, X i ⟶ Z i j)
    (hf : Tame G.cost (fun p ↦ F p.1 p.2)) :
    ∃ f : ∀ i, X i ⟶ hz.box i, Tame u f ∧ ∀ i j, f i ≫ hz.π i j = F i j := by
  exact hz.exists_lift_aux F hf

theorem exists_desc (F : ∀ i j, Z i j ⟶ X i)
    (hf : Tame G.cost (fun p ↦ F p.1 p.2)) :
    ∃ f : ∀ i, hz.box i ⟶ X i, Tame u f ∧ ∀ i j, hz.ι i j ≫ f i = F i j := by
  exact hz.exists_desc_aux F hf

theorem tame_box_iff {f : ∀ i, X i ⟶ hz.box i} :
    Tame u f ↔ Tame G.cost (fun p ↦ f p.1 ≫ hz.π p.1 p.2) := by
  refine ⟨fun hf ↦ ((hf.reindex Sigma.fst).mono G.cost_base).comp hz.tame_π, fun h ↦ ?_⟩
  obtain ⟨g,hg,he⟩ := hz.exists_lift (fun i j ↦ f i ≫ hz.π i j) h
  exact hg.congr fun i ↦ boxπ_ext (he i)

theorem tame_box_base_iff {f : ∀ i, X i ⟶ hz.box i} :
    Tame u f ↔ Tame (fun p : Sigma J ↦ u p.1) (fun p ↦ f p.1 ≫ hz.π p.1 p.2) :=
  ⟨fun h ↦ (h.reindex Sigma.fst).comp hz.tame_π,
    fun h ↦ hz.tame_box_iff.mpr (h.mono G.cost_base)⟩

theorem tame_box_iff' {f : ∀ i, hz.box i ⟶ X i} :
    Tame u f ↔ Tame G.cost (fun p ↦ hz.ι p.1 p.2 ≫ f p.1) := by
  refine ⟨fun hf ↦ hz.tame_ι.comp ((hf.reindex Sigma.fst).mono G.cost_base), fun h ↦ ?_⟩
  obtain ⟨g,hg,he⟩ := hz.exists_desc (fun i j ↦ hz.ι i j ≫ f i) h
  exact hg.congr fun i ↦ boxι_ext (he i)

theorem tame_box_base_iff' {f : ∀ i, hz.box i ⟶ X i} :
    Tame u f ↔ Tame (fun p : Sigma J ↦ u p.1) (fun p ↦ hz.ι p.1 p.2 ≫ f p.1) :=
  ⟨fun h ↦ hz.tame_ι.comp (h.reindex Sigma.fst),
    fun h ↦ hz.tame_box_iff'.mpr (h.mono G.cost_base)⟩

end

variable {K : I → Type} {H : Grading u K}
  {X : ∀ i, J i → Lat P} {Y : ∀ i, K i → Lat P}
  (hx : GoodBox G X) (hy : GoodBox H Y)

/-- Tame matrices. Entries are indexed by source then target. -/
theorem exists_matrix (M : ∀ i j k, X i j ⟶ Y i k)
    (h : Tame (fun p : Σ i, J i × K i ↦ |u p.1| + G.deg p.1 p.2.1 + H.deg p.1 p.2.2)
      (fun p ↦ M p.1 p.2.1 p.2.2)) :
    ∃ f : ∀ i, hx.box i ⟶ hy.box i,
      Tame u f ∧ ∀ i j k, hx.ι i j ≫ f i ≫ hy.π i k = M i j k := by
  let H' := (H.reindex Sigma.fst).mono G.cost_base
  have hy' : GoodBox H' _ := (hy.reindex Sigma.fst).mono G.cost_base
  let r (p : Σ q : Sigma J, K q.1) : Σ i, J i × K i := ⟨p.1.1,p.1.2,p.2⟩
  have h' : Tame H'.cost (fun p ↦ M p.1.1 p.1.2 p.2) :=
    (h.reindex r).mono ((Poly.refl _).of_le fun p ↦ by
      rw [Grading.cost, abs_of_nonneg (G.cost_nonneg _)]
      exact le_rfl)
  obtain ⟨a,ha,ea⟩ := hy'.exists_lift (fun p ↦ M p.1 p.2) h'
  obtain ⟨f,hf,ef⟩ := hx.exists_desc (X := hy.box) (fun i j ↦ a ⟨i,j⟩) ha
  exact ⟨f,hf,fun i j k ↦ by rw [← Category.assoc, ef]; exact ea ⟨i,j⟩ k⟩

theorem base_of_tame {f : ∀ i, hx.box i ⟶ hy.box i} (hf : Tame u f) :
    Tame (fun p : Σ i, J i × K i ↦ u p.1)
      (fun p ↦ hx.ι p.1 p.2.1 ≫ f p.1 ≫ hy.π p.1 p.2.2) :=
  (tame_boxι _ _ _).comp ((hf.reindex Sigma.fst).comp (tame_boxπ _ _ _))

private theorem base_poly (G : Grading u J) (H : Grading u K) :
    Poly (fun p : Σ i, J i × K i ↦ |u p.1| + G.deg p.1 p.2.1 + H.deg p.1 p.2.2)
      (fun p ↦ u p.1) :=
  (Poly.refl _).of_le' fun _ ↦
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem tame_box_box_iff {f : ∀ i, hx.box i ⟶ hy.box i} :
    Tame u f ↔
    Tame (fun p : Σ i, J i × K i ↦ |u p.1| + G.deg p.1 p.2.1 + H.deg p.1 p.2.2)
      (fun p ↦ hx.ι p.1 p.2.1 ≫ f p.1 ≫ hy.π p.1 p.2.2) := by
  refine ⟨fun h ↦ (hx.base_of_tame hy h).mono (base_poly ..), fun h ↦ ?_⟩
  obtain ⟨g,hg,e⟩ := hx.exists_matrix hy (fun i j k ↦ hx.ι i j ≫ f i ≫ hy.π i k) h
  exact hg.congr fun i ↦ boxπ_ext fun k ↦ boxι_ext fun j ↦ e i j k

theorem tame_box_box_base_iff {f : ∀ i, hx.box i ⟶ hy.box i} :
    Tame u f ↔
    Tame (fun p : Σ i, J i × K i ↦ u p.1)
      (fun p ↦ hx.ι p.1 p.2.1 ≫ f p.1 ≫ hy.π p.1 p.2.2) :=
  ⟨hx.base_of_tame hy, fun h ↦ (hx.tame_box_box_iff hy).mpr (h.mono (base_poly ..))⟩

theorem exists_matrix_base (M : ∀ i j k, X i j ⟶ Y i k)
    (h : Tame (fun p : Σ i, J i × K i ↦ u p.1) (fun p ↦ M p.1 p.2.1 p.2.2)) :
    ∃ f : ∀ i, hx.box i ⟶ hy.box i,
      Tame u f ∧ ∀ i j k, hx.ι i j ≫ f i ≫ hy.π i k = M i j k :=
  hx.exists_matrix hy M (h.mono (base_poly ..))

end GoodBox

section

variable {A : Type} {Z : A → Lat P} {X : Lat P} (hz : HasBox Z)

theorem isTame_box_iff (f : X ⟶ box Z hz) :
    f.IsTame ↔ Tame (fun _ ↦ 0) (fun j ↦ f ≫ boxπ Z hz j) := by
  have e := hz.choose_spec.tame_box_base_iff (f := fun _ ↦ f)
  exact e.trans ⟨fun h ↦ h.reindex (fun j : A ↦ ⟨(),j⟩),
    fun h ↦ h.reindex (fun p : Σ _ : Unit, A ↦ p.2)⟩

variable (F : ∀ j, X ⟶ Z j) (hf : Tame (fun _ ↦ 0) F)

include hf in
theorem HasBox.exists_lift :
    ∃ f : X ⟶ box Z hz, ∀ j, f ≫ boxπ Z hz j = F j := by
  obtain ⟨f,-,he⟩ := hz.choose_spec.exists_lift (X := fun _ ↦ X) (fun _ ↦ F)
    ((hf.reindex Sigma.snd).mono hz.choose.cost_base)
  exact ⟨f (), he ()⟩

def liftBox (_hf : Tame (fun _ ↦ 0) F) : X ⟶ box Z hz :=
  (hz.exists_lift F _hf).choose

@[reassoc (attr := simp)] theorem liftBox_π (j : A) :
    liftBox hz F hf ≫ boxπ Z hz j = F j :=
  (hz.exists_lift F hf).choose_spec j

@[simp] theorem isTame_liftBox : (liftBox hz F hf).IsTame := by
  rw [isTame_box_iff]; simpa

@[simp] theorem integral_liftBox : (liftBox hz F hf).Integral ↔ ∀ j, (F j).Integral := by
  rw [integral_box_iff]; simp

end

section

variable {A : Type} {Z : A → Lat P} {X : Lat P} (hz : HasBox Z)

theorem isTame_box_iff' (f : box Z hz ⟶ X) :
    f.IsTame ↔ Tame (fun _ ↦ 0) (fun j ↦ boxι Z hz j ≫ f) := by
  have e := hz.choose_spec.tame_box_base_iff' (f := fun _ ↦ f)
  exact e.trans ⟨fun h ↦ h.reindex (fun j : A ↦ ⟨(),j⟩),
    fun h ↦ h.reindex (fun p : Σ _ : Unit, A ↦ p.2)⟩

variable (F : ∀ j, Z j ⟶ X) (hf : Tame (fun _ ↦ 0) F)

include hf in
theorem HasBox.exists_desc :
    ∃ f : box Z hz ⟶ X, ∀ j, boxι Z hz j ≫ f = F j := by
  obtain ⟨f,-,he⟩ := hz.choose_spec.exists_desc (X := fun _ ↦ X) (fun _ ↦ F)
    ((hf.reindex Sigma.snd).mono hz.choose.cost_base)
  exact ⟨f (), he ()⟩

def descBox (_hf : Tame (fun _ ↦ 0) F) : box Z hz ⟶ X :=
  (hz.exists_desc F _hf).choose

@[reassoc (attr := simp)] theorem ι_descBox (j : A) :
    boxι Z hz j ≫ descBox hz F hf = F j :=
  (hz.exists_desc F hf).choose_spec j

@[simp] theorem isTame_descBox : (descBox hz F hf).IsTame := by
  rw [isTame_box_iff']; simpa

@[simp] theorem integral_descBox : (descBox hz F hf).Integral ↔ ∀ j, (F j).Integral := by
  rw [integral_box_iff']; simp

end

section

variable {A B : Type} {X : A → Lat P} {Y : B → Lat P}
  (hx : HasBox X) (hy : HasBox Y)

theorem box_matrix_ext {f g : box X hx ⟶ box Y hy}
    (e : ∀ j k, boxι X hx j ≫ f ≫ boxπ Y hy k = boxι X hx j ≫ g ≫ boxπ Y hy k) :
    f = g :=
  boxπ_ext fun k ↦ boxι_ext fun j ↦ e j k

theorem isTame_box_box_iff (f : box X hx ⟶ box Y hy) :
    f.IsTame ↔ Tame (fun _ : A × B ↦ 0)
      (fun p ↦ boxι X hx p.1 ≫ f ≫ boxπ Y hy p.2) := by
  have e := hx.choose_spec.tame_box_box_base_iff hy.choose_spec (f := fun _ ↦ f)
  exact e.trans ⟨fun h ↦ h.reindex (fun p : A × B ↦ ⟨(),p⟩),
    fun h ↦ h.reindex (fun p : Σ _ : Unit, A × B ↦ p.2)⟩

variable (M : ∀ j k, X j ⟶ Y k)
  (h : Tame (fun _ : A × B ↦ 0) (fun p ↦ M p.1 p.2))

include h in
theorem HasBox.exists_matrix :
    ∃ f : box X hx ⟶ box Y hy, ∀ j k, boxι X hx j ≫ f ≫ boxπ Y hy k = M j k := by
  obtain ⟨f,-,e⟩ := hx.choose_spec.exists_matrix_base hy.choose_spec
    (fun _ ↦ M) (h.reindex (fun p : Σ _ : Unit, A × B ↦ p.2))
  exact ⟨f (), e ()⟩

def matrixBox (_h : Tame (fun _ : A × B ↦ 0) (fun p ↦ M p.1 p.2)) :
    box X hx ⟶ box Y hy :=
  (hx.exists_matrix hy M _h).choose

@[reassoc (attr := simp)] theorem ι_matrixBox_π (j : A) (k : B) :
    boxι X hx j ≫ matrixBox hx hy M h ≫ boxπ Y hy k = M j k :=
  (hx.exists_matrix hy M h).choose_spec j k

@[simp] theorem isTame_matrixBox : (matrixBox hx hy M h).IsTame := by
  rw [isTame_box_box_iff]; simpa

@[simp] theorem integral_matrixBox :
    (matrixBox hx hy M h).Integral ↔ ∀ j k, (M j k).Integral := by
  rw [integral_box_box_iff]; simp

end

namespace GoodBox

section

variable {X : I → Lat P} {Z : ∀ i, J i → Lat P} (hz : GoodBox G Z)
  (F : ∀ i j, X i ⟶ Z i j)
  (hf : Tame G.cost (fun p ↦ F p.1 p.2))

include hz hf

theorem base_lift :
    Tame (fun p : Sigma J ↦ u p.1) (fun p ↦ F p.1 p.2) := by
  obtain ⟨f,h,e⟩ := hz.exists_lift F hf
  exact (hz.tame_box_base_iff.mp h).congr fun _ ↦ e _ _

theorem single_lift (i : I) : Tame (fun _ ↦ 0) (F i) :=
  ((hz.base_lift F hf).reindex (fun j : J i ↦ ⟨i,j⟩)).mono (Poly.const _ (u i))

abbrev lift (_hf : Tame G.cost (fun p ↦ F p.1 p.2)) (i : I) :
    X i ⟶ hz.box i :=
  liftBox (hz.single i) (F i) (hz.single_lift F _hf i)

theorem tame_lift : Tame u (hz.lift F hf) := by
  rw [hz.tame_box_iff]; simpa [lift]

end

section

variable {X : I → Lat P} {Z : ∀ i, J i → Lat P} (hz : GoodBox G Z)
  (F : ∀ i j, Z i j ⟶ X i)
  (hf : Tame G.cost (fun p ↦ F p.1 p.2))

include hz hf

theorem base_desc :
    Tame (fun p : Sigma J ↦ u p.1) (fun p ↦ F p.1 p.2) := by
  obtain ⟨f,h,e⟩ := hz.exists_desc F hf
  exact (hz.tame_box_base_iff'.mp h).congr fun _ ↦ e _ _

theorem single_desc (i : I) : Tame (fun _ ↦ 0) (F i) :=
  ((hz.base_desc F hf).reindex (fun j : J i ↦ ⟨i,j⟩)).mono (Poly.const _ (u i))

abbrev desc (_hf : Tame G.cost (fun p ↦ F p.1 p.2)) (i : I) :
    hz.box i ⟶ X i :=
  descBox (hz.single i) (F i) (hz.single_desc F _hf i)

theorem tame_desc : Tame u (hz.desc F hf) := by
  rw [hz.tame_box_iff']; simpa [desc]

end

variable {K : I → Type} {H : Grading u K}
  {X : ∀ i, J i → Lat P} {Y : ∀ i, K i → Lat P}
  (hx : GoodBox G X) (hy : GoodBox H Y)
  (M : ∀ i j k, X i j ⟶ Y i k)
  (h : Tame (fun p : Σ i, J i × K i ↦ |u p.1| + G.deg p.1 p.2.1 + H.deg p.1 p.2.2)
    (fun p ↦ M p.1 p.2.1 p.2.2))

include hx hy h

theorem base_matrix :
    Tame (fun p : Σ i, J i × K i ↦ u p.1) (fun p ↦ M p.1 p.2.1 p.2.2) := by
  obtain ⟨f,hf,e⟩ := hx.exists_matrix hy M h
  exact (hx.base_of_tame hy hf).congr fun _ ↦ e _ _ _

theorem single_matrix (i : I) :
    Tame (fun _ : J i × K i ↦ 0) (fun p ↦ M i p.1 p.2) :=
  ((hx.base_matrix hy M h).reindex (fun p : J i × K i ↦ ⟨i,p⟩)).mono (Poly.const _ (u i))

abbrev matrix
    (_h : Tame (fun p : Σ i, J i × K i ↦ |u p.1| + G.deg p.1 p.2.1 + H.deg p.1 p.2.2)
    (fun p ↦ M p.1 p.2.1 p.2.2)) (i : I) :
    hx.box i ⟶ hy.box i :=
  matrixBox (hx.single i) (hy.single i) (M i) (hx.single_matrix hy M _h i)

theorem tame_matrix : Tame u (hx.matrix hy M h) := by
  rw [hx.tame_box_box_iff hy]; simpa [matrix]

end GoodBox
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
