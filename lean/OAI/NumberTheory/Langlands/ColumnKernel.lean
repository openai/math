module

public import OAI.NumberTheory.Langlands.AF.Columns
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Presenting columns as kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

variable [Abel C] [Abel D]
  {X Y : C} {X' Y' : D}
  {a : IsoA (F X) X'} {b : IsoA (F Y) Y'}

theorem colVia_ker_desc (he : F.Exact) {f : I → Mor X Y} {g : I → Mor X' Y'}
    (h : ∀ i, F.Carries a b (f i) (g i)) :
    F.colVia a (bipro.desc f).ker = (bipro.desc g).ker :=
  (F.carries_bipro_desc (fun _ => a) b h).subVia_ker he

theorem colVia_range_lift (he : F.Exact) {f : I → Mor X Y} {g : I → Mor X' Y'}
    (h : ∀ i, F.Carries a b (f i) (g i)) :
    F.colVia b (bipro.lift f).range = (bipro.lift g).range :=
  (F.carries_bipro_lift (fun _ => b) a h).subVia_range he

theorem columns_ker_desc (he : F.Exact) (f : I → Mor X Y) :
    F.columns (bipro.desc f).ker = (bipro.desc (fun i => F.map (f i))).ker := by
  rw [← F.colVia_refl]
  exact F.colVia_ker_desc he (fun i => F.carries_map (f i))

theorem columns_range_lift (he : F.Exact) (f : I → Mor X Y) :
    F.columns (bipro.lift f).range = (bipro.lift (fun i => F.map (f i))).range := by
  rw [← F.colVia_refl]
  exact F.colVia_range_lift he (fun i => F.carries_map (f i))

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] {I : Type*} [Finite I] {X Y Z : C}

theorem exists_ker_desc (p : Sb (copies I X)) :
    ∃ (Y : C) (f : I → Mor X Y), p = (bipro.desc f).ker :=
  ⟨p.quot, fun i => bipro.incl (fun _ => X) i ≫ₐ p.proj, by rw [← bipro.desc_seq]; simp⟩

theorem exists_range_lift (p : Sb (copies I X)) :
    ∃ (Y : C) (f : I → Mor Y X), p = (bipro.lift f).range :=
  ⟨p.obj, fun i => p.incl ≫ₐ bipro.proj _ i, by rw [← bipro.seq_lift]; simp⟩

theorem ker_desc_post (f : I → Mor X Y) {g : Mor Y Z} (hg : g.Monic) :
    (bipro.desc (fun i => f i ≫ₐ g)).ker = (bipro.desc f).ker := by
  rw [← bipro.desc_seq, Mor.ker_seq, hg.ker, Mor.pull_bot]

theorem pull_ker_desc (f : Mor X Y) (g : I → Mor Y Z) :
    (bipro.map (fun _ : I => f)).pull (bipro.desc g).ker =
      (bipro.desc (fun i => f ≫ₐ g i)).ker := by
  rw [← Mor.ker_seq, bipro.map_desc]

end OAI.NumberTheory.Langlands.Sb
