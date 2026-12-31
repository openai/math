module

public import OAI.NumberTheory.Langlands.ColumnKernel
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Columns via frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

variable [Abel C] [Abel D] [Abel E]
  {X Y : C} {X' Y' : D}
  (a : IsoA (F X) X') (b : IsoA (F Y) Y')

theorem colVia_eq (p : Sb (copies I X)) :
    F.colVia a p = (bipro.map (fun _ => a.hom)).push (F.columns p) := by
  rw [colVia, biproFrame, subVia, columns, subVia, IsoA.trans_hom, Mor.seq_push]
  rfl

theorem colVia_eq_iff (p : Sb (copies I X)) (q : Sb (copies I X')) :
    F.colVia a p = q ↔ F.columns p = (bipro.map (fun _ => a.hom)).pull q := by
  let e := bipro.iso (fun _ : I => a)
  rw [colVia_eq]
  change e.hom.push _ = _ ↔ _ = e.hom.pull _
  exact ⟨fun h => by rw [← h, e.hom_monic.pull_push], fun h => by rw [h, e.hom_epic.push_pull]⟩

variable {F a b} {f : Mor X Y} {g : Mor X' Y'}

theorem Carries.colVia_push (h : F.Carries a b f g) (he : F.Exact)
    (p : Sb (copies I X)) :
    F.colVia b ((bipro.map (fun _ => f)).push p) =
      (bipro.map (fun _ => g)).push (F.colVia a p) :=
  (F.carries_bipro_map (fun _ : I => a) (fun _ => b) (fun _ => h)).subVia_push he _

theorem Carries.colVia_pull (h : F.Carries a b f g) (he : F.Exact)
    (p : Sb (copies I Y)) :
    F.colVia a ((bipro.map (fun _ => f)).pull p) =
      (bipro.map (fun _ => g)).pull (F.colVia b p) :=
  (F.carries_bipro_map (fun _ : I => a) (fun _ => b) (fun _ => h)).subVia_pull he _


omit [Abel C] [Abel D] [Abel E] in
theorem Carries.through (h : F.Carries a b f g)
    {G : AF D E} {X'' Y'' : E} {a' : IsoA (G X') X''} {b' : IsoA (G Y') Y''} {k : Mor X'' Y''}
    (h' : G.Carries a' b' g k) :
    (F.seq G).Carries ((G.iso a).trans a') ((G.iso b).trans b') f k := by
  change G.map (F.map f) ≫ₐ G.map b.hom ≫ₐ b'.hom = (G.map a.hom ≫ₐ a'.hom) ≫ₐ k
  rw [← Mor.seq_assoc, ← G.map_seq, h.comm, G.map_seq, Mor.seq_assoc, h'.comm, Mor.seq_assoc]

variable (F a)

theorem colVia_seq {G : AF D E} {X'' : E} (hf : F.Exact) (hg : G.Exact)
    (a' : IsoA (G X') X'') (p : Sb (copies I X)) :
    (F.seq G).colVia ((G.iso a).trans a') p = G.colVia a' (F.colVia a p) := by
  obtain ⟨Y, f, rfl⟩ := p.exists_ker_desc
  have c (i) := F.carries a (.refl _) (f i)
  have d (i) := G.carries a' (.refl _) (a.inv ≫ₐ F.map (f i) ≫ₐ (IsoA.refl _).hom)
  rw [F.colVia_ker_desc hf c, G.colVia_ker_desc hg d]
  exact (F.seq G).colVia_ker_desc (fun _ _ _ _ _ h => hg (hf h))
    (fun i => (c i).through (d i))

end OAI.NumberTheory.Langlands.AF
