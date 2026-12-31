module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathDrop
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
open Studio DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {a d e : D}

abbrev enter (a : D) (K : Set D) : K ⊆ insert a K := Set.subset_insert _ _

theorem cut_bij (m : F.Monic K a) (i : ℤ)
    (h : ∀ j, (F.slot K (d-a)).Van j) :
    Bij (cut F (enter a K) i) d d := by
  have s := m.short d
  exact (cut_runs ..).bij ⟨inj_of_van (s.exact_H i) (h i),
    surj_of_van (s.exact_H_δ i (i+1) rfl) (h (i+1))⟩

theorem drop_runs (m : F.Monic K a) (d : D) (i : ℤ) :
    Runs (drop F K (insert a K) a i) d (d-a) ((m.short d).δ i (i+1) rfl) := by
  exact (drop_exact m.pierce (sub_add_cancel d a) i).congr ((m.pierce.sub_row d).delta_eq rfl)

theorem drop_bij (m : F.Monic K a) (i : ℤ)
    (h : ∀ j, (F.slot K d).Van j) (eq : d-a=e) :
    Bij (drop F K (insert a K) a i) d e := by
  have s := m.short d
  rw [← eq]
  exact (drop_runs m d i).bij ⟨inj_of_van (s.exact_H_δ _ _ _) (h i),
    surj_of_van (s.exact_δ_H _ _ _) (h (i+1))⟩

theorem up_lift (m : F.Monic K a) {i : ℤ} (x : (stage F K i).obj d)
    (h : Lands (cut F (enter a K) i) x (0 : (stage F (insert a K) i).obj d))
    (eq : d-a=e) :
    ∃ x' : (stage F K i).obj e, Lands (unit _) x' x := by
  rw [← eq]
  obtain ⟨y, rfl⟩ := ((m.short d).exact_H i x).mp ((cut_runs ..).lands x |>.uniq h)
  exact ⟨y, Lands.slot (X := stage F K i) y (sub_le_self d m.nonneg)⟩

theorem drop_lift (m : F.Monic K a) (i : ℤ)
    (h : (F.slot K d).Van (i+1)) (eq : d-a=e) (x : (stage F K (i+1)).obj e) :
    ∃ y : (stage F (insert a K) i).obj d,
      Lands (drop F K (insert a K) a i) y x := by
  subst e
  obtain ⟨y, rfl⟩ := surj_of_van ((m.short d).exact_δ_H i (i+1) rfl) h x
  exact ⟨y, (drop_runs m d i).lands y⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
