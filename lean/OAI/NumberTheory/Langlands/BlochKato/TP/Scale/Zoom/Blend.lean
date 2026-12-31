module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Glassware

/-!
# Coordinates and embeddings for trays

Ice commutes with taking a **fixed finite** family of batches,
and encoding a vector in the designated component.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

variable {E : Point} (T : Zoom E)
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]

section

variable (I : Batch) (A : ∀ n, ACloud E (X n))

private theorem single_mem (n : ℕ) (x : X n) {p : X n → Prop} (zero : p 0) :
    (∀ i, p ((Pi.single (I.first n) x : I n → X n) i)) ↔ p x := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · simpa using h (I.first n)
  · rw [Pi.single_apply]
    split <;> assumption

theorem summon_tame (x) :
    T.summon I x ∈ T.tame (tray I A) ↔ x ∈ T.tame A := by
  rw [mem_tame, mem_tame]
  apply eventually_congr
  filter_upwards [T.rep_summon I x] with _ e
  rw [e, mem_tray_tame]
  exact single_mem I _ _ (Submodule.zero_mem _)

theorem summon_floe (r x) :
    T.summon I x ∈ T.floe (tray I A) r ↔ x ∈ T.floe A r := by
  rw [mem_floe, mem_floe]
  apply eventually_congr
  filter_upwards [T.rep_summon I x] with _ e
  rw [e, mem_tray_ball]
  exact single_mem I _ _ ((A _).zero _)

theorem summon_ice (r x) :
    T.summon I x ∈ T.ice (tray I A) r ↔ x ∈ T.ice A r := by
  simp only [mem_ice, summon_floe]

theorem summon_dose (a) {x} (hx : x ∈ T.tame A) :
    T.summon I (T.dose A a x) = T.dose (tray I A) a (T.summon I x) := by
  refine T.lin_dose _ _ _ (Eventually.of_forall fun n _ h => ?_) _ hx
  rw [mem_tray_tame]
  exact (single_mem I _ _ (Submodule.zero_mem _)).mpr h

end

-- Common factor lemma (also for vectors on one tray)
theorem all_ice_iff (A : ∀ n, ACloud E (X n)) {J : Type} [Finite J] (r : HR)
    (x : J → T.Obj X) :
    (∀ j, x j ∈ T.ice A r) ↔ ∃ k : HR, 0 < k ∧ QP k ∧ ∀ j, x j ∈ T.floe A (k*r) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases isEmpty_or_nonempty J with hJ|hJ
    · exact ⟨1, one_pos, qp_one, isEmptyElim⟩
    have := Fintype.ofFinite J
    choose k p q t using fun j => (T.mem_ice A).mp (h j)
    obtain ⟨j, _, m⟩ := Finset.exists_max_image Finset.univ (fun i => k i * r)
      Finset.univ_nonempty
    exact ⟨k j, p j, q j, fun i => T.floe_mono A (m i (Finset.mem_univ i)) (t i)⟩
  · rintro ⟨k, p, q, t⟩ j
    exact ⟨k, p, q, t j⟩

variable (I : ℕ → Type) [∀ n, Finite (I n)] (J : Type) [Finite J]
  (A : ∀ n, ACloud E (X n))

theorem decant_tame (x) :
    (∀ j, T.decant I J X x j ∈ T.tame (tray I A)) ↔
      x ∈ T.tame (tray I (tray (fun _ => J) A)) := by
  simp only [mem_tame, ← eventually_all, mem_tray_tame]
  apply eventually_congr
  filter_upwards [T.rep_decant I J X x] with _ e
  simp_rw [e]
  exact forall_comm

theorem decant_floe (r x) :
    (∀ j, T.decant I J X x j ∈ T.floe (tray I A) r) ↔
      x ∈ T.floe (tray I (tray (fun _ => J) A)) r := by
  simp only [mem_floe, ← eventually_all, mem_tray_ball]
  apply eventually_congr
  filter_upwards [T.rep_decant I J X x] with _ e
  simp_rw [e]
  exact forall_comm

theorem decant_ice (r x) :
    (∀ j, T.decant I J X x j ∈ T.ice (tray I A) r) ↔
      x ∈ T.ice (tray I (tray (fun _ => J) A)) r := by
  rw [all_ice_iff, mem_ice]
  simp_rw [decant_floe]

theorem decant_dose (a) {x} (hx : x ∈ T.tame (tray I (tray (fun _ => J) A))) (j) :
    T.decant I J X (T.dose (tray I (tray (fun _ => J) A)) a x) j =
      T.dose (tray I A) a (T.decant I J X x j) := by
  rw [decant_apply, decant_apply]
  refine T.lin_dose _ _ _ (Eventually.of_forall fun n => ?_) _ hx
  simp only [mem_tray_tame]
  exact fun _ h i => h i j

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
