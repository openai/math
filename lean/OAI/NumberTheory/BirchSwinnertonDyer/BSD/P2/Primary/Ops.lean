module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap

/-!
# Tape matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {A B C : ℕ → Type} {c d e : Coords σ}
variable {u v z : ℝ}

abbrev Mx (A B : ℕ → Type) := ∀ n, Matrix (B n) (A n) Qbar

variable {M N : Mx A B}

def Moderate (σ : Scale) (F : Level) (M : Mx A B) :=
  ∃ u : ℝ, Allowed σ F u M

namespace Allowed

lemma moderate (hM : Allowed σ F u M) : Moderate σ F M := ⟨_, hM⟩

lemma zero : Allowed σ F u (0 : Mx A B) :=
  ⟨.zero, .of_forall fun _ _ _ ↦ isIntegral_zero⟩

lemma add (hM : Allowed σ F u M) (hN : Allowed σ F u N) :
    Allowed σ F u (M+N) :=
  ⟨hM.bound.add hN.bound, (hM.entire.and hN.entire).mono fun _ h _ _ ↦ (h.1 ..).add (h.2 ..)⟩

lemma neg (hM : Allowed σ F u M) : Allowed σ F u (-M) :=
  ⟨hM.bound.neg, hM.entire.mono fun _ h _ _ ↦ (h ..).neg⟩

lemma congr (hM : Allowed σ F u M) (h : ∀ᶠ n in σ.f, M n = N n) : Allowed σ F u N :=
  ⟨hM.bound.congr h, (hM.entire.and h).mono fun _ g ↦ g.2 ▸ g.1⟩


lemma mul [∀ n, Fintype (A n)] {L : Mx C A} (hM : Allowed σ F u M) (hL : Allowed σ F v L)
    (hs : Slow σ (fun n ↦ Fintype.card (A n))) :
    Allowed σ F (u+v) (fun n ↦ M n * L n) := by
  constructor
  · rw [add_smul]; exact hM.bound.mul hL.bound hs
  · filter_upwards [hM.entire, hL.entire] with n h k i j
    rw [Matrix.mul_apply]
    exact IsIntegral.sum _ fun a _ ↦ (h ..).mul (k ..)

lemma comp {M : Mx A c} {N : Mx c C} (hN : Allowed σ F (z-v) N) (hM : Allowed σ F (v-u) M) :
    Allowed σ F (z-u) (fun n ↦ N n * M n) :=
  (hN.mul hM c.slow).mono (sub_add_sub_cancel ..).le

lemma of_entries {D : ℕ → Type} {L : Mx C D} (hM : Allowed σ F u M)
    (h : ∀ᶠ n in σ.f, ∀ i j, L n i j = 0 ∨ ∃ x y, L n i j = M n x y) :
    Allowed σ F u L := by
  constructor
  · apply Bound.of_range hM.bound
    filter_upwards [h] with n hn ⟨i,j⟩
    exact (hn i j).imp id (fun ⟨x,y,h'⟩ ↦ ⟨⟨x,y⟩,h'.symm⟩)
  · filter_upwards [h, hM.entire] with n hn k i j
    rcases hn i j with e|⟨x,y,e⟩
    · exact e.symm ▸ isIntegral_zero
    · rw [e]; apply k


lemma bit (h : ∀ᶠ n in σ.f, ∀ i j, M n i j = 0 ∨ M n i j = 1) : Allowed σ F 0 M := by
  apply of_entries (.one (A := fun _ ↦ Unit) le_rfl)
  filter_upwards [h] with n hn i j
  exact (hn i j).imp id fun e ↦ ⟨(),(),by simp [e]⟩

end Allowed

namespace Moderate

lemma up (h : Moderate σ F M) (u : ℝ) : ∃ v ≥ u, Allowed σ F (v-u) M := by
  obtain ⟨a,h⟩ := h
  exact ⟨max u (u+a), le_max_left .., h.mono (by rw [le_sub_iff_add_le, add_comm]; exact le_max_right ..)⟩

lemma joint (h : Moderate σ F M) (k : Moderate σ F N) (u : ℝ) :
    ∃ v ≥ u, Allowed σ F (v-u) M ∧ Allowed σ F (v-u) N := by
  obtain ⟨v,hv,hM⟩ := h.up u
  obtain ⟨z,hz,hN⟩ := k.up u
  exact ⟨max v z, hv.trans (le_max_left ..), hM.mono (by gcongr; exact le_max_left ..),
    hN.mono (by gcongr; exact le_max_right ..)⟩

lemma zero : Moderate σ F (0 : Mx A B) := ⟨0,.zero⟩

lemma add (h : Moderate σ F M) (k : Moderate σ F N) : Moderate σ F (M+N) :=
  let ⟨_,_,hM,hN⟩ := h.joint k 0
  ⟨_,hM.add hN⟩

lemma neg (h : Moderate σ F M) : Moderate σ F (-M) :=
  let ⟨_,hM⟩ := h
  ⟨_,hM.neg⟩


lemma mul {M : Mx A c} {N : Mx c C} (h : Moderate σ F N) (k : Moderate σ F M) :
    Moderate σ F (fun n ↦ N n * M n) :=
  let ⟨_,hN⟩ := h
  let ⟨_,hM⟩ := k
  ⟨_,hN.mul hM c.slow⟩

lemma sum {ι : Type*} (s : Finset ι) (M : ι → Mx A B)
    (h : ∀ i ∈ s, Moderate σ F (M i)) : Moderate σ F (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj))

end Moderate

section
variable {M N : Mat c d}

lemma feed_add (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) :
    feed F u v (M+N) = feed F u v M + feed F u v N :=
  roomMap_add (valH _) (valH _) hM.mb hN.mb

lemma feed_zero : feed F u v (0 : Mat c d) = 0 :=
  roomMap_zero (valH _) (valH _)

lemma feed_congr (hM : Allowed σ F (v-u) M) (h : ∀ᶠ n in σ.f, M n = N n) :
    feed F u v M = feed F u v N :=
  roomMap_congr (valH _) (valH _) hM.mb h


namespace World

variable (w : World σ F)

lemma through_add (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) :
    w.through u v (M+N) = w.through u v M + w.through u v N := by
  simp only [through,feed_add hM hN,Functor.map_add]

lemma through_zero : w.through u v (0 : Mat c d) = 0 := by
  simp only [through,feed_zero,Functor.map_zero]

lemma through_congr (hM : Allowed σ F (v-u) M) (h : ∀ᶠ n in σ.f, M n = N n) :
    w.through u v M = w.through u v N :=
  congrArg w.inc.map (feed_congr hM h)

end World
end

/-! ## Row selection -/

def Subrow (σ : Scale) (M : Mx A B) (N : Mx A C) :=
  ∀ᶠ n in σ.f, ∀ i, M n i = 0 ∨ ∃ j, M n i = N n j

lemma Allowed.subrow {N : Mx A C} (h : Allowed σ F u N) (k : Subrow σ M N) :
    Allowed σ F u M :=
  h.of_entries <| k.mono fun _ hk i j ↦ (hk i).imp (congrFun · j)
    (fun ⟨l,e⟩ ↦ ⟨l,j,congrFun e j⟩)

lemma Moderate.subrow {N : Mx A C} (h : Moderate σ F N) (k : Subrow σ M N) :
    Moderate σ F M :=
  let ⟨_,hN⟩ := h; ⟨_,hN.subrow k⟩


lemma Subrow.factor [∀ n, Fintype (C n)] {N : Mx A C} (h : Subrow σ M N) (F : Level) :
    ∃ D : Mx C B, Allowed σ F 0 D ∧ ∀ᶠ n in σ.f, D n * N n = M n := by
  let D : Mx C B := fun n ↦ .of fun i j ↦
    if h : ∃ l, M n i = N n l then if h.choose = j then 1 else 0 else 0
  refine ⟨D,.bit ?_,?_⟩
  · exact .of_forall fun _ _ _ ↦ by dsimp [D]; split_ifs <;> simp
  · filter_upwards [h] with n hn
    ext i j
    by_cases e : ∃ l, M n i = N n l
    · simpa [Matrix.mul_apply,D,e] using congrFun e.choose_spec.symm j
    · have hm := (hn i).resolve_right e
      simpa [Matrix.mul_apply,D,e] using congrFun hm.symm j

/-! ## Pivoting -/


lemma pivot {K I R : Type*} [Field K] [Fintype I] [Fintype R] (X : Matrix R I K)
    (h : Function.Surjective X.mulVec) :
    ∃ D : Matrix I R K, (∀ i j, D i j = 0 ∨ D i j = 1) ∧ Function.Injective (X*D).mulVec := by
  obtain ⟨κ,b,_,hs,hli⟩ := exists_linearIndependent' K X.col
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top.mpr h] at hs
  let e : R ≃ κ := (Pi.basisFun K R).indexEquiv (.mk hli hs.ge)
  let D : Matrix I R K := .of fun i j ↦ if i = b (e j) then 1 else 0
  have hx : (X*D).col = (X.col ∘ b) ∘ e := by
    ext i j
    simp [Matrix.col, Matrix.mul_apply,D]
  refine ⟨D,fun i j ↦ by dsimp [D]; split <;> simp, ?_⟩
  rw [Matrix.mulVec_injective_iff,hx]
  exact hli.comp _ e.injective

variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

def Surj (σ : Scale) (M : Mx A B) := ∀ᶠ n in σ.f, Function.Surjective (M n).mulVec

lemma Surj.pivot (h : Surj σ M) (F : Level) :
    ∃ D : Mx B A, Allowed σ F 0 D ∧ Inj σ (fun n ↦ M n * D n) := by
  choose! D hD using fun n ↦ Primary.pivot (M n)
  exact ⟨D, .bit (h.mono fun n hn ↦ (hD n hn).1), h.mono fun n hn ↦ (hD n hn).2⟩

lemma Inj.surj {M : Mx A A} (h : Inj σ M) : Surj σ M :=
  h.mono fun n hn ↦ (LinearMap.injective_iff_surjective (f := (M n).mulVecLin)).mp hn

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
