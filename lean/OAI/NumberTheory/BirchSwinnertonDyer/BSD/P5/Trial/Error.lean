module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Rules for sensor errors

Defects of sending subobjects are measured as ranks modulo the desired
subobject. They add along a composition by the triangle inequality for
directed gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

namespace Obs
variable {E : Obs C} {X Y Z : C}
  {f f' : X ⟶ Y} {g : Y ⟶ Z}
  {S : E.Subobjects X} {T : E.Subobjects Y} {U : E.Subobjects Z}
  {N : E.Test} {a b : ℝ}

namespace Sends

theorem comp (hf : E.Sends f S T) (hg : E.Sends g T U) : E.Sends (f ≫ g) S U := by
  intro s
  rw [Functor.map_comp, Subobject.push_comp]
  exact (Subobject.push_mono _ (hf s)).trans (hg s)

theorem mono_right (hf : E.Sends f S T) {T'} (ht : T ≤ T') : E.Sends f S T' :=
  fun s => (hf s).trans (ht s)

theorem id : E.Sends (𝟙 X) S S := by
  intro s
  rw [CategoryTheory.Functor.map_id, Subobject.push_id]

theorem zero : E.Sends 0 S T := by
  intro s
  rw [Functor.map_zero, Subobject.push_zero]
  exact bot_le

theorem top : E.Sends f S ⊤ := fun _ => le_top

theorem bot : E.Sends f ⊥ T := by
  intro s
  change Subobject.push _ ⊥ ≤ _
  rw [Subobject.push_bot]
  exact bot_le

theorem add (hf : E.Sends f S T) (hf' : E.Sends f' S T) :
    E.Sends (f + f') S T := by
  intro s
  rw [Functor.map_add]
  exact (Subobject.push_add_le ..).trans (sup_le (hf s) (hf' s))

theorem nsmul (hf : E.Sends f S T) (n : ℕ) : E.Sends (n • f) S T := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

end Sends

private theorem asGap {D : Type*} [Category* D] [Abelian D] [LengthInf D]
    {X Y : D} (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    erk (S.arrow ≫ f ≫ T.proj) = edefect (S.push f) T := by
  rw [edefect_eq_esize_push, ← Subobject.push_comp, esize_push_eq_erk]

private theorem unit_add (s : E.Sensor) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (E.unit s * (a + b)) =
      ENNReal.ofReal (E.unit s * a) + ENNReal.ofReal (E.unit s * b) := by
  have := E.unit_pos s
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]

theorem Sends.error (hf : E.Sends f S T) : E.Error N f S T 0 :=
  ⟨le_rfl, fun s _ => by rw [asGap, edefect_of_le (hf s)]; exact bot_le⟩

namespace Error

private theorem gap (hf : E.Error N f S T a) (s) (hs : s ∈ E.tests N) :
    edefect ((S s).push ((E.see s).map f)) (T s) ≤ ENNReal.ofReal (E.unit s * a) := by
  rw [← asGap]
  exact hf.le s hs

theorem mono (hf : E.Error N f S T a) (h : a ≤ b) : E.Error N f S T b :=
  ⟨hf.nonneg.trans h, fun s hs => (hf.le s hs).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (E.unit_pos s).le))⟩

theorem comp (hf : E.Error N f S T a) (hg : E.Error N g T U b) :
    E.Error N (f ≫ g) S U (a + b) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun s hs => ?_⟩
  rw [asGap, Functor.map_comp, Subobject.push_comp, unit_add s hf.nonneg hg.nonneg]
  exact (edefect_triangle ..).trans
    (add_le_add ((edefect_push_le ..).trans (hf.gap s hs)) (hg.gap s hs))

theorem add (hf : E.Error N f S T a) (hf' : E.Error N f' S T b) :
    E.Error N (f + f') S T (a + b) := by
  refine ⟨add_nonneg hf.nonneg hf'.nonneg, fun s hs => ?_⟩
  rw [Functor.map_add, add_comp, comp_add, unit_add s hf.nonneg hf'.nonneg]
  exact (erk_add_le ..).trans (add_le_add (hf.le s hs) (hf'.le s hs))

theorem neg (hf : E.Error N f S T a) : E.Error N (-f) S T a := by
  refine ⟨hf.nonneg, fun s hs => ?_⟩
  rw [Functor.map_neg, neg_comp, comp_neg, erk_neg]
  exact hf.le s hs

theorem post (hf : E.Error N f S T a) (hg : E.Sends g T U) :
    E.Error N (f ≫ g) S U a := by simpa only [add_zero] using hf.comp hg.error

theorem pre (hg : E.Error N g T U b) (hf : E.Sends f S T) :
    E.Error N (f ≫ g) S U b := by simpa only [zero_add] using hf.error.comp hg

theorem post_bot (hf : E.Error N f S ⊥ a) (g : Y ⟶ Z) :
    E.Error N (f ≫ g) S ⊥ a := hf.post .bot

theorem pre_top (hg : E.Error N g ⊤ U b) (f : X ⟶ Y) :
    E.Error N (f ≫ g) S U b := hg.pre .top

theorem nsmul (hf : E.Error N f S T a) (n : ℕ) : E.Error N (n • f) S T a := by
  rw [← Category.comp_id f, ← comp_nsmul]
  exact hf.post (Sends.id.nsmul n)

theorem zero (ha : 0 ≤ a) : E.Error N 0 S T a := Sends.zero.error.mono ha

theorem sum {ι : Type*} {F : ι → (X ⟶ Y)} (h : ∀ i, E.Error N (F i) S T a) (s : Finset ι) :
    E.Error N (∑ i ∈ s, F i) S T (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Sends.zero.error (N := N) (S := S) (T := T))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * _)]
    exact (h i).add ih

theorem of_pre (hg : E.Error N (f ≫ g) S U a)
    (hf : ∀ s, (S s).push ((E.see s).map f) = T s) :
    E.Error N g T U a := by
  refine ⟨hg.nonneg, fun s hs => ?_⟩
  rw [asGap, ← hf, ← Subobject.push_comp, ← Functor.map_comp]
  exact hg.gap s hs

theorem of_post (hf : E.Error N (f ≫ g) S U a)
    (hg : ∀ s, (U s).pull ((E.see s).map g) = T s) :
    E.Error N f S T a := by
  refine ⟨hf.nonneg, fun s hs => ?_⟩
  rw [asGap, ← hg, ← edefect_push, ← Subobject.push_comp, ← Functor.map_comp]
  exact hf.gap s hs

theorem by_size (ha : 0 ≤ a)
    (h : ∀ s, esize (S s) ≤ ENNReal.ofReal (E.unit s * a)) :
    E.Error N f S T a := by
  refine ⟨ha, fun s _ => ?_⟩
  rw [asGap, edefect_push]
  exact (edefect_le_esize ..).trans (h s)

theorem by_len (ha : 0 ≤ a)
    (h : ∀ s, elen ((E.see s).obj X) ≤ ENNReal.ofReal (E.unit s * a)) :
    E.Error N f S T a :=
  by_size ha fun s => (esize_le_elen _).trans (h s)

theorem by_colength {T : E.Subobjects X} (ha : 0 ≤ a) (h : T ≤ S)
    (hfin : ∀ s, esize (T s) ≠ ∞)
    (hle : ∀ s, esize (S s) ≤ esize (T s) + ENNReal.ofReal (E.unit s * a)) :
    E.Error N (𝟙 X) S T a := by
  refine ⟨ha, fun s _ => ?_⟩
  rw [asGap, CategoryTheory.Functor.map_id, Subobject.push_id]
  rw [← ENNReal.add_le_add_iff_left (hfin s), esize_add_edefect, sup_eq_left.mpr (h s)]
  exact hle s

end Error
end Obs

namespace Kit.Laws

variable {K : Kit C} {N : K.Test} {b : K.Bg} (x : K.Axis) {a c p q t : ℝ}

theorem tail_sends (laws : K.Laws) (ha : 0 < a) (hpq : p ≤ q)
    (hq : q ≤ K.mass b) (hqt : q ≤ t) :
    K.Sends (K.crop x q t p t) (K.V x b a q t) (K.V x b a p t) :=
  fun s => Subobject.push_le_iff_le_pull.mpr (laws.tail x ha hpq hq hqt s).ge

/-- Charge for imposing a slightly lower cutoff. -/
theorem cutoff_error (laws : K.Laws) (ha : 0 < a) (hac : a ≤ c) (hp : p ≤ K.mass b)
    (ht : K.mass b + c ≤ t) :
    K.Error N (𝟙 _) (K.V x b c p t) (K.V x b a p t) (K.r * (c - a)) := by
  have hpt : p ≤ t := by linarith
  apply Obs.Error.by_colength (mul_nonneg laws.r_nonneg (by linarith))
    (laws.cutoff x ha hac hp hpt) _ (laws.size_cutoff x ha hac hp ht)
  exact fun s => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((esize_le_elen _).trans (laws.len_band x hpt s))

end Kit.Laws
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
