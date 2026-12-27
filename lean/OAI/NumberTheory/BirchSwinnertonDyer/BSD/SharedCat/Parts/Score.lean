module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Spec

/-!
# Stacking simple scores across a frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace BSD.SharedCat.Parts

open BSD.P2 BSD.P2.H
open Filter MeasureTheory

variable {I : Type*}

section general

variable [Finite I] {C : Type*} [Category* C] [Abelian C] {X Y : I → C} {A B : C}
  (p : Parts X A) (q : Parts Y B)
  (s t : ∀ i, SimpleScore (Subobject (X i)))

def score : SimpleScore (Subobject A) where
  level x := p.stack (fun i => (s i).level x)
  antitone _ _ h := p.stack_mono (fun i => (s i).antitone h)
  exhaustive := by
    obtain ⟨x,hx⟩ := (eventually_all.mpr (fun i => (s i).eventually_level_top)).exists
    exact ⟨x, (congrArg p.stack (funext hx)).trans p.stack_top⟩
  separates := by
    obtain ⟨x,hx⟩ := (eventually_all.mpr (fun i => (s i).eventually_level_bot)).exists
    exact ⟨x, (congrArg p.stack (funext hx)).trans p.stack_bot⟩
  exists_fit := by
    let := Fintype.ofFinite I
    use Finset.univ.biUnion (fun i => (s i).grid)
    intro a b h hab
    exact congrArg p.stack (funext fun i =>
      (s i).grid_grid h (fun _ he => hab _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)))

lemma level_score (x) :
    (p.score s).level x = p.stack (fun i => (s i).level x) := rfl

lemma score_mono {s t : ∀ i, SimpleScore (Subobject (X i))} (h : ∀ i, s i ≤ t i) :
    p.score s ≤ p.score t :=
  fun _ => p.stack_mono (fun i => h i _)

lemma score_const (c) : p.score (fun _ => SimpleScore.const c) = SimpleScore.const c := by
  apply SimpleScore.ext
  intro a
  simp only [level_score,SimpleScore.level_const]
  split_ifs
  · exact p.stack_top
  · exact p.stack_bot

lemma score_zero : p.score (fun _ => 0) = 0 := p.score_const 0

lemma push_score (f : A ⟶ B) [Epi f] (g : ∀ i, X i ⟶ Y i) [∀ i, Epi (g i)]
    (h : ∀ i, p.ι i ≫ f = g i ≫ q.ι i) :
    (p.score s).push f = q.score (fun i => (s i).push (g i)) :=
  SimpleScore.ext fun _ => p.push_stack _ _ f g h

lemma pull_score (f : B ⟶ A) [Mono f] (g : ∀ i, Y i ⟶ X i) [∀ i, Mono (g i)]
    (h : ∀ i, f ≫ p.π i = q.π i ≫ g i) :
    (p.score s).pull f = q.score (fun i => (s i).pull (g i)) :=
  SimpleScore.ext fun _ => p.pull_stack _ _ f g h

lemma score_add :
    p.score s + p.score t = p.score (fun i => s i + t i) := by
  apply SimpleScore.ext
  intro x
  apply eq_of_forall_ge_iff
  intro z
  simp only [SimpleScore.level_add_le_iff, level_score, ← stack_inf, stack_le,
    Subobject.push_le_iff_le_pull]
  exact ⟨fun h i a b e => h a b e i, fun h a b e i => h i a b e⟩

end general

variable {A : Arith} {X Y : I → A.C} {B C : A.C}
  (p : Parts X B) (q : Parts Y C)
  (s : ∀ i, SimpleScore (Subobject (X i)))
  (u : ∀ i, SimpleScore (Cut (X i)))

section
variable [Finite I]

/-- Stack generic flags, keeping the type as a generic cut. -/
abbrev flags : SimpleScore (Cut B) := p.gen.score u

lemma level_flags (x) :
    (p.flags u).level x = p.gen.stack (fun i => (u i).level x) := rfl

lemma rational_flags (hu : ∀ i, (u i).Rational) :
    (p.flags u).Rational :=
  fun _ => p.rational_stack _ (fun i => hu i _)

lemma reduce_score (d : Depth A) :
    (p.score s).reduce d = (p.red d).score (fun i => (s i).reduce d) :=
  SimpleScore.ext fun _ => p.push_π_stack_red _ d

lemma sat_flags [Bundle B] [∀ i, Bundle (X i)] (hu : ∀ i, (u i).Rational) :
    (p.flags u).sat (p.rational_flags u hu) = p.score (fun i => (u i).sat (hu i)) :=
  SimpleScore.ext fun _ => p.sat_stack _ (fun i => hu i _)

lemma spec_flags [Bundle B] [∀ i, Bundle (X i)] (hu : ∀ i, (u i).Rational) (d : Depth A) :
    (p.flags u).spec d (p.rational_flags u hu) =
      (p.red d).score (fun i => (u i).spec d (hu i)) := by
  rw [SimpleScore.spec,sat_flags,reduce_score]
  rfl

lemma tensor_flags (v : SimpleScore (Cut C)) :
    (p.flags u).tensor v = (p.right C).flags (fun i => (u i).tensor v) := by
  apply SimpleScore.ext
  intro x
  apply eq_of_forall_ge_iff
  intro z
  simp only [SimpleScore.level_tensor_le_iff, level_flags, tensorCut_stack, stack_le,
    Subobject.push_le_iff_le_pull]
  exact ⟨fun h i a b e => h a b e i, fun h a b e i => h i a b e⟩

lemma boxInt_score (t : SimpleScore (Subobject C)) :
    (p.score s).boxInt t = (p.right C).score (fun i => (s i).boxInt t) := by
  apply SimpleScore.ext
  intro x
  apply eq_of_forall_ge_iff
  intro z
  simp only [SimpleScore.level_boxInt_le_iff, level_score, tensor_stack, stack_le,
    Subobject.push_le_iff_le_pull]
  exact ⟨fun h i a b e => h a b e i, fun h a b e i => h i a b e⟩

lemma pushCut_flags (f : B ⟶ C) [Epi (A.η.map f)] (g : ∀ i, X i ⟶ Y i)
    [∀ i, Epi (A.η.map (g i))] (h : ∀ i, p.ι i ≫ f = g i ≫ q.ι i) :
    (p.flags u).pushCut f = q.flags (fun i => (u i).pushCut (g i)) :=
  SimpleScore.ext fun _ => p.pushCut_stack q _ f g h

lemma pullCut_flags (f : C ⟶ B) [Mono (A.η.map f)] (g : ∀ i, Y i ⟶ X i)
    [∀ i, Mono (A.η.map (g i))] (h : ∀ i, f ≫ p.π i = q.π i ≫ g i) :
    (p.flags u).pullCut f = q.flags (fun i => (u i).pullCut (g i)) :=
  SimpleScore.ext fun _ => p.pullCut_stack q _ f g h

end

section
variable [Fintype I]

lemma d₁_score_torsion [Torsion B] [∀ i, Torsion (X i)]
    (t : ∀ i, SimpleScore (Subobject (X i))) :
    (p.score s).d₁ (p.score t) = ∑ i, (s i).d₁ (t i) := by
  simp only [SimpleScore.d₁, level_score, dist_stack_torsion]
  exact integral_finsetSum _ (fun _ _ => SimpleScore.integrable_d₁ _ _)

lemma d₁_flags (v : ∀ i, SimpleScore (Cut (X i))) :
    (p.flags u).d₁ (p.flags v) = ∑ i, (u i).d₁ (v i) := by
  simp only [SimpleScore.d₁, level_flags, dist_stack_gen]
  exact integral_finsetSum _ (fun _ _ => SimpleScore.integrable_d₁ _ _)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
