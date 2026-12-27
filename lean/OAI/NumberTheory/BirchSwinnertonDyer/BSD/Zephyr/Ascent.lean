module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr

/-!
# Ultrapower comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open Filter Topology

variable {C D : Type} [SmallCategory C] [SmallCategory D]
  {A : Atmos C} {B : Atmos D}
  {u : Ultrafilter ℕ} {w : ℕ → ℝ≥0∞ → ℝ≥0∞}
  {S T : TestSite}

-- Fields adapted from Laurent.Pointed
/-- Common part of `Builds`, `Ultrapower`, `Lens`. -/
structure Stem (A : Atmos C) (u : Ultrafilter ℕ) (w : ℕ → ℝ≥0∞ → ℝ≥0∞) (S : TestSite) where
  seq : S.T ≃ (ℕ → C)
  join {X Y} : (∀ n, seq X n ⟶ seq Y n) → (X ⟶ Y)
  onto (X Y) : Function.Surjective (join (X := X) (Y := Y))
  join_eq {X Y} (a b : ∀ n, seq X n ⟶ seq Y n) :
    join a = join b ↔ ∀ᶠ n in u, a n = b n
  id (X) : join (fun _ => 𝟙 _) = 𝟙 X
  comp {X Y Z} (a : ∀ n, seq X n ⟶ seq Y n) (b : ∀ n, seq Y n ⟶ seq Z n) :
    join (fun n => a n ≫ b n) = join a ≫ join b
  silent {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    S.silent (join a) ↔ ∀ᶠ n in u, A.silent (a n)
  loss {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    Tendsto (fun n => w n (A.loss (a n))) u (𝓝 (S.loss (join a)))

namespace Stem

variable (s : Stem A u w S) (t : Stem B u w T) (F : C ⥤ D)

section Graft
variable {X Y Z : T.T} {x y z : ℕ → D}
variable (hx : t.seq X = x) (hy : t.seq Y = y) (hz : t.seq Z = z)

def graft (hx : t.seq X = x) (hy : t.seq Y = y) (a : ∀ n, x n ⟶ y n) : X ⟶ Y :=
  t.join (fun n => eqToHom (congrFun hx n) ≫ a n ≫ eqToHom (congrFun hy n).symm)

lemma graft_self (a : ∀ n, t.seq X n ⟶ t.seq Y n) :
    t.graft rfl rfl a = t.join a := by simp [graft]

lemma graft_eq (a b : ∀ n, x n ⟶ y n) :
    t.graft hx hy a = t.graft hx hy b ↔ ∀ᶠ n in u, a n = b n := by
  subst x y; rw [graft_self, graft_self, join_eq]

lemma graft_onto : Function.Surjective (t.graft hx hy) := by
  subst x y
  intro f
  obtain ⟨a, rfl⟩ := t.onto _ _ f
  exact ⟨a, t.graft_self a⟩

lemma graft_id : t.graft hx hx (fun _ => 𝟙 _) = 𝟙 _ := by
  subst x; rw [graft_self, t.id]

lemma graft_comp (a : ∀ n, x n ⟶ y n) (b : ∀ n, y n ⟶ z n) :
    t.graft hx hy a ≫ t.graft hy hz b = t.graft hx hz (fun n => a n ≫ b n) := by
  subst x y z; simp only [graft_self, comp]

lemma graft_silent (a : ∀ n, x n ⟶ y n) :
    T.silent (t.graft hx hy a) ↔ ∀ᶠ n in u, B.silent (a n) := by
  subst x y; rw [graft_self, silent]

lemma graft_loss (a : ∀ n, x n ⟶ y n) :
    Tendsto (fun n => w n (B.loss (a n))) u (𝓝 (T.loss (t.graft hx hy a))) := by
  subst x y; rw [graft_self]; exact t.loss a

end Graft

def obj (U : S.T) : T.T := t.seq.symm (fun n => F.obj (s.seq U n))

lemma graft_at (U : S.T) :
    t.seq (s.obj t F U) = fun n => F.obj (s.seq U n) :=
  t.seq.apply_symm_apply _

variable {U V W : S.T}

def map (a : U ⟶ V) : s.obj t F U ⟶ s.obj t F V :=
  t.graft (s.graft_at t F U) (s.graft_at t F V) (fun n => F.map ((s.onto _ _ a).choose n))

lemma map_join (f : ∀ n, s.seq U n ⟶ s.seq V n) :
    s.map t F (s.join f) =
      t.graft (s.graft_at t F U) (s.graft_at t F V) (fun n => F.map (f n)) := by
  rw [map, graft_eq]
  exact ((s.join_eq _ _).mp (s.onto _ _ (s.join f)).choose_spec).mono
    (fun _ e => congrArg F.map e)

def functor : S.T ⥤ T.T where
  obj := s.obj t F
  map := s.map t F
  map_id U := by
    rw [← s.id, map_join]
    simp_rw [F.map_id, graft_id]
  map_comp f g := by
    obtain ⟨a, rfl⟩ := s.onto _ _ f
    obtain ⟨b, rfl⟩ := s.onto _ _ g
    rw [← comp, map_join, map_join, map_join, graft_comp]
    simp only [Functor.map_comp]

variable {F}

lemma small (hw : ∀ᶠ n in u, ∀ a, w n a ≤ a)
    (f : ∀ n, s.seq U n ⟶ s.seq V n) (δ)
    (h : ∀ᶠ n in u, A.loss (f n) < δ) :
    S.loss (s.join f) ≤ δ :=
  le_of_tendsto (s.loss f) ((hw.and h).mono fun _ he => (he.1 _).trans he.2.le)

lemma lift (b : Breeze A B F) (hw : ∀ᶠ n in u, ∀ a, w n a ≤ a)
    (a : s.obj t F U ⟶ s.obj t F V) (ε) (he : 0 < ε) :
    ∃ W, ∃ f : W ⟶ U, S.loss f < ε ∧
      ∃ g : W ⟶ V, s.map t F f ≫ a = s.map t F g := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between he
  obtain ⟨a, rfl⟩ := t.graft_onto (s.graft_at t F U) (s.graft_at t F V) a
  choose W f hf g e using fun n => b.lift (a n) δ hδ
  obtain ⟨W, rfl⟩ := s.seq.surjective W
  refine ⟨W, s.join f, (s.small hw _ δ (.of_forall hf)).trans_lt hδε, s.join g, ?_⟩
  rw [map_join, map_join, graft_comp, graft_eq]
  exact .of_forall e

lemma detect (b : Breeze A B F) (hw : ∀ᶠ n in u, ∀ a, w n a ≤ a)
    (f g : U ⟶ V) (e : s.map t F f = s.map t F g) (ε) (he : 0 < ε) :
    ∃ W, ∃ a : W ⟶ U, S.loss a < ε ∧
      (a ≫ f = a ≫ g ∨ S.silent (a ≫ f) ∧ S.silent (a ≫ g)) := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between he
  obtain ⟨f, rfl⟩ := s.onto _ _ f
  obtain ⟨g, rfl⟩ := s.onto _ _ g
  rw [map_join, map_join, graft_eq] at e
  have each (n) : ∃ W, ∃ a : W ⟶ s.seq U n, F.map (f n) = F.map (g n) →
      A.loss a < δ ∧
        (a ≫ f n = a ≫ g n ∨ A.silent (a ≫ f n) ∧ A.silent (a ≫ g n)) := by
    by_cases h : F.map (f n) = F.map (g n)
    · obtain ⟨W, a, ha⟩ := b.detect _ _ h δ hδ
      exact ⟨W, a, fun _ => ha⟩
    · exact ⟨_, 𝟙 _, fun nh => False.elim (h nh)⟩
  choose W a ha using each
  obtain ⟨W, rfl⟩ := s.seq.surjective W
  refine ⟨W, s.join a, (s.small hw _ _ (e.mono fun n h => (ha n h).1)).trans_lt hδε, ?_⟩
  rw [← comp, ← comp, join_eq, silent, silent, ← eventually_and, ← Ultrafilter.eventually_or]
  exact e.mono fun n h => (ha n h).2

theorem ascends (b : Breeze A B F) (hw : ∀ᶠ n in u, ∀ a, w n a ≤ a) :
    Ascends F s.seq s.join t.seq t.join := by
  refine ⟨s.functor t F, ⟨?_, ?_, ?_, ?_, s.lift t b hw, s.detect t b hw⟩,
    fun U => congrFun (s.graft_at t F U), fun _ _ => s.map_join t F⟩
  · intro X Y f g
    obtain ⟨f, rfl⟩ := t.onto _ _ f
    obtain ⟨g, rfl⟩ := t.onto _ _ g
    change T.silent _ → T.silent _ → _
    rw [silent, silent, join_eq]
    exact fun hf hg => (hf.and hg).mono fun _ h => b.unique _ _ h.1 h.2
  · intro U V f
    obtain ⟨f, rfl⟩ := s.onto _ _ f
    change S.silent _ → T.silent (s.map _ _ _)
    rw [silent, map_join, graft_silent]
    exact fun h => h.mono fun _ => b.silent _
  · intro U V f
    obtain ⟨f, rfl⟩ := s.onto _ _ f
    change T.loss (s.map _ _ _) = S.loss _
    rw [map_join]
    refine tendsto_nhds_unique (t.graft_loss ..) ?_
    simp_rw [b.loss]
    exact s.loss f
  · intro X ε he
    obtain ⟨δ, hδ, hδε⟩ := exists_between he
    choose U f hf using fun n => b.dense (t.seq X n) δ hδ
    obtain ⟨U, rfl⟩ := s.seq.surjective U
    exact ⟨U, t.graft (s.graft_at t F U) rfl f, lt_of_le_of_lt
      (le_of_tendsto (t.graft_loss ..) (hw.mono fun n h => (h _).trans (hf n).le)) hδε⟩

end Stem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
