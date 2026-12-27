module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpCore

/-!
# Diagonal tests in the ultrapower

For tails, truncate the arbitrary family in each coordinate. For
the cone axiom we have finite compatible cones; use diagonal
selection on their components to realize a countable cone, with
no increase in loss to the common base.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal Topology

namespace BSD.Probe.Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}


theorem diagonal {L : Filter ℕ} (h : L ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ i, ∀ᶠ n in L, p i n) :
    ∃ d : ℕ → ℕ, Tendsto d L atTop ∧ ∀ᶠ n in L, p (d n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun i => p i n) n, tendsto_atTop.mpr (fun i => ?_), ?_⟩
  · filter_upwards [hp i,(eventually_ge_atTop i).filter_mono h] with n hn hi
    exact Nat.le_findGreatest hi hn
  · filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (P := fun i => p i n) (Nat.zero_le _) hn

private theorem tails_fin {C : Type u} [SmallCategory C] (k : Kit C)
    (X : ℕ → C) (n : ℕ) :
    ∃ T : ℕ → C, ∀ i < n, T i = k.prod (T (i+1)) (X i) := by
  induction n generalizing X with
  | zero => exact ⟨X,by simp⟩
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih (fun i => X (i+1))
    refine ⟨fun i => Nat.casesOn i (k.prod (T 0) (X 0)) T, ?_⟩
    rintro (_|i) hi
    · rfl
    · exact hT i (by omega)

private theorem cone_fin {P : Probe.{u}} {Y : P.C} {X : ℕ → P.C}
    (f : ∀ i, X (i+1) ⟶ X i)
    (g : ∀ i, X i ⟶ Y)
    (hc : ∀ i, f i ≫ g i = g (i+1)) (n : ℕ) :
    ∃ p : ∀ i, X n ⟶ X i, p 0 ≫ g 0 = g n ∧ ∀ i < n, p (i+1) ≫ f i = p i := by
  induction n generalizing X with
  | zero =>
    let p : ∀ i, X 0 ⟶ X i :=
      fun i => Nat.casesOn i (𝟙 _) (fun _ => (P.k.nonempty_hom ..).some)
    exact ⟨p,Category.id_comp _,by simp⟩
  | succ n ih =>
    obtain ⟨p,e,h⟩ := ih (X := fun i => X (i+1))
      (fun i => f (i+1)) (fun i => g (i+1)) (fun i => hc (i+1))
    let q : ∀ i, X (n+1) ⟶ X i := fun i => Nat.casesOn i (p 0 ≫ f 0) p
    refine ⟨q,?_,?_⟩
    · change (p 0 ≫ f 0) ≫ _ = _
      rw [Category.assoc,hc]; exact e
    · rintro (_|i) hi
      · rfl
      · exact h _ (by omega)


/-- Diagonal selection while retaining a scaled upper bound. -/
theorem diagonal_scale (h : (F : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (a : ℕ → ℕ → ℝ≥0∞) (B : ℝ≥0∞)
    (hp : ∀ i, ∀ᶠ n in F, p i n) (ha : ∀ i, scale F w (a i) ≤ B) :
    ∃ d : ℕ → ℕ, Tendsto d F atTop ∧ (∀ᶠ n in F, p (d n) n) ∧
      scale F w (fun n => a (d n) n) ≤ B := by
  obtain hB | hB := lt_or_eq_of_le (show B ≤ ∞ from le_top)
  · obtain ⟨b,_,hb,t⟩ := exists_seq_strictAnti_tendsto' hB
    obtain ⟨d,td,e⟩ := diagonal h (fun i n => p i n ∧ (w n : ℝ≥0∞) * a i n < b i)
      (fun i => (hp i).and <| (tendsto_scale F w _).eventually <|
        gt_mem_nhds ((ha i).trans_lt (hb i).1))
    exact ⟨d,td,e.mono (fun _ hn => hn.1),
      le_of_tendsto_of_tendsto (tendsto_scale ..) (t.comp td) (e.mono fun _ hn => hn.2.le)⟩
  · subst B; simpa using diagonal h p hp

theorem saturated (h : (F : Filter ℕ) ≤ atTop) : (P.upScale F w).Saturated where
  tails X := by
    choose T hT using fun n => tails_fin P.k (fun i => X i n) n
    refine ⟨fun i => mkObj (fun n => T n i),fun i => iso ?_⟩
    filter_upwards [(eventually_gt_atTop i).filter_mono h] with n hn
    change Nonempty (T n i ≅ P.k.prod (T n (i+1)) (X i n))
    rw [hT n i hn]
    exact ⟨Iso.refl _⟩

  cone {Y X B} f g hc hb := by
    choose p e c using cone_fin f g hc
    let rel (i n : ℕ) := ∀ j < i, run (p i (j+1)) n ≫ run (f j) n = run (p i j) n
    let a (i n : ℕ) := P.loss (run (p i 0) n ≫ run (g 0) n)
    have rp (i) : ∀ᶠ n in F, rel i n := by
      apply (eventually_all_finite (Set.finite_Iio i)).mpr
      intro j hj
      filter_upwards [run_comp (p i (j+1)) (f j)] with n hn
      rw [←hn,c i j hj]
    have ha (i) : scale F w (a i) ≤ B := by
      refine le_trans ?_ (hb i)
      rw [←e i,loss_eq]
      apply scale_mono
      filter_upwards [run_comp (p i 0) (g 0)] with n hn
      rw [hn]
    obtain ⟨d,td,rd,ad⟩ := diagonal_scale h rel a B rp ha
    let T : (P.upScale F w).C := mkObj (fun n => X (d n) n)
    let q (j : ℕ) (n : ℕ) : T n ⟶ X j n := run (p (d n) j) n
    refine ⟨T,fun j => arrow (q j),?_,?_⟩
    · intro j
      rw [← arrow_run (f j),← arrow_comp,arrow_eq]
      filter_upwards [rd,td.eventually (eventually_gt_atTop j)] with n rn hn
      exact rn j hn
    · rw [← arrow_run (g 0),← arrow_comp,loss_arrow]
      exact ad

instance : (P.upScale (hyperfilter ℕ) w).Saturated :=
  saturated (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

end BSD.Probe.Up

end OAI.NumberTheory.BirchSwinnertonDyer
