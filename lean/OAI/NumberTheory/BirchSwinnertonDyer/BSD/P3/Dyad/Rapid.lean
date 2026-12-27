module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.RapidDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
# The rapidly approximable ideal
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ZeroObject ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]


-- Rank facts.
private theorem rank_zero : ∃ X : Ban ℝ P, X.rank = 0 := by
  exact ⟨0, Ban.rank_zero_iff.mpr (isZero_zero _)⟩

private theorem rank_pair (X Y : Ban ℝ P) :
    ∃ s : BinSum X Y, s.pt.rank ≤ X.rank + Y.rank := by
  exact ⟨⟨Ban.prodBicone X Y, Ban.prod_total ..⟩,(Ban.rank_prod X Y).le⟩

private theorem rank_finite (X : Ban ℝ P) (h : X.Finite) : X.rank ≠ ⊤ := by
  exact h.rank_ne_top

section Rapid
variable {I : Type*} {X Y : I → Ban 𝕜 P}
  {f g : ∀ i, X i ⟶ Y i}

theorem Rapid.zero : Rapid (fun i => (0 : X i ⟶ Y i)) := by
  obtain ⟨Z,h⟩ := rank_zero (P := P)
  exact Rapid.of_factor (Z := fun _ => Z) Tight.zero (fun _ => 0) (fun _ => 0)
    (by simp) (r := 0) (by simp [h])

theorem Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (fun i => f i + g i) := by
  obtain ⟨p,c,hc,h⟩ := hf.approximation
  obtain ⟨q,d,hd,k⟩ := hg.approximation
  refine ⟨hf.tight.add hg.tight, (p+q).comp (Growth.id + 1), c+d, by simp [hc,hd], ?_⟩
  intro i t ht
  obtain ⟨Z,a,b,hZ,hab⟩ := h i (t+1) (by linarith)
  obtain ⟨W,e,u,hW,heu⟩ := k i (t+1) (by linarith)
  obtain ⟨s,hs⟩ := rank_pair Z W
  refine ⟨s.pt,s.lift a e,s.desc b u, hs.trans ((add_le_add hZ hW).trans ?_), ?_⟩
  · simp [max_eq_right (zero_le_one.trans ht), ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  · rw [s.lift_desc, Ban.add_real, add_sub_add_comm]
    refine (ocost_add _ _ ?_).trans (add_le_add hab heu)
    calc
      _ ≤ Real.exp 1 * Real.exp (-(t+1)) := by
        rw [← two_mul]; gcongr; linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_add]; ring_nf

theorem Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Rapid.sum {J : Type*} {s : Finset J} {f : J → ∀ i, X i ⟶ Y i}
    (hf : ∀ j ∈ s, Rapid (f j)) : Rapid (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Rapid.zero (X := X) (Y := Y))
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using
      (hf j (by simp)).add (ih (fun k hk => hf k (by simp [hk])))

end Rapid

variable {X Y Z : Ban 𝕜 P} {f g : X ⟶ Y}

theorem Fast.zero : Fast (0 : X ⟶ Y) := Rapid.zero

theorem Fast.add (hf : Fast f) (hg : Fast g) : Fast (f + g) := Rapid.add hf hg

theorem Fast.sub (hf : Fast f) (hg : Fast g) : Fast (f - g) := Rapid.sub hf hg

theorem Fast.sum {J : Type*} {s : Finset J} {f : J → (X ⟶ Y)}
    (hf : ∀ j ∈ s, Fast (f j)) : Fast (∑ j ∈ s, f j) :=
  Rapid.sum (f := fun j _ => f j) hf

theorem Fast.finite_id (h : X.Finite) : Fast (𝟙 X) :=
  Rapid.of_factor (Z := fun _ => X.real) (Tight.const _) (fun _ => 𝟙 _) (fun _ => 𝟙 _)
    (by simp) (fun _ => (ENNReal.ofReal_toReal (rank_finite X.real h)).symm.le)

theorem Fast.finite_source (h : X.Finite) : Fast f := by
  simpa using (Fast.finite_id h).comp_right f

theorem Fast.finite_target (h : Y.Finite) : Fast f := by
  simpa using (Fast.finite_id h).comp_left f

/-! ### Congruence modulo fast arrows -/

theorem Fast.symm (h : Fast (f - g)) : Fast (g - f) := by simpa using h.neg

theorem Fast.trans {k : X ⟶ Y} (h : Fast (f - g)) (h' : Fast (g - k)) : Fast (f - k) := by
  simpa using h.add h'

theorem Fast.refl (f : X ⟶ Y) : Fast (f - f) := by rw [sub_self]; exact Fast.zero

theorem Fast.comp {u v : Y ⟶ Z}
    (h : Fast (f - g)) (h' : Fast (u - v)) : Fast (f ≫ u - g ≫ v) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using (h.comp_right u).add (h'.comp_left g)

theorem Fast.inv_sub_inv [IsIso f] [IsIso g] (h : Fast (f - g)) : Fast (inv f - inv g) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using ((h.symm.comp_left (inv f)).comp_right (inv g))

theorem Fast.comp_sub_id {u v : X ⟶ X} (h : Fast (u - 𝟙 _)) (h' : Fast (v - 𝟙 _)) :
    Fast (u ≫ v - 𝟙 _) := by simpa using h.comp h'

theorem Fast.inv_sub_id {u : X ⟶ X} [IsIso u] (h : Fast (u - 𝟙 _)) :
    Fast (inv u - 𝟙 _) := by simpa using h.inv_sub_inv

theorem Fast.conj_sub_id {u : X ⟶ X} (h : Fast (u - 𝟙 _)) (g : X ⟶ Y) [IsIso g] :
    Fast (inv g ≫ u ≫ g - 𝟙 _) := by
  simpa [Preadditive.sub_comp, Preadditive.comp_sub] using (h.comp_right g).comp_left (inv g)

/-! ### Blocks -/

variable {A B : Ban 𝕜 P} (s : BinSum A B)

theorem fast_lift_iff {a : X ⟶ A} {b : X ⟶ B} :
    Fast (s.lift a b) ↔ Fast a ∧ Fast b := by
  constructor
  · intro h
    exact ⟨by simpa using h.comp_right s.fst, by simpa using h.comp_right s.snd⟩
  · exact fun h => (h.1.comp_right _).add (h.2.comp_right _)

theorem fast_desc_iff {a : A ⟶ X} {b : B ⟶ X} :
    Fast (s.desc a b) ↔ Fast a ∧ Fast b := by
  constructor
  · intro h
    exact ⟨by simpa using h.comp_left s.inl, by simpa using h.comp_left s.inr⟩
  · exact fun h => (h.1.comp_left _).add (h.2.comp_left _)


theorem fast_out_iff {f : s.pt ⟶ X} : Fast f ↔ Fast (s.inl ≫ f) ∧ Fast (s.inr ≫ f) := by
  rw [← fast_desc_iff s, s.desc_inl_inr]

theorem fast_into_iff {f : X ⟶ s.pt} : Fast f ↔ Fast (f ≫ s.fst) ∧ Fast (f ≫ s.snd) := by
  rw [← fast_lift_iff s, s.lift_fst_snd]

theorem fast_mat_iff (t : BinSum X Y) {a : A ⟶ X} {b : B ⟶ X} {c : A ⟶ Y} {d : B ⟶ Y} :
    Fast (s.mat t a b c d) ↔ Fast a ∧ Fast b ∧ Fast c ∧ Fast d := by
  rw [BinSum.mat, fast_lift_iff, fast_desc_iff, fast_desc_iff, and_assoc]

theorem fast_entries_iff (t : BinSum X Y) {f : s.pt ⟶ t.pt} :
    Fast f ↔ Fast (s.inl ≫ f ≫ t.fst) ∧ Fast (s.inr ≫ f ≫ t.fst) ∧
      Fast (s.inl ≫ f ≫ t.snd) ∧ Fast (s.inr ≫ f ≫ t.snd) := by
  rw [← fast_mat_iff s t, s.mat_eta]

theorem fast_mat_sub_id_iff {a : A ⟶ A} {b : B ⟶ A} {c : A ⟶ B} {d : B ⟶ B} :
    Fast (s.mat s a b c d - 𝟙 _) ↔ Fast (a - 𝟙 _) ∧ Fast b ∧ Fast c ∧ Fast (d - 𝟙 _) := by
  rw [fast_entries_iff s s]
  simp [Preadditive.sub_comp, Preadditive.comp_sub]

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
