module

public import OAI.GeometricTopology.TorusCompression.Control

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain Cut
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section

/-- Rules for building the wall's portrait. Only needs a certain number of *known pivot points*,
with daughters in one of two poses. Does not specify that the link of exits is the iterated Bing
double of the parent's core; a theorem supplying the height is likely to use an honest incarnation
of Bing, e.g. thickening a toroidal stage of a grope.

Root no issue but options if there are interrupting disks within a pivot run. Don't use them as
relays if unable to have control of *all* the exits (e.g., a self-plumb disk).
-/
inductive IteratedCut : (n : ℕ) → {ι : Type} → [Finite ι] → {s : TorusParametrization} → Cut s ι → Prop
 | done {ι : Type} [Finite ι] {s} {p : Cut s ι} (C : DisjointTori ι) : p.Realizable C → HasPlugs C → IteratedCut 0 p
 | follow {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {s n} (a : Cut s ι) (b : ChildCuts (κ := κ) a)
     (w : CompatibleCuts a b) : (∀ i, IteratedCut n (b i)) → AdmitsSmallTori a → IteratedCut n (w.composeCuts a b)
 | shift {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {s n} (a : Cut s ι) (b : ChildCuts (κ := κ) a)
     (w : CompatibleCuts a b) : (∀ i, IteratedCut n (b i)) → AdmitsAngularControl a → IteratedCut (n+1) (w.composeCuts a b)

namespace IteratedCut
variable {ι : Type} [Finite ι] {p : TorusParametrization} {a : Cut p ι}
   {M : Type*} [MetricSpace M]
lemma apply_step (a : Cut p ι) {κ : ι → Type} [∀ i, Finite (κ i)] (b : ChildCuts (κ := κ) a)
    (w : CompatibleCuts a b)
    (f : OpenSolidTorus → M) (u : ContinuousOn f solid) (C : DisjointTori ι) (c : a.Realizable C) {ε δ : ℝ} {n : ℕ}
    (H : ∀ i, OscillationBound (f ∘ (C.charts i).e) ε n) (v : ε<δ)
    (r : ∀ i,∀ f : OpenSolidTorus → M,∀ ε δ, OscillationBound f ε n → ContinuousOn f solid → ε<δ → ∃ D, (b i).Realizable D ∧ HasPlugs D ∧ ∀ i, HasSmallImage δ f (D.charts i).solidImage) :
    ∃ D, (w.composeCuts a b).Realizable D ∧ HasPlugs D ∧ ∀ i, HasSmallImage δ f (D.charts i).solidImage := by
 choose D p q K using fun i => r i (f ∘ (C.charts i).e) ε δ (H i) (u.comp (C.charts i).embeds.continuous.continuousOn
   (fun x y => interior_subset (C.inside i (mem_image_of_mem _ y)))) v
 refine ⟨TorusCompression.composeTori C D, c.append w p, fun ⟨x, t⟩ => Series.exists_plugTemplate C D x t (q _ _), fun ⟨i, j⟩ x u z k =>?_⟩
 rw [Series.image_solidTorus] at u k; obtain ⟨x, t, rfl⟩ := u; obtain ⟨z, w, rfl⟩ := k; exact K i j x t z w

lemma exists_small_child_tori {n : ℕ} (t : IteratedCut n a) (f : OpenSolidTorus → M) (ε δ)
    (p' : OscillationBound f ε n) (c : ContinuousOn f solid) (w : ε<δ) :
    ∃ D, a.Realizable D ∧ HasPlugs D ∧ ∀ i, HasSmallImage δ f (D.charts i).solidImage := by
 -- finite instance issue induction
 induction t generalizing f ε δ with
 | done C h u => exact ⟨C, h, u, fun i x v y b => lt_of_le_of_lt (p' x (interior_subset (C.inside i v)) y (interior_subset (C.inside i b))) w⟩
 | follow a b j _ h r =>
   obtain ⟨C, v, t⟩ := OscillationBound.exists_child_bound f c (show ε < (ε+δ)/2 by linarith) h p'; exact apply_step _ _ _ f c C v t (by linarith) r
 | shift a b j _ h r =>
   obtain ⟨C, v, t⟩ := OscillationBound.realize_with_bound f c (show ε < (ε+δ)/2 by linarith) h p'; exact apply_step _ _ _ f c C v t (by linarith) r
end IteratedCut

lemma eventually_oscillationBound {M} [MetricSpace M] {h : OpenSolidTorus → M}
    (c : Continuous h) {δ : ℝ} (d : 0<δ) :
    ∀ᶠ n : ℕ in atTop, OscillationBound h δ n := by
 obtain ⟨ε, s, p⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (s := EmbeddedArc.parameterInterval) (c.comp aim_up).continuousOn) δ d
 have l : ∀ᶠ n : ℕ in atTop, (1:ℝ)/((n:ℝ)+(n:ℝ)) < ε := by
   obtain ⟨n, v⟩ := exists_nat_gt (1/ε)
   filter_upwards [eventually_ge_atTop n] with k b
   have i : 0 < (n : ℝ) := lt_trans (by positivity) v; have q' : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr b
   rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ s] at v; nlinarith
 filter_upwards [l, eventually_gt_atTop 0] with n v z
 cases n with
 | zero => exfalso; omega
 | succ n =>
  let m := n+1+(n+1); have t : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  let y (x : ℕ) : ℝ := x / (m : ℝ)
  have Y : y m = 1 := div_self t.ne'; have Y' : y 0 = 0 := by simp [y]
  have k : StrictMono y := by intro x q w; unfold y; gcongr
  have a (j : ℕ) (t' : j ≤ m) : SmallPartition (h ∘ coreAt) δ j 0 (y j) := by
    induction j with
    | zero => rw [Y']; exact SmallPartition.nil _
    | succ j IH =>
      have J := Nat.lt_succ_self j; refine (IH (by omega)).append (.put (k J) ?_ (.nil _))
      have L : Icc (y j) (y (j+1)) ⊆ EmbeddedArc.parameterInterval := Icc_subset_Icc (by unfold y; positivity) (Y ▸ k.monotone t')
      intro x w z q; refine (p x (L w) z (L q) ?_).le
      apply lt_of_le_of_lt _ v; rw [← show (m : ℝ) = _ from Nat.cast_add (n+1) (n+1), Real.dist_eq]
      have D : y (j+1)-y j = 1/(m : ℝ) := by unfold y; push_cast; ring
      have b := w.1; have k := w.2; have v := q.1; have V := q.2; apply abs_le.mpr; constructor <;> linarith
  exact ⟨0,by simpa only [Y,zero_add] using a m le_rfl⟩ -- tuple issue

end
end GeometricTopology.TorusCompression

end

end OAI
