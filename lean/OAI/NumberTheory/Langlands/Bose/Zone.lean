module

public import OAI.NumberTheory.Langlands.Bose.Extra

/-!
# Thickening panels

Add common segments to both the old and the new panels to study an
increment. Choose the segments so all endpoints that beat another
can reach to a common highest translate of that other endpoint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

inductive Zone : Fan E → Prop
  | zero : Zone (.single 0)
  | step {Z : Fan E} : Zone Z → ∀ w : AffineEnd E, w.2 < 0 →
      Zone (Z ⊔ Z.move w)

def Fan.Fits (Z : Fan E) (s : Finset (AffineEnd E)) : Prop :=
  ∀ x, ∃ z ∈ Z, Z.prof x = aff z x ∧
    ∀ a ∈ s, ∀ b ∈ s, aff a x ≤ aff b x → ∃ y ∈ Z, a+z = b+y

namespace Zone

omit [InnerProductSpace ℝ E] in
theorem mem {Z : Fan E} (h : Zone Z) : (0 : AffineEnd E) ∈ Z := by
  induction h with
  | zero => simp
  | step _ _ _ ih => exact Fan.mem_max.mpr (.inl ih)

theorem peak {Z : Fan E} (h : Zone Z) : Z.Peak 0 := by
  induction h with
  | zero => exact Fan.peak_single _
  | step _ _ hn ih => exact ih.max (by simpa)

private def enabled (w : AffineEnd E) (x : E) (u : AffineEnd E) : Prop :=
  (u = 0 ∧ aff w x ≤ 0) ∨ (u = w ∧ 0 ≤ aff w x)

private theorem pair {a b : AffineEnd E} (hne : a.2 ≠ b.2) :
    ∃ w : AffineEnd E, w.2 < 0 ∧ ∀ x, ∃ u, enabled w x u ∧
      (aff a x ≤ aff b x → ∃ v, (v = 0 ∨ v = w) ∧ a+u = b+v) := by
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨a-b, sub_neg.mpr h, fun x => ?_⟩
    by_cases l : aff a x ≤ aff b x
    · exact ⟨0, .inl ⟨rfl, by simpa⟩, fun _ => ⟨a-b, .inr rfl, by abel⟩⟩
    · exact ⟨a-b, .inr ⟨rfl, by rw [aff_sub]; linarith⟩, fun h => (l h).elim⟩
  · refine ⟨b-a, sub_neg.mpr h, fun x => ?_⟩
    by_cases l : aff a x ≤ aff b x
    · exact ⟨b-a, .inr ⟨rfl, by simpa⟩, fun _ => ⟨0, .inl rfl, by abel⟩⟩
    · exact ⟨0, .inl ⟨rfl, by rw [aff_sub]; linarith⟩, fun h => (l h).elim⟩

private theorem make (s : Finset (AffineEnd E × AffineEnd E))
    (h : ∀ a b, (a, b) ∈ s → a.2 ≠ b.2) :
    ∃ Z : Fan E, Zone Z ∧ ∀ x, ∃ z ∈ Z, Z.prof x = aff z x ∧
      ∀ a b, (a, b) ∈ s → aff a x ≤ aff b x → ∃ y ∈ Z, a+z = b+y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, zero, fun _ => ⟨0, by simp⟩⟩
  | @insert p s _ ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨Z, hZ, old⟩ := ih fun _ _ h' => h _ _ (Finset.mem_insert_of_mem h')
    obtain ⟨w, hw, k⟩ := pair (h a b (by simp))
    refine ⟨_, hZ.step w hw, fun x => ?_⟩
    obtain ⟨z, hz, e, t⟩ := old x
    obtain ⟨u, hu, r⟩ := k x
    have mem' {y v : AffineEnd E} (hy : y ∈ Z) (hv : v = 0 ∨ v = w) :
        y+v ∈ Z ⊔ Z.move w := by
      rw [Fan.mem_max, Fan.mem_move]
      rcases hv with rfl|rfl
      · left; rwa [add_zero]
      · exact .inr ⟨y, hy, rfl⟩
    have hv : u = 0 ∨ u = w := hu.imp And.left And.left
    refine ⟨z+u, mem' hz hv, ?_, fun c d hm le => ?_⟩
    · rw [Fan.prof_max, Fan.prof_move, e, aff_add]
      rcases hu with ⟨rfl, hu⟩|⟨rfl, hu⟩
      · rw [zero_aff, add_zero, max_eq_left (by linarith)]
      · rw [max_eq_right (by linarith)]
    · rcases Finset.mem_insert.mp hm with he|he
      · cases he
        obtain ⟨v, m, eq⟩ := r le
        exact ⟨z+v, mem' hz m, by rw [add_comm z, ← add_assoc, eq, add_assoc, add_comm v]⟩
      · obtain ⟨y, hy, eq⟩ := t c d he le
        exact ⟨y+u, mem' hy hv, by rw [← add_assoc, eq, add_assoc]⟩

theorem exists_fits (s : Finset (AffineEnd E)) (h : Set.InjOn Prod.snd (s : Set (AffineEnd E))) :
    ∃ Z : Fan E, Zone Z ∧ Z.Fits s := by
  classical
  let t := (s ×ˢ s).filter fun p => p.1.2 ≠ p.2.2
  obtain ⟨Z, hZ, k⟩ := make t (fun _ _ hm => (Finset.mem_filter.mp hm).2)
  refine ⟨Z, hZ, fun x => ?_⟩
  obtain ⟨z, hz, eq, hk⟩ := k x
  refine ⟨z, hz, eq, fun a ha b hb le => ?_⟩
  by_cases e : a.2 = b.2
  · exact ⟨z, hz, by rw [h ha hb e]⟩
  · exact hk _ _ (by simp [t, ha, hb, e]) le

end Zone

namespace Panel
omit [InnerProductSpace ℝ E]

variable {ι : Type} {P Q : Panel E ι} {Z : Fan E}

def thicken (P : Panel E ι) (Z : Fan E) : Panel E ι :=
  ⟨P.J × Z.I, fun i => P.L i.1, fun i => P.e i.1 + Z.e i.2⟩

theorem has_thicken {L c} : (P.thicken Z).Has L c ↔
    ∃ a, P.Has L a ∧ ∃ z ∈ Z, a + z = c := by
  constructor
  · rintro ⟨⟨j, i⟩, rfl, rfl⟩; exact ⟨_, P.has j, _, Z.mem i, rfl⟩
  · rintro ⟨_, ⟨j, rfl, rfl⟩, _, ⟨i, rfl⟩, rfl⟩; exact (P.thicken Z).has (j, i)

theorem le_thicken (P : Panel E ι) (hZ : Zone Z) : P ≤ P.thicken Z :=
  fun _ _ h => has_thicken.mpr ⟨_, h, 0, hZ.mem, add_zero _⟩

theorem has_move {w L c} :
    (P.move w).Has L c ↔ ∃ a, P.Has L a ∧ a+w=c := by
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨_, P.has j, rfl⟩
  · rintro ⟨_, h, rfl⟩; exact h.move w

theorem has_step {w L c} :
    (P.thicken (Z ⊔ Z.move w)).Has L c ↔
      (P.thicken Z + (P.thicken Z).move w).Has L c := by
  rw [has_add, has_move]
  simp only [has_thicken, Fan.mem_max, Fan.mem_move]
  constructor
  · rintro ⟨a, h, z, hz, rfl⟩
    rcases hz with h'|⟨z, hz, rfl⟩
    · exact .inl ⟨_, h, _, h', rfl⟩
    · exact .inr ⟨_, ⟨_, h, _, hz, rfl⟩, add_assoc ..⟩
  · rintro (⟨a, h, z, hz, rfl⟩|⟨_, ⟨a, h, z, hz, rfl⟩, rfl⟩)
    · exact ⟨_, h, _, .inl hz, rfl⟩
    · exact ⟨_, h, _, .inr ⟨_, hz, rfl⟩, (add_assoc ..).symm⟩

end Panel

namespace Roots
open Panel MvPolynomial

variable {ι K : Type} [Fintype ι] [Field K]
  (R : Roots E ι) (σ : Stage E K)

theorem price_congr {P Q}
    (h : ∀ L e, P.Has L e ↔ Q.Has L e) :
    R.price σ P = R.price σ Q :=
  le_antisymm (R.price_mono σ (fun _ _ => (h _ _).mp))
    (R.price_mono σ (fun _ _ => (h _ _).mpr))

theorem thicken_gain (hok : CutOK K R.q) {Z : Fan E} (hZ : Zone Z) :
    ∃ r : ℝ, ∀ P, R.panel ≤ P →
      R.price σ (P.thicken Z) = R.price σ P + r := by
  induction hZ with
  | zero =>
    refine ⟨0, fun P _ => ?_⟩
    rw [EReal.coe_zero, add_zero]
    exact R.price_congr σ fun L c => by simp [has_thicken]
  | @step Z h w hw ih =>
    obtain ⟨r, k⟩ := ih
    refine ⟨r + R.gain σ w, fun P hp => ?_⟩
    rw [R.price_congr σ (fun _ _ => has_step), R.segment σ hok (P.thicken Z)
        (hp.trans (P.le_thicken h)) hw, k P hp, add_assoc, EReal.coe_add]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- If in the thickened old panel we have backup taps over a profile,
then the cost of adding taps to the unthickened panel is bounded by
excess over that (unthickened) profile. -/
theorem backup (hok : CutOK K R.q) (hd : σ.Euclidean)
    {Z : Fan E} (hZ : Zone Z) {P} (hp : R.panel ≤ P)
    {L : ι → ℤ} {G : Fan E}
    (hcov : Covers σ (R.base K σ.b) ((P.thicken Z).sheet σ.b X) (dot L X) G)
    {g : E → ℝ} (hg : ∀ z, G.prof z = g z + Z.prof z)
    {d} (peak : G.Peak d)
    {F : Fan E} (gap : R.q = 0 → F.prof 0 < g 0) :
    R.price σ (P + F.panel L) ≤
      R.price σ P + ↑(∫ z, delta F.prof g z ∂cutNu E σ.b R.q) := by
  obtain ⟨r, k⟩ := R.thicken_gain σ hok hZ
  let Q := (F+Z).panel L
  have le : (P+F.panel L).thicken Z ≤ P.thicken Z + Q := by
    intro M c h
    obtain ⟨a, ha, z, hz, rfl⟩ := has_thicken.mp h
    rw [has_add]
    rcases has_add.mp ha with h|⟨i, rfl, rfl⟩
    · exact .inl (has_thicken.mpr ⟨_, h, _, hz, rfl⟩)
    · exact .inr (Fan.panel_has (Fan.mem_add.mpr ⟨_, F.mem i, _, hz, rfl⟩) _)
  apply (EReal.addLECancellable_coe r).add_le_add_iff_right.mp
  rw [add_right_comm (R.price σ P), ← k _ hp, ← k _ (hp.trans le_add_left)]
  refine (R.price_mono σ le).trans ?_
  rw [price, sheet_add, Fan.panel_sheet]
  have eq : delta (F+Z).prof G.prof = delta F.prof g := by
    ext z; simp only [delta, Fan.prof_add, hg]; grind
  have hid : Hidden R.q (R.base K σ.b) (dot L X) := Hidden.sum hok (fun i => by
    rw [zsmul_eq_mul]
    exact (R.base_hidden _ _ i).mul_left _)
  rw [← eq]
  exact (peak.pays hok hd hid hcov (fun h => by simp [hg, gap h])).le

end Roots
end OAI.NumberTheory.Langlands.Bose
