module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Scan

/-!
# Multiscale matching cost (Paper 2, §16)

We need only **one** cheap threshold, not an integral bound. Apply graph
submodularity from coarse to fine at a threshold given by one-dimensional
averaging (`Scan`). The conclusion is by approximation from the left,
for use with left continuity of the target path and lsc cost.

The source `A` models rational cuts; `B` includes irrational cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Scan

variable {A B : Type} [Preorder A] [SemilatticeSup B]

public structure Multiscale (C : ℝ → A) (V : ℝ → B)
    (f : A → ℝ) (g : B → ℝ) (Ok : B → Prop) (M : ℝ) where
  monoC : Monotone C
  monoV : Monotone V
  nonneg (x) : 0 ≤ f x
  bound (t) : f (C t) ≤ M
  pos : 0 < M
  push : ℕ → A → B
  pole : ℕ → A → ℝ
  map_mono (n) : Monotone (push n)
  interleave (n t) : t ≤ 1 →
    V (t - s n / 64) ≤ push n (C t) ∧ push n (C t) ≤ V (t + s n / 64)
  pole_mono (n) : Monotone (pole n)
  pole_nn (n x) : 0 ≤ pole n x
  pole_bound (n x) : pole n x ≤ 2^n * M
  map_bound (n x) : Ok (push n x) ∧ g (push n x) ≤ f x + pole n x
  graph (n x z u) : Ok u → z ≤ x → push n z ≤ u →
    Ok (u ⊔ push n x) ∧ ∃ y, z ≤ y ∧ y ≤ x ∧
      g (u ⊔ push n x) ≤ g u + f x - f y + (pole n x - pole n y)

namespace Multiscale

variable {C : ℝ → A} {V : ℝ → B}
  {f : A → ℝ} {g : B → ℝ} {Ok : B → Prop} {M : ℝ}
  (D : Multiscale C V f g Ok M)

open Set

-- Open intervals give measurability.
private def gate (_ : Multiscale C V f g Ok M) (n : ℕ) (t : ℝ) : Set A :=
  {x | ∃ a b, t - 2*s n < a ∧ b < t ∧ C a ≤ x ∧ x ≤ C b}

private def m (n : ℕ) (t : ℝ) := sInf (f '' D.gate n t)

private lemma mem (n : ℕ) (t : ℝ) : C (t-s n) ∈ D.gate n t :=
  ⟨_, _, by linarith only [(small n).1], by linarith only [(small n).1], le_rfl, le_rfl⟩

private lemma mle {n t x} (hx : x ∈ D.gate n t) : D.m n t ≤ f x :=
  csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact D.nonneg _⟩ (mem_image_of_mem f hx)

private lemma lem {n t r} (h : ∀ x ∈ D.gate n t, r ≤ f x) : r ≤ D.m n t := by
  apply le_csInf ⟨_, mem_image_of_mem f (D.mem n t)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h _ hx

private lemma approx {n t r} (h : D.m n t < r) : ∃ x ∈ D.gate n t, f x < r := by
  by_contra! e
  exact h.not_ge (D.lem e)

private lemma measurable_m (n : ℕ) : Measurable (D.m n) := by
  apply measurable_of_Iio
  intro r
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨x, ⟨a, b, ha, hb, l, h⟩, hx⟩ := D.approx ht
  refine ⟨Ioo b (a+2*s n), ?_, isOpen_Ioo, hb, sub_lt_iff_lt_add.mp ha⟩
  rintro u ⟨hu, hu'⟩
  exact (D.mle ⟨_, _, sub_lt_iff_lt_add.mpr hu', hu, l, h⟩).trans_lt hx

private lemma mono_m : Monotone D.m := by
  apply monotone_nat_of_le_succ
  intro n t
  apply D.lem
  rintro x ⟨a, b, ha, hb, l, h⟩
  rw [step] at ha
  exact D.mle ⟨_, _, by linarith only [ha, (small n).1], hb, l, h⟩

private def fee (n : ℕ) (t : ℝ) := charge D.m (fun n t => D.pole n (C t)) n t

private def cheap (_ : Multiscale C V f g Ok M) (n : ℕ) (t r : ℝ) :=
  ∃ u, Ok u ∧ V (t-s n) ≤ u ∧ u ≤ V t ∧ g u < r

private lemma next {n t r} (ht : t ≤ 1) (h : D.cheap n t r) :
    D.cheap (n+1) t (r + D.fee n t) := by
  obtain ⟨u, ok, l, h, gu⟩ := h
  have hs := (small n).1
  let v := t - s n / 32
  obtain ⟨x, ⟨a, b, ha, hb, la, ub⟩, hx⟩ := D.approx
    (show D.m (n+2) v < D.m (n+2) v + (r-g u) by linarith only [gu])
  rw [step (n+1), step] at ha
  unfold v at ha hb
  let c := t - (3/2) * s n
  have lo : C (t-s n /16) ≤ x := (D.monoC (by linarith only [ha])).trans la
  have up : x ≤ C v := ub.trans (D.monoC hb.le)
  obtain ⟨ok', y, yl, yu, cost⟩ := D.graph n x (C c) u ok
    ((D.monoC (by unfold c; linarith only [hs])).trans lo)
    ((D.interleave n c (by unfold c; linarith only [ht, hs])).2.trans
      ((D.monoV (by unfold c; linarith only [hs])).trans l))
  refine ⟨_, ok', le_sup_of_le_right ?_, sup_le h ?_, ?_⟩
  · exact (D.monoV (by rw [step]; linarith only [hs])).trans
      ((D.interleave n _ (by linarith only [hs, ht])).1.trans (D.map_mono n lo))
  · exact (D.map_mono n up).trans
      ((D.interleave n _ (by unfold v; linarith only [hs, ht])).2.trans
        (D.monoV (by unfold v; linarith only [hs])))
  · have dy : D.m n v ≤ f y :=
      D.mle ⟨c, b, by unfold c v; linarith only [hs], hb, yl, yu.trans ub⟩
    have p := D.pole_mono n (up.trans (D.monoC (sub_le_self t (by positivity))))
    have q := D.pole_mono n ((D.monoC
      (show t-3*s n ≤ c by unfold c; linarith only [hs])).trans yl)
    unfold fee charge
    linarith only [dy, p, q, hx, cost]

private lemma start (t : ℝ) (ht : t ≤ 1) : D.cheap 0 t (3*M + 0) := by
  have s0 : s 0 = 1 := pow_zero _
  have i := D.interleave 0 (t-1/2) (by linarith)
  obtain ⟨ok, h⟩ := D.map_bound 0 (C (t-1/2))
  refine ⟨_, ok, (D.monoV (by linarith)).trans i.1, i.2.trans (D.monoV (by linarith)), ?_⟩
  exact h.trans_lt ((add_le_add (D.bound _) (D.pole_bound ..)).trans_lt
    (by rw [pow_zero]; linarith only [D.pos]))

include D

public theorem exists_cheap :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ n, ∃ u, Ok u ∧ V (t-s n) ≤ u ∧ u ≤ V t ∧ g u ≤ 14*M := by
  obtain ⟨t, ht, r, r0, add, bound⟩ := Scan.choose D.m (fun n t => D.pole n (C t)) D.pos
    D.measurable_m (fun _ _ => D.lem fun _ _ => D.nonneg _)
    (fun _ _ => (D.mle (D.mem ..)).trans (D.bound _))
    (fun _ _ => D.pole_nn ..) (fun _ _ => D.pole_bound ..) D.mono_m
    (fun n => (D.pole_mono n).comp D.monoC)
  have h n : D.cheap n t (3*M + r n) := by
    induction n with
    | zero => rw [r0]; exact D.start t ht.2
    | succ n ih =>
      rw [← add n, ← add_assoc]
      exact D.next ht.2 ih
  refine ⟨t, ht, fun n => ?_⟩
  obtain ⟨u, a, b, c, d⟩ := h n
  exact ⟨u, a, b, c, by linarith only [d, bound n]⟩

end Multiscale
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
