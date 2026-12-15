module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeDisplacement

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

/-- Make a diagonal choice respecting countably many eventual truths. -/
theorem diagonal (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : ∀ d, ∀ᶠ k in atTop, ∀ᶠ i in u, p d k i) :
    ∃ k : ι → ℕ, ∀ d, ∀ᶠ i in u, p d (k i) i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  have hfin (m : ℕ) : ∃ k, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i :=
    (show ∀ᶠ k in atTop, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i from
      by simp only [eventually_all]; exact fun _ => h _).exists
  choose k hk using hfin
  let q i m := ∀ j : Fin m, p (d j) (k m) i
  let m i := Nat.findGreatest (q i) (n i)
  refine ⟨k ∘ m, fun d' => ?_⟩
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk (j+1), hn.eventually (eventually_ge_atTop (j+1))] with i hi hni
  have hj : j+1 ≤ m i := Nat.le_findGreatest hni hi
  have hq : q i (m i) := Nat.findGreatest_spec hni hi
  exact hq ⟨j,hj⟩

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    (F : ℕ → Probe L I X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F n).Close P (Asymptotic.const u ε) := by
  let G n := (F n).rep
  choose N hN using h
  have hpair {ε : ℝ} (he : 0 < ε) {m k : ℕ} (hm : N ε he ≤ m) (hk : N ε he ≤ k) :
      ∀ᶠ i in u, Raw.defectAt I (G m) (G k) i ≤ ε + ε := by
    have hh : (mk I (G m)).defect (mk I (G k)) ≤ Asymptotic.const u ε := by
      simpa [G] using hN ε he m hm k hk
    rw [defect_eq_mk, ← Asymptotic.mk_const] at hh
    exact Asymptotic.mk_le.mp hh ε he
  let p (z : ℚ × ℕ) k i :=
    ∀ hq : (0 : ℝ) < z.1,
      Good ((G k).b i) z.1 ∧
      (N z.1 hq ≤ z.2 →
        Raw.defectAt I (G z.2) (G k) i ≤ z.1 + (z.1 : ℝ) ∧
        Raw.defectAt I (G k) (G z.2) i ≤ z.1 + (z.1 : ℝ))
  obtain ⟨k,hk⟩ := diagonal hu p (by
    intro z
    simp only [p, eventually_all, eventually_and]
    intro hq
    exact ⟨.of_forall fun k => (G k).valid _ hq, fun hm =>
      ⟨(eventually_ge_atTop _).mono fun _ h => hpair hq hm h,
       (eventually_ge_atTop _).mono fun _ h => hpair hq h hm⟩⟩)
  let P : Raw L X := {
    Y i := (G (k i)).Y i
    B i := (G (k i)).B i
    addB i := (G (k i)).addB i
    b i := (G (k i)).b i
    valid := by
      intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      exact (hk (q,0)).mono fun _ hi => good_mono (hi hq).1 hqe.le
  }
  have e (i : ι) : P.entry i = (G (k i)).entry i := rfl
  refine ⟨mk I P, fun ε hε => ?_⟩
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn (half_pos hε)
  have h2 : (q : ℝ) + q ≤ ε := by linarith
  filter_upwards [eventually_ge_atTop (N q hq)] with m hm
  have hmk : mk I (G m) = F m := mk_rep _
  rw [← hmk, Close, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_const]
  refine ⟨Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_),
    Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_)⟩
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).1.trans h2
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).2.trans h2

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
