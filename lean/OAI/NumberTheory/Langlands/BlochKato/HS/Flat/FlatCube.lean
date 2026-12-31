module

public import OAI.NumberTheory.Langlands.BlochKato.HS.TubeBounds
public import OAI.NumberTheory.Langlands.BlochKato.HS.BoxMetric
import Mathlib.Tactic.Module

/-!
# Testing large boxes in a flat

Points of the limiting flat have uniformly bounded motion; so averaging
over arbitrarily large boxes suppresses the effect of this motion on
sensor readings. We lift a box by choosing representatives at its
vertices only, then interpolating; we check closeness to the flat even
at varying parameters in the cube.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology RealInnerProductSpace

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Flat
variable {n : ℕ}

/-- Coordinates in a flat parallelepiped. -/
def span (x : E) (g : Fin n → E) (p : Fin n → ℝ) : E := x + ∑ j, p j • g j

def indicator (a : Fin n → Bool) (j : Fin n) : ℝ := if a j then 1 else 0

lemma span_faces (x : E) (g : Fin n → E) (p) (j) :
    span x g (Function.update p j 1) - span x g (Function.update p j 0) = g j := by
  rw [span, span, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ h
    simp only [Function.update_of_ne h, sub_self]

lemma edges (x : E) (g : Fin n → E) (a) (j) :
    dist (span x g (indicator (Function.update a j false)))
      (span x g (indicator (Function.update a j true))) = ‖g j‖ := by
  have h b : indicator (Function.update a j b) =
      Function.update (indicator a) j (if b then 1 else 0) := by
    funext i
    by_cases hi : i = j <;> simp [indicator,hi]
  rw [dist_comm, dist_eq_norm, h, h]
  simp [span_faces]

private def base (x : E) (g : Fin (n+1) → E) (b : Bool) :=
  x + (if b then (1:ℝ) else 0) • g 0

private lemma span_vertex_face (x : E) (g : Fin (n+1) → E) (b a) :
    span x g (indicator (Fin.cons b a)) =
      span (base x g b) (fun j => g j.succ) (indicator a) := by
  rw [span, Fin.sum_univ_succ, span, ← add_assoc]
  simp only [indicator, Fin.cons_zero, Fin.cons_succ, base]

private lemma span_mix (x : E) (g : Fin (n+1) → E) (q) :
    span x g q = mix (span (base x g false) (fun j => g j.succ) (fun j => q j.succ))
      (span (base x g true) (fun j => g j.succ) (fun j => q j.succ)) (q 0) := by
  simp only [span, base, mix, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_succ]
  module

/-- Realization of the vertices. -/
def Lifts (v : Flat U S E) (x : E) (g : Fin n → E) (B : ∀ i, Box n (S i).X) : Prop :=
  ∀ a, v.Sep (fun i => B i a) (v.pt (span x g (indicator a))) 0

variable {v : Flat U S E} {x : E} {g : Fin n → E} {B : ∀ i, Box n (S i).X}

lemma Lifts.sep_eval (h : v.Lifts x g B)
    {p : I → Fin n → ℝ} {q} (ht : Tendsto p U.f (𝓝 q)) (hp : ∀ᶠ i in U.f, InCube (p i)) :
    v.Sep (fun i => (B i).eval (p i)) (v.pt (span x g q)) 0 := by

  induction n generalizing x with
  | zero =>
    simp only [Box.eval]
    convert h (fun j => j.elim0) using 1
    simp [span]
  | succ n ih =>
    rw [tendsto_pi_nhds] at ht
    have hf (b) : v.Lifts (base x g b) (fun j => g j.succ) (fun i => (B i).face b) := by
      intro a
      rw [← span_vertex_face]
      exact h _
    have ht' : Tendsto (fun i j => p i (Fin.succ j)) U.f (𝓝 (fun j => q j.succ)) :=
      tendsto_pi_nhds.mpr fun j => ht j.succ
    have hi (b) := ih (hf b) ht' (hp.mono fun _ h' j => h' j.succ)
    simp only [Box.eval_succ]
    rw [span_mix x g q]
    exact sep_mix (((v.sep_pt _ _).of_left (hi false).symm).of_right (hi true).symm)
      ((v.sep_pt _ _).of_left (hi false).symm) ((v.sep_pt _ _).of_left (hi true).symm)
      (ht 0) (hp.mono fun _ h' => h' 0)

lemma Lifts.edges (h : v.Lifts x g B) {r} (hr : ∀ j, ‖g j‖ < r) :
    ∀ᶠ i in U.f, (B i).Edges (r * (S i).t) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun j => ?_
  have hf b := h (Function.update a j b)
  have ht := ((v.sep_pt _ _).of_left (hf false).symm).of_right (hf true).symm
  rw [Flat.edges] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (hr j))] with i hi
  exact (div_le_iff₀ (S i).t_pos).mp (le_of_lt hi)

private lemma ultra_imp {p q : I → Prop}
    (h : (∀ᶠ i in U.f, p i) → ∀ᶠ i in U.f, q i) :
    ∀ᶠ i in U.f, p i → q i := by
  by_cases hp : ∀ᶠ i in U.f, p i
  · exact (h hp).mono fun _ hi _ => hi
  · exact (Ultrafilter.eventually_not.mpr hp).mono fun _ hi hi' => (hi hi').elim

private lemma ultra_cube {p : I → Fin n → ℝ} (hp : ∀ᶠ i in U.f, InCube (p i)) :
    ∃ q, Tendsto p U.f (𝓝 q) := by
  obtain ⟨q,-,hq⟩ := compact_ultra isCompact_Icc
    (hp.mono fun i => (inCube_iff_mem_Icc (p i)).mp)
  exact ⟨q,hq⟩

lemma Lifts.read (h : v.Lifts x g B) (s : Sensor v) (j) :
    ∀ᶠ i in U.f, ∀ p, InCube p →
      s.response (g j) - (2 * s.err + 1) ≤
        ⟪s.w i, (S i).d ((S i).P ((B i).eval (Function.update p j 1))) -
          (S i).d ((S i).P ((B i).eval (Function.update p j 0)))⟫ / (S i).t := by
  refine U.eventually_forall.mpr fun p => ultra_imp fun hp => ?_
  obtain ⟨q, ht⟩ := ultra_cube hp
  have ht' t : Tendsto (fun i => Function.update (p i) j t) U.f
      (𝓝 (Function.update q j t)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : k = j

    · simp only [hk, Function.update_self]; exact tendsto_const_nhds
    · simp only [Function.update_of_ne hk]; exact tendsto_pi_nhds.mp ht k
  rw [← span_faces x g q j]
  exact s.read_bound
    (h.sep_eval (ht' 1) (hp.mono fun _ hi => hi.update _ ⟨zero_le_one, le_rfl⟩))
    (h.sep_eval (ht' 0) (hp.mono fun _ hi => hi.update _ ⟨le_rfl, zero_le_one⟩))

variable [U.CI]

private lemma infinitesimal (U : UFrame I) [U.CI] :
    ∃ r : I → ℝ, (∀ i, 0 < r i) ∧ Tendsto r U.f (𝓝 0) := by
  obtain ⟨m,hm⟩ := UFrame.CI.exists_tendsto U
  exact ⟨fun i => 1/((m i:ℝ)+1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm⟩

lemma Lifts.surplus (h : v.Lifts x g B) (hl : 0 < lam)
    {e} (he : v.budget v.h - c < e) :
    ∀ᶠ i in U.f, ∃ ε > 0, ∀ p, InCube p → ∀ y, dist y ((B i).eval p) < ε →
      (S i).Surplus y e := by
  obtain ⟨r,hr,ht⟩ := infinitesimal U
  suffices H : ∀ᶠ i in U.f, ∀ p, InCube p → ∀ y, dist y ((B i).eval p) < r i * (S i).t →
      (S i).Surplus y e from H.mono fun i hi => ⟨_,mul_pos (hr i) (S i).t_pos,hi⟩
  have : ∀ i, Nonempty (S i).X := fun i => ⟨v.pt x i⟩

  refine U.eventually_forall.mpr fun p => ultra_imp fun hp =>
    U.eventually_forall.mpr fun y => ultra_imp fun hy => ?_
  obtain ⟨q,hq⟩ := ultra_cube hp
  have hs : v.Sep y (fun i => (B i).eval (p i)) 0 :=
    squeeze_zero' (Eventually.of_forall fun i => (S i).sep_nonneg ..)
      (hy.mono fun i hi => (div_le_iff₀ (S i).t_pos).mpr hi.le) ht
  exact ((h.sep_eval hq hp).of_left hs.symm).surplus hl he

lemma exists_lifts (v : Flat U S E) (x : E) (g : Fin n → E) :
    ∃ B, v.Lifts x g B ∧ ∀ i a, B i a ∈ (S i).simple := by
  obtain ⟨r,hr,ht⟩ := infinitesimal U
  have h (i) (a) : ∃ z ∈ (S i).simple,
      (S i).sep z (v.pt (span x g (indicator a)) i) ≤ r i := by
    obtain ⟨z,hz,hz'⟩ := Metric.dense_iff.mp (S i).dense (v.pt (span x g (indicator a)) i)
      (r i * (S i).t) (mul_pos (hr i) (S i).t_pos)
    exact ⟨z,hz',(div_le_iff₀ (S i).t_pos).mpr (Metric.mem_ball.mp hz).le⟩
  choose B h₁ h₂ using h
  exact ⟨B, fun a => squeeze_zero (fun i => (S i).sep_nonneg ..) (fun i => h₂ i a) ht, h₁⟩

end Flat
end OAI.NumberTheory.Langlands.BlochKato.HS
