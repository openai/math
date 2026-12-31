module

public import Mathlib.Algebra.CharP.Algebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Fog

/-!
# Evaluation by uniform approximation at the Gauss point
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology

namespace Mist

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (d : Disk K)
variable {L : Type} [NormedField L]

/-- Approximation on some fronds by a perfected rational function. -/
def Near (f : K → K) (ε : ℝ) (n : ℕ) (p q : K[X]) : Prop :=
  ∃ g : K → K, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in d.fronds,
    g z ^ (ringExpChar K ^ n) * q.eval z = p.eval z ∧
    δ ≤ ‖q.eval z‖ ∧ dist (f z) (g z) ≤ ε

lemma near_exists (f : clearing d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n p q, Near d f.val ε n p q := by
  obtain ⟨_,hD,h⟩ := f.property
  obtain ⟨g,⟨n,_,hp,_,hq,δ,hδ,r⟩,e⟩ := h _ hε
  obtain ⟨p,rfl⟩ := mem_poly.mp hp
  obtain ⟨q,rfl⟩ := mem_poly.mp hq
  exact ⟨n,p,q,g,δ,hδ, mem_of_superset hD (fun z hz ↦ ⟨(r z hz).1, (r z hz).2, e z hz⟩)⟩

/-- Criterion characterizing evaluation by uniform approximation. -/
def Reads (i : K →+* L) (t : L) (f : K → K) (x : L) : Prop :=
  ∀ ε n p q, Near d f ε n p q →
    q.eval₂ i t ≠ 0 ∧ ∃ y : L,
      y ^ (ringExpChar K ^ n) * q.eval₂ i t = p.eval₂ i t ∧ dist x y ≤ ε

theorem read_unique (i : K →+* L) (t : L) (f : clearing d) {x x' : L}
    (h : Reads d i t f.val x) (h' : Reads d i t f.val x') : x = x' := by
  have := expChar_of_injective_ringHom i.injective (ringExpChar K)
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,p,q,r⟩ := near_exists d f _ (half_pos hε)
  obtain ⟨ne,y,ey,hy⟩ := h _ _ _ _ r
  obtain ⟨_,y',ey',hy'⟩ := h' _ _ _ _ r
  have : y = y' := iterateFrobenius_inj _ (ringExpChar K) n
    (mul_right_cancel₀ ne (ey.trans ey'.symm))
  subst y'
  rw [zero_add]
  exact (dist_triangle_right x x' y).trans ((add_le_add hy hy').trans_eq (add_halves _))

theorem see_reads (f : clearing d) :
    Reads d (algebraMap K _) (eta d) f.val (see d f) := by
  rintro ε n p q ⟨g,δ,hδ,h⟩
  let G : clearing d := ⟨g, _, h, PerfOn.approx
    ⟨n, _, mem_poly.mpr ⟨p,rfl⟩, _, mem_poly.mpr ⟨q,rfl⟩, δ,hδ,
      fun _ hz ↦ ⟨hz.1,hz.2.1⟩⟩⟩
  let T : clearing d := ⟨id, germ_le d (line_regOn_id d.g (Set.mem_univ _))⟩
  have ee (p : K[X]) : p.eval₂ (algebraMap K _) (eta d) = see d (aeval T p) :=
    aeval_algHom_apply (see d) T p
  have ea (p : K[X]) (z : K) : (aeval T p).val z = p.eval z :=
    (aeval_algHom_apply ((Pi.evalAlgHom K _ z).comp (clearing d).val) T p).symm
  rw [ee, ee]
  refine ⟨?_, see d G, ?_, ?_⟩
  · refine norm_pos_iff.mp <| hδ.trans_le <| ge_of_tendsto (altitude_observe d _) ?_
    exact h.mono fun z hz ↦ by rw [ea]; exact hz.2.1
  · rw [← map_pow, ← map_mul]
    apply see_congr
    filter_upwards [h] with z hz
    change _ * (aeval T q).val z = _
    rw [ea, ea]
    exact hz.1
  · rw [dist_eq_norm_sub, ← map_sub]
    exact le_of_tendsto (altitude_observe d _)
      (h.mono fun _ hz ↦ (dist_eq_norm_sub ..).symm.trans_le hz.2.2)

omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem Reads.map {i : K →+* L} {t : L} {f : K → K} {x : L}
    (h : Reads d i t f x)
    {M : Type} [NormedField M] (j : L →+* M) (hj : ∀ y, ‖j y‖ = ‖y‖) :
    Reads d (j.comp i) (j t) f (j x) := by
  intro ε n p q r
  obtain ⟨ne,y,e,le⟩ := h _ _ _ _ r
  rw [← hom_eval₂, ← hom_eval₂]
  refine ⟨(_root_.map_ne_zero j).mpr ne, j y, ?_, ?_⟩
  · rw [← map_pow, ← map_mul, e]
  · rwa [dist_eq_norm_sub, ← map_sub, hj, ← dist_eq_norm_sub]
