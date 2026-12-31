module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLift

-- internal

/-!
# Integer Sobolev multiplication on bounded Lipschitz domains and in germs

`HGeom` is a quantitative bounded-geometry condition; see `Sob.R`.
For level-preserving operations (`.mul` etc.), we use the familiar
algebra threshold d/2. `.bilinear` takes three levels.

The estimates descend quickly from torus `Mul`. Apply the common
lift to each component of both factors (`uniform`); a bound on that
scalar product on the torus pulls back via `mul_unpack`. Thus general
mixed tame estimates (`hNorm_bilinear_mixed`). All geometry losses
here are polynomial in L.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set

variable {d a b c n : ℕ} {s : Set (X d)} {x : X d} {L : ℝ}

variable (E F G : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

-- begin internal

open MeasureTheory Filter Torus

namespace IntProduct
open scoped Price

private theorem agreement {u v : D d} (hu : (tor d).Has 0 u) (hv : (tor d).Has 0 v)
    (h : (tor d).Has 0 (mulD u v)) (hL : 1 ≤ L) :
    ∀ᵐ x ∂volIn s, reprD (mulD u v) (L⁻¹ • x) = reprD u (L⁻¹ • x) * reprD v (L⁻¹ • x) := by
  have e : reprD (mulD u v) =ᵐ[volIn univ] (fun x => reprD u x * reprD v x) := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet,
      ← eqIn_fc_per_iff (per_reprD _) (integrable_reprD _)
        ((per_reprD u).mul (per_reprD v)) ((memLp_reprD u).integrable_mul (memLp_reprD v)),
      eqIn_univ, fc_reprD h, fc_mul (memLp_reprD u) (memLp_reprD v),
      fc_reprD hu, fc_reprD hv]
  exact (hPull_dilate (s := s) (inv_ne_zero (one_pos.trans_le hL).ne')
    (fun _ _ => mem_univ _)).ae e

private theorem mul_unpack {f g : X d → ℝ} (hf : MemH a f s) (hg : MemH b g s)
    (hs : HGeom s L) {A : ℝ} (h : (tor d).Bd c (mulD (hLift s L f) (hLift s L g)) A) :
    MemH c (f*g) s ∧ hNorm c (f*g) s ≤ unpackCost d c * L^d * A := by
  have e := agreement (s := s) ((hf.lift hs).has.lower (by positivity))
    ((hg.lift hs).has.lower (by positivity)) (h.has.lower (by positivity)) hs.one_le
  have ea : hUnpack L (mulD (hLift s L f) (hLift s L g)) =ᵐ[volIn s] f*g := by
    filter_upwards [e, hf.ae_lift hs, hg.ae_lift hs,
      ae_restrict_mem isOpen_interior.measurableSet] with x he ef eg hx
    rw [hUnpack_apply _ hs.one_le (hs.small x (interior_subset hx)), he, ef, eg]
    simp
  have hu := h.has.unpack hs.one_le
  have hs' := hu.mono (subset_univ s)
  exact ⟨hs'.congr ea, (hs'.norm_congr ea).symm.le.trans
    ((hu.norm_mono (subset_univ s)).trans (h.unpack_le hs.one_le))⟩

open Auer Module

private theorem uniform (d n : ℕ) :
    ∃ (N : ℕ) (P : ℝ), 0 < P ∧ ∀ j ≤ n, ∀ ⦃E : Type⦄
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      ⦃s : Set (X d)⦄ ⦃L⦄ ⦃f : X d → E⦄,
      HGeom s L → MemH j f s → ∀ i,
        (tor d).Bd j (hLift s L (proj E i ∘ f)) (P * L^N * hNorm j f s) := by
  choose C hC H using liftCost_bound d
  obtain ⟨K, hK⟩ := ((Set.finite_Iic n).image C).bddAbove
  refine ⟨liftExp d * (n+1), max 1 K, by positivity, ?_⟩
  intro j hj E _ _ _ s L f hs hf i
  have := hs.one_le
  refine ((hf.clm (proj E i)).lift hs).mono
    (mul_le_mul ((H j L hs.one_le).trans ?_)
      ((hf.norm_clm _).trans (mul_le_of_le_one_left (hNorm_nonneg ..) (proj_le E i)))
      (hNorm_nonneg ..) (by positivity))
  gcongr
  exact le_max_of_le_right (hK ⟨_, hj, rfl⟩)

private abbrev Pairs (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Fin (finrank ℝ E) × Fin (finrank ℝ F)

omit [FiniteDimensional ℝ G] in
private theorem drops (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ slot : Pairs E F → ℝ →L[ℝ] G, (∀ ij, ‖slot ij‖ ≤ ‖B‖) ∧ ∀ x y,
      B x y = ∑ ij, slot ij (proj E ij.1 x * proj F ij.2 y) := by
  refine ⟨fun ij => .toSpanSingleton ℝ (B (basis E ij.1) (basis F ij.2)), ?_, ?_⟩
  · rintro ⟨i, j⟩
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact (B.le_opNorm₂ _ _).trans
      ((mul_le_of_le_one_right (by positivity) (basis_le F j)).trans
        (mul_le_of_le_one_right (norm_nonneg B) (basis_le E i)))
  · intro x y
    conv => lhs; rw [← Auer.sum x, ← Auer.sum y]
    rw [map_sum B, sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [incl_apply, map_smul, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      mul_smul]
    exact smul_comm ..

private theorem assemble {f : X d → E} {g : X d → F} (B : E →L[ℝ] F →L[ℝ] G)
    {R : ℝ} (h : ∀ i j,
      MemH c ((proj E i ∘ f) * (proj F j ∘ g)) s ∧
      hNorm c ((proj E i ∘ f) * (proj F j ∘ g)) s ≤ R) :
    MemH c (fun x => B (f x) (g x)) s ∧
    hNorm c (fun x => B (f x) (g x)) s ≤ Fintype.card (Pairs E F) * (‖B‖ * R) := by
  obtain ⟨slot, bound, decomp⟩ := drops E F G B
  obtain ⟨m, l⟩ := memH_of_decomp (G := fun _ => ℝ) slot (fun ij => (h ij.1 ij.2).1)
    (f := fun x => B (f x) (g x)) (fun x => decomp (f x) (g x))
  refine ⟨m, l.trans ?_⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ij _ =>
    mul_le_mul (bound ij) (h ij.1 ij.2).2 (hNorm_nonneg ..) (norm_nonneg B)

private theorem vector (d a b a' b' c : ℕ)
    (ha : c ≤ a) (hb : c ≤ b) (ha' : a' ≤ a) (hb' : b' ≤ b)
    (had : d + 2*c < 2*(a+b')) (hbd : d + 2*c < 2*(a'+b)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃s : Set (X d)⦄ ⦃L f g⦄,
        HGeom s L → MemH a f s → MemH b g s →
        MemH c (fun x => B (f x) (g x)) s ∧
        hNorm c (fun x => B (f x) (g x)) s ≤
          C * L^N * ‖B‖ * (hNorm a f s * hNorm b' g s + hNorm a' f s * hNorm b g s) := by
  obtain ⟨N, P, _, H⟩ := uniform d (a+b)
  obtain ⟨Q, _, HQ⟩ := bd_mulD_mixed d a b a' b' c
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by positivity) (by positivity)
    (by price only [had]) (by price only [hbd])
  let C := Fintype.card (Pairs E F) * (unpackCost d c * Q * P * P)
  refine ⟨d+N+N, max 1 C, by positivity, fun B s L f g hs hf hg => ?_⟩
  obtain ⟨m, l⟩ := assemble E F G B fun i j =>
    mul_unpack (hf.clm _) (hg.clm _) hs (HQ
      (H a (by omega) hs hf i) (H b (by omega) hs hg j)
      (H a' (by omega) hs (hf.of_le ha') i) (H b' (by omega) hs (hg.of_le hb') j))
  have nn := add_nonneg (mul_nonneg (hNorm_nonneg a f s) (hNorm_nonneg b' g s))
    (mul_nonneg (hNorm_nonneg a' f s) (hNorm_nonneg b g s))
  have := hs.one_le
  refine ⟨m, l.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)) (norm_nonneg B)) nn))⟩
  unfold C; ring

end IntProduct

open IntProduct Topology

-- end internal

theorem hNorm_bilinear (d a b c : ℕ)
    (ha : c ≤ a) (hb : c ≤ b) (hab : d + 2*c < 2*(a+b)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃s : Set (X d)⦄ ⦃L f g⦄,
        HGeom s L → MemH a f s → MemH b g s →
        hNorm c (fun x => B (f x) (g x)) s ≤
          C * L^N * ‖B‖ * hNorm a f s * hNorm b g s := /-impl-/ by
  obtain ⟨N, P, hP, H⟩ := vector E F G d a b a b c ha hb le_rfl le_rfl hab hab
  exact ⟨N, 2*P, by positivity, fun B _ _ _ _ hs hf hg =>
    (H B hs hf hg).2.trans (le_of_eq (by ring))⟩

/-- Mixed tame estimate. -/
theorem hNorm_bilinear_mixed (d a b a' b' c : ℕ)
    (ha : c ≤ a) (hb : c ≤ b) (ha' : a' ≤ a) (hb' : b' ≤ b)
    (had : d + 2*c < 2*(a+b')) (hbd : d + 2*c < 2*(a'+b)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃s : Set (X d)⦄ ⦃L f g⦄,
        HGeom s L → MemH a f s → MemH b g s →
        hNorm c (fun x => B (f x) (g x)) s ≤
          C * L^N * ‖B‖ * (hNorm a f s * hNorm b' g s + hNorm a' f s * hNorm b g s) := /-impl-/ by
  obtain ⟨N, P, hP, H⟩ := vector E F G d a b a' b' c ha hb ha' hb' had hbd
  exact ⟨N, P, hP, fun B _ _ _ _ hs hf hg => (H B hs hf hg).2⟩

theorem hNorm_bilinear_tame (d n r : ℕ) (hr : d < 2*r) (hn : r ≤ n) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃s : Set (X d)⦄ ⦃L f g⦄,
        HGeom s L → MemH n f s → MemH n g s →
        hNorm n (fun x => B (f x) (g x)) s ≤
          C * L^N * ‖B‖ * (hNorm n f s * hNorm r g s + hNorm r f s * hNorm n g s) := /-impl-/ by
  exact hNorm_bilinear_mixed E F G d n n r r n le_rfl le_rfl hn hn (by omega) (by omega)

section Closure

variable {E F G} {f : X d → E} {g : X d → F}

theorem MemH.bilinear (hf : MemH a f s) (hg : MemH b g s) (hs : HGeom s L)
    (B : E →L[ℝ] F →L[ℝ] G) (ha : c ≤ a) (hb : c ≤ b) (hab : d + 2*c < 2*(a+b)) :
    MemH c (fun x => B (f x) (g x)) s := /-impl-/ by
  obtain ⟨_, _, _, H⟩ := vector E F G d a b a b c ha hb le_rfl le_rfl hab hab
  exact (H B hs hf hg).1

theorem HOn.bilinear (hf : HOn a f s) (hg : HOn b g s) (hs : HGeom s L)
    (B : E →L[ℝ] F →L[ℝ] G) (ha : c ≤ a) (hb : c ≤ b) (hab : d + 2*c < 2*(a+b)) :
    HOn c (fun x => B (f x) (g x)) s := /-impl-/ by
  exact ⟨hf.1.bilinear hg.1 hs B ha hb hab, (B.continuous.comp_continuousOn hf.2).clm_apply hg.2⟩

theorem HAt.bilinear (hf : HAt a f x) (hg : HAt b g x)
    (B : E →L[ℝ] F →L[ℝ] G) (ha : c ≤ a) (hb : c ≤ b) (hab : d + 2*c < 2*(a+b)) :
    HAt c (fun x => B (f x) (g x)) x := /-impl-/ by
  obtain ⟨s, ns, hs⟩ := hf
  obtain ⟨t, nt, ht⟩ := hg
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem ns nt)
  obtain ⟨_, hB⟩ := (lipDomain_ball x hr).hGeom Metric.isBounded_ball
  exact ⟨_, Metric.ball_mem_nhds _ hr, (hs.mono (h.trans inter_subset_left)).bilinear
    (ht.mono (h.trans inter_subset_right)) hB B ha hb hab⟩

theorem HNear.bilinear (hf : HNear a f s) (hg : HNear b g s)
    (B : E →L[ℝ] F →L[ℝ] G) (ha : c ≤ a) (hb : c ≤ b) (hab : d + 2*c < 2*(a+b)) :
    HNear c (fun x => B (f x) (g x)) s := /-impl-/ by
  intro x hx
  obtain ⟨t, nt, f', hf', ef⟩ := hf x hx
  obtain ⟨u, nu, g', hg', eg⟩ := hg x hx
  obtain ⟨v, nv, h⟩ := HAt.bilinear ⟨_, nt, hf'⟩ ⟨_, nu, hg'⟩ B ha hb hab
  refine ⟨_, inter_mem (inter_mem nt nu) nv, _, h.mono inter_subset_right, fun y hy => ?_⟩
  exact congrArg₂ (fun p q => B p q) (ef ⟨hy.1, hy.2.1.1⟩) (eg ⟨hy.1, hy.2.1.2⟩)

end Closure

/-! A uniform set of wrappers for the common algebra-threshold case. -/

section Mul

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {f g : X d → A}

theorem MemH.mul (hf : MemH n f s) (hg : MemH n g s) (hs : HGeom s L)
    (hn : d < 2*n) : MemH n (fun x => f x * g x) s := /-impl-/ by
  exact hf.bilinear hg hs (.mul ℝ A) le_rfl le_rfl (by omega)

theorem HOn.mul (hf : HOn n f s) (hg : HOn n g s) (hs : HGeom s L)
    (hn : d < 2*n) : HOn n (fun x => f x * g x) s := /-impl-/ by
  exact hf.bilinear hg hs (.mul ℝ A) le_rfl le_rfl (by omega)

theorem HAt.mul (hf : HAt n f x) (hg : HAt n g x)
    (hn : d < 2*n) : HAt n (fun x => f x * g x) x := /-impl-/ by
  exact hf.bilinear hg (.mul ℝ A) le_rfl le_rfl (by omega)

theorem HNear.mul (hf : HNear n f s) (hg : HNear n g s)
    (hn : d < 2*n) : HNear n (fun x => f x * g x) s := /-impl-/ by
  exact hf.bilinear hg (.mul ℝ A) le_rfl le_rfl (by omega)

end Mul

section Apply

variable {E F} {f : X d → E →L[ℝ] F} {g : X d → E} {u : X d → ℝ}

theorem MemH.clm_apply (hf : MemH n f s) (hg : MemH n g s) (hs : HGeom s L)
    (hn : d < 2*n) : MemH n (fun x => f x (g x)) s := /-impl-/ by
  exact hf.bilinear hg hs (.id ℝ _) le_rfl le_rfl (by omega)

theorem HOn.clm_apply (hf : HOn n f s) (hg : HOn n g s) (hs : HGeom s L)
    (hn : d < 2*n) : HOn n (fun x => f x (g x)) s := /-impl-/ by
  exact hf.bilinear hg hs (.id ℝ _) le_rfl le_rfl (by omega)

theorem HAt.clm_apply (hf : HAt n f x) (hg : HAt n g x)
    (hn : d < 2*n) : HAt n (fun x => f x (g x)) x := /-impl-/ by
  exact hf.bilinear hg (.id ℝ _) le_rfl le_rfl (by omega)

theorem HNear.clm_apply (hf : HNear n f s) (hg : HNear n g s)
    (hn : d < 2*n) : HNear n (fun x => f x (g x)) s := /-impl-/ by
  exact hf.bilinear hg (.id ℝ _) le_rfl le_rfl (by omega)

theorem MemH.smul_field (hu : MemH n u s) (hg : MemH n g s) (hs : HGeom s L)
    (hn : d < 2*n) : MemH n (fun x => u x • g x) s := /-impl-/ by
  exact hu.bilinear hg hs (.lsmul ℝ ℝ) le_rfl le_rfl (by omega)

theorem HOn.smul_field (hu : HOn n u s) (hg : HOn n g s) (hs : HGeom s L)
    (hn : d < 2*n) : HOn n (fun x => u x • g x) s := /-impl-/ by
  exact hu.bilinear hg hs (.lsmul ℝ ℝ) le_rfl le_rfl (by omega)

theorem HAt.smul_field (hu : HAt n u x) (hg : HAt n g x)
    (hn : d < 2*n) : HAt n (fun x => u x • g x) x := /-impl-/ by
  exact hu.bilinear hg (.lsmul ℝ ℝ) le_rfl le_rfl (by omega)

theorem HNear.smul_field (hu : HNear n u s) (hg : HNear n g s)
    (hn : d < 2*n) : HNear n (fun x => u x • g x) s := /-impl-/ by
  exact hu.bilinear hg (.lsmul ℝ ℝ) le_rfl le_rfl (by omega)

end Apply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
