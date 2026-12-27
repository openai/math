module
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Contractive retractions

To transfer a local splitting criterion over a completion's extension
to the original completion we will project scalar entries linearly, at
norm at most one. Here is the elementary Hahn-Banach input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear

section NA

variable {K E : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]

private def small (K E : Type*) [NormedField K] [NormedAddCommGroup E] [NormedSpace K E] :
    Set (Submodule K (E × K)) :=
  {s | ∀ z ∈ s, ‖z.2‖ ≤ ‖z.1‖}

private lemma maximal (x : E) (y : K) (h : ‖y‖ ≤ ‖x‖) :
    ∃ s, (x,y) ∈ s ∧ Maximal (fun s => s ∈ small K E) s := by
  have hs : K ∙ (x,y) ∈ small K E := by
    intro z hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    simpa [norm_smul] using mul_le_mul_of_nonneg_left h (norm_nonneg c)
  refine (zorn_le_nonempty₀ (small K E) ?_ _ hs).imp (fun s ⟨le,hm⟩ =>
    ⟨le (Submodule.mem_span_singleton_self _), hm⟩)
  intro c hc chain z hz
  have : Nonempty c := ⟨⟨z,hz⟩⟩
  refine ⟨⨆ u : c, u.val, ?_, fun u hu => le_iSup (fun v : c => v.val) ⟨u,hu⟩⟩
  intro z hz
  obtain ⟨u, hu⟩ := (Submodule.mem_iSup_of_directed _ chain.directedOn.directed_val).mp hz
  exact hc u.2 z hu

variable [ProperSpace K] [IsUltrametricDist K] [IsUltrametricDist E]

private lemma pickY (s : Submodule K (E × K)) (hs : s ∈ small K E) (x : E) :
    ∃ y : K, ∀ z ∈ s, ‖y - z.2‖ ≤ ‖x - z.1‖ := by
  let B (z : s) := Metric.closedBall z.1.2 (dist x z.1.1)
  have mono (i j : s) (h : dist x i.1.1 ≤ dist x j.1.1) : B i ⊆ B j := by
    intro y hy
    change dist y i.1.2 ≤ _ at hy
    refine (dist_triangle_max y i.1.2 j.1.2).trans (max_le (hy.trans h) ?_)
    have : dist i.1.2 j.1.2 ≤ dist i.1.1 j.1.1 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hs _ (s.sub_mem i.2 j.2)
    exact this.trans ((dist_triangle_max _ x _).trans
      (max_le ((dist_comm _ x).le.trans h) le_rfl))
  have hd : Directed (· ⊇ ·) B := by
    intro i j
    rcases le_total (dist x i.1.1) (dist x j.1.1) with h|h
    · exact ⟨i, Set.Subset.rfl, mono i j h⟩
    · exact ⟨j, mono j i h, Set.Subset.rfl⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hd
    (fun i => ⟨_, Metric.mem_closedBall_self dist_nonneg⟩)
    (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isClosed_closedBall)
  refine ⟨y, fun z hz => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact Set.mem_iInter.mp hy ⟨z,hz⟩

private lemma total (s : Submodule K (E × K))
    (hs : Maximal (fun s => s ∈ small K E) s) (x : E) : ∃ y : K, (x,y) ∈ s := by
  obtain ⟨y, hy⟩ := pickY s hs.1 x
  have hh : K ∙ (x,y) ⊔ s ∈ small K E := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rcases eq_or_ne c 0 with rfl|hc
    · simp only [zero_smul, zero_add]; exact hs.1 _ hv
    have g := hy _ (s.smul_mem (-c⁻¹) hv)
    change ‖y - (-c⁻¹) • v.2‖ ≤ ‖x - (-c⁻¹) • v.1‖ at g
    simp only [neg_smul, sub_neg_eq_add] at g
    have gg := mul_le_mul_of_nonneg_left g (norm_nonneg c)
    rw [← norm_smul c, ← norm_smul c, smul_add, smul_add, smul_inv_smul₀ hc, smul_inv_smul₀ hc] at gg
    exact gg
  exact ⟨y, ((le_sup_left.trans (hs.2 hh le_sup_right)) (Submodule.mem_span_singleton_self _))⟩

lemma exists_weak_na_dual (x : E) (y : K) (h : ‖y‖ ≤ ‖x‖) :
    ∃ f : E →ₗ[K] K, f x = y ∧ ∀ z, ‖f z‖ ≤ ‖z‖ := by
  obtain ⟨s,hxy,hs⟩ := maximal x y h
  choose g hg using total s hs
  have eq (u : E) (v : K) (hv : (u,v) ∈ s) : g u = v := by
    have h := hs.1 _ (s.sub_mem (hg u) hv)
    simpa [sub_eq_zero] using h
  let f : E →ₗ[K] K :=
    { toFun := g
      map_add' := fun u v => eq _ _ (s.add_mem (hg u) (hg v))
      map_smul' := fun c u => eq _ _ (s.smul_mem c (hg u)) }
  exact ⟨f, eq x y hxy, fun z => hs.1 _ (hg z)⟩

end NA

variable {K L : Type*}

/-- Contractive K-linear retraction along e. -/
structure Retraction [NormedField K] [NormedField L] (e : K →+* L) where
  r : L →+ K
  r_one : r 1 = 1
  r_mul (a : K) (z : L) : r (e a * z) = a * r z
  norm_le (z : L) : ‖r z‖ ≤ ‖z‖

lemma retraction_na [NormedField K] [IsUltrametricDist K] [ProperSpace K]
    [NormedField L] (e : K →+* L) (h : ∀ a, ‖e a‖ = ‖a‖) :
    Nonempty (Retraction e) := by
  let := e.toAlgebra
  let : NormedSpace K L := .mk fun a z => by
    change ‖e a * z‖ ≤ _
    rw [norm_mul, h]
  have : IsUltrametricDist L :=
    .isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
      rw [← map_natCast e, h]
      exact IsUltrametricDist.norm_natCast_le_one _ _
  obtain ⟨f,hf,hb⟩ := exists_weak_na_dual (1 : L) (1 : K) (by simp)
  exact ⟨⟨f.toAddMonoidHom,hf, fun a z => f.map_smul a z, hb⟩⟩

lemma retraction_arch [RCLike K] [NormedField L]
    (e : K →+* L) (h : ∀ a, ‖e a‖ = ‖a‖) :
    Nonempty (Retraction e) := by
  let := e.toAlgebra
  let : NormedSpace K L := .mk fun a z => by
    change ‖e a * z‖ ≤ _
    rw [norm_mul, h]
  obtain ⟨f,hb,hf⟩ := exists_dual_vector K (1 : L) (by simp)
  rw [norm_one,RCLike.ofReal_one] at hf
  exact ⟨⟨f.toLinearMap.toAddMonoidHom, hf, fun a z => f.map_smul a z, fun z =>
    (f.le_opNorm z).trans (by rw [hb,one_mul])⟩⟩

namespace Retraction

variable [NormedField K] [NormedField L] {e : K →+* L} (p : Retraction e)

@[simp] lemma r_apply (x) : p.r (e x) = x := by
  simpa [p.r_one] using p.r_mul x 1

end Retraction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear
