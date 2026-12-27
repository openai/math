module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FamilyBoundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Tubes

/-!
# Gauge for affine sheet
Extend [1,1/g,x] to a compactification. Ratio of first coordinate
gives an analytic gauge vanishing on boundary. A power of this gauge
lower bounds the Stem tube radius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open Plate Common CategoryTheory
open scoped Common.Analytic

variable {k : Type} [Field k]

/-- Point set of a single component. -/
def edge {X : QP k} (D : Boundary X) (s : k →+* ℂ) (i : D.I) : Set (X.pt s) :=
  range ((D.stratumι {i}).pt s)

lemma mem_edge {X : QP k} (D : Boundary X) (s : k →+* ℂ) (i : D.I) (x : X.pt s) :
    x ∈ edge D s i ↔ (D.cut i).Zero x := by
  rw [edge, D.mem_range_stratum]
  simp

/-- Compactification with adapted gauge. -/
structure Pericarp (A : QP k) (s : k →+* ℂ) where
  X : QP k
  proj : X.Proj
  D : Boundary X
  j : A ⟶ X
  good : D.Complement j
  ρ : X.pt s → ℝ
  system : System (X.scene s) (edge D s) ρ
  nonneg (x) : 0 ≤ ρ x
  inside (x) : 0 < ρ x → x ∈ range (j.pt s)

section Ratio

variable {X : QP k} (D : Boundary X)
  {I : Type} [Fintype I] (u : X ⟶ QP.ps k I) (s : k →+* ℂ) (l : I)

/-- Any projective ratio is a local unit times absolute holomorphic.
Thus if its zeros lie inside the divisor we get adapted systems. -/
lemma system_ratio (h : ∀ x, D.Good x → 0 < PS.ratio l (u.pt s x)) :
    System (X.scene s) (edge D s) (fun x => PS.ratio l (u.pt s x)) := by
  intro x
  obtain ⟨J, fin, c, e, he, -⟩ := D.exists_box x univ_mem
  have hz : 0 ∈ e.symm.source := he.center ▸ e.map_source he.mem
  have ez : e.symm 0 = x := by rw [← he.center, e.left_inv he.mem]
  have hc i : IsClosed (edge D s i) :=
    ((D.stratumι {i}).hom.isClosedEmbedding_app s).isClosed_range
  have he' i (hi : e.symm 0 ∈ edge D s i) :
      ∃ j, ∀ᶠ y in 𝓝 0, e.symm y ∈ edge D s i ↔ y j = 0 := by
    rw [ez, mem_edge] at hi
    refine ⟨c ⟨i, hi⟩, ?_⟩
    filter_upwards [e.symm.open_source.mem_nhds hz] with y hy
    rw [mem_edge]
    exact (he.zero_active (e.map_target hy) ⟨i, hi⟩).trans (by rw [e.right_inv hy])
  have h' y (hy : ∀ i, y ∉ edge D s i) : PS.ratio l (u.pt s y) ≠ 0 :=
    (h y (fun i => ((D.cut i).field y).mpr (mt (mem_edge ..).mpr (hy i)))).ne'
  let v z := u.pt s (e.symm z)
  obtain ⟨m, hm⟩ := PS.Point.exists_inChart (v 0)
  let w z := PS.spot m (v z)
  have hw : AnalyticAt ℂ w 0 :=
    ((he.map.hol_inv hz).trans (u.hom.holAt_spot hm)).analyticAt
  let F z := w z l ^ 2
  let g z := ∑ i, ‖w z i‖ ^ 2
  have hF : AnalyticAt ℂ F 0 := ((analyticAt_pi_iff (f := fun i z => w z i)).mp hw l).pow _
  have hg : ContinuousAt g 0 := tendsto_finsetSum _ fun i _ =>
    (((continuous_apply i).continuousAt.comp hw.continuousAt).norm.pow _)
  have pg : 0 < g 0 := (PS.coords_spot hm).sq_pos
  have eg : ∀ᶠ z in 𝓝 0, PS.ratio l (v z) = (g z)⁻¹ * ‖F z‖ := by
    have hv := ((he.map.hol_inv hz).trans (u.hol_pt s _)).continuousAt
    filter_upwards [hv ((PS.isOpen_inChart s m).mem_nhds hm)] with z hz'
    rw [(PS.coords_spot (show PS.Point.InChart (v z) m from hz')).ratio_eq l,
      div_eq_inv_mul]
    unfold F; rw [norm_pow]
  obtain ⟨P, eP, aP, hP⟩ := Patch.exists_analytic hc h' e.symm hz he' F
    (hF.eventually_analyticAt.mono fun _ h => h.differentiableAt) _
    (hg.inv₀ pg.ne') (inv_pos.mpr pg) eg
  rw [ez] at hP
  exact ⟨J, fin, P, eP.symm ▸ he.map.symm, aP, hP⟩

end Ratio

namespace Lens

variable {I R S : Type} [Fintype I] (g : Poly I k)
  [CommRing R] [CommRing S]

def tuple {s : k →+* R} (x : (U g).space.pt s) : Option (Option I) → R
  | none => 1
  | some none => Ring.inverse ((g.bc s).eval x.val)
  | some (some i) => x.val i

lemma span {s : k →+* R} (x : (U g).space.pt s) :
    Ideal.span (range (tuple g x)) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨none, rfl⟩)

lemma tuple_map {s : k →+* R} {t : k →+* S}
    (f : R →+* S) (h : f.comp s = t) (x : (U g).space.pt s) :
    tuple g ((U g).space.map f h x) = fun i => f (tuple g x i) := by
  apply funext; rintro (_ | (_ | i))
  · exact (map_one _).symm
  · simp only [tuple, U.map_val, ← Poly.map_eval_bc _ f h]
    apply left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (x.property.map f))
    rw [← map_mul, Ring.mul_inverse_cancel _ x.property, map_one]
  · rfl

def lens : U g ⟶ QP.ps k (Option (Option I)) where
  hom := {
    app := fun _ x => PS.Point.mkPts _ (span g x)
    naturality := by
      intro _ _ _ _ _ _ f h x
      apply (PS.Point.coords_mkPts ..).unique
      rw [tuple_map]
      exact (PS.Point.coords_mkPts ..).map f
  }

variable (s : k →+* ℂ)

def gauge (x : (U g).pt s) := PS.ratio none ((lens g).pt s x)

lemma gauge_pos (x : (U g).pt s) : 0 < gauge g s x :=
  PS.inChart_iff_ratio_pos.mp
    ((PS.Point.coords_mkPts _ (span g x)).inChart_iff_ne_zero.mpr one_ne_zero)

lemma little (x : (U g).pt s) (i) : gauge g s x * ‖tuple g x i‖ ^ 2 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => ‖tuple g x j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    (gauge_pos g s x).le).trans_eq ?_
  refine ((PS.Point.coords_mkPts _ (span g x)).ratio_mul none).trans ?_
  simp [tuple]

lemma gv_le (x : (U g).pt s) : gauge g s x ≤ ‖(g.bc s).eval x.val‖ ^ 2 := by
  have hh := little g s x (some none)
  rw [tuple, Ring.inverse_eq_inv, norm_inv, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr x.property.ne_zero)), one_mul] at hh
  exact hh

lemma mul_le (x : (U g).pt s) : gauge g s x * max 1 ‖x.val‖ ≤ 1 := by
  have hp := gauge_pos g s x
  rw [← le_div_iff₀' hp, max_le_iff]
  have h₁ : 1 ≤ 1 / gauge g s x := by
    rw [le_div_iff₀' hp, mul_one]
    simpa [tuple] using little g s x none
  refine ⟨h₁, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  by_cases hi : ‖x.val i‖ ≤ 1
  · exact hi.trans h₁
  exact (le_self_pow₀ (not_le.mp hi).le (by decide : 2 ≠ 0)).trans
    ((le_div_iff₀' hp).mpr (little g s x (some (some i))))

lemma bounded {c : ℝ} (hc : 0 < c) :
    ∃ K, IsCompact K ∧ ∀ x, c ≤ gauge g s x → x ∈ K := by
  let K := closedBall (0 : I → ℂ) (1/c) ∩ {y | c ≤ ‖(g.bc s).eval y‖ ^ 2}
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const ((g.bc s).continuous.norm.pow _))
  let p : (U g).pt s → (I → ℂ) := fun x => x.val
  refine ⟨p ⁻¹' K, ?_, ?_⟩
  · have sub : K ⊆ range p := by
      rintro y ⟨-, (hy : c ≤ _)⟩
      have h : (g.bc s).eval y ≠ 0 := by
        intro hz; rw [hz, norm_zero] at hy; linarith
      exact ⟨⟨y, h.isUnit⟩, rfl⟩
    rw [(leaf_emb g s).isCompact_iff, image_preimage_eq_of_subset sub]
    exact hK
  · intro x hx
    refine ⟨?_, hx.trans (gv_le ..)⟩
    rw [mem_closedBall, dist_zero_right, le_div_iff₀' hc]
    exact (mul_le_mul hx (le_max_right ..) (norm_nonneg _) (gauge_pos g s x).le).trans
      (mul_le ..)

lemma exists_pericarp [CharZero k] :
    ∃ P : Pericarp (U g) s, ∀ x, P.ρ (P.j.pt s x) = gauge g s x := by
  obtain ⟨X, p, D, j, hj, h⟩ := (U g).exists_snc (Y := fun _ : Unit => QP.ps k (Option (Option I)))
    (fun _ => lens g) (fun _ => QP.ps_proj ..)
  obtain ⟨u, hu⟩ := h ()
  let ρ (y : X.pt s) := PS.ratio none (u.pt s y)
  have eqn x : ρ (j.pt s x) = gauge g s x :=
    congrArg (fun v => PS.ratio none (QP.Hom.pt v s x)) hu
  refine ⟨⟨X, p, D, j, hj, ρ, system_ratio D u s none ?_, ?_, ?_⟩, eqn⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := (hj.mem_range y).mpr hy
    exact (gauge_pos ..).trans_eq (eqn x).symm
  · intro y
    obtain ⟨m, hm⟩ := PS.Point.exists_inChart (u.pt s y)
    unfold ρ
    rw [(PS.coords_spot hm).ratio_eq]
    positivity
  · intro y hy
    obtain ⟨c, hc, hcy⟩ := exists_between hy
    obtain ⟨K, hK, hK'⟩ := bounded g s hc
    have hρ : Continuous ρ := u.hom.continuous_ratio ..
    have : T2Space (X.space.pt s) := (X.scene s).t2
    have hI : IsClosed ((j.pt s) '' K) := (hK.image (j.hol_pt s).continuous).isClosed
    apply image_subset_range _ K
    rw [← hI.closure_eq, mem_closure_iff_frequently]
    refine ((mem_closure_iff_frequently.mp (hj.denseRange s y)).and_eventually
      ((hρ.tendsto y).eventually (eventually_mem_set.mpr (lt_mem_nhds hcy)))).mono ?_
    rintro _ ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, hK' x ((le_of_lt h).trans_eq (eqn x)), rfl⟩

lemma lower (x : (U g).pt s) (m : ℕ) :
    gauge g s x ^ (m+1) ≤ ‖(g.bc s).eval x.val‖ ^ 2 / max 1 ‖x.val‖ ^ m := by
  rw [le_div_iff₀ (by positivity), pow_succ', mul_assoc, ← mul_pow]
  exact (mul_le_of_le_one_right (gauge_pos g s x).le (pow_le_one₀
    (mul_nonneg (gauge_pos g s x).le (by positivity)) (mul_le ..))).trans (gv_le ..)

end Lens

open Ad.Door

/-- Choose a pericarp (compactification, edge, gauge) on which
the tube radius on the open part dominates a power of the gauge. -/
lemma exists_pericarp {L : Latch} {d : ℕ} {F : Flower L d}
    {b : BaseLeaf d L.K} {h : F.Splits b} {R : ℝ} (f : h.Flask R) :
    ∃ (P : Pericarp (U b.g) L.σ) (m : ℕ), ∀ x,
      f.c * P.ρ (P.j.pt L.σ x) ^ m ≤ f.tube.radius x := by
  obtain ⟨P, hP⟩ := Lens.exists_pericarp b.g L.σ
  refine ⟨P, branchDegree d + 1, fun x => ?_⟩
  rw [f.radius, hP]
  exact mul_le_mul_of_nonneg_left (Lens.lower ..) f.pos.le

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
