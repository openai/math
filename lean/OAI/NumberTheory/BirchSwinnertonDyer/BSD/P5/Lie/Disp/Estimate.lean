module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic

/-!
# Archimedean estimate for affine displacement

Compare to one chart at zero, using ideals of asymptotic estimates.
The estimates are uniform on any bounded array evaluating the stage,
when the difference specializes to the exponential at a bounded argument.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common

variable {G : GS ℚ} [G.Separated] [G.IsSmooth] (l : Module.Dual ℚ G.Lie)
variable {R A : Type} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A]

/-! ### Displacement from the square-zero logarithm -/

omit [G.IsSmooth] in
theorem reduce {I : Ideal R} {x : G.pts R} :
    x ∈ G.reductionKernel I ↔ fault G x ≤ I := (fault_le x I).symm

open Classical in
private def apply (x : G.pts R) : R :=
  if h : (fault G x)^2 = ⊥ then
    (G.sqLogCoord _ h l ⟨x,reduce.mpr le_rfl⟩).1
  else 0

private theorem apply_eq {I : Ideal R} (hI : I^2 = ⊥) (x : G.pts R)
    (hx : fault G x ≤ I) :
    apply l x = (G.sqLogCoord I hI l ⟨x,reduce.mpr hx⟩).1 := by
  rw [apply,_root_.dite_eq_left (small_fault hI hx)]
  have e := congrArg Subtype.val
    (G.sqLogCoord_map (small_fault hI hx) (.id _ _) hx hI l ⟨x,reduce.mpr le_rfl⟩)
  simpa [GS.idealMap] using e.symm

/-- Displacement from a rational Lie dual. -/
def diffLog : Differential G where
  apply := apply l
  functor x f hx := by
    have h : (fault G (G.mapPts f x))^2 = ⊥ := by
      rw [fault_map, ←Ideal.map_pow,hx,Ideal.map_bot]
    rw [apply_eq l h _ le_rfl, apply_eq l hx _ le_rfl]
    have e := congrArg Subtype.val
      (G.sqLogCoord_map hx f (by rw [←Ideal.map_le_iff_le_comap,fault_map])
        h l ⟨x,reduce.mpr le_rfl⟩)
    simpa [GS.idealMap] using e
  add h _ _ hx hy := by
    rw [apply_eq l h _ hx, apply_eq l h _ hy, apply_eq l h _ (fault_add hx hy)]
    simpa only [Submodule.coe_add] using! congrArg Subtype.val (map_add (G.sqLogCoord _ h l) ⟨_,reduce.mpr hx⟩ ⟨_,reduce.mpr hy⟩)

theorem diffLog_val {I : Ideal R} (hI : I^2 = ⊥) (x : G.reductionKernel I) :
    (diffLog l).val x.1 = (G.sqLogCoord I hI l x).1 := by
  have h := reduce.mp x.2
  rw [Differential.val_eq _ _ (small_fault hI h)]
  exact apply_eq _ hI x.1 h

/-! ### Chart comparison in a test ring -/

local instance chartAlg {X : Sch ℚ} (c : X.AffChart) : Algebra ℚ c.S :=
  c.a.toAlgebra

variable (c : G.space.AffChart) (hc : c.contains (0 : G.pt (.id ℚ)))

private def lift {x : G.pts A} (hx : c.contains x) : c.S →ₐ[ℚ] A :=
  { toRingHom := c.lift hx
    commutes' := DFunLike.congr_fun (c.lift_a hx) }

include hc

omit [G.IsSmooth] in
private theorem chart_close (J : Ideal A) (f : c.S →ₐ[ℚ] A)
    (hf : ∀ a, f a - algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ))) ∈ J) :
    fault G (G.mapPts f c.pt) ≤ J := by
  have hz := c.contains_zero hc (algebraMap ℚ A)
  set g := lift c hz
  have eq : G.mapPts g c.pt = 0 := c.map_lift hz
  rw [←sub_zero (G.mapPts f c.pt), ← eq]
  refine fault_match c.pt f g (fun a => ?_)
  have : g a = algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ))) :=
    (c.coord_of_contains hz a).symm.trans (c.coord_zero hc _ a)
  rw [this]; exact hf a

private theorem chart_log (J : Ideal A) (hJ : J^2 = ⊥) (f : c.S →ₐ[ℚ] A)
    (hf : fault G (G.mapPts f c.pt) ≤ J)
    (u : c.S) (hu : c.coord u (0 : G.pt (.id ℚ)) = 0) (hl : c.dlie hc u = l) :
    (diffLog l).val (G.mapPts f c.pt) = f u := by
  rw [←hl]
  refine (diffLog_val (c.dlie hc u) hJ ⟨_,reduce.mpr hf⟩).trans ?_
  rw [c.sqLogCoord_dlie, c.coord_zero hc, hu, map_zero, sub_zero]
  exact (c.coord_map c.contains_pt f.toRingHom f.comp_algebraMap u).trans
    (congrArg f (c.coord_pt u))

private theorem chart_estimate (J K : Ideal A) (hK : K ≤ J) (hJ : J^2 ≤ K)
    (f : c.S →ₐ[ℚ] A)
    (hf : ∀ a, f a - algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ))) ∈ J)
    (u : c.S) (hu : c.coord u (0 : G.pt (.id ℚ)) = 0) (hl : c.dlie hc u = l)
    (g : R →ₐ[ℚ] A) (x : G.pts R)
    (h : fault G (G.mapPts g x - G.mapPts f c.pt) ≤ K) :
    (∀ b ∈ fault G x, g b ∈ J) ∧ g ((diffLog l).val x) - f u ∈ K := by
  have h₁ := chart_close c hc J f hf
  have h₂ := fault_add (h.trans hK) h₁
  rw [sub_add_cancel, fault_map, Ideal.map_le_iff_le_comap] at h₂
  refine ⟨fun _ hb => h₂ hb, ?_⟩

  let π := Ideal.Quotient.mkₐ ℚ K
  have h₃ : fault G (G.mapPts (π.comp f) c.pt) ≤ J.map π := by
    rw [← GS.mapPts_mapPts, fault_map]; exact Ideal.map_mono h₁
  have hs : (J.map π)^2 = ⊥ := by
    rw [←Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker_mk]; exact hJ
  rw [fault_le, map_sub, sub_eq_zero, GS.mapPts_mapPts, GS.mapPts_mapPts] at h
  apply Ideal.Quotient.eq.mp
  change (π.comp g) _ = (π.comp f) u
  rw [Differential.travel _ _ _ (by rw [h]; exact small_fault hs h₃), h]
  exact chart_log l c hc _ hs _ h₃ u hu hl

omit hc

/-! ### Estimates in a filter -/

open Filter Topology Asymptotics
open scoped TensorProduct

variable {I : Type}

private abbrev Bounded (F : Filter I) (z : I → ℂ) : Prop :=
  z =O[F] (fun _ => (1 : ℝ))

private def atMost (F : Filter I) (ev : I → (A →ₐ[ℚ] ℂ))
    (hb : ∀ a, Bounded F (fun i => ev i a)) (r : I → ℝ) : Ideal A where
  carrier := {a | (fun i => ev i a) =O[F] r}
  add_mem' := by simp only [_root_.Set.mem_ofPred_eq,map_add]; exact fun h k => h.add k
  zero_mem' := by simpa using (isBigO_zero (E' := ℂ) r F)
  smul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq,smul_eq_mul,map_mul]
    intro a b h; simpa using (hb a).mul h

include hc

/-- Comparing the two families of bounded evaluations on the stage and
on the chart. -/
private theorem tensor_estimate (F : Filter I) (r : I → ℝ)
    (hr : (fun i => r i ^ 2) =O[F] r)
    (u : c.S) (hu : c.coord u (0 : G.pt (.id ℚ)) = 0) (hl : c.dlie hc u = l)
    (k : I → c.S →ₐ[ℚ] ℂ) (hk : ∀ a, Bounded F (fun i => k i a))
    (hk' : ∀ a, (fun i => k i a - algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ)))) =O[F] r)
    (x : G.pts R) (p : I → R →ₐ[ℚ] ℂ) (hp : ∀ b, Bounded F (fun i => p i b))
    (h : ∀ᶠ i in F, G.mapPts (p i) x = G.mapPts (k i) c.pt) :
    (∀ b ∈ fault G x, (fun i => p i b) =O[F] r) ∧
    (fun i => p i ((diffLog l).val x) - k i u) =O[F] (fun i => r i ^ 2) := by
  let ev i := Algebra.TensorProduct.lift (k i) (p i) (fun _ _ => Commute.all ..)
  have hb a : Bounded F (fun i => ev i a) := by
    induction a with
    | add a b ia ib => simp only [map_add]; exact ia.add ib
    | tmul a b =>
      simp only [ev,Algebra.TensorProduct.lift_tmul]
      simpa using (hk a).mul (hp b)
  let J := atMost F ev hb r
  let K := atMost F ev hb (fun i => r i ^ 2)

  have hK : K ≤ J := fun _ hb => IsBigO.trans hb hr
  have hJ : J^2 ≤ K := by
    rw [sq, Ideal.mul_le]
    intro a ha b hb
    change (fun i => ev i (a*b)) =O[F] _
    simp only [map_mul,pow_two]
    exact IsBigO.mul ha hb
  let f : c.S →ₐ[ℚ] c.S ⊗[ℚ] R := Algebra.TensorProduct.includeLeft
  let g : R →ₐ[ℚ] c.S ⊗[ℚ] R := Algebra.TensorProduct.includeRight
  have e₁ i a : ev i (f a) = k i a := by simp [ev,f]
  have e₂ i b : ev i (g b) = p i b := by simp [ev,g]
  have hf a : f a - algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ))) ∈ J := by
    change (fun i => ev i _) =O[F] _
    simp only [map_sub,e₁,AlgHom.commutes]
    exact hk' a
  have hx : fault G (G.mapPts g x - G.mapPts f c.pt) ≤ K := by
    intro a ha
    suffices (fun i => ev i a) =ᶠ[F] (fun _ => 0) from (isBigO_zero ..).congr' this.symm .rfl
    filter_upwards [h] with i hi
    refine fault_le_ker (ev i) ?_ ha
    rw [map_sub,sub_eq_zero,GS.mapPts_mapPts,GS.mapPts_mapPts,
      show (ev i).comp g = _ from AlgHom.ext (e₂ i),
      show (ev i).comp f = _ from AlgHom.ext (e₁ i),hi]

  obtain ⟨h₁,h₂⟩ := chart_estimate l c hc J K hK hJ f hf u hu hl g x hx
  constructor
  · intro b hb
    simp only [← e₂]
    exact h₁ _ hb
  · simp only [← e₂, ← e₁, ← map_sub]
    exact h₂

omit hc

private theorem near_estimate (F : Filter I) (x : G.pts R) (p : I → R →ₐ[ℚ] ℂ)
    (hp : ∀ b, Bounded F (fun i => p i b)) (v : I → G.LieOver ℂ)
    (hv : Tendsto v F (𝓝 0)) (hx : ∀ i, G.mapPts (p i) x = G.expOver ℂ (v i)) :
    (∀ b ∈ fault G x, (fun i => p i b) =O[F] (fun i => ‖v i‖)) ∧
    (fun i => G.lieDualOver ℂ l (v i) - p i ((diffLog l).val x)) =O[F] (fun i => ‖v i‖^2) := by
  classical
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id ℚ))
  have hz := c.contains_zero hc (algebraMap ℚ ℂ)
  obtain ⟨hexp, ha⟩ := (c.analyticPtAt_iff (x := G.expOver ℂ) (a := 0) (by rw [map_zero]; exact hz)).mp
    (G.analyticPtAt_expOver 0)
  obtain ⟨u,hu,hl⟩ := c.exists_dlie hc l

  let k (i) :=
    if h : c.contains (G.expOver ℂ (v i)) then lift c h else lift c hz
  have hk a : (fun i => k i a) =ᶠ[F] (fun i => c.coord a (G.expOver ℂ (v i))) := by
    filter_upwards [hv.eventually hexp] with i hi
    simp only [k,_root_.dite_eq_left hi,c.coord_of_contains hi]
    rfl
  have hk₁ a : Bounded F (fun i => k i a) :=
    (((ha a).continuousAt.tendsto.comp hv).isBigO_one ℝ).congr' (hk a).symm .rfl
  have hr : (fun i => ‖v i‖^2) =O[F] (fun i => ‖v i‖) := by
    simpa [sq] using (hv.norm.isBigO_one ℝ).mul (isBigO_refl (fun i => ‖v i‖) F)

  have hk₂ a : (fun i => k i a - algebraMap _ _ (c.coord a (0 : G.pt (.id ℚ)))) =O[F]
      (fun i => ‖v i‖) := by
    refine IsBigO.congr' ?_ ((hk a).symm.sub .rfl) .rfl
    simpa [Function.comp_def, c.coord_zero hc (algebraMap ℚ ℂ)] using!
      (ha a).differentiableAt.isBigO_sub.comp_tendsto hv
  obtain ⟨hf,hq⟩ := tensor_estimate l c hc F _ hr u hu hl k hk₁ hk₂ x p hp (by
    filter_upwards [hv.eventually hexp] with i hi
    rw [hx]
    simp only [k,_root_.dite_eq_left hi]
    exact (c.map_lift hi).symm)
  have htt : (fun i => k i u - G.lieDualOver ℂ l (v i)) =O[F] (fun i => ‖v i‖^2) := by
    refine IsBigO.congr' ?_ ((hk u).symm.sub .rfl) .rfl
    simpa [Function.comp_def,hu,hl] using!
      (c.isBigO_coord_expOver ℂ u hc).comp_tendsto hv
  exact ⟨hf, by simpa using (hq.add htt).neg_left⟩

private theorem extend {E : Type} [SeminormedAddCommGroup E]
    {f : I → ℂ} (hf : Bounded ⊤ f) (v : I → E) (n : ℕ)
    (h : f =O[comap v (𝓝 0)] (fun i => ‖v i‖^n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖f i‖ ≤ C * ‖v i‖^n := by
  obtain ⟨D,hD,h₁⟩ := hf.exists_pos
  obtain ⟨c,h₂⟩ := h.bound
  obtain ⟨ε,hε,h₃⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp h₂)
  refine ⟨max c (D/ε^n),lt_max_of_lt_right (by positivity),fun i => ?_⟩
  rcases lt_or_ge ‖v i‖ ε with g|g
  · have g' : ‖f i‖ ≤ c * ‖v i‖^n := by
      simpa using h₃ (y := v i) (by simpa using g) i rfl
    exact g'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · calc
      _ ≤ D := by simpa using eventually_top.mp h₁.bound i
      _ = D/ε^n * ε^n := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ hε.le g n) (by positivity) (le_trans (by positivity) (le_max_right ..))

/-- Archimedean displacement estimates in any bounded family. -/
theorem arch_estimate
    (x : G.pts R) (p : I → R →ₐ[ℚ] ℂ)
    (hp : ∀ b, ∃ C, ∀ i, ‖p i b‖ ≤ C)
    (v : I → G.LieOver ℂ) (hv : ∃ C, ∀ i, ‖v i‖ ≤ C)
    (hx : ∀ i, G.mapPts (p i) x = G.expOver ℂ (v i)) :
    (∀ b ∈ fault G x, ∃ C : ℝ, 0 < C ∧ ∀ i, ‖p i b‖ ≤ C * ‖v i‖) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ i,
      ‖G.lieDualOver ℂ l (v i) - p i ((diffLog l).val x)‖ ≤ C * ‖v i‖^2 := by
  have hv' : v =O[⊤] (fun _ => (1:ℝ)) := by simpa only [isBigO_iff, eventually_top, norm_one,
    mul_one] using hv
  have hp' b : Bounded ⊤ (fun i => p i b) := by
    simpa only [Bounded,isBigO_iff,eventually_top,norm_one,mul_one] using hp b
  obtain ⟨h₁,h₂⟩ := near_estimate l _ x p (fun b => (hp' b).mono le_top)
    v tendsto_comap hx
  constructor
  · intro b hb
    simpa only [pow_one] using extend (hp' b) v 1 (by simp only [pow_one]; exact h₁ b hb)
  · refine extend ?_ v 2 h₂
    apply IsBigO.sub _ (hp' _)
    exact ((G.lieDualOver ℂ l).toContinuousLinearMap.isBigO_comp ..).trans hv'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
