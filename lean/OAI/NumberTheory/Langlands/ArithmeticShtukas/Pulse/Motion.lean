module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Local
public import OAI.NumberTheory.Langlands.FiniteUnits

/-!
# Proximity of periods in the motion

As motions x and y become close *relative to one another* in the idèle
class group, the periods also become close: the finite lattices agree up
to rational gauge, diagonal in the line coordinates; the real frames are
close in physical coordinates after the same gauge.

This is uniform even for periods escaping to infinity. Moreover we can
ignore finite unit factors outside the subtotal bad set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period _root_.NumberField
open Matrix.GeneralLinearGroup

variable {ι κ J E : Type} [Field E] [NumberField E]


open Filter Topology

/-- Inaudible off the bad set. -/
structure Quiet (S : Finset Nat.Primes) (x : Idele E) : Prop where
  unit : x ∈ Idele.finiteUnits E
  bad (v : FinPlace E) : v.p ∈ S → x v.toPlace = 1

/-- Cast idèles to classes in a tuple. -/
def classes : (J → Idele E) →ₜ* (J → IdeleClass E) where
  toFun x j := IdeleClass.mk E (x j)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  continuous_toFun := continuous_pi fun _ => (IdeleClass.mk E).continuous.comp (continuous_apply _)

lemma classes_open : IsOpenMap (classes (J := J) (E := E)) :=
  IsOpenMap.piMap (fun _ => (IdeleClass.isOpenQuotientMap_mk E).isOpenMap)
    (Eventually.of_forall fun _ => IdeleClass.mk_surjective E)

namespace BandData

variable [Fintype ι] [DecidableEq ι]
variable (D : BandData ι κ J E)

/-- A rational frame matching x to y with relative distortion at most δ. -/
structure Warp (x y : J → Idele E) (g : GL ι ℚ) (δ : ℝ) : Prop where
  lines : ∃ a, D.lines.coeff * map (algebraMap _ _) g = gdiag a * D.lines.coeff
  finite (p : Nat.Primes) :
    Same (map (algebraMap _ _) g * (D.period x).fin p.val) ((D.period y).fin p.val)
  arch (z) :
    ‖lin ((D.period y).real * map (algebraMap _ _) g * (D.period x).real⁻¹) z - z‖ ≤ δ * ‖z‖

def small (δ : ℝ) : Set (J → IdeleClass E) :=
  {a | ∀ x y, classes (y/x) = a → ∃ g, D.Warp x y g δ}

lemma moved_mul_right (x y) :
    D.moved (x*y) = D.moved y * (D.moved 1)⁻¹ * D.moved x := by
  rw [mul_comm x y, D.moved_mul]
  simp [moved, mul_assoc]

variable [Fintype κ] [Fintype J] {D}

lemma Valid.principal [IsGalois ℚ E] (h : D.Valid) {x : J → Idele E} (hx : classes x = 1) :
    ∃ (g : GL ι ℚ) (a : ι → Eˣ), D.twist x = map (algebraMap _ _) g ∧
      D.lines.coeff * map (algebraMap _ _) g = gdiag a * D.lines.coeff := by
  have hc (i : ι) : D.chars x i ∈ (Idele.principal E).range := by
    unfold chars
    refine Subgroup.prod_mem _ (fun j _ => Subgroup.prod_mem _ (fun σ _ => pow_mem ?_ _))
    obtain ⟨b, hb⟩ := (IdeleClass.mk_eq_one (x j)).mp (congrFun hx j)
    rw [← hb, Idele.map_principal]
    exact ⟨_, rfl⟩
  choose a ha using hc
  let g' := D.lines.coeff⁻¹ * gdiag a * D.lines.coeff
  have hg' : map (Adele.map (algebraMap ℚ E)) (D.twist x) =
      map (algebraMap E _) g' := by
    rw [eq_inv_mul_iff_mul_eq.mpr (h.diag x)]
    unfold g'
    rw [map_mul, map_mul, map_inv, map_gdiag, mul_assoc]
    have ea : D.chars x = _ := (funext ha).symm
    rw [ea]
    rfl
  obtain ⟨g,hg⟩ := rat_principal_gl hg'
  refine ⟨g,a,hg.symm,?_⟩
  have hg0 : map (algebraMap _ E) g = g' := by
    apply glMap_injective (algebraMap E (Adele E)) (RingHom.injective _)
    rw [← hg', ← hg]
    ext i j : 2
    exact (Adele.map_algebraMap (algebraMap ℚ E) (g i j)).symm
  rw [hg0]
  simp [g', mul_assoc]

lemma Valid.small_of_base [IsGalois ℚ E] (h : D.Valid) {u} {δ : ℝ}
    (hf : ∀ p : Nat.Primes, Same ((D.period 1).fin p.val) ((D.period u).fin p.val))
    (ha : ∀ z, ‖lin ((D.period u).real * (D.period 1).real⁻¹) z - z‖ ≤ δ * ‖z‖) :
    classes u ∈ D.small δ := by
  intro x y e
  obtain ⟨g, a, ht, hl⟩ := h.principal
    (show classes (y/x/u) = 1 by rw [map_div, e, div_self'])
  have hy : D.moved y = map (algebraMap _ _) g * (D.moved x * (D.moved 1)⁻¹ * D.moved u) := by
    rw [← ht, ← D.moved_mul_right, ← D.moved_mul]
    simp [div_eq_mul_inv, mul_assoc]
  refine ⟨g, ⟨a, hl⟩, fun p => ?_, fun z => ?_⟩
  · have he : (D.period y).fin p.val =
        map (algebraMap _ _) g * ((D.period x).fin p.val * ((D.period 1).fin p.val)⁻¹ *
          (D.period u).fin p.val) := by
      dsimp only [period, fromAdele]
      rw [hy, map_mul, map_mul, map_mul, map_inv]
      congr 1
      ext i j
      simp
    rw [he, same_mul_left]
    simpa using (hf p).mul_left ((D.period x).fin p.val * ((D.period 1).fin p.val)⁻¹)
  · convert ha z using 5
    dsimp only [period, fromAdele]
    rw [hy, map_mul, map_mul, map_mul, map_inv]

    have : map Adele.real (map (algebraMap ℚ _) g) = map (algebraMap _ _) g := by
      ext i j; simp
    rw [this]
    simp [mul_assoc]

lemma quiet_real {S} {u} (h : D.Valid) (hu : ∀ j, Quiet S (u j)) :
    (D.period u).real = (D.period 1).real := by
  simpa using h.real_congr (fun j => (Idele.mem_finiteUnits.mp (hu j).unit).2) 1

lemma Suited.quiet_fin {S} {u} (h : D.Suited S) (hu : ∀ j, Quiet S (u j)) (p : Nat.Primes) :
    Same ((D.period 1).fin p.val) ((D.period u).fin p.val) := by
  by_cases hp : p ∈ S
  · have hc := h.toValid.fin_congr p (fun j v hv => (hu j).bad v (hv.symm ▸ hp)) 1
    rw [mul_one] at hc
    rw [hc]
  obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := E) p
  let w : AbovePrime E p := ⟨v,hv⟩
  obtain ⟨a, ha⟩ := (h.base hp w).splits
  let d := fun i => Idele.eval w.val.toPlace (D.chars u i)
  have hm : D.lines.chart w ((D.period u).fin p.val) =
      gdiag d * D.lines.chart w ((D.period 1).fin p.val) := by
    simpa only [mul_one, chart_finite] using h.toValid.chart_mul w.val.toPlace u 1
  rw [← D.lines.same_chart w, hm]
  apply Same.trans ha
  refine Same.trans ?_ ((Same.symm ha).mul_left _)
  rw [← map_mul, mul_comm d a, map_mul]

  have hd (i : ι) : ‖(d i).val‖ = 1 := by
    apply (w.val.mem_ringUnits _).mp
    unfold d chars
    rw [map_prod]
    apply Subgroup.prod_mem
    intro j _
    rw [map_prod]
    apply Subgroup.prod_mem
    intro σ _
    rw [map_pow]
    apply pow_mem
    have er : w.val.toPlace.restrict σ.toRingHom = (σ⁻¹ • w.val).toPlace := rfl
    rw [FinPlace.mem_ringUnits, Idele.eval_apply, Idele.map_apply _ er]
    change ‖Place.map _ er ((u j (σ⁻¹ • w.val).toPlace).val)‖ = 1
    rw [(Place.isometry_map _ er).norm_map_of_map_zero (map_zero _), ← FinPlace.mem_ringUnits]
    exact (Idele.mem_finiteUnits.mp (hu j).unit).1 _
  constructor
  · rw [inv_mul_cancel_left, whole_gdiag]
    exact fun i => (hd i).le
  · rw [mul_inv_rev, inv_mul_cancel_right, ← map_inv, whole_gdiag]
    intro i
    simp [hd]

lemma lin_near_one (ι : Type) [Fintype ι] [DecidableEq ι] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : GL ι ℝ in 𝓝 1, ∀ z, ‖lin g z - z‖ ≤ δ * ‖z‖ := by
  let op : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hc : Continuous (fun g : GL ι ℝ => ‖op g.val - op 1‖) :=
    ((op.continuous_of_finiteDimensional.comp Units.continuous_val).sub continuous_const).norm
  have hz : ‖op 1 - op 1‖ < δ := by simpa
  filter_upwards [(hc.tendsto 1).eventually (gt_mem_nhds hz)] with g hg z
  have e : (op g.val - op 1) z = lin g z - z := by
    change lin g z - (1 : Matrix ι ι ℝ).mulVec z = _
    rw [Matrix.one_mulVec]
  rw [← e]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hg.le (norm_nonneg z))

lemma Suited.small_zero {S} [IsGalois ℚ E] {u} (h : D.Suited S) (hu : ∀ j, Quiet S (u j)) :
    classes u ∈ D.small 0 := by
  refine h.toValid.small_of_base (h.quiet_fin hu) (fun z => ?_)
  rw [quiet_real h.toValid hu, mul_inv_cancel]
  simp [lin_apply]

lemma Suited.nhds_small {S} [IsGalois ℚ E] {u} (h : D.Suited S) (hu : ∀ j, Quiet S (u j))
    {δ : ℝ} (hδ : 0 < δ) : D.small δ ∈ 𝓝 (classes u) := by
  have hm : Continuous D.moved := D.twist.continuous.mul continuous_const
  have ha : Tendsto (fun x => (D.period x).real * (D.period 1).real⁻¹) (𝓝 u) (𝓝 1) := by
    rw [← mul_inv_cancel (D.period 1).real]
    exact ((continuous_real_fromAdele.comp hm).tendsto u |>.mono_right
      (le_of_eq (congrArg nhds (quiet_real h.toValid hu)))).mul tendsto_const_nhds
  refine mem_of_superset (classes_open.image_mem_nhds
    (show classes ⁻¹' (D.small δ) ∈ 𝓝 u from ?_)) (Set.image_preimage_subset _ _)
  filter_upwards [ha.eventually (lin_near_one ι hδ),
    (hm.tendsto u).eventually (eventually_same_fin _)] with x hx hx'
  exact h.toValid.small_of_base (fun p => (h.quiet_fin hu p).trans (hx' p.val)) hx

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
