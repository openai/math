module

public import OAI.NumberTheory.Langlands.FiniteRS.Couple
public import OAI.NumberTheory.Langlands.FiniteRS.Boxes.RegularBoxes
public import OAI.NumberTheory.Langlands.FiniteRS.ChartShell
import OAI.NumberTheory.Langlands.FiniteRS.Criterion
import OAI.NumberTheory.Langlands.FiniteRS.PrimalSeries
import OAI.NumberTheory.Langlands.FiniteRS.PivotSupport
import OAI.NumberTheory.Langlands.HaarBasic

/-! # Uniform projection against a linked wave -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}


omit [LocalFld K] [IsUltrametricDist K] in
private lemma pull_lc {B : Boxes K m} (hB : B.Regular) :
    IsLocallyConstant (fun g : MGL m K => (B.pull g⁻¹).ucut) := by
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun g => ?_
  have t : Tendsto (fun x => x⁻¹*g) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous (fun x => x⁻¹*g) by fun_prop).tendsto g
  filter_upwards [t.eventually hB] with x hx
  ext r u
  change u.val.val ∈ (B.pull x⁻¹).cut r ↔ u.val.val ∈ (B.pull g⁻¹).cut r
  rw [Boxes.pull_cut,Boxes.pull_cut, ← hx.cut r ((g⁻¹).val * u.val.val), ← mul_assoc,
    ← Units.val_mul _ g⁻¹,mul_inv_cancel_right]

private lemma uniform_lc {X : Type*} [TopologicalSpace X] {I : Type} (l : Filter I)
    {P : X → I → Prop} (hc : IsLocallyConstant P) (hp : ∀ x, ∀ᶠ i in l, P x i)
    {S} (hs : IsCompact S) :
    ∀ᶠ i in l, ∀ x ∈ S, P x i := by
  let : Finite (P '' S) := (lc_image hc hs).to_subtype
  have h : ∀ᶠ i in l, ∀ p : P '' S, p.val i := eventually_all.mpr (by rintro ⟨_,x,_,rfl⟩; exact hp _)
  exact h.mono fun i hi x hx => hi ⟨_,x,hx,rfl⟩


variable [MeasurableSpace K] [BorelSpace K] {k : ℕ} {B : Boxes K (k+1)}
  {V Z : MGL (k+1) K → ℂ}

def shoot (ψ : AddCharacter K) (b : MGL m K → ℂ) (B : Boxes K m) (g : MGL m K) (r) :=
  ∫ v in (B.pull g⁻¹).ucut r, ψ⁻¹.whit v * b (v.val⁻¹*g) ∂dN ψ

lemma uniform_shoot [Fourier K] [Jacobian K] (hψ : ψ ≠ 1) (c : Couple ψ V Z)
    (hB : B.Regular) {S : Set (MGL (k+1) K)} (hs : IsCompact S) :
    ∀ᶠ r in spread (k+1), ∀ g ∈ S, shoot ψ (link ψ V Z) B g r = Z g := by
  simp only [shoot,c.transit]
  refine uniform_lc _ ?_ (fun g => ?_) hs
  · simpa only [Function.comp_def,one_mul] using ((pull_lc hB).prodMk c.right.translate_lc).comp
      (fun p r =>
        (∫ v in p.1 r, ψ⁻¹.whit v *
          ∫ h, V (ul 1 h * v.val) * p.2 (ul 1 h) ∂dQ ψ ∂dN ψ) = p.2 1)
  · filter_upwards [projection hψ c.left (c.right.translate g) c.support (B.pull g⁻¹)] with r hr
    simpa [c.left_one] using hr


omit [IsUltrametricDist K] in
lemma shoot_shift (ψ : AddCharacter K) (b : MGL m K → ℂ) (B : Boxes K m)
    (u : unip m K) (g : MGL m K) (r) :
    shoot ψ b B (u.val*g) r = ψ⁻¹.whit u * shoot ψ b B g r := by
  have e : (u * ·) ⁻¹' (B.pull (u.val*g)⁻¹).ucut r = (B.pull g⁻¹).ucut r := by
    ext v
    change (u*v).val.val ∈ (B.pull (u.val*g)⁻¹).cut r ↔ v.val.val ∈ (B.pull g⁻¹).cut r
    rw [Boxes.pull_cut,Boxes.pull_cut, ← Units.val_mul, ← Units.val_mul,Subgroup.coe_mul,
      mul_inv_rev,mul_assoc, inv_mul_cancel_left]
  unfold shoot
  rw [← (measurePreserving_mul_left (dN ψ) u).setIntegral_preimage_emb
    (Homeomorph.mulLeft u).measurableEmbedding, e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [mul_assoc]
  ac_rfl


omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma big_core (B : Boxes K m) {S : Set (Mat K m d)} (hs : IsCompact S) :
    ∀ᶠ r in spread (m+d), ∀ A ∈ S, ∀ g : MGL m K, ∀ v : unip m K,
      core (v.val⁻¹*g) A ∈ B.cut r ↔
        v ∈ (B.pull g⁻¹).ucut (r ∘ catR (Nat.add_comm d m)) := by
  let t := Nat.add_comm d m
  have c (j) : Continuous (fun A : Mat K m d => A.col j) :=
    continuous_pi fun _ => continuous_apply_apply _ _
  filter_upwards [eventually_all.mpr fun j => (spread_high (catL t j)).eventually
    (B.big (hs.image (c j)))] with r hr A hA g v
  change _ ↔ v.val.val ∈ (B.pull g⁻¹).cut _
  rw [Boxes.pull_cut, ← Units.val_mul,core,mul_inv_rev,inv_inv]
  let X := (g⁻¹*v.val).val
  have l (j) : (hcat t A (-X)).col (catL t j) = A.col j := by ext; simp [Matrix.col]
  have e (j) : (hcat t A (-X)).col (catR t j) = -(X.col j) := by ext; simp [Matrix.col]
  constructor
  · intro h j
    have hj := h (catR t j)
    rw [e,neg_mem_iff] at hj
    exact hj
  · intro h j
    induction j using cat_cases t
    · rw [l]; exact hr _ ⟨A,hA,rfl⟩
    · rw [e,neg_mem_iff]; exact h _


private lemma cylinder [Fourier K] [Jacobian K] (hψ : ψ ≠ 1) (c : Couple ψ V Z)
    (hB : B.Regular) (f : Space K (k+1) d → ℂ)
    (hf : ∀ A g (v : unip (k+1) K), f (A,v.val⁻¹*g) = ψ⁻¹.whit v * f (A,g))
    {S T} (hs : IsCompact S) (ht : IsCompact T)
    (sup : ∀ A g, f (A,g) ≠ 0 → A ∈ S ∧ ∃ u : unip (k+1) K, ∃ x ∈ T, g = u.val*x) :
    ∀ᶠ r in spread (k+1+d), ∀ A g,
      (∫ v : unip (k+1) K, (coreCut (B.cut r)).indicator
        (fun x => f x * link ψ V Z x.2) (A,v.val⁻¹*g) ∂dN ψ) = f (A,g) * Z g := by
  let t := Nat.add_comm d (k+1)
  filter_upwards [big_core B hs, (spread_tail t).eventually (uniform_shoot hψ c hB ht)]
    with r hr hz A g
  by_cases h : f (A,g) = 0
  · simp [Set.indicator,hf,h]
  obtain ⟨ha,u,x,hx,e⟩ := sup A g h
  have z : shoot ψ (link ψ V Z) B g (r ∘ catR t) = Z g := by
    rw [e,shoot_shift,hz x hx,c.right.wh]
  rw [← z, shoot, ← integral_indicator ((B.pull g⁻¹).compact_ucut _).measurableSet,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)

  simp only [Set.indicator,hf]
  split
  next h => rw [ite_eq_left ((hr A ha g v).mp h)]; ac_rfl
  next h => rw [ite_eq_right ((hr A ha g v).not.mp h),mul_zero]

private lemma unimod_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [Unimodular G] (ν : Measure G) [ν.IsHaarMeasure] :
    ν.IsInvInvariant := Unimodular.inv _

omit [IsUltrametricDist K] in
private lemma via_cylinder
    {F : Space K m d → ℂ} (hF : Integrable F (chartBase ψ m d))
    {G} (hG : Integrable G (dualMeasure ψ (dQ (n:=m) ψ) d))
    (h : ∀ A g,
      ∫ v : unip m K, F (A,v.val⁻¹*g) ∂dN ψ = G (g,A)) :
    ∫ x, F x ∂chartBase ψ m d = ∫ x, G x ∂dualMeasure ψ (dQ ψ) d := by
  have := (dQ_measure (n:=m) ψ).sigmaFinite
  have := unimod_inv (dN (n:=m) ψ)
  unfold dualMeasure at *
  rw [integral_prod _ hF,integral_prod_symm _ hG]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae] with A hA
  rw [(dQ_isQ ψ).integral measurable_subtype_coe hA]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← h, ← integral_inv_eq_self]
  rfl


lemma unclip [Fourier K] [Jacobian K] (hψ : ψ ≠ 1) (c : Couple ψ V Z) (hB : B.Regular)
    {π : SmRep (MGL (k+1+d) K)} {W Φ s}
    (hW : W ∈ Whittaker ψ π) (hΦ : IsLocalSB Φ)
    (hi : Integrable (dual W Z Φ s) (dualMeasure ψ (dQ ψ) d)) (j : ℤ) :
    ∀ᶠ r in spread (k+1+d),
      ∫ x in sheet (B.cut r) j, dual W (link ψ V Z) Φ s x.swap ∂chartBase ψ (k+1) d =
      shell (dualMeasure ψ (dQ ψ) d) (fun x => level x.swap) (dual W Z Φ s) j := by
  let f : Space K (k+1) d → ℂ :=
    {x | level x = j}.indicator fun x => dual W (fun _ => 1) Φ s x.swap
  have fac (A g) b (e : level (A,g) = j) :
      dual W b Φ s (g,A) = f (A,g) * b g := by
    simp only [dual,f,Set.indicator,Set.mem_ofPred,e,↓reduceIte,Prod.swap_prod_mk,mul_one]
    ac_rfl
  have hf (A g) (v : unip (k+1) K) : f (A,v.val⁻¹*g) = ψ⁻¹.whit v * f (A,g) := by
    have hv : v.val⁻¹ ∈ unip (k+1) K := (v⁻¹).property
    simp only [f,Set.indicator,Set.mem_ofPred,level,dg_mul,dg_unip hv,zero_add]
    split
    swap
    · rw [mul_zero]

    simp only [dual,Prod.swap_prod_mk,mul_one]
    rw [pivot_left,columnTest_left _ _ hv,map_mul,nu_unip _ hv,one_mul,
      wh_block_left _ (Whittaker_isWhittaker hW) (Subgroup.one_mem _) hv,
      simpleSum_one,zero_add,ψ.whit_inv, ← map_inv]
    simp only [AddCharacter.whit_apply,Subgroup.coe_inv,mul_assoc]
  obtain ⟨C,hC⟩ := sb_bound hΦ
  obtain ⟨S,hS,sup⟩ := pivot_support hψ hW C
  obtain ⟨T,hT,gt⟩ := pivot_g_compact hψ hW C (-j)
  have sp : ∀ A g, f (A,g) ≠ 0 → A ∈ S ∧ ∃ u : unip (k+1) K, ∃ x ∈ T, g = u.val*x := by
    intro A g h
    simp only [f,Set.indicator,Set.mem_ofPred,level] at h
    split at h
    next e =>
      simp only [dual,Prod.swap_prod_mk,mul_one,mul_ne_zero_iff] at h
      exact ⟨sup g A h.1.1 (hC _ h.1.2),gt g A h.1.1 (hC _ h.1.2) (by omega)⟩
    · contradiction
  filter_upwards [cylinder hψ c hB f hf hS hT sp] with r hr
  have hc := compact_sheet (B.compact_cut r) j
  have hm : MeasurableSet {x : MGL (k+1) K × Mat K (k+1) d | level x.swap = j} :=
    (measurable_level.comp measurable_swap) (measurableSet_singleton j)
  rw [shell, ← integral_indicator hm, ← integral_indicator hc.measurableSet]
  refine via_cylinder ?_ (hi.indicator hm) ?_

  · have cc : Continuous (dual W (link ψ V Z) Φ s) :=
      ((((Whittaker_locallyConstant hW).continuous.comp continuous_pivot).mul
        (c.link_lc.continuous.comp continuous_fst)).mul
        (hΦ.lc.continuous.comp continuous_columnTest)).mul
        ((continuous_nu _).comp continuous_fst)
    exact ((cc.comp continuous_swap).continuousOn.integrableOn_compact hc).integrable_indicator
      hc.measurableSet
  · intro A g
    refine Eq.trans ?_ ((hr A g).trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      by_cases hx : (A,v.val⁻¹*g) ∈ coreCut (B.cut r)
      · by_cases e : level (A,v.val⁻¹*g) = j
        · rw [Set.indicator_of_mem (show _ ∈ sheet (B.cut r) j from ⟨hx,e⟩), Set.indicator_of_mem hx]
          exact fac _ _ _ e
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (fun h => e h.2)]
          simp [f,e]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.1)]
    · simp only [Set.indicator,Set.mem_ofPred,Prod.swap_prod_mk]
      split
      next e => rw [fac _ _ _ e]
      next e => simp [f,e]

end OAI.NumberTheory.Langlands.FiniteRS
