module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Arena.Minkowski

/-!
# Representing measure for one configuration and all segments

Use dual sphere K and positive extension on C(K) plus a cost coordinate. Riesz
representation gives a single measure that integrates the support function to
the sweep price on the chosen configuration and on every segment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open scoped Pointwise
open MeasureTheory

abbrev Sky : Type := Metric.sphere (0 : Point →L[ℝ] ℝ) 1

scoped instance : MeasurableSpace Sky := borel _
scoped instance : BorelSpace Sky := ⟨rfl⟩

variable {A B D : Finset Point}

def roof (h : A.Nonempty) : C(Sky,ℝ) where
  toFun k := A.sup' h (fun a => k.val a)
  continuous_toFun := Continuous.finset_sup'_apply h (by intros; fun_prop)

theorem roof_max (h : A.Nonempty) (k : Sky) : ∃ a ∈ A, roof h k = k.val a :=
  Finset.exists_mem_eq_sup' h _

theorem roof_ge (h : A.Nonempty) (k : Sky) {a} (ha : a ∈ A) : k.val a ≤ roof h k :=
  Finset.le_sup' (fun a => k.val a) ha

theorem roof_add (ha : A.Nonempty) (hb : B.Nonempty) :
    roof (ha.add hb) = roof ha + roof hb := by
  ext k
  rw [ContinuousMap.add_apply]
  apply le_antisymm
  · obtain ⟨_,hab,e⟩ := roof_max (ha.add hb) k
    obtain ⟨a,h₁,b,h₂,rfl⟩ := Finset.mem_add.mp hab
    rw [e,map_add]
    exact add_le_add (roof_ge _ _ h₁) (roof_ge _ _ h₂)
  · obtain ⟨a,h₁,e⟩ := roof_max ha k
    obtain ⟨b,h₂,f⟩ := roof_max hb k
    rw [e,f,← map_add]
    exact roof_ge _ _ (Finset.add_mem_add h₁ h₂)

theorem roof_smul (ha : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    roof (ha.smul_finset (a:=r)) = r • roof ha := by
  ext k
  rw [ContinuousMap.smul_apply]
  apply le_antisymm
  · obtain ⟨_,hab,e⟩ := roof_max (ha.smul_finset (a:=r)) k
    obtain ⟨a,h₁,rfl⟩ := Finset.mem_smul_finset.mp hab
    rw [e,map_smul]
    exact smul_le_smul_of_nonneg_left (roof_ge _ _ h₁) hr
  · obtain ⟨a,h₁,e⟩ := roof_max ha k
    rw [e,← map_smul]
    exact roof_ge _ _ (Finset.smul_mem_smul_finset h₁)

@[simp] theorem roof_zero (h : (0 : Finset Point).Nonempty) : roof h = 0 := by
  ext k
  obtain ⟨p,hp,e⟩ := roof_max h k
  simp at hp
  simp [e,hp]

theorem roof_cover (f : C(Sky,ℝ)) : ∃ A : Finset Point, ∃ h : A.Nonempty, f ≤ roof h := by
  let U (p : Point) := {k : Sky | f k < k.val p}
  have h : Set.univ ⊆ ⋃ p, U p := by
    intro k _
    have : ∃ p, k.val p ≠ 0 := by
      by_contra! bad
      have e : k.val = 0 := ContinuousLinearMap.ext bad
      simpa [e] using k.property
    obtain ⟨p,hp⟩ := this
    apply Set.mem_iUnion.mpr
    refine ⟨((f k+1) / k.val p) • p, ?_⟩
    simp [U, hp]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun p => isOpen_lt f.continuous (by fun_prop)) h
  refine ⟨insert 0 s,by simp,fun k => ?_⟩
  obtain ⟨p,hp,hk⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ k))
  exact (le_of_lt hk).trans (roof_ge _ _ (Finset.mem_insert_of_mem hp))

namespace Arena
variable (T : Arena)

theorem roof_mono {ha : A.Nonempty} {hb : B.Nonempty} (h : roof ha ≤ roof hb) :
    T.phi A ≤ T.phi B := by
  apply T.phi_hull ha
  intro a ha'
  by_contra bad
  obtain ⟨g,u,hu,hg⟩ := geometric_hahn_banach_closed_point (convex_convexHull ..)
    (B.finite_toSet.isCompact_convexHull ℝ).isClosed bad
  have less {b} (hb : b ∈ B) : g b < g a :=
    (hu _ (subset_convexHull _ _ hb)).trans hg
  have ng : 0 < ‖g‖ := by
    obtain ⟨b,hb⟩ := hb
    exact norm_pos_iff.mpr (by rintro rfl; simpa using less hb)
  let k : Sky := ⟨‖g‖⁻¹ • g,by simp [norm_smul,ng.ne']⟩
  obtain ⟨b,hb',e⟩ := roof_max hb k
  exact ((roof_ge ha k ha').trans ((h k).trans_eq e)).not_gt
    (smul_lt_smul_of_pos_left (less hb') (inv_pos.mpr ng))

def exactConfig (B : Finset Point) : Prop :=
  ∀ A : Finset Point, A.Nonempty → ∀ t : ℝ, 0 ≤ t →
    T.phi (A + t • B) = T.phi A + t * T.phi B

theorem exact_pair (p q : Point) : T.exactConfig {p,q} := by
  intro A ha t ht
  rw [← T.phi_smul (by simp : ({p,q} : Finset Point).Nonempty) ht,
    Finset.smul_finset_insert, Finset.smul_finset_singleton,T.phi_segment ha]

theorem exact_zero : T.exactConfig 0 := by
  intro A ha t ht
  simp

variable {T}

theorem exactConfig.shift (h : T.exactConfig B) (ha : A.Nonempty) :
    T.phi (A+B) = T.phi A + T.phi B := by simpa using h A ha 1 zero_le_one

theorem exactConfig.add (a : T.exactConfig A) (b : T.exactConfig B)
    (ha : A.Nonempty) : T.exactConfig (A+B) := by
  intro D hd t ht
  rw [smul_add,← add_assoc,b _ (hd.add ha.smul_finset) _ ht,a _ hd _ ht,b.shift ha]
  ring

theorem exactConfig.smul (a : T.exactConfig A) (ha : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    T.exactConfig (r • A) := by
  intro D hd t ht
  rw [smul_smul,a _ hd _ (mul_nonneg ht hr),T.phi_smul ha hr,mul_assoc]

variable (T)
private abbrev R := C(Sky,ℝ) × ℝ

private def feasible (hd : D.Nonempty) (x : R) : Prop :=
  ∃ A B : Finset Point, ∃ ha : A.Nonempty, ∃ hb : B.Nonempty,
  T.exactConfig B ∧ ∃ r : ℝ, 0 ≤ r ∧
  r • roof hd + roof hb ≤ roof ha + x.1 ∧
  T.phi A ≤ r * T.phi D + T.phi B + x.2

private theorem feasible_easy (hd : D.Nonempty) (x : R) (ha : A.Nonempty)
    (le : -x.1 ≤ roof ha) (lt : T.phi A ≤ x.2) : T.feasible hd x :=
  ⟨A,0,ha,by simp,T.exact_zero,0,le_rfl,
    by simp only [zero_smul,roof_zero,add_zero]; exact fun k => neg_le_iff_add_nonneg.mp (le k),by simpa⟩

private def market (hd : D.Nonempty) : PointedCone ℝ R where
  carrier := {x | T.feasible hd x}
  zero_mem' := T.feasible_easy hd _ (A:=0) (by simp) (by simp) (by simp)
  add_mem' := by
    rintro x y ⟨A,B,ha,hb,b,r,hr,l,m⟩ ⟨A',B',ha',hb',b',r',hr',l',m'⟩
    refine ⟨_,_,ha.add ha',hb.add hb',b.add b' hb,_,add_nonneg hr hr',?_,?_⟩
    · rw [roof_add hb hb',roof_add ha ha',add_smul,Prod.fst_add,add_add_add_comm,
        add_add_add_comm (roof ha)]
      exact fun k => add_le_add (l k) (l' k)
    · rw [b'.shift hb,Prod.snd_add]
      linarith only [m,m',T.phi_add_le ha ha']
  smul_mem' := by
    rintro ⟨s,hs⟩ x ⟨A,B,ha,hb,b,r,hr,l,m⟩
    change T.feasible hd (s • x)
    refine ⟨s • A,_,ha.smul_finset,hb.smul_finset,b.smul hb hs,
      _,mul_nonneg hs hr,?_,?_⟩
    · rw [roof_smul hb hs,roof_smul ha hs,Prod.smul_fst,← smul_smul,← smul_add,← smul_add]
      exact fun k => smul_le_smul_of_nonneg_left (l k) hs
    · rw [T.phi_smul ha hs,T.phi_smul hb hs,Prod.smul_snd,smul_eq_mul,
        mul_assoc,← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left m hs

private theorem extension (hd : D.Nonempty) :
    ∃ L : C(Sky,ℝ) →ₗ[ℝ] ℝ, ∀ x : R, T.feasible hd x → 0 ≤ L x.1 + x.2 := by
  let f : R →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.ker (LinearMap.fst ..), (LinearMap.snd ..).comp (Submodule.subtype _)⟩
  obtain ⟨g,e,l⟩ := riesz_extension (T.market hd) f
    (by
      rintro ⟨x,hx⟩ ⟨A,B,ha,hb,b,r,hr,l,m⟩
      change x.1 = 0 at hx
      change _ ≤ _ + x.1 at l
      rw [hx,add_zero,← roof_smul hd hr,← roof_add] at l
      have h := T.roof_mono l
      rw [b.shift hd.smul_finset,T.phi_smul hd hr] at h
      exact nonneg_of_le_add_right (h.trans m))
    (by
      intro y
      obtain ⟨A,ha,h⟩ := roof_cover (-y.1)
      refine ⟨⟨(0,T.phi A - y.2),show (0 : C(Sky,ℝ)) = 0 from rfl⟩,?_⟩
      exact T.feasible_easy hd ((0,T.phi A - y.2) + y) ha (by simpa) (by simp))
  refine ⟨g.comp (LinearMap.inl ..),fun x hx => ?_⟩
  have v : g (0,x.2) = x.2 := e ⟨_,show (0 : C(Sky,ℝ)) = 0 from rfl⟩
  calc
    0 ≤ g x := l _ hx
    _ = g (x.1,0) + x.2 := by rw [← v,← map_add]; congr; ext <;> simp

open scoped CompactlySupported

private theorem measure_of (L : C(Sky,ℝ) →ₗ[ℝ] ℝ)
    (h : Monotone L) :
    ∃ μ : Measure Sky, IsFiniteMeasure μ ∧ ∀ f, ∫ k, f k ∂μ = L f := by
  let r : C_c(Sky,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => map_add L _ _
      map_smul' := fun r f => map_smul L r _
      monotone' := fun _ _ e => h e }
  refine ⟨RealRMK.rieszMeasure r,inferInstance,fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure r ⟨f,HasCompactSupport.of_compactSpace _⟩

/-- Measure integrating `D` and every segment exactly. -/
theorem representation (hd : D.Nonempty) :
    ∃ μ : Measure Sky, IsFiniteMeasure μ ∧
      ∫ k, roof hd k ∂μ = T.phi D ∧
      ∀ {B : Finset Point} (hb : B.Nonempty), T.exactConfig B →
        ∫ k, roof hb k ∂μ = T.phi B := by
  obtain ⟨L,l⟩ := T.extension hd
  obtain ⟨μ,hμ,v⟩ := measure_of L (by
    intro f g e
    rw [← sub_nonneg,← map_sub]
    simpa using l (g-f,0) (T.feasible_easy hd _ (A:=0) (by simp)
      (by rw [roof_zero]; exact fun k => neg_nonpos.mpr (sub_nonneg.mpr (e k))) (by simp)))
  have u {A} (ha : A.Nonempty) : L (roof ha) ≤ T.phi A := by
    simpa using l (-roof ha,T.phi A) (T.feasible_easy hd _ ha (by simp) le_rfl)
  refine ⟨μ,hμ,?_,fun {B} hb e => ?_⟩
  · rw [v]
    apply le_antisymm (u hd)
    simpa using l (roof hd,-T.phi D)
      ⟨0,0,by simp,by simp,T.exact_zero,1,zero_le_one,by simp,by simp⟩
  · rw [v]
    apply le_antisymm (u hb)
    simpa using l (roof hb,-T.phi B)
      ⟨0,B,by simp,hb,e,0,le_rfl,by simp,by simp⟩

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
