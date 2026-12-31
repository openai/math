module

public import OAI.AlgebraicGeometry.Langlands.CFF.LiftPlane
public import OAI.AlgebraicGeometry.Langlands.CFF.ConstDensity
public import OAI.AlgebraicGeometry.Langlands.CFF.ModelFrames
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Approx
import OAI.AlgebraicGeometry.Langlands.CFF.PuncturedFrame

/-! # Charts in the residue-curve case -/

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.CFF

open ArithmeticGeometry.Langlands NumberTheory.Langlands

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
  [IsUltrametricDist L] {k F : Type} [Field k] [Field F] [Algebra k F]
  [Algebra k K] [Algebra k L] [IsScalarTower k K L] {S : Finset (Place k F)}

variable [Curve k F] [IsAlgClosed k] {A : Type} [NormedCommRing A] [NormedAlgebra K A]

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
private theorem big_star (Γ : Frame K S A) : ∃ R, Strict K S R ∧ Γ.star R = univ := by
  have h (w) : ∃ r : ℝ, (0 < r ∧ ∃ a : K, ‖a‖ = Real.exp (-r)) ∧ ∀ x, Γ.leg w x ≤ r := by
    obtain ⟨c,hc⟩ := (isCompact_range (Γ.continuous_leg w)).bddAbove
    obtain ⟨a,ha⟩ := NormedField.exists_lt_norm K (Real.exp (max 0 c))
    have hp := (Real.exp_pos _).trans ha
    have hl := (Real.lt_log_iff_exp_lt hp).mpr ha
    refine ⟨_,⟨(le_max_left ..).trans_lt hl,a⁻¹,?_⟩,fun x =>
      (hc (mem_range_self x)).trans ((le_max_right ..).trans hl.le)⟩
    rw [Real.exp_neg,Real.exp_log hp,norm_inv]
  choose R hr hx using h
  exact ⟨R,fun _ _ => hr _, eq_univ_of_forall fun x w _ => hx w x⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)
  (hl : Study.LineFacts K)

include h hl

private theorem bright_model [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
    {Γ : Frame K S A} {R} (m : Γ.Model R) (P : Plane S)
    {x : Berk A} (hx : ∀ c : k, line K (Γ.eval P.t) x (algebraMap k K c) = 1) :
    Bright K x := by
  have := h.countable p
  obtain ⟨V⟩ := View.exists_view m
  obtain ⟨y,hy,rfl⟩ := V.surjOn (mem_univ x)
  change ∀ c, V.proj P y (algebraMap k K c) = 1 at hx
  have he : y = BLine.gauss 0 1 := by
    rw [← V.center_iff P hy,V.base.center_iff]
    rintro (_|a)
    · change V.base.r V.base.pole _ = _
      rw [V.base.r_pole,← map_zero (algebraMap k K),hx,max_self,inv_one]
    · rw [V.base.r_ne (by intro h; cases h)]
      change min 1 (V.proj P y (algebraMap k K a)) = _
      rw [hx,min_self]
  subst y
  exact ⟨_,V.chart_center p h,V.admissible_chart P p h hl, V.rigid_chart p h⟩

theorem const_contradiction (D : Dimmed K L) (he : Emergence K)
    (hr : Stability.Represents k K) (φ : F →ₐ[k] L) (hφ : ∀ x, x ≠ 0 → ‖φ x‖ = 1)
    (hd : Dense (Submodule.span K (range φ) : Set L)) : False := by
  obtain ⟨S,⟨P⟩⟩ := exists_plane k F
  have hn : aeval (φ (P.t : F)) P.denom ≠ 0 := by
    rw [aeval_algHom_apply]
    exact (_root_.map_ne_zero φ).mpr P.denom_ne
  obtain ⟨E,e,hc,hready,ht,hu⟩ := P.approx_lift D
    (φ.comp (affine (S : Set (Place k F))).val) hn (half_pos zero_lt_one)
  change dist _ (φ (P.t : F)) < _ at ht
  change dist _ (φ (P.u : F)) < _ at hu
  obtain ⟨Δ,rfl⟩ := Frame.of_eval e hc hr P.nonempty
  obtain ⟨R,hR,hΔ⟩ := big_star Δ
  obtain ⟨A,Γ,m⟩ := exists_model hr P.nonempty hR
  obtain ⟨f,hf⟩ := m.lift Δ hΔ
  refine he E f (m.full_of_finite p h).curve
    ⟨Γ.eval P.t,by rw [hf]; exact hready⟩ ?_ (bright_model p h hl m P ?_)
  · intro J hj hj'
    have good a (ha : dist (E.val (Δ.eval a)) (φ (a : F)) < 1/2) :
        Half J (φ (a : F)) := by
      by_cases hz : (a : F) = 0
      · rw [hz,_root_.map_zero]; exact half_of_mem J.zero_mem
      refine ⟨_,hj' (Γ.eval a),?_⟩
      rw [hf,hφ _ hz,← dist_eq_norm,dist_comm]
      exact ha.le
    exact P.all_mem hr φ hφ hd J hj (good _ ht) (good _ hu)
  · intro c
    have ht' : ‖φ (P.t:F) - algebraMap k L c‖ = 1 := by
      have hne : (P.t:F) - algebraMap k F c ≠ 0 :=
        fun he => P.tr ⟨X - C c, X_sub_C_ne_zero c, by simpa⟩
      simpa using hφ _ hne
    change E.x (f (Γ.eval P.t - algebraMap K A (algebraMap k K c))) = 1
    rw [← E.norm,_root_.map_sub,_root_.map_sub,f.commutes,E.val.commutes,
      ← IsScalarTower.algebraMap_apply,hf]
    refine (NA.norm_eq ?_).trans ht'
    rw [ht',sub_sub_sub_cancel_right,← dist_eq_norm]
    exact ht.trans (by norm_num)

theorem no_const (D : Dimmed K L) (he : Emergence K)
    (hr : Stability.Represents k K) : ¬Stability.ConstChart k K L := by
  rintro ⟨R,hR,hd,hg⟩
  have : Curve k R := ⟨hg⟩
  exact const_contradiction p h hl D he hr R.val hR.1 (by simpa using hd)

end OAI.AlgebraicGeometry.Langlands.CFF
