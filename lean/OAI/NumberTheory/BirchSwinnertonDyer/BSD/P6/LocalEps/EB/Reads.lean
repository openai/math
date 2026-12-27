module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Palette

/-!
# Reduction of continuous cochains to residuals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


variable {θ r : ℝ}

section

variable {X J R : Type} [TopologicalSpace X] [NormedCommRing R]

lemma coeC [Fintype J] [CompactSpace X] (f : C(X, J → R)) (x) (j) :
    ‖f x j‖ ≤ ‖f‖ :=
  (norm_le_pi_norm ..).trans (f.norm_coe_le_norm x)

lemma boundC [Fintype J] [CompactSpace X] {f : C(X, J → R)}
    (hr : 0 ≤ r) (h : ∀ x j, ‖f x j‖ ≤ r) : ‖f‖ ≤ r :=
  (f.norm_le hr).mpr fun x => (pi_norm_le_iff_of_nonneg hr).mpr (h x)

variable (R)

/-- Canonical set-theoretic lift of residual coordinates. -/
def digit (f : C(X, J → ZMod p)) : C(X, J → R) where
  toFun x j := (f x j).val
  continuous_toFun := continuous_pi fun j =>
    (continuous_of_discreteTopology (f := fun z : ZMod p => (z.val : R))).comp
      ((continuous_apply j).comp f.continuous)

variable [IsUltrametricDist R]

lemma digit_le [Fintype J] [CompactSpace X] [NormOneClass R] (f : C(X, J → ZMod p)) :
    ‖digit R f‖ ≤ 1 :=
  boundC zero_le_one fun _ _ => IsUltrametricDist.norm_natCast_le_one R _

namespace Palette
variable {R} (P : Palette p R θ r)

def seeC (i : P.I) (f : C(X, J → R)) : C(X, J → ZMod p) :=
  ⟨_, (P.continuous_seeV i).comp f.continuous⟩

lemma seeC_apply (i) (f : C(X, J → R)) (x) : P.seeC i f x = P.seeV i (f x) := rfl


lemma zeroC (i) : P.seeC i (0 : C(X, J → R)) = 0 :=
  ContinuousMap.ext fun _ => funext fun _ => P.see_zero _

variable [Fintype J] [CompactSpace X]

open Filter

lemma ev_seeC (f : C(X, J → R)) : ∀ᶠ i in cofinite, P.seeC i f = 0 := by
  have : ∀ᶠ i in cofinite, ∀ j x, P.see i (f x j) = 0 :=
    eventually_all.mpr fun j => P.ev_see_comp ((continuous_apply j).comp f.continuous)
  exact this.mono fun _ h => ContinuousMap.ext fun x => funext fun j => h j x

lemma liftC (u : P.I → C(X, J → ZMod p)) (hu : ∀ᶠ i in cofinite, u i = 0) :
    ∃ f, ‖f‖ ≤ r ∧ ∀ i, P.seeC i f = u i := by
  choose f hc hb he using fun j => P.lift_fun (fun i x => u i x j)
    (hu.mono fun i hi x => by rw [hi]; rfl)
    (fun i => (continuous_apply j).comp (u i).continuous)
  exact ⟨⟨_, continuous_pi hc⟩, boundC P.hr.le (fun x j => hb j x),
    fun i => ContinuousMap.ext fun x => funext fun j => he j i x⟩

lemma detectC {f : C(X, J → R)} (hf : ‖f‖ ≤ r) : (∀ i, P.seeC i f = 0) ↔ ‖f‖ ≤ θ*r := by
  rw [f.norm_le (mul_pos P.pos P.hr).le]
  simp_rw [← P.detectV ((f.norm_coe_le_norm _).trans hf), ContinuousMap.ext_iff, seeC_apply]
  exact forall_comm


lemma subC (i) {f g : C(X, J → R)} (hf : ‖f‖ ≤ r) (hg : ‖g‖ ≤ r) :
    P.seeC i (f-g) = P.seeC i f - P.seeC i g :=
  ContinuousMap.ext fun x => funext fun j =>
    P.see_sub _ ((coeC _ x j).trans hf) ((coeC _ x j).trans hg)

lemma nearC {f g : C(X, J → R)} (hf : ‖f‖ ≤ r) (hg : ‖g‖ ≤ r)
    (h : ∀ i, P.seeC i f = P.seeC i g) : ‖f-g‖ ≤ θ*r :=
  (P.detectC (sub_le hf hg)).mp fun i => by rw [P.subC _ hf hg, h, sub_self]

lemma sumC {K : Type} (i) {s : Finset K} {f : K → C(X, J → R)} (hf : ∀ k ∈ s, ‖f k‖ ≤ r) :
    P.seeC i (∑ k ∈ s, f k) = ∑ k ∈ s, P.seeC i (f k) := by
  refine ContinuousMap.ext fun x => ?_
  rw [seeC_apply, ContinuousMap.sum_apply, ContinuousMap.sum_apply]
  exact P.sumV _ (fun k hk => ((f k).norm_coe_le_norm x).trans (hf k hk))

lemma smulC (i) {u : C(X, J → ZMod p)} {f : C(X, J → R)}
    (hf : ‖f - digit R u‖ ≤ θ) {a : R} (ha : ‖a‖ ≤ r) :
    P.seeC i (a • f) = P.see i a • u := by
  refine ContinuousMap.ext fun x => funext fun j => ?_
  change P.see i (a * f x j) = P.see i a * u x j
  have h : ‖a * f x j - (u x j).val • a‖ ≤ θ*r := by
    rw [mul_comm, nsmul_eq_mul, ← sub_mul]
    exact (norm_mul_le ..).trans (mul_le_mul ((coeC _ x j).trans hf) ha (norm_nonneg _) P.pos.le)
  rw [P.see_near _ h, P.see_nsmul _ _ ha, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end Palette
end

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {c : Coord V} {w : R} (hc : c.Integral) (hw : ‖w‖ < 1)
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)
local notation "M" => res hc

variable {n : ℕ}

include hc in
lemma et_d_le (f : (E).Cochain n) : ‖(E).d n f‖ ≤ ‖f‖ := by
  refine (((E).d n f).norm_le (norm_nonneg _)).mpr (fun x => ?_)
  rw [CRep.d_apply, Simplex.δ]
  refine sum_le (norm_nonneg _) (fun _ _ => (IsUltrametricDist.norm_zsmul_le ..).trans ?_)
  rw [c.norm_et_ρ hc w hw]
  exact f.norm_coe_le_norm _

variable (p) in
include hw in
lemma tw_near (g : Gp p) (z : R) : ‖tw p w g * z - z‖ ≤ ‖w‖ * ‖z‖ := by
  unfold tw
  refine PadicInt.denseRange_natCast.induction_on (cycExp p g)
    (isClosed_le (((continuous_binPow p hw).mul continuous_const).sub continuous_const).norm
      continuous_const) ?_
  intro m
  rw [binPow_nat]
  have hm (n : ℕ) : ‖(1+w)^n * z‖ ≤ ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, add_mul, one_mul]
      exact add_le ih ((norm_mul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hw.le).trans ih))
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [pow_succ', mul_assoc, add_mul, one_mul, add_sub_right_comm]
    exact add_le ih ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hm m) (norm_nonneg _)))

namespace Palette
variable (P : Palette p R θ r)

lemma see_et (hwθ : ‖w‖ ≤ θ) (i) (g) {x} (hx : ‖x‖ ≤ r) :
    P.seeV i ((E).ρ g x) = (M).ρ g (P.seeV i x) := by
  have h : ‖c.etAct g x‖ ≤ r := by rw [c.norm_etAct hc]; exact hx
  ext j
  rw [res_ρ, seeV, c.et_ρ, Pi.smul_apply, smul_eq_mul]
  rw [P.see_near _ ((tw_near p hw g _).trans
    (mul_le_mul hwθ ((norm_le_pi_norm _ j).trans h) (norm_nonneg _) P.pos.le)),
    c.etAct_apply]
  rw [P.see_sum]
  · exact Finset.sum_congr rfl (fun k _ => P.see_smul i (act hc g j k) ((norm_le_pi_norm _ k).trans hx))
  · intro k _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc ..)).trans ((norm_le_pi_norm _ k).trans hx)

lemma see_d (hwθ : ‖w‖ ≤ θ) (i) {f : (E).Cochain n} (hf : ‖f‖ ≤ r) :
    P.seeC i ((E).d n f) = (M).d n (P.seeC i f) := by
  have h (g y) : ‖(E).ρ g (f y)‖ ≤ r := by
    rw [c.norm_et_ρ hc]
    exact (f.norm_coe_le_norm y).trans hf
  refine ContinuousMap.ext fun x => ?_
  rw [seeC_apply, CRep.d_apply, CRep.d_apply, Simplex.δ, Simplex.δ, P.sumV]
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [P.zsmulV _ _ (h ..), P.see_et hc hw hwθ _ _ ((f.norm_coe_le_norm _).trans hf)]
    rfl
  · exact fun _ _ => (IsUltrametricDist.norm_zsmul_le ..).trans (h ..)

lemma see_cycle (hwθ : ‖w‖ ≤ θ) (i) {f : (E).Cochain n} (hf : ‖f‖ ≤ r)
    (hd : (E).d n f = 0) : (M).d n (P.seeC i f) = 0 := by
  rw [← P.see_d hc hw hwθ i hf, hd, P.zeroC]

end Palette

/-! ## Strict lifting -/

open Filter

lemma strict_lift {X Y F : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [IsUltrametricDist X] [CompleteSpace X] [FunLike F X Y] [AddMonoidHomClass F X Y]
    (f : F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
    (h0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ y, 0 < ‖y‖ → ∃ x, ‖x‖ ≤ ‖y‖ ∧ ‖y - f x‖ ≤ θ * ‖y‖)
    (y : Y) : ∃ x, f x = y ∧ ‖x‖ ≤ ‖y‖ := by
  have lc : LipschitzWith 1 f := .of_dist_le_mul (fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]; exact hf _)
  have ha (z) : ∃ x, ‖x‖ ≤ ‖z‖ ∧ ‖z - f x‖ ≤ θ * ‖z‖ := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    exact h z (norm_pos_iff.mpr hz)
  choose g hg he using ha
  let u : ℕ → X := Nat.rec 0 (fun _ x => x + g (y - f x))
  have s (k) : u (k+1) = u k + g (y - f (u k)) := rfl
  have er (k) : ‖y - f (u k)‖ ≤ ‖y‖ * θ^k := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [s, map_add, ← sub_sub, pow_succ, ← mul_assoc, mul_comm _ θ]
      exact (he _).trans (mul_le_mul_of_nonneg_left ih h0)
  have ca : CauchySeq u := cauchySeq_of_le_geometric θ ‖y‖ hθ (fun k => by
    rw [dist_comm, dist_eq_norm, s, add_sub_cancel_left]
    exact (hg _).trans (er k))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨x, ?_, le_of_tendsto hx.norm (.of_forall (fun k => ?_))⟩
  · have hz : ‖y - f x‖ ≤ ‖y‖ * 0 := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub ((lc.continuous.tendsto x).comp hx)).norm
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hθ).const_mul _) er
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hz
    exact hz.symm
  · induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [s]
      exact add_le ih ((hg _).trans ((er k).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 hθ.le))))


omit [NormedAlgebra ℚ_[p] R] [CompleteSpace R] [IsUltrametricDist R] in
variable (p) in
include hw in
lemma some_tint : ∃ θ : ℝ, (p.1 : ℝ)⁻¹ ≤ θ ∧ ‖w‖ ≤ θ ∧ θ < 1 := by
  have hp : 1 < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  exact ⟨_, le_max_left _ _, le_max_right _ _, max_lt (inv_lt_one_of_one_lt₀ hp) hw⟩

variable {hc} (s : Seed hc)
include s

lemma strict_three (z : (E).Cochain 3) (hz : (E).d 3 z = 0) :
    ∃ x, (E).d 2 x = z ∧ ‖x‖ ≤ ‖z‖ := by
  obtain ⟨θ,hlo,hwθ,hθ⟩ := some_tint p hw
  let f := ((E).d 2).codRestrict (LinearMap.ker ((E).d 3)) (E).d_sq
  suffices hs : ∀ y : LinearMap.ker ((E).d 3), ∃ x, f x = y ∧ ‖x‖ ≤ ‖y‖ by
    obtain ⟨x,e,h⟩ := hs ⟨z,hz⟩
    exact ⟨x, congrArg Subtype.val e, h⟩
  refine strict_lift f (et_d_le hc hw) ((norm_nonneg _).trans hwθ) hθ ?_
  intro y hy
  obtain ⟨P⟩ := Palette.exists_palette p R hlo hθ hy
  let v (i) := P.seeC i y.val
  have hi (i) : ∃ x, (M).d 2 x = v i ∧ (v i = 0 → x = 0) := by
    by_cases h : v i = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x,e⟩ := s.vanish (v i) (P.see_cycle hc hw hwθ i le_rfl y.2)
    exact ⟨x,e, fun he => (h he).elim⟩
  choose u hu hu0 using hi
  obtain ⟨x,hx,e⟩ := P.liftC u ((P.ev_seeC y.val).mono hu0)
  refine ⟨x,hx, ?_⟩
  change ‖y.val - (E).d 2 x‖ ≤ _
  refine P.nearC le_rfl ((et_d_le hc hw x).trans hx) (fun i => ?_)
  rw [P.see_d hc hw hwθ i hx, e, hu]

lemma lift_two [NormOneClass R] (y : (M).liveTrio.X2)
    (hlo : (p.1 : ℝ)⁻¹ ≤ θ) (hwθ : ‖w‖ ≤ θ) (hθ : θ < 1) :
    ∃ z : (A).X2, ‖z.val - digit R y.val‖ ≤ θ := by
  let f : (E).Cochain 2 := digit R y.val
  have hf : ‖f‖ ≤ 1 := digit_le R _
  obtain ⟨P⟩ := Palette.exists_palette p R hlo hθ zero_lt_one
  have hy (i) : P.seeC i f = P.see i 1 • y.val :=
    (congrArg (P.seeC i) (one_smul R f)).symm.trans
      (P.smulC i (by change ‖f - f‖ ≤ _; rw [sub_self, norm_zero]; exact P.pos.le) norm_one.le)
  have he : ‖(E).d 2 f‖ ≤ θ * 1 := by
    refine (P.detectC ((et_d_le hc hw _).trans hf)).mp (fun i => ?_)
    rw [P.see_d hc hw hwθ i hf, hy, map_smul, (y.2 : (M).d 2 y.val = 0), smul_zero]
  obtain ⟨x,hx,h⟩ := strict_three hw s _ ((E).d_sq f)
  have hd : (E).d 2 (f-x) = 0 := by rw [map_sub, hx, sub_self]
  refine ⟨⟨_,hd⟩, ?_⟩
  change ‖f - x - f‖ ≤ θ
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  exact h.trans (he.trans_eq (mul_one _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
