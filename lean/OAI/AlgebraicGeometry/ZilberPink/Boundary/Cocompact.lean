module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.FiniteLift

/-!
# Compactness modulo scaling

Locally on Y, the X-fibers are covered by scaling some compact set.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

/-- Available horizontal translations. -/
def translations : AddSubgroup (n → ℝ) where
  carrier := {v | ∃ z, S.N (cx v) z ∈ T.Γ}
  add_mem' := by
    rintro v w ⟨x,hx⟩ ⟨y,hy⟩
    have h := T.Γ.mul_mem hx hy
    rw [S.N_mul,← cx_add] at h
    exact ⟨_,h⟩
  zero_mem' := ⟨0,by rw [show cx 0 = 0 by ext; simp [cx],S.N_zero]; exact one_mem _⟩
  neg_mem' := by
    rintro v ⟨x,hx⟩
    exact ⟨-x,by
      rw [show cx (-v) = -cx v by ext; simp [cx],← S.N_inv]
      exact inv_mem hx⟩

omit [Needs] [DomainLaws] in
lemma Nx_rat (S : Seed n) (q : n → ℚ) (z : ℚ) :
    S.N (cx fun i => q i) z ∈ S.J.pts ℚ := by
  refine QGrp.mem_pts_iff.mpr fun σ _ => ?_
  rw [S.N_gal,map_ratCast,S.N_eq]
  refine ⟨funext fun i => ?_,rfl⟩
  change σ ((q i : ℝ) : ℂ) = _
  simp [cx]

lemma single_translation (i : n) : ∃ a : ℝ, 0 < a ∧ Pi.single i a ∈ T.translations := by
  let v := cx (n := n) (Pi.single i 1)
  have hr : S.N v 0 ∈ S.J.pts ℚ := by
    rw [show v = cx (fun j => ((Pi.single i 1 : n → ℚ) j : ℝ)) by
      ext j; by_cases h : j = i <;> simp [v,cx,h]]
    simpa using Nx_rat S (Pi.single i 1) 0
  obtain ⟨k,hk⟩ := power_mem (S.N_sq ..) hr (DomainLaws.arithmetic S.jac T.KJ)
  refine ⟨k.val, by exact_mod_cast k.pos,0,?_⟩
  have e := n_pow (fun a => S.N (a • v) (a*0)) (S.N_line v 0) k.val
  simp only [one_smul,mul_zero] at e
  rw [show cx (Pi.single i (k.val:ℝ)) = (k.val:ℂ) • v by
    ext j; by_cases h : j = i <;> simp [v,cx,h], ← e]
  exact hk

lemma reduce_translation : ∃ K : Set (n → ℝ), IsCompact K ∧
    ∀ v, ∃ w ∈ T.translations, w + v ∈ K := by
  choose a ha ht using T.single_translation
  refine ⟨Icc 0 a,isCompact_Icc,fun v => ?_⟩
  choose m hm using fun i => (existsUnique_add_zsmul_mem_Ico (ha i) (v i) 0).exists
  let w i := m i • a i
  have h (i) : (w+v) i ∈ Icc 0 (a i) := by
    rw [add_comm]
    exact Ico_subset_Icc_self (by simpa only [zero_add,Pi.add_apply,w] using hm i)
  refine ⟨w,?_,fun i => (h i).1,fun i => (h i).2⟩
  rw [← Finset.univ_sum_single w]
  refine sum_mem fun i _ => ?_
  rw [show w i = m i • a i from rfl,Pi.single_smul]
  exact T.translations.zsmul_mem (ht i) _

lemma π_cont : Continuous T.π :=
  continuous_iff_continuousAt.mpr fun x => (T.π_hol x).continuousAt

def sample (b : S.pure.dom) (v : n → ℝ) (z : ℂ) := T.π (S.point b v z)

lemma sample_cont : Continuous
    (fun p : S.pure.dom × (n → ℝ) × ℂ => T.sample p.1 p.2.1 p.2.2) :=
  T.π_cont.comp S.point_cont

lemma sample_shift (t b v z) :
    T.scale (wind t) (T.sample b v z) = T.sample b v (T.k.val*t + z) := by
  rw [sample,T.scale_wind,S.step_point,sample]

lemma sample_translate (b v z) {w} (hw : w ∈ T.translations) :
    ∃ z', T.sample b (w+v) z' = T.sample b v z := by
  obtain ⟨t,ht⟩ := hw
  have h := T.π_act ht (S.point b v z)
  rw [point,← PointedDomain.act_mul (S.Nx_moves ..) (S.Nx_moves ..), S.N_mul, ← cx_add] at h
  exact ⟨_,h⟩

lemma cocompact (y : T.Y) :
    ∃ C : Set T.X, IsCompact C ∧ ∀ᶠ z in 𝓝 y, ∀ x, T.R x = z →
      ∃ c ∈ C, ∃ t ≠ 0, T.scale t c = x := by
  obtain ⟨K,hK,h⟩ := T.compact_lift y
  obtain ⟨L,hL,h'⟩ := T.reduce_translation
  refine ⟨_, (hK.prod (hL.prod (isCompact_singleton (x := (0:ℂ))))).image T.sample_cont, ?_⟩
  filter_upwards [h] with z hz x hx
  obtain ⟨a,rfl,hK⟩ := hz x hx
  obtain ⟨v,u,ha⟩ := S.point_of a
  obtain ⟨w,hw,hL⟩ := h' v
  obtain ⟨u',he⟩ := T.sample_translate (S.r a) v u hw
  refine ⟨T.sample (S.r a) (w+v) 0,
    ⟨(_,_,_), ⟨hK,hL,rfl⟩,rfl⟩,_, wind_ne (u'/T.k.val), ?_⟩
  rw [T.sample_shift,mul_div_cancel₀ _ (knz _),add_zero,he,sample,← ha]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
