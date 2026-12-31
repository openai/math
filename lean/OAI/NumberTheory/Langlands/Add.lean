module

public import OAI.NumberTheory.Langlands.Combo
import OAI.NumberTheory.Langlands.Dot
import OAI.NumberTheory.Langlands.PagesChain

/-!
# Binary addition of book points

Elementary API complementing Combo. `Joined` means there is a common page,
so addition is well behaved for the pair.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω : Type}

namespace BookPoint

def Joined (x y : BookPoint Ω) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (s t : ι → ℝ),
    x = p.point s ∧ y = p.point t

def size (rate : ℝ) (x : BookPoint Ω) : ℝ := √(rate * x.energy)

theorem size_nonneg (rate : ℝ) (x : BookPoint Ω) : 0 ≤ x.size rate := Real.sqrt_nonneg _

theorem joined_point {ι : Type} [Fintype ι] (p : Page Ω ι) (s t) :
    Joined (p.point s) (p.point t) :=
  ⟨_, inferInstance, p, s, t, rfl, rfl⟩

theorem Joined.refl (x : BookPoint Ω) : Joined x x := by
  obtain ⟨_,_,_,_,rfl⟩ := x.exists_page
  exact joined_point ..

theorem add_zero (x : BookPoint Ω) : x.add 0 = x := by
  obtain ⟨_,_,p,_,rfl⟩ := x.exists_page
  rw [← p.point_zero, p.add_point, _root_.add_zero]

theorem zero_add (x : BookPoint Ω) : (0 : BookPoint Ω).add x = x := by
  obtain ⟨_,_,p,_,rfl⟩ := x.exists_page
  rw [← p.point_zero, p.add_point, _root_.zero_add]

theorem scale_zero (x : BookPoint Ω) : x.scale 0 = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := x.exists_page
  rw [← Page.point_smul _ _ le_rfl, zero_smul, Page.point_zero]

theorem scale_one (x : BookPoint Ω) : x.scale 1 = x := by
  obtain ⟨_,_,_,_,rfl⟩ := x.exists_page
  rw [← Page.point_smul _ _ zero_le_one, one_smul]

theorem zero_scale {a : ℝ} (ha : 0 ≤ a) : (0 : BookPoint Ω).scale a = 0 := by
  rw [← (Page.one Ω).point_zero, ← Page.point_smul _ _ ha, smul_zero]

variable {x y : BookPoint Ω} {r a : ℝ}

theorem Joined.symm (h : Joined x y) : Joined y x := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  exact joined_point ..

theorem Joined.add_comm (h : Joined x y) : x.add y = y.add x := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  rw [Page.add_point, Page.add_point, _root_.add_comm]

theorem Joined.map_add {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
    (h : Joined x y) (B : Book Ω X) :
    B (x.add y) = coneAdd (B x) (B y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  rw [Page.add_point, B.map_point_add]

theorem Joined.scale_left (h : Joined x y) (ha : 0 ≤ a) : Joined (x.scale a) y := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  rw [← Page.point_smul _ _ ha]
  exact joined_point ..

theorem Joined.scale_right (h : Joined x y) (ha : 0 ≤ a) : Joined x (y.scale a) :=
  (h.symm.scale_left ha).symm

theorem Joined.scale_add (h : Joined x y) (ha : 0 ≤ a) :
    (x.add y).scale a = (x.scale a).add (y.scale a) := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  simp only [Page.add_point, ← Page.point_smul _ _ ha, smul_add]

variable [Finite Ω] [Nonempty Ω]

theorem size_sq (hr : 0 ≤ r) (z : BookPoint Ω) : z.size r ^ 2 = r * z.energy :=
  Real.sq_sqrt (mul_nonneg hr z.energy_nonneg)

theorem size_scale (r : ℝ) (ha : 0 ≤ a) (z : BookPoint Ω) :
    (z.scale a).size r = a * z.size r := by
  rw [size, energy_scale _ ha, mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, size]

theorem Joined.size_add_le (h : Joined x y) (hr : 0 ≤ r) :
    (x.add y).size r ≤ x.size r + y.size r := by
  obtain ⟨ι,_,p,s,t,rfl,rfl⟩ := h
  simp only [Page.add_point, size, Page.energy_point, Real.sqrt_mul hr, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have c : p.dot s t ≤ √(p.dot s s) * √(p.dot t t) := by
    let w (x : ι → ℝ) i := √(p.weight i) * x i
    have f (x y : ι → ℝ) : p.dot x y = ∑ i, w x i * w y i := by
      unfold Page.dot w
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      conv_lhs => rw [← Real.sq_sqrt (p.weight_nonneg i)]
      ring
    rw [f,f,f]
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ (w s) (w t)).trans_eq (by simp only [sq])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Page.dot_add_left, Page.dot_add_right, Page.dot_add_right, p.dot_comm t s, add_sq,
    Real.sq_sqrt (p.dot_self_nonneg s), Real.sq_sqrt (p.dot_self_nonneg t)]
  linarith only [c]

theorem size_le_iff (z : BookPoint Ω) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    z.size r ≤ a ↔ r * z.energy ≤ a^2 := by
  rw [← sq_le_sq₀ (size_nonneg ..) ha, size_sq hr]

end BookPoint

theorem Book.dist_zero_eq_size {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
    [Finite Ω] [Nonempty Ω] (B : Book Ω X) (z : BookPoint Ω) :
    dist (B z) 0 = z.size B.rate := by
  rw [BookPoint.size, ← B.dist_zero_sq, Real.sqrt_sq dist_nonneg]


namespace Reading
variable [Finite Ω] [Nonempty Ω] {P Q A B : Reading Ω}

theorem size_mono (h : P ≤ Q) {r} (hr : 0 ≤ r) :
    P.point.size r ≤ Q.point.size r := by
  simp only [BookPoint.size, energy_point]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Partn.mass_mono h) hr)

theorem joined (h : P ≤ Q) : P.point.Joined Q.point := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := exists_page_pair h
  rw [← Page.point_indicator, ← Page.point_indicator]
  exact BookPoint.joined_point ..

/-- Four nested readings on a common page. -/
theorem exists_page_four (hp : P ≤ Q) (hq : Q ≤ A) (ha : A ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (s t u v : Set ι),
      s ⊆ t ∧ t ⊆ u ∧ u ⊆ v ∧
      P = p.read s ∧ Q = p.read t ∧ A = p.read u ∧ B = p.read v := by
  let f := ![P, Q, A, B, (⊤ : Reading Ω)]
  have hm : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact ha
    · exact (le_top : B ≤ ⊤)
  have ht : (⨆ i, (f i).part) = ⊤ := top_unique (le_iSup_of_le 4 le_rfl)
  refine ⟨_, inferInstance, chainPage f hm ht,
    Set.Iic 0, Set.Iic 1, Set.Iic 2, Set.Iic 3,
    Set.Iic_subset_Iic.mpr (by decide), Set.Iic_subset_Iic.mpr (by decide),
    Set.Iic_subset_Iic.mpr (by decide),
    (read_Iic_chainPage f hm ht 0).symm, (read_Iic_chainPage f hm ht 1).symm,
    (read_Iic_chainPage f hm ht 2).symm, (read_Iic_chainPage f hm ht 3).symm⟩

theorem joined_add (hp : P ≤ Q) (hq : Q ≤ A) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((P.point.scale u).add (Q.point.scale v)).Joined A.point := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,-⟩ := exists_page_four hp hq le_rfl
  rw [← Page.point_indicator, ← Page.point_indicator, ← Page.point_indicator,
    ← Page.point_smul _ _ hu, ← Page.point_smul _ _ hv, Page.add_point]
  exact BookPoint.joined_point ..

theorem size_add (hp : P ≤ Q) {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    ((P.point.scale u).add (Q.point.scale v)).size r ≤ (u + v) * Q.point.size r := by
  refine ((((joined hp).scale_left hu).scale_right hv).size_add_le hr).trans ?_
  rw [BookPoint.size_scale _ hu, BookPoint.size_scale _ hv, add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (size_mono hp hr) hu) _

end Reading
end OAI.NumberTheory.Langlands
