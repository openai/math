module

public import OAI.AlgebraicGeometry.Langlands.CFF.Frame
public import OAI.AlgebraicGeometry.Langlands.Berk.Levels

/-! # Slope comparison on star arcs -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.CFF.Frame

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A] [Algebra k K]
  {S : Finset (Place k F)}
variable (Γ : Frame K S A)

variable {w v : Place k F} {x : Berk A}

section Harmonic
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem harm_difference (h : LocalFinite p k) (hw : w ∈ S) (hv : v ∈ S) :
    HarmAt x (fun z : A →ₐ[K] K => Γ.leg w (pt z) - Γ.leg v (pt z)) := by
  classical
  obtain ⟨n,hn,f,hf,e⟩ := pic_pair p h v w
  have hord (u : Place k F) : u.ord f = (if v = u then (n:ℤ) else 0) - if w = u then (n:ℤ) else 0 := by
    erw [← principal_apply, e]
    simp [Finsupp.single_apply]
  have h0 (u) (hu : u ∉ S) : u.ord f = 0 := by
    rw [hord, ite_eq_right, ite_eq_right, sub_zero] <;> rintro rfl <;> contradiction
  have hmem : f ∈ affine (S : Set (Place k F)) :=
    mem_affine.mpr fun u hu => u.mem.mpr (h0 u hu).ge
  have hi : f⁻¹ ∈ affine (S : Set (Place k F)) :=
    mem_affine.mpr fun u hu => u.mem.mpr (by simp [h0 u hu])
  have hp : 0 < x (Γ.eval ⟨f,hmem⟩) := by
    have he : x (Γ.eval ⟨f,hmem⟩) * x (Γ.eval ⟨f⁻¹,hi⟩) = 1 := by
      rw [← map_mul, ← map_mul]
      trans x (Γ.eval 1)
      · exact congrArg (x ∘ Γ.eval) (Subtype.ext (mul_inv_cancel₀ hf))
      · simp
    exact (apply_nonneg x _).lt_of_ne (left_ne_zero_of_mul_eq_one he).symm

  apply ((HarmAt.log _ hp).const_mul (n:ℝ)⁻¹).congr
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Γ.leg_pt hw, Γ.leg_pt hv,Γ.eval_branch,(Γ.branch z).norm_eval hf,
    Real.log_zpow,hord, Branch.length, ← div_eq_inv_mul,
    div_eq_iff (by positivity : (n:ℝ) ≠ 0)]
  split_ifs <;> push_cast <;> ring


variable {s : Place k F → ℝ}

theorem harm_balanced (h : LocalFinite p k) (hv : v ∈ S) :
    HarmAt x (fun z : A →ₐ[K] K => Γ.slope s (pt z) -
      (∑ w ∈ S, s w) * Γ.leg v (pt z)) := by
  unfold slope
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  exact HarmAt.sum (fun w hw => (Γ.harm_difference p h hw hv).const_mul (s w))

theorem harm_slope (h : LocalFinite p k) (hs : ∑ w ∈ S, s w = 0) :
    HarmAt x (fun z : A →ₐ[K] K => Γ.slope s (pt z)) := by
  obtain rfl | ⟨v,hv⟩ := Finset.eq_empty_or_nonempty S
  · simp only [slope,Finset.sum_empty]; exact .const _
  simpa only [hs, zero_mul, sub_zero] using Γ.harm_balanced (x := x) (s := s) p h hv

end Harmonic
variable [IsAlgClosed K]

theorem _root_.OAI.AlgebraicGeometry.Langlands.Berk.Covered.wpsh_log_max (hx : Covered K x) (a : A) {r : ℝ} (hr : 0 < r) :
    WPSHAt x (fun z : A →ₐ[K] K => Real.log (max r ‖z a‖)) := by
  have hc := (HarmAt.const (Real.log r)).wpshAt hx
  obtain h | h := lt_or_ge (x a) r
  · apply hc.congr
    filter_upwards [tendsto_eval_cn a (Iic_mem_nhds h)] with z hz
    rw [max_eq_left hz]
  · have hp := hr.trans_le h
    apply (hc.max ((HarmAt.log a hp).wpshAt hx)).congr
    filter_upwards [tendsto_eval_cn a (lt_mem_nhds hp)] with z hz
    obtain hg | hg := le_total r ‖z a‖
    · rw [max_eq_right hg,max_eq_right (Real.log_le_log hr hg)]
    · rw [max_eq_left hg,max_eq_left (Real.log_le_log hz hg)]

theorem wpsh_leg (hx : Covered K x) (w) :
    WPSHAt x (fun z : A →ₐ[K] K => Γ.leg w (pt z)) := by
  simp only [leg,pt_apply,div_eq_inv_mul]
  exact (hx.wpsh_log_max _ zero_lt_one).const_mul
    (inv_nonneg.mpr (by exact_mod_cast w.poleDegree_pos.le))

variable {s : Place k F → ℝ}

theorem wpsh_slope (hx : Covered K x) (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : LocalFinite p k) (hs : 0 ≤ ∑ w ∈ S, s w) :
    WPSHAt x (fun z : A →ₐ[K] K => Γ.slope s (pt z)) := by
  obtain rfl | ⟨v,hv⟩ := Finset.eq_empty_or_nonempty S
  · simp only [slope,Finset.sum_empty]; exact (HarmAt.const _).wpshAt hx
  simpa using (((Γ.harm_balanced (s := s) p h hv).wpshAt hx).add
    ((Γ.wpsh_leg hx v).const_mul hs))

variable {R : Place k F → ℝ}

omit [IsAlgClosed K] in
theorem level_edge (hr : Strict K S R) (hx : x ∈ Γ.edge R) :
    ∃ a : A, 0 < x a ∧ (∃ c : K, ‖c‖ = x a) ∧
      ∀ z : A →ₐ[K] K, ‖z a‖ = x a → pt z ∈ Γ.edge R := by
  obtain ⟨hx,hx'⟩ := hx
  simp only [inside,mem_ofPred_eq] at hx'
  push Not at hx'
  obtain ⟨w,hw,hg⟩ := hx'
  obtain ⟨hr₀,c,hc⟩ := hr w hw
  have he : Γ.leg w x = R w := (hx _ hw).antisymm hg
  have hp : 1 < x (Γ.pole w) := by
    by_contra! hle
    have hh := hr₀.trans_le hg
    simp [leg,max_eq_left hle] at hh
  refine ⟨_,zero_lt_one.trans hp, ⟨c⁻¹ ^ w.poleDegree, ?_⟩, fun z hz => ?_⟩
  · have hn : (w.poleDegree:ℝ) ≠ 0 := by exact_mod_cast w.poleDegree_pos.ne'
    rw [leg,max_eq_right hp.le,div_eq_iff hn,mul_comm] at he
    rw [norm_zpow,norm_inv,hc,Real.exp_neg,inv_inv]
    apply Real.log_injOn_pos (zpow_pos (Real.exp_pos _) _) (zero_lt_one.trans hp)
    rw [Real.log_zpow,Real.log_exp, he]
  · have h : Γ.leg w (pt z) = R w := (by rw [leg,pt_apply,hz]; exact he)
    rw [Γ.pt_mem_edge hr]
    rw [Γ.leg_pt hw] at h
    split at h
    · subst w; exact ⟨hw,h⟩
    · exact absurd h hr₀.ne

/-- Compare on a star by its strict classical edge. -/
theorem maximum (hr : Strict K S R) {u}
    (hu : WPSHOn (Γ.star R) u) {c : ℝ}
    (h : ∀ z : A →ₐ[K] K, pt z ∈ Γ.edge R → u z ≤ c) :
    ∀ z, pt z ∈ Γ.star R → u z ≤ c := by
  apply hu.compare_level (Γ.isCompact_star R) (fun _ _ => HarmAt.const _)
  intro y hy
  obtain ⟨a,ha,hak,he⟩ := Γ.level_edge hr (Γ.frontier_star R hy)
  exact ⟨a,ha,hak,Eventually.of_forall fun z hz => h z (he z hz)⟩

omit [IsAlgClosed K] [Affinoid K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsUltrametricDist K] [CompleteSpace K] in
theorem slope_neg (x) : Γ.slope (-s) x = - Γ.slope s x := by simp [slope]

omit [IsAlgClosed K] [Affinoid K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsUltrametricDist K] [CompleteSpace K] in
theorem slope_add (s t) (x) :
    Γ.slope (s + t) x = Γ.slope s x + Γ.slope t x := by
  simp [slope,add_mul, Finset.sum_add_distrib]

theorem compare_slope (hr : Strict K S R) (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : LocalFinite p k) (hs : ∑ w ∈ S, s w ≤ 0)
    {u} (hu : WPSHOn (Γ.star R) u) {c : ℝ}
    (hb : ∀ z : A →ₐ[K] K, pt z ∈ Γ.edge R → u z ≤ c + Γ.slope s (pt z)) :
    ∀ z, pt z ∈ Γ.star R → u z ≤ c + Γ.slope s (pt z) := by
  have hw : WPSHOn (Γ.star R) (fun z => u z + Γ.slope (-s) (pt z)) :=
    fun y hy => (hu y hy).add (Γ.wpsh_slope (hu y hy).covered p h (by simpa))
  simp only [← sub_le_iff_le_add, sub_eq_add_neg, ← Γ.slope_neg] at hb ⊢
  exact Γ.maximum hr hw hb

end OAI.AlgebraicGeometry.Langlands.CFF.Frame
