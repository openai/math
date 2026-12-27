module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RR

/-!
# Generating rational functions by translated pairs of zeros
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common
open Filter hiding principal

open Sch Cartier

attribute [local instance] integral_curve proper_curve smooth_dim_curve
variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve]

variable [AddCommGroup (X.pts K)]

/-- Modulo functions in H and degree times [o],
most basepoints let us realize D by a single displacement. -/
private def glide (H : Subgroup X.ffˣ) (o : X.pts K) : AddSubgroup X.Cartier where
  carrier := {D | ∃ d, ∀ᶠ b in cofinite, ∃ f ∈ H,
    principal f = D - D.deg • point o + point b - point (b+d)}
  zero_mem' := ⟨0,Eventually.of_forall fun b => ⟨1,H.one_mem,by simp⟩⟩
  add_mem' := by
    rintro D D' ⟨d,h⟩ ⟨d',h'⟩
    refine ⟨d+d', ?_⟩
    filter_upwards [h, (add_left_injective d).tendsto_cofinite.eventually h']
      with b ⟨f,hf,e⟩ ⟨g,hg,e'⟩
    refine ⟨f*g,H.mul_mem hf hg, ?_⟩
    rw [principal_mul,e,e',deg_add,add_smul,←add_assoc b]
    abel
  neg_mem' := by
    rintro D ⟨d,h⟩
    refine ⟨-d, ?_⟩
    filter_upwards [(add_left_injective (-d)).tendsto_cofinite.eventually h] with b ⟨f,hf,e⟩
    refine ⟨f⁻¹,H.inv_mem hf, ?_⟩
    rw [principal_inv,e,neg_add_cancel_right,deg_neg,neg_smul]
    abel

theorem axle (hg : g X = 1) (z : X.pts K)
    (half : ∀ x : X.pts K, ∃ y, y+y = x)
    (H : Subgroup X.ffˣ)
    (scalar : ∀ (f : X.ffˣ) (a : K), f.val = algebraMap _ _ a → f ∈ H)
    (gen : ∀ a b m, a+b=m+m → a ≠ b → a ≠ z → b ≠ z → m ≠ z →
      ∃ f ∈ H, principal f = point a + point b - (point m + point m))
    (f : X.ffˣ) (hf : (principal f).coeff z = 0) : f ∈ H := by
  have : Infinite (X.pts K) := infinite_points_smooth
  obtain ⟨o,ho⟩ := exists_ne z
  have one (a) (ha : a ≠ z) : point a ∈ glide H o := by
    refine ⟨a-o, ?_⟩
    have t := (add_left_injective (a-o)).tendsto_cofinite
    filter_upwards [eventually_cofinite_ne a,eventually_cofinite_ne z,
      t.eventually (eventually_cofinite_ne o),t.eventually (eventually_cofinite_ne z),
      (add_right_injective a).tendsto_cofinite.eventually (eventually_cofinite_ne (z+z))]
      with b h hb h' hc r
    obtain ⟨m,e⟩ := half (a+b)
    have hm : m ≠ z := by rintro rfl; exact r e.symm
    obtain ⟨p,hp,ep⟩ := gen _ _ m e.symm h.symm ha hb hm
    obtain ⟨q,hq,eq⟩ := gen _ _ m (by rw [e];abel) h' hc ho hm
    exact ⟨p/q,H.div_mem hp hq, by rw [div_eq_mul_inv,principal_mul,principal_inv,ep,eq,deg_point,one_smul]; abel⟩

  have s : principal f ∈ glide H o := by
    have e : principal f = (toWeil (principal f)).sum fun a n => n • point a := by
      apply toWeil_injective
      symm
      simp only [Finsupp.sum,map_sum,map_zsmul,toWeil_point,Finsupp.smul_single,
        zsmul_eq_mul,Int.cast_id,mul_one]
      exact Finsupp.sum_single (toWeil (principal f))
    rw [e]
    apply AddSubgroup.sum_mem
    exact fun a ha => AddSubgroup.zsmul_mem _ (one a (by rintro rfl;exact (Finsupp.mem_support_iff.mp ha) hf)) _
  obtain ⟨d,h⟩ := s
  obtain ⟨b,p,hp,e⟩ := h.exists
  have k : ↑(f/p) ∈ (point b).sections := by
    rw [val_mem_sections,div_eq_mul_inv,principal_mul,principal_inv,e,deg_principal,zero_smul,sub_zero]
    convert point_nonneg (b+d) using 1
    abel
  have rr := rr_large (D := point b) (by rw [deg_point,hg];norm_num)
  have fr : Module.finrank K (point b).sections = 1 := by simpa [hg,ell] using rr
  have un : (1:X.ff) ∈ (point b).sections :=
    (val_mem_sections (point b) 1).mpr (by simpa using point_nonneg b)

  have sp := (finrank_eq_one_iff_of_nonzero (⟨_,un⟩ : (point b).sections)
    (fun h => one_ne_zero (congrArg Subtype.val h))).mp fr
  obtain ⟨a,ea⟩ := Submodule.mem_span_singleton.mp (sp.ge (show (⟨_,k⟩ : (point b).sections) ∈ _ from trivial))
  have h : (f/p).val = algebraMap _ _ a := by
    simpa [Algebra.smul_def] using congrArg Subtype.val ea.symm
  simpa using H.mul_mem (scalar _ _ h) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
