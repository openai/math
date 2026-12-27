module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientAC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange

/-!
# Rectangles

Algebraizing the recovered rectangle. For our purpose one doesn't need
a general existence theorem for elliptic curves with prescribed periods.
We already have a curve with the right lattice up to commensurability;
it is enough to use quotients to enlarge the lattice by finite index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open BSD.Common Abelian CategoryTheory ComplexConjugate

namespace Curve

/-! ## Quotients by finite subgroups -/


private lemma quotientC (G : GS ℂ) [G.IsAV] (P : AddSubgroup (G.pts ℂ))
    (hf : (P : Set (G.pts ℂ)).Finite) :
    ∃ (Q : GS ℂ) (p : G ⟶ Q), Q.IsAV ∧ ∀ x, p.onPts ℂ x = 0 ↔ x ∈ P := by
  obtain ⟨H,i,_,_,hi⟩ := G.exists_closure_ac P
  let f : G.pts ℂ → _ := G.space.support
  have hc : IsClosed (f '' P) := by
    rw [Set.image_eq_iUnion]
    exact hf.isClosed_biUnion (fun x _ => by
      have h : f x ∈ closedPoints _ := by rw [← Sch.range_support]; exact ⟨x,rfl⟩
      exact h)
  rw [hc.closure_eq] at hi
  obtain ⟨Q,p,_,hp⟩ := GS.exists_quotient_ac i
  refine ⟨Q,p,hp.isAV,fun x => (hp.exact (.id ℂ) x).trans ?_⟩
  refine (Sch.range_app_field i.space x).trans ?_
  rw [hi]
  exact Sch.support_injective.mem_set_image

private lemma real_kernel (G : GS ℝ) [G.IsAV] (P : AddSubgroup (G.pts ℂ))
    (hf : (P : Set (G.pts ℂ)).Finite)
    (hc : ∀ x ∈ P, G.mapPts Complex.conjAe.toAlgHom x ∈ P) :
    ∃ (B : GS ℝ) (q : G ⟶ B), B.IsAV ∧ ∀ x, q.onPts ℂ x = 0 ↔ x ∈ P := by
  obtain ⟨Q,p,_,hp⟩ := quotientC (G.bc (algebraMap ℝ ℂ)) P hf
  refine ⟨Q.res ℝ, GS.resLift p, inferInstance, fun x => ?_⟩
  change (GS.resLift p).app _ x = 0 ↔ _
  let F := Q.resPtPi (RingPushout.embeddings ℝ ℂ ℂ).flip
  rw [← F.injective.eq_iff, map_zero, funext_iff]
  simp only [F, GS.resPtPi_apply, GS.resPt_resLift, Pi.zero_apply]
  change (∀ σ, p.onPts ℂ (G.mapPts σ x) = 0) ↔ _
  simp_rw [hp]
  constructor
  · intro h
    simpa using h (.id _ _)
  · intro hx σ
    rcases Complex.real_algHom_eq_id_or_conj σ with rfl | rfl
    · simpa
    · exact hc _ hx

private lemma quotient_derivative {G H : GS ℝ} (q : G ⟶ H) [Epi q]
    (r : H ⟶ G) (m : ℤ) (hm : m ≠ 0) (hr : q ≫ r = m • 𝟙 _) :
    Function.Bijective q.lie := by
  have h : r ≫ q = m • 𝟙 _ := by
    rw [← cancel_epi q, ← Category.assoc, hr, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  replace hr := congrArg GS.NatHom.lie hr
  replace h := congrArg GS.NatHom.lie h
  rw [GS.comp_lie, GS.zsmul_lie, GS.id_lie] at hr h
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_), fun y => ?_⟩
  · have e := DFunLike.congr_fun hr x
    rw [LinearMap.comp_apply,hx,map_zero,LinearMap.smul_apply,LinearMap.id_apply,
      ← Int.cast_smul_eq_zsmul ℝ] at e
    exact (smul_eq_zero.mp e.symm).resolve_left hn
  · refine ⟨r.lie ((m : ℝ)⁻¹ • y), ?_⟩
    rw [← LinearMap.comp_apply,h,LinearMap.smul_apply,LinearMap.id_apply,
      ← Int.cast_smul_eq_zsmul ℝ, smul_inv_smul₀ hn]

/-- For a conjugation-stable finite subgroup we obtain a quotient.
Use the complex quotient and Weil restriction to see the subgroup as
kernel. Take the image. To simplify, we can add a multiplication-map
coordinate without changing the kernel subgroup on complex points;
now we visibly have an inverse up to multiples. -/
private lemma real_quotient (G : GS ℝ) [G.IsAV] (P : AddSubgroup (G.pts ℂ))
    (hf : (P : Set (G.pts ℂ)).Finite)
    (hc : ∀ x ∈ P, G.mapPts Complex.conjAe.toAlgHom x ∈ P) :
    ∃ (H : GS ℝ) (q : G ⟶ H), H.IsAV ∧ Function.Bijective q.lie ∧
      ∀ x, q.onPts ℂ x = 0 ↔ x ∈ P := by
  obtain ⟨B,u,_,hu⟩ := real_kernel G P hf hc
  have : Finite P := hf
  let m : ℤ := Nat.card P
  have hm : m ≠ 0 := by unfold m; exact_mod_cast (Nat.card_pos (α := P)).ne'
  obtain ⟨H,q,i,h⟩ := GS.exists_image (GS.prodLift u (m • 𝟙 _))
  have : Epi q := GS.FpqcEpi.epi h.fpqcEpi
  refine ⟨H,q,h.isAV, quotient_derivative q (i ≫ GS.prodSnd _ _) m hm ?_, fun x => ?_⟩
  · rw [← Category.assoc,h.fac,GS.prodLift_snd]
  · change q.app _ x = _ ↔ _
    rw [← ((GS.mono_iff_app i).mp h.mono _).eq_iff, map_zero, ← GS.comp_app, h.fac]
    change (u.onPts ℂ x,m • x) = (0,0) ↔ _
    rw [Prod.mk.injEq, hu, and_iff_left_iff_imp]
    intro hx
    rw [show m = _ from (rfl : m = Nat.card P), natCast_zsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : P)))

variable (R : Curve ℝ)

/-- Enlarge the period lattice to D via a finite subgroup. -/
private lemma enlarge (D : Submodule ℤ ℂ) (hD : R.c.grid ≤ D)
    (hc : ∀ z ∈ D, conj z ∈ D) (hf : (R.c.ex '' D).Finite) :
    ∃ S : Curve ℝ, S.c.grid = D := by
  let P : AddSubgroup (R.pts ℂ) := D.toAddSubgroup.map R.c.ex
  have hP : ∀ x ∈ P, R.mapPts Complex.conjAe.toAlgHom x ∈ P := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hc _ hz,(R.conj_ex z).symm⟩
  obtain ⟨H,q,_,hq,h⟩ := real_quotient R.toGS P hf hP
  let S : Curve ℝ :=
    ⟨⟨H,inferInstance⟩, R.b.map (LinearEquiv.ofBijective q.lie hq)⟩
  have m : R.multiplier S q = 1 := by
    rw [multiplier, S.vec.symm_apply_eq, vec_eq,vec_eq,one_smul,one_smul]
    exact (R.b.map_apply (LinearEquiv.ofBijective q.lie hq) 0).symm
  refine ⟨S,?_⟩
  ext z
  have e := R.c.app_ex S.c (q.bc _) z
  rw [R.multiplier_bc S, m, map_one, one_mul] at e
  rw [mem_grid, ← e]
  refine (h _).trans ⟨?_,fun hz => ⟨z,hz,rfl⟩⟩
  rintro ⟨w,hw,he⟩
  have hz : z - w ∈ R.c.grid := by
    rw [mem_grid, map_sub]
    exact sub_eq_zero.mpr he.symm
  exact (D.sub_mem_iff_left hw).mp (hD hz)

/-! ## Rectangles -/

def rect (s : ℝ) := Submodule.span ℤ ({1, Complex.I * s} : Set ℂ)

variable {R} {s : ℝ}

lemma mem_rect (z : ℂ) :
    z ∈ rect s ↔ ∃ x y : ℤ, z = x + y * Complex.I * s := by
  simp_rw [rect, Submodule.mem_span_pair, zsmul_eq_mul, mul_one,mul_assoc]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

lemma conj_rect (z : ℂ) (hz : z ∈ rect s) : conj z ∈ rect s := by
  obtain ⟨x,y,rfl⟩ := (mem_rect _).mp hz
  exact (mem_rect _).mpr ⟨x,-y,by simp⟩

lemma rect_calibrated (hp : 0 < s) (hg : R.c.grid = rect s) :
    R.c.Calibrated s := by
  constructor
  · exact hp
  · rw [hg]; exact Submodule.subset_span (Submodule.subset_span (by simp))
  · rw [hg]; exact Submodule.subset_span (Submodule.subset_span (by simp))

lemma rect_rectangle (hp : 0 < s) (hg : R.c.grid = rect s) :
    Rectangle R.spec s := by
  refine ⟨R.elliptic,hp,R.basis,(R.inf_exists ℂ).some,fun z => ?_⟩
  rw [exp_zero, hg, mem_rect]

lemma clear_rect (h : R.c.Calibrated s) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ R.c.grid, n * z ∈ rect s := by
  have hs : hull R.c.grid ≤ hull (rect s) := by
    rw [h.eq]
    exact Submodule.span_mono Submodule.subset_span
  simpa using R.c.clear (rect s) 1 (fun z hz => by rw [one_mul]; exact hs (Submodule.subset_span hz))

lemma finite_rect (h : R.c.grid ≤ rect s) : (R.c.ex '' rect s).Finite := by
  let M := Submodule.span ℚ ({1,Complex.I*s} : Set ℂ)
  have : FiniteDimensional ℚ M := FiniteDimensional.span_of_finite _ (by simp)
  have he : hull R.c.grid = M := by
    have le : rect s ≤ M.restrictScalars ℤ :=
      Submodule.span_le.mpr Submodule.subset_span
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (fun z hz => le (h hz))) ?_
    rw [hull_rank]
    classical
    apply (finrank_span_le_card _).trans
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le ..).trans (by simp)
  have t (z : ℂ) (hz : z ∈ M) : IsOfFinAddOrder (R.c.ex z) := by
    rw [← he] at hz
    obtain ⟨n,hn,hz⟩ := mem_hull.mp hz
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨n,hn, by rw [← map_nsmul,nsmul_eq_mul]; exact hz⟩
  have finite (z) (hz : z ∈ M) : Set.Finite (AddSubgroup.zmultiples (R.c.ex z) : Set (R.pts ℂ)) :=
    (t z hz).finite_zmultiples
  have ha := finite 1 (Submodule.subset_span (by simp))
  have hb := finite (Complex.I*s) (Submodule.subset_span (by simp))
  refine (ha.add hb).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,y,rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [map_add,map_zsmul,map_zsmul]
  exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩

lemma Calibrated.rectangle (h : R.c.Calibrated s) :
    ∃ B, Rectangle B s := by
  obtain ⟨n,hn,hnD⟩ := clear_rect h
  let S := R.scale (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0))
  have hS : S.c.grid ≤ rect s := by
    intro z hz
    have hz' : z * (n : ℂ)⁻¹ ∈ R.c.grid := by
      simpa [S,c,bc_scale,mem_grid_scale] using hz
    simpa [mul_comm z, hn.ne'] using hnD _ hz'
  obtain ⟨T,hT⟩ := S.enlarge (rect s) hS conj_rect (finite_rect hS)
  exact ⟨T.spec,rect_rectangle h.pos hT⟩

lemma Calibrated.rectangle_related (h : R.c.Calibrated s) (B : Points ℝ)
    (hB : Rectangle B s) : RelatedReal B R.spec := by
  obtain ⟨hB,hp,b,hb⟩ := hB
  let S := Curve.of B hB.1 b
  have hS : S.c.grid = rect s := by
    have e : b = S.basis := (basis_of ..).symm
    rw [e] at hb
    obtain ⟨D,hD⟩ := hb
    ext z
    rw [mem_rect, ← hD]
    exact (S.exp_zero D z).symm
  have hrat : IsRat (s/s) := ⟨1,by simp [hp.ne']⟩
  exact S.relatedReal R (((rect_calibrated hp hS).plus h).mpr hrat)

end Curve

lemma rectangle {A : Points ℝ} {b : A.LieBasis 1} {s : ℝ}
    (h : Elliptic A) (hb : Frame b s) :
    (∃ B, Rectangle B s) ∧ (∀ B, Rectangle B s → RelatedReal B A) :=
  ⟨(frame_calibrated h hb).rectangle,(frame_calibrated h hb).rectangle_related⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
