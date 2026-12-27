module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Simplicity in the horizontal cubic example (general lemmas)

We use absence of isogeny between conjugates of elliptic curves to
* rule out CM (via complex lattices),
* get simplicity for a quadratic restriction,
* get simplicity for a cubic trace kernel, using a negative discriminant
  at one place,
* see that the two surfaces really are different even over the algebraic
  closure, up to isogeny.

We get endomorphism ring ℤ as a certificate of simplicity.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Common BSDSpec.Ratio CategoryTheory

@[expose] def Scalar {K : Type} [Field K] (X : GS K) : Prop :=
  ∀ u : X ⟶ X, ∃ n : ℤ, u = n • 𝟙 _

section CM

open Curve

theorem hom_zero (X Y : Curve ℂ) (h : ¬ X.toGS.Isogenous Y.toGS)
    (u : X.toGS ⟶ Y.toGS) : u = 0 := by
  by_contra hu
  exact h ⟨u, (u.finiteIsogeny_iff_surj.mpr
    ⟨u.surjective_one Y.dim_eq_one.le hu,
     X.dim_eq_one.le.trans Y.dim_eq_one.ge⟩).isIsogeny⟩

variable {K : Type} [Field K] (A : Curve K)

theorem scalar (h : ¬ CM A.spec) (i : K →+* ℂ) :
    Scalar (A.toGS.bc i) := by
  intro u
  by_contra! hu
  exact h ((A.cm_iff_complex i).mpr ⟨u, hu⟩)

/-- CM gives isogenous conjugates. The same quadratic equation works
for both complex multipliers. -/
private theorem conjugate_extra (h : A.Extra) (i j : K →+* ℂ) :
    (A.toGS.bc i).Isogenous (A.toGS.bc j) := by
  by_contra hn
  obtain ⟨u, hu⟩ := h
  let X := A.bc i
  let Y := A.bc j
  let m := A.multiplier A u
  have hm (n : ℤ) : i m ≠ n := by
    intro he
    refine hu n (GS.bc_injective_ff (ff_field i) ?_)
    change u.bc i = n • 𝟙 X.toGS
    apply X.multiplier_injective X
    rw [multiplier_zsmul, multiplier_id, mul_one,
      show X.multiplier X (u.bc i) = i m by exact multiplier_bc .., he]
  let p : ℂ := X.pair 0
  let q : ℂ := X.pair 1
  have hp : p ≠ 0 := fun h => X.pair.ne_zero _ (Subtype.ext h)
  have mx (z) (hz : z ∈ X.grid) : i m * z ∈ X.grid := by
    unfold m; rw [← multiplier_bc]; exact maps_grid X X (u.bc i) hz
  obtain ⟨a,b,hb⟩ := X.decompose (mx p (X.pair 0).property)
  obtain ⟨c,d,hd⟩ := X.decompose (mx q (X.pair 1).property)
  change i m * p = a*p + b*q at hb
  change i m * q = c*p + d*q at hd
  have hb0 : (b : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hb
    exact hm a (mul_right_cancel₀ hp hb)
  have quad : (i m - a)*(i m - d) = b*(c:ℂ) := by
    apply mul_right_cancel₀ hp
    linear_combination (i m - d) * hb + (b:ℂ) * hd
  have quad' : (m-a)*(m-d) = b*(c:K) := i.injective (by simpa using quad)
  have quad2 := congrArg j quad'
  simp at quad2
  have prod : (i m - j m) * (i m + j m - a - d) = 0 := by
    linear_combination quad - quad2
  let r : ℂ := Y.pair 0
  have hr : r ≠ 0 := fun h => Y.pair.ne_zero _ (Subtype.ext h)
  have hr' : r ∈ Y.grid := (Y.pair 0).property
  have jy : j m * r ∈ Y.grid := by
    unfold m; rw [← multiplier_bc]; exact maps_grid Y Y (u.bc j) hr'
  have iy : i m * r ∈ Y.grid := by
    rcases mul_eq_zero.mp prod with h|h
    · rwa [sub_eq_zero.mp h]
    · rw [show i m * r = (a+d) • r - j m * r by
        rw [zsmul_eq_mul, Int.cast_add]; linear_combination r*h]
      exact Y.grid.sub_mem (Y.grid.smul_mem _ hr') jy
  let k := b*r/p
  have kval : k ≠ 0 := div_ne_zero (mul_ne_zero hb0 hr) hp
  have kp : k * p ∈ Y.grid := by
    rw [div_mul_cancel₀ _ hp, ← zsmul_eq_mul]
    exact Y.grid.smul_mem _ hr'
  have kq : k * q ∈ Y.grid := by
    rw [show k * q = i m * r - a • r by
      rw [div_mul_eq_mul_div, div_eq_iff hp, zsmul_eq_mul]; linear_combination -r*hb]
    exact Y.grid.sub_mem iy (Y.grid.smul_mem _ hr')
  have hk (z) (hz : z ∈ X.grid) : k * z ∈ Y.grid := by
    obtain ⟨s,t,h⟩ := X.decompose hz
    change z = s*p+t*q at h
    rw [show k*z = s • (k*p) + t • (k*q) by rw [zsmul_eq_mul, zsmul_eq_mul, h]; ring]
    exact Y.grid.add_mem (Y.grid.smul_mem _ kp) (Y.grid.smul_mem _ kq)
  obtain ⟨v,hv⟩ := X.exists_multiplier Y _ hk
  rw [hom_zero X Y hn v, multiplier_zero] at hv
  exact kval hv.symm

theorem not_cm (i j : K →+* ℂ)
    (h : ¬(A.toGS.bc i).Isogenous (A.toGS.bc j)) :
    ¬ CM A.spec := by
  obtain ⟨i,rfl⟩ := extend_embedding i
  obtain ⟨j,rfl⟩ := extend_embedding j
  intro hcm
  exact h (conjugate_extra _ (A.cm_iff.mp hcm) i j)

end CM

open Preadditive

section Coordinates

/-- The two coordinates exhibit a biproduct. -/
@[expose] def Joint {Y X X' : GS ℂ} (p : Y ⟶ X) (q : Y ⟶ X') : Prop :=
  ∃ (i : X ⟶ Y) (j : X' ⟶ Y), i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧
    (p ≫ i) + (q ≫ j) = 𝟙 _

open GS in
private theorem joint_pi {I : Type} [Finite I] {Y : GS ℂ} {X : I → GS ℂ}
    (e : Y ≅ pi X) (a b : I) (hne : a ≠ b) (exh : ∀ t, t = a ∨ t = b) :
    Joint (e.hom ≫ piπ _ a) (e.hom ≫ piπ _ b) := by
  refine ⟨piι _ a ≫ e.inv, piι _ b ≫ e.inv, by simp, by simp,
    by simp [hne], by simp [hne.symm], ?_⟩
  rw [← cancel_mono e.hom]
  apply pi_ext
  intro t
  rcases exh t with rfl | rfl <;> simp [add_comp, hne, hne.symm]

variable {Y X X' : GS ℂ} {p : Y ⟶ X}

private theorem Joint.disjoint {q : Y ⟶ X'} (h : Joint p q)
    (hx : Scalar X) (h' : ∀ v : X' ⟶ X, v = 0)
    (r : Y ⟶ X) :
    ∃ n : ℤ, r = n • p := by
  obtain ⟨i,j,-,-,-,-,e⟩ := h
  obtain ⟨n,hn⟩ := hx (i ≫ r)
  refine ⟨n, ?_⟩
  rw [← Category.id_comp r, ← e, add_comp, Category.assoc, Category.assoc,
    hn, comp_zsmul, h' (j ≫ r)]
  simp

private theorem Joint.scalar {q : Y ⟶ X} (h : Joint p q)
    (hx : Scalar X) (r : Y ⟶ X) :
    ∃ m n : ℤ, r = m • p + n • q := by
  obtain ⟨i,j,-,-,-,-,e⟩ := h
  obtain ⟨m,hm⟩ := hx (i ≫ r)
  obtain ⟨n,hn⟩ := hx (j ≫ r)
  exact ⟨m,n, by rw [← Category.id_comp r, ← e, add_comp, Category.assoc,
    Category.assoc, hm, hn, comp_zsmul, comp_zsmul, Category.comp_id, Category.comp_id]⟩

private theorem Joint.fixed {q : Y ⟶ X} (h : Joint p q) {r s : Y ⟶ X}
    (hs : s + p + q = 0)
    (hx : Scalar X)
    (swap : ∀ m n : ℤ, r = m • p + n • q → r = m • q + n • p) :
    ∃ n : ℤ, r = n • s := by
  obtain ⟨m,n,hm⟩ := h.scalar hx r
  obtain ⟨i,j,hp,-,hq,-,-⟩ := h
  have eq : m • 𝟙 X = n • 𝟙 X := by
    have e := congrArg (i ≫ ·) (hm.symm.trans (swap m n hm))
    simpa [comp_add, comp_zsmul, hp, hq] using e
  refine ⟨-n, ?_⟩
  have ep : m • p = n • p := by simpa [comp_zsmul] using congrArg (p ≫ ·) eq
  rw [add_assoc, add_eq_zero_iff_neg_eq] at hs
  rw [hm, ep, ← smul_add, ← hs, smul_neg, neg_smul]

end Coordinates

open BSDSpec.Ratio.Curve

/-- A product of unrelated curves is not isogenous to two copies of the second. -/
theorem different (X Y : Curve ℂ) (h : ¬ X.toGS.Isogenous Y.toGS)
    {V W : GS ℂ} {p : V ⟶ X.toGS} {q : V ⟶ Y.toGS} {r s : W ⟶ Y.toGS}
    (hV : Joint p q) (hW : Joint r s) :
    ¬ V.Isogenous W := by
  rintro ⟨u,n,hn,v,huv,_⟩
  obtain ⟨i,_,hi,-⟩ := hV
  have zero (z : X.toGS ⟶ W) : z = 0 := by
    obtain ⟨k,l,-,-,-,-,e⟩ := hW
    rw [← Category.comp_id z, ← e, comp_add, ← Category.assoc,
      hom_zero X Y h (z ≫ r), ← Category.assoc z, hom_zero X Y h (z ≫ s)]
    simp
  have ei : (n : ℤ) • 𝟙 X.toGS = 0 := by
    have : i ≫ (u ≫ v) ≫ p = 0 := by
      rw [Category.assoc, ← Category.assoc, zero (i ≫ u)]; simp
    simpa [huv, nsmul_comp, comp_nsmul, hi] using this
  have := congrArg (X.multiplier X) ei
  rw [multiplier_zsmul, multiplier_id, multiplier_zero, mul_one] at this
  exact hn.ne' (by exact_mod_cast this)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

open GS

/-- Read equality using just one coordinate in the restriction of scalars. -/
private theorem ext_one {X : GS L} [HasRes K X] {Y : GS K} {u v : Y ⟶ X.res K}
    {f : K →+* ℂ} {i : L →+* ℂ} {h : i.comp (algebraMap K L) = f}
    (e : u.bc f ≫ X.resCoord f i h = v.bc f ≫ X.resCoord f i h) :
    u = v := by
  subst f
  rw [resCoord_eq] at e
  exact res_hom_ext (bc_injective_ff (ff_field i) e)

variable [PerfectField K] [FiniteDimensional K L]

open scoped WeilSep

/-- Quadratic restriction with unrelated conjugates has scalar endomorphisms. -/
theorem quadratic [Algebra K ℂ] (hd : Module.finrank K L = 2)
    (X : Curve L) (i j : L →ₐ[K] ℂ) (hne : i ≠ j)
    (h : ¬ (X.toGS.bc i.toRingHom).Isogenous (X.toGS.bc j.toRingHom)) :
    Scalar (X.toGS.res K) ∧
      ∃ (p : (X.toGS.res K).bc (algebraMap K ℂ) ⟶ X.toGS.bc i.toRingHom)
        (q : (X.toGS.res K).bc (algebraMap K ℂ) ⟶ X.toGS.bc j.toRingHom), Joint p q := by
  classical
  have all : ({i,j} : Finset _) = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp [AlgHom.card, hd, hne])
  have both := joint_pi (X.toGS.resSplit (RingPushout.embeddings K L ℂ)) i j hne (by
    intro t; have : t ∈ ({i,j} : Finset _) := by rw [all]; exact Finset.mem_univ _
    simpa using this)
  rw [resSplit_π, resSplit_π] at both
  refine ⟨fun u => ?_, _, _, both⟩
  let p := X.toGS.resCoord _ i.toRingHom i.comp_algebraMap
  have hi := scalar X (not_cm X _ _ h) i.toRingHom
  obtain ⟨n, hn⟩ := both.disjoint hi
    (hom_zero (X.bc j.toRingHom) (X.bc i.toRingHom) (fun h' => h h'.symm))
    (u.bc _ ≫ p)
  refine ⟨n, ext_one (h := i.comp_algebraMap) ?_⟩
  change u.bc _ ≫ p = (n • 𝟙 _) ≫ p
  rw [hn, zsmul_comp, Category.id_comp]

section

variable (X : GS K) [HasRes K (X.bc (algebraMap K L))]

private def coord (f : K →+* ℂ) (i : L →+* ℂ) (h : i.comp (algebraMap K L) = f) :
    (ker (X.resTrace L)).bc f ⟶ X.bc f :=
  (kerι (X.resTrace L)).bc f ≫ X.resBCoord f i h

variable {X}

private theorem ext_coord {u v : ker (X.resTrace L) ⟶ ker (X.resTrace L)}
    {f : K →+* ℂ} {i : L →+* ℂ} {h : i.comp (algebraMap K L) = f}
    (e : u.bc f ≫ coord X f i h = v.bc f ≫ coord X f i h) :
    u = v := by
  subst f
  rw [← cancel_mono (kerι (X.resTrace L))]
  exact ext_one (h := rfl (a := i.comp (algebraMap K L))) e

private def relation (u : ker (X.resTrace L) ⟶ ker (X.resTrace L)) (m n : ℤ)
    (f : K →+* ℂ) (a b c : L →+* ℂ) : Prop :=
  ∃ ha hb hc, u.bc f ≫ coord X f a ha = m • coord X f b hb + n • coord X f c hc

private theorem coord_bc {f : K →+* ℂ} {a : L →+* ℂ}
    (ha : a.comp (algebraMap K L) = f) (g : ℂ →+* ℂ) :
    (coord X f a ha).bc g = coord X (g.comp f) (g.comp a) (by subst f; rfl) := by
  subst f
  rfl

private theorem relation_bc {u : ker (X.resTrace L) ⟶ ker (X.resTrace L)} {m n : ℤ}
    {f : K →+* ℂ} {a b c : L →+* ℂ} (h : relation u m n f a b c) (g : ℂ →+* ℂ) :
    relation u m n (g.comp f) (g.comp a) (g.comp b) (g.comp c) := by
  obtain ⟨ha,hb,hc,e⟩ := h
  have h' : u.bc (g.comp f) ≫ (coord X f a ha).bc g =
      m • (coord X f b hb).bc g + n • (coord X f c hc).bc g :=
    congrArg (·.bc g) e
  rw [coord_bc, coord_bc, coord_bc] at h'
  exact ⟨_,_,_,h'⟩

variable (X) [Algebra K ℂ]

omit [PerfectField K] [Algebra K ℂ] in
private theorem bc_mult {Y : GS K} (f : K →+* ℂ) (n : ℤ) :
    (show Y ⟶ Y from n • 𝟙 Y).bc f = n • 𝟙 (Y.bc f) := rfl

/-- Cubic kernel with a transposition (and no CM) has scalar endomorphisms.
The hypotheses with `g` will use conjugation. -/
theorem cubic (hd : Module.finrank K L = 3)
    (a b c : L →ₐ[K] ℂ) (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (g : ℂ →+* ℂ) (hf : g.comp (algebraMap K ℂ) = algebraMap K ℂ)
    (ha : g.comp (a : L →+* ℂ) = (a : L →+* ℂ))
    (hb : g.comp (b : L →+* ℂ) = (c : L →+* ℂ))
    (hc : g.comp (c : L →+* ℂ) = (b : L →+* ℂ))
    (hx : Scalar (X.bc (algebraMap K ℂ))) :
    Scalar (ker (X.resTrace L)) ∧
      ∃ p q : (ker (X.resTrace L)).bc (algebraMap K ℂ) ⟶ X.bc (algebraMap K ℂ), Joint p q := by
  classical
  have all : ({a,b,c} : Finset _) = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp [AlgHom.card, hd, hba.symm, hca.symm, hbc])
  let f := algebraMap K ℂ
  let p := coord X f (b : L →+* ℂ) b.comp_algebraMap
  let q := coord X f (c : L →+* ℂ) c.comp_algebraMap
  let s := coord X f (a : L →+* ℂ) a.comp_algebraMap
  have both : Joint p q := by
    have h := joint_pi (X.kerTraceSplit (RingPushout.embeddings K L ℂ) a)
      ⟨b,hba⟩ ⟨c,hca⟩ (by simp [hbc]) (by
        rintro ⟨t,ht⟩
        have : t ∈ ({a,b,c} : Finset _) := by rw [all]; exact Finset.mem_univ _
        simpa [ht] using this)
    rw [kerTraceSplit_π, kerTraceSplit_π] at h
    exact h
  have hs : s + p + q = 0 := by
    have h : (kerι (X.resTrace L)).bc (algebraMap K ℂ) ≫
        (X.resTrace L).bc (algebraMap K ℂ) = 0 :=
      congrArg (·.bc f) (kerι_comp (X.resTrace L))
    rw [X.resTrace_split (RingPushout.embeddings K L ℂ), comp_sum, ← all,
      Finset.sum_insert (by simp [hba.symm,hca.symm]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at h
    rw [add_assoc]
    exact h
  refine ⟨fun u => ?_, _, _, both⟩
  have swap (m n : ℤ) (h : u.bc f ≫ s = m • p + n • q) :
      u.bc f ≫ s = m • q + n • p := by
    have h' := relation_bc ⟨a.comp_algebraMap,b.comp_algebraMap,c.comp_algebraMap,h⟩ g
    rw [hf,ha,hb,hc] at h'
    obtain ⟨_,_,_,e⟩ := h'
    exact e
  obtain ⟨n,hn⟩ := both.fixed hs hx swap
  refine ⟨n, ext_coord (h := a.comp_algebraMap) ?_⟩
  rw [bc_mult]
  change u.bc f ≫ s = (n • 𝟙 _) ≫ s
  rw [hn, zsmul_comp, Category.id_comp]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
