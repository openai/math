module

public import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.ArithmeticGeometry.Langlands.SheetAlg

/-!
# Descent of a letter quotient to Ainf

Transport of length, sliced quotient and matching along identification of
a principal quotient of an algebra with a principal quotient of the base.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]
local notation "A" => AinfC p

/-- The principal quotient descends to Ainf with equation `a`. -/
structure BoxDescends (x : T) (a : A) : Prop where
  repr (y : T) : ∃ b : A, x ∣ y - algebraMap _ _ b
  dvd (b : A) : x ∣ algebraMap _ _ b ↔ a ∣ b

namespace BoxDescends

variable {p} {x : T} {a : AinfC p} (h : BoxDescends p x a)
include h

theorem mem_pair (b c : A) :
    algebraMap _ _ c ∈ boxPair x (algebraMap _ _ b) ↔ c ∈ boxPair a b := by
  constructor
  · intro hmem
    obtain ⟨y,z,he⟩ := mem_boxPair.mp hmem
    obtain ⟨d,t,ht⟩ := h.repr z
    have he' : a ∣ c - d * b := by
      rw [← h.dvd, map_sub, map_mul]
      refine ⟨y + t * algebraMap _ _ b, ?_⟩
      linear_combination -he + algebraMap _ _ b * ht
    obtain ⟨e,he⟩ := he'
    exact mem_boxPair.mpr ⟨e,d,by linear_combination -he⟩
  · intro hmem
    obtain ⟨e,d,rfl⟩ := mem_boxPair.mp hmem
    obtain ⟨t,ht⟩ := (h.dvd a).mpr dvd_rfl
    rw [map_add,map_mul,map_mul,ht]
    exact mem_boxPair.mpr ⟨algebraMap _ _ e * t,algebraMap _ _ d, by ring⟩

theorem mem_slice (r : ℚ) (b : A) :
    algebraMap _ _ b ∈ boxSlice p x r ↔ b ∈ boxSlice p a r :=
  h.mem_pair _ _

theorem match_iff (r : ℚ) (b : A) :
    BoxMatch p x (algebraMap _ _ b) r ↔ BoxMatch p a b r :=
  ⟨fun hm ↦ .of_mem hm.nonneg ((h.mem_slice _ _).mp hm.mem)
    ((h.mem_pair _ _).mp hm.scale),
   fun hm ↦ .of_mem hm.nonneg ((h.mem_slice _ _).mpr hm.mem)
    ((h.mem_pair _ _).mpr hm.scale)⟩

theorem regular (hx : ∀ b : A, IsRegular b → IsRegular (algebraMap _ T b))
    (ha : IsRegular a) : IsRegular x := by
  obtain ⟨t,ht⟩ := (h.dvd a).mpr dvd_rfl
  have := hx _ ha
  rw [ht] at this
  exact (isRegular_mul_iff.mp this).1

theorem pairEquiv (b : A) :
    Nonempty ((A ⧸ boxPair a b) ≃ₗ[A] (T ⧸ boxPair x (algebraMap _ _ b))) := by
  let I := boxPair x (algebraMap _ _ b)
  let f : A →ₗ[A] T ⧸ I := Algebra.linearMap _ _
  have hf (b : A) : f b = Ideal.Quotient.mk I (algebraMap _ _ b) := rfl
  have hk : f.ker = boxPair a b := by
    ext1 c
    rw [LinearMap.mem_ker, hf, Ideal.Quotient.eq_zero_iff_mem]
    exact h.mem_pair _ _
  rw [← hk]
  refine ⟨f.quotKerEquivOfSurjective ?_⟩
  intro y
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c,hc⟩ := h.repr y
  refine ⟨c, ?_⟩
  rw [hf, eq_comm, Ideal.Quotient.eq]
  exact Ideal.mem_of_dvd _ hc (boxPair_left _ _)

theorem sliceEquiv (r : ℚ) :
    Nonempty ((A ⧸ boxSlice p a r) ≃ₗ[A] (T ⧸ boxSlice p x r)) :=
  h.pairEquiv _

theorem regularMod (b : A) (hb : BoxRegularMod b a) :
    BoxRegularMod (algebraMap _ _ b) x := by
  intro y hy
  obtain ⟨c,hc⟩ := h.repr y
  have hbc : a ∣ b*c := by
    rw [← h.dvd, map_mul]
    have hd := dvd_mul_of_dvd_right hc (algebraMap _ _ b)
    rwa [mul_sub, dvd_sub_right hy] at hd
  exact (dvd_sub_left ((h.dvd c).mpr (hb _ hbc))).mp hc

theorem letter (hx : IsRegular x) (ha : BoxLetter p a) : BoxLetter p x where
  regular := hx
  cancel_scale r := h.regularMod _ (ha.cancel_scale r)
  lift := h.repr
  small r := (ha.small r).equiv (h.sliceEquiv r).some
  length {r} hr := (boxReal_congr (h.sliceEquiv r).some).symm.trans (ha.length hr)

end BoxDescends
end OAI.ArithmeticGeometry.Langlands

/-!
# Moving letters on a sheet

Given a one-generator Eisenstein presentation at a sheet, deduce the moving
letter calculus. No untilt theory needed.
-/

namespace OAI.ArithmeticGeometry.Langlands

namespace AinfOrder
open NumberField Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "A" => AinfC p
local notation "T" => AinfOrder p K

structure SheetModel (S : Set T) (π : 𝓞 K) (e : ℕ) : Prop where
  pos : 0 < e
  idem : IsIdempotentElem (sheetIdem p S)
  monic : (sheetPoly p S π).Monic
  degree : (sheetPoly p S π).natDegree = e
  equation (P : A[X]) :
    sheetIdem p S * aeval (algebraMap (𝓞 K) _ π) P = 0 ↔ sheetPoly p S π ∣ P
  eis : ∃ U : A[X], IsUnit (U.eval 0) ∧
    sheetPoly p S π = X ^ e + (p : A[X]) * U
  generate (t : T) :
    ∃ P : A[X], sheetIdem p S * t =
      sheetIdem p S * aeval (algebraMap (𝓞 K) _ π) P

namespace SheetModel

variable {S : Set (AinfOrder p K)} {π : 𝓞 K} {e : ℕ} (h : SheetModel S π e)
local notation "w" => sheetIdem p S
local notation "E" => sheetPoly p S π
local notation "z" => algebraMap (𝓞 K) T π

include h

theorem off (y : A) : motion p S π y ∣ 1-w := by
  refine ⟨1-w, ?_⟩
  unfold motion
  linear_combination (z - algebraMap _ T y - 1) * h.idem.eq

theorem cut_mul (y : A) :
    w * motion p S π y = w * aeval z (X - C y) := by
  rw [motion, map_sub, aeval_X, aeval_C]
  linear_combination (z - algebraMap _ T y - 1) * h.idem.eq

/-- Test divisibility by a motion in sheet coordinates. -/
theorem dvd_eval (y : A) (P : A[X]) (t : T) (ht : w*t = w*aeval z P) :
    motion p S π y ∣ t ↔ (E).eval y ∣ P.eval y := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨Q,hQ⟩ := h.generate u
    have hd : E ∣ P - (X - C y)*Q := by
      rw [← h.equation, map_sub, map_mul, mul_sub, ← ht, ← mul_assoc,
        h.cut_mul]
      linear_combination aeval z (X - C y) * hQ
    obtain ⟨R,hR⟩ := hd
    have := congrArg (Polynomial.eval y) hR
    simp at this
    exact ⟨_,this⟩
  · rintro ⟨a,ha⟩
    have hd : X - C y ∣ P - E * C a := by
      rw [dvd_iff_isRoot]
      simp [IsRoot, ha]
    obtain ⟨Q,hQ⟩ := hd
    have he : E ∣ P - (X - C y)*Q := ⟨C a, by rw [← hQ, sub_sub_cancel]⟩
    rw [← h.equation, map_sub, map_mul, mul_sub, ← ht, ← mul_assoc,
      ← h.cut_mul, sub_eq_zero] at he
    rw [show t = (1-w)*t + w*t by ring, he]
    exact dvd_add (dvd_mul_of_dvd_left (h.off y) _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem descends (y : A) : BoxDescends p (motion p S π y) ((E).eval y) where
  repr t := by
    obtain ⟨P,hP⟩ := h.generate t
    refine ⟨P.eval y, (h.dvd_eval y (P - C (P.eval y)) _ ?_).mpr (by simp)⟩
    rw [map_sub, aeval_C, mul_sub, hP, ← mul_sub]
  dvd b := by simpa using h.dvd_eval y (C b) (algebraMap _ _ b) (by rw [aeval_C])

variable {y : AinfC p} {d : ℚ} (hd : 0 < d) (hy : boxBracket p d ∣ y)
include hd hy

omit h hy in
private theorem unit_near {a b : A} (ha : IsUnit a) (hdvd : boxBracket p d ∣ b - a) :
    IsUnit b := by
  let M := IsLocalRing.maximalIdeal A
  have hm : boxBracket p d ∈ M := by
    rw [show M = _ from rfl, box_mem_maximal, WittVector.constantCoeff_apply,
      norm_boxBracket_coeff p hd.le, ← pRad_zero p]
    exact pRad_lt_pRad.mpr (by exact_mod_cast hd)
  by_contra hb
  exact (show ¬ IsUnit a from show a ∈ M by
    simpa using M.sub_mem (show b ∈ M from hb) (M.mem_of_dvd hdvd hm)) ha

theorem up_to_unit : ∃ u : A, IsUnit u ∧ (E).eval y = y ^ e + p * u := by
  obtain ⟨U,hU,hE⟩ := h.eis
  have hdvd : y ∣ U.eval y - U.eval 0 := by simpa using sub_dvd_eval_sub y 0 U
  exact ⟨_, unit_near hd hU (hy.trans hdvd), by rw [hE]; simp⟩

theorem evalLetter : BoxLetter p ((E).eval y) := by
  obtain ⟨u,hu,he⟩ := h.up_to_unit hd hy
  refine ((BoxLetter.p_letter p).associated (show Associated _ (p*u) from
    ⟨hu.unit,rfl⟩)).congr_base hd ?_
  rw [he, add_sub_cancel_right]
  exact hy.trans (dvd_pow_self _ h.pos.ne')

private theorem primitive : ∃ u : A, IsUnit u ∧
    (E).eval y = (WittVector.teichmuller p (y.coeff 0)) ^ e + p * u := by
  let t := WittVector.teichmuller p (y.coeff 0)
  have ht : boxBracket p d ∣ t := by
    have := map_dvd (WittVector.teichmuller p)
      (map_dvd WittVector.constantCoeff hy)
    rw [boxBracket_eq, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
      ← boxBracket_eq] at this
    exact this
  have hp : (p : A) ∣ y^e - t^e := by
    rw [boxP_dvd, ← WittVector.constantCoeff_apply, map_sub, map_pow, map_pow]
    simp [t]
  obtain ⟨v,hv⟩ := hp
  obtain ⟨u,hu,hE⟩ := h.up_to_unit hd hy
  refine ⟨v+u, unit_near hd hu ?_, ?_⟩
  · rw [add_sub_cancel_right]
    apply boxP_regular_mod
    rw [← hv]
    exact dvd_sub (hy.trans (dvd_pow_self _ h.pos.ne')) (ht.trans (dvd_pow_self _ h.pos.ne'))
  · rw [hE, mul_add, ← hv, ← add_assoc, add_sub_cancel]

private theorem p_mem {r : ℚ} (hr : boxBracket p r ∣ y) :
    (p : A) ∈ boxSlice p ((E).eval y) (e*r) := by
  rcases le_total r 0 with hr0 | hr0
  · rw [boxSlice_of_nonpos p _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr0)]
    trivial
  obtain ⟨u,hu,hE⟩ := h.up_to_unit hd hy
  have he : boxScale p A (e*r) ∣ y^e := by
    rw [boxScale_self, boxBracket_nat_mul p e hr0]
    exact pow_dvd_pow_of_dvd hr _
  let I := boxSlice p ((E).eval y) (e*r)
  have hm : (p : A)*u ∈ I := by
    rw [eq_sub_of_add_eq' hE.symm]
    exact I.sub_mem (boxSlice_left _ _ _) (I.mem_of_dvd he (boxSlice_scale _ _ _))
  exact I.mem_of_dvd ((mul_dvd_mul_left (p : A) (show u ∣ 1 from hu.dvd)).trans (by rw [mul_one])) hm

private theorem match_p {r : ℚ} (hr : ‖y.coeff 0‖ = pRad p r) :
    BoxMatch p ((E).eval y) (p : A) (e*r) := by
  have hr0 : 0 ≤ r := by
    have hle : pRad p r ≤ pRad p 0 := by
      rw [← hr, pRad_zero]
      exact (y.coeff 0).property
    exact_mod_cast pRad_le_pRad.mp hle
  apply BoxMatch.symm _ (BoxLetter.p_letter p) (h.evalLetter hd hy)
  refine ⟨mul_nonneg (by positivity) hr0, ?_⟩
  obtain ⟨u,_,hE⟩ := h.up_to_unit hd hy
  have heq : boxVal p ((E).eval y) = boxVal p (boxBracket p (e*r)) := by
    have he : (p : A) ∣ (E).eval y - y ^ e := ⟨u, by rw [hE, add_sub_cancel_left]⟩
    have hy' : boxVal p y = boxVal p (boxBracket p r) := by
      rw [le_antisymm_iff, boxVal_le, boxVal_le, hr, norm_boxBracket_coeff p hr0]
      exact ⟨le_rfl,le_rfl⟩
    rw [boxVal_congr p he, boxBracket_nat_mul p e hr0, boxVal_pow, boxVal_pow, hy']
  ext1
  rw [boxSlice, boxScale_self, mem_boxPair_p, mem_boxPair_p, heq]

variable [NumberField K]

omit h hd hy in
theorem _root_.OAI.ArithmeticGeometry.Langlands.AinfOrder.regular_left (b : A) (hb : IsRegular b) :
    IsRegular (algebraMap _ T b) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y he
  apply (absoluteEquiv p K).injective
  change _ * x = _ * y at he
  rw [← Algebra.smul_def, ← Algebra.smul_def] at he
  have he' := congrArg (absoluteEquiv p K) he
  rw [map_smul, map_smul] at he'
  exact funext fun i ↦ hb.1 (congrFun he' i)

theorem motionInfo : BoxMotionInfo S π e y where
  letter :=
    let he := h.evalLetter hd hy
    let desc := h.descends y
    desc.letter (desc.regular regular_left he.regular) he
  off := h.off y
  dvd_left := (h.descends y).dvd
  primitive := h.primitive hd hy
  p_mem hr := by
    rw [← map_natCast (algebraMap A T), (h.descends y).mem_slice]
    exact h.p_mem hd hy hr
  match_p hr := by
    rw [← map_natCast (algebraMap A T), (h.descends y).match_iff]
    exact h.match_p hd hy hr

end SheetModel
end AinfOrder
end OAI.ArithmeticGeometry.Langlands
