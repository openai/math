module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Dictionary
public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.WidthRR.API
import OAI.NumberTheory.BSD.AG.Widths.Negative
import OAI.NumberTheory.BSD.AG.Stage.Level
import OAI.NumberTheory.BSD.AG.Jet.Koszul

/-!
# Positivity of widths, dimension and pencil trick

Here we discharge `MarkRR`.

The argument for positive semidefiniteness uses only section algebra,
not Riemann-Roch or cohomology vanishing:

* Given an effective width W with negative direction, shear that
  direction into a fresh variable i. Adding the two opposite shear
  pullbacks gives 2 W minus n times the square of i, n > 0.
* Applying to the given section f, we get a section there which is
  nonzero even when we turn off the variable i (restricts to f²).
* Multiply by Z(i) ^ n to get a section of width 2 W. This section
  now doesn't use i. Turning off i therefore changes nothing, but
  Z(i) vanishes at the origin. So the section is zero, impossible
  by the domain property.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.MarkConstruction

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

open RankCircuits.EC (Geo)
open scoped ComplexOrder

local notation "k" => Kalg
local notation "ii" => Kalg.I

variable {E : Geo} {t : Bool} {J : Scope}
variable {U V W : Width} {f g : MarkVal}

section PSD
variable [MarkAPI]

private theorem pull_z_outside {i : Axis} (hi : i ∉ J) :
    pullM (projW J) (markZ E i) = 0 := by
  have hz : (projW J).rf i = 0 :=
    Finsupp.ext fun _ => FMat.In.proj.1 hi
  rw [pullM_markZ E .proj, hz, rowZ_zero]

private theorem width_psd (hf : f ∈ sections E t W) (hne : f ≠ 0) : 0 ≤ W := by
  replace hf := mem_marks_of_mem_sections hf
  have hw := raw_of_mem_sections hf hne
  obtain ⟨J,hj⟩ := W.exists_in
  by_contra hn
  obtain ⟨i,hi,-,A,B,ha,hb,hsa,hsb,hpa,hpb,n,hpos,eqn⟩ := hw.nonpsd hj hn
  let p := pullM A f * pullM B f
  have hp := mul_mem_sections (pullM_mem ha hsa.pullOK hf) (pullM_mem hb hsb.pullOK hf)
  have hp0 : p ≠ 0 := by
    have he : pullM (projW J) p = f ^ 2 := by
      rw [map_mul, pullM_pullM ha.toRatBlock .proj, pullM_pullM hb.toRatBlock .proj,
        hpa, hpb, pullM_proj_of_mem_sections hf hj, pow_two]
    intro hz
    rw [hz, map_zero] at he
    exact MarkVal.pow_ne_zero hne 2 he.symm
  have hzn := pow_mem_sections (markZ_mem E true i) n
  have hprod : p * markZ E i ^ n ∈ marks E (W + W) := by
    have h := mul_mem_sections hp hzn
    rwa [eqn, neg_add_cancel_right] at h
  apply mul_ne_zero_sections hp hzn hp0 (MarkVal.pow_ne_zero (markZ_ne_zero E i) n)
  change p * markZ E i ^ n = 0
  rw [← pullM_proj_of_mem_sections hprod (hj.add hj), map_mul, map_pow, pull_z_outside hi,
    zero_pow hpos.ne', mul_zero]

end PSD

/-! ## Pencil trick -/

local notation "X" => stage E k t J

private theorem encode_cancel (L A : Line X) (a f : Val X) :
    encode L (a*f) = encode A a * encode (L-A) f := by
  rw [← encode_mul, add_sub_cancel]

private theorem koszul_local {R : Type} [CommRing R] {a b x y : R}
    (h : IsUnit a) (e : a*x = b*y) :
    ∃ z, x = b*z ∧ y = a*z := by
  let z := (h.unit⁻¹).val * y
  have hz : y = a*z := (Units.mul_inv_cancel_left h.unit y).symm
  exact ⟨z, h.mul_right_inj.mp (by rw [e, hz, mul_left_comm]), hz⟩

private theorem regAt_div {S : Space} {A L : Line S} {a z : Val S} {p : Point S}
    (ha : A.Section a) (h : L.Section (a*z)) (hp : IsUnit (a p.x)) :
    (L-A).RegAt p z := by
  rw [sub_eq_add_neg, add_comm]
  refine (((ha p).inv hp).mul (h p)).congr ?_
  refine ((ha p).eventually_unit hp).mono fun q hq => ?_
  change Ring.inverse (a q.x) * (a q.x * z q.x) = z q.x
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hq, one_mul]

private theorem koszul_kernel {S : Space} (L A B : Line S) {a b x y : Val S}
    (ha : A.Section a) (hb : B.Section b)
    (h : ∀ ⦃R : LR⦄ (p : S R), IsUnit (a p) ∨ IsUnit (b p))
    (hx : (L-A).Section x) (hy : (L-B).Section y)
    (e : a*x = b*y) :
    ∃ z, (L-A-B).Section z ∧ x = b*z ∧ y = a*z := by
  have solve {R : LR} (p : S R) : ∃ z, x p = b p * z ∧ y p = a p * z := by
    have eqn : a p * x p = b p * y p := congrArg (Val.eval p) e
    rcases h p with hp | hp
    · exact koszul_local hp eqn
    obtain ⟨z,hz⟩ := koszul_local hp eqn.symm
    exact ⟨z,hz.symm⟩
  let z : Val S := .ofFun fun p => (solve p).choose
  have ex : x = b*z := Val.ext _ _ fun p => (solve p).choose_spec.1
  have ey : y = a*z := Val.ext _ _ fun p => (solve p).choose_spec.2
  rw [ex] at hx
  rw [ey] at hy
  refine ⟨z, fun p => ?_, ex, ey⟩
  rcases h p.x with hp | hp
  · rw [sub_right_comm]
    exact regAt_div ha hy hp
  · exact regAt_div hb hx hp

variable [EncodeAPI] [stage.GradeAPI]
variable {a b : MarkVal}

private theorem pencil_lift [stage.WidthRR] [Curve.IsogenyAPI] [Curve.GeometryAPI]
    (hu : RawWidth t U) (hv : RawWidth t V) (hw : RawWidth t W)
    (hn : NoBase a b) (ha : a ∈ sections E t U) (hb : b ∈ sections E t V)
    (hU : U.In J) (hV : V.In J) (hPD : (W - U - V).PD J)
    {s : MarkVal} (hs : s ∈ sections E t W) :
    ∃ f ∈ sections E t (W - U), ∃ g ∈ sections E t (W - V), s = a*f + b*g := by
  let A := stage.line E ii t J U
  let B := stage.line E ii t J V
  let C := stage.line E ii t J (W-U-V)
  let L := C + B + A
  have hA : HasWidth A U := .line E hu hU
  have hB : HasWidth B V := .line E hv hV
  have hC : HasWidth C (W-U-V) := .line E ((hw.sub hu).sub hv) hPD.supp
  have hL : HasWidth L W := by
    simpa only [sub_add_cancel] using (hC.add hB).add hA
  obtain ⟨a',ha',rfl⟩ := mem_realized.mp (hA.mem_realized ha)
  obtain ⟨b',hb',rfl⟩ := mem_realized.mp (hB.mem_realized hb)
  obtain ⟨s',hs',rfl⟩ := mem_realized.mp (hL.mem_realized hs)
  have free := (noBase_encode ha' hb').mp hn
  have eqr : L - A - B = C := by simp [L]
  have ac : (L-A-B).Acyclic := eqr.symm ▸ stage.acyclic_line E ii hC.raw hPD (.inl Kalg.I_sq)
  obtain ⟨f,g,hf,hg,rfl⟩ := koszul_disjoint hs' ha' hb' (ac 0)
    (fun p _ za zb => (free p.x).elim (fun h => h.ne_zero za) (fun h => h.ne_zero zb))
  refine ⟨_, (hL.sub hA).encode_mem hf, _, (hL.sub hB).encode_mem hg, ?_⟩
  rw [map_add, encode_cancel L A, encode_cancel L B b']

private theorem pencil_kernel (hu : RawWidth t U) (hv : RawWidth t V) (hw : RawWidth t W)
    (hn : NoBase a b) (ha : a ∈ sections E t U) (hb : b ∈ sections E t V)
    (hf : f ∈ sections E t (W - U)) (hg : g ∈ sections E t (W - V))
    (hfg : a * f = b * g) :
    ∃ h ∈ sections E t (W - U - V), f = b * h ∧ g = a * h := by
  obtain ⟨I,hiu,hiv⟩ := U.exists_in₂ V
  obtain ⟨K,hk⟩ := W.exists_in
  let A := stage.line E ii t (I ∪ K) U
  let B := stage.line E ii t (I ∪ K) V
  let L := stage.line E ii t (I ∪ K) W
  have hA : HasWidth A U := .line E hu (hiu.mono Finset.subset_union_left)
  have hB : HasWidth B V := .line E hv (hiv.mono Finset.subset_union_left)
  have hL : HasWidth L W := .line E hw (hk.mono Finset.subset_union_right)
  obtain ⟨a',ha',rfl⟩ := mem_realized.mp (hA.mem_realized ha)
  obtain ⟨b',hb',rfl⟩ := mem_realized.mp (hB.mem_realized hb)
  obtain ⟨f',hf',rfl⟩ := mem_realized.mp ((hL.sub hA).mem_realized hf)
  obtain ⟨g',hg',rfl⟩ := mem_realized.mp ((hL.sub hB).mem_realized hg)
  have free := (noBase_encode ha' hb').mp hn
  have he : a'*f' = b'*g' := by
    have hl := ha'.mul hf'
    have hr := hb'.mul hg'
    rw [add_sub_cancel] at hl hr
    apply encode_inj hl hr
    rwa [encode_cancel L A, encode_cancel L B b']
  obtain ⟨h,hh,rfl,rfl⟩ := koszul_kernel L A B ha' hb' free hf' hg' he
  refine ⟨_, ((hL.sub hA).sub hB).encode_mem hh, encode_cancel _ _ _ _, ?_⟩
  rw [encode_cancel _ A, sub_right_comm]

/-! ## Interface -/

public theorem markRR [MarkAPI] [stage.WidthRR] [Curve.IsogenyAPI] [Curve.GeometryAPI] :
    MarkRR where
  nonneg_of_mem_sections := width_psd
  finrank_sections E {W} hw {J} hp := by
    rw [← realized_line E hw hp.supp,
      ← (encodeEquiv (stage.line E ii false J W)).finrank_eq]
    exact stage.finrank_line E ii hw hp (.inl Kalg.I_sq)
  NoBase_kernel := fun hu hv hw _ _ hn ha hb _ _ hf hg hfg =>
    pencil_kernel hu hv hw hn ha hb hf hg hfg
  NoBase_surj := fun hu hv hw _ _ hn ha hb _ hU hV hPD _ hs =>
    pencil_lift hu hv hw hn ha hb hU hV hPD hs

end OAI.NumberTheory.BSD.AG.MarkConstruction
