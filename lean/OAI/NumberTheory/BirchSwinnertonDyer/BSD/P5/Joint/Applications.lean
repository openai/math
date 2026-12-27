module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CrisCompatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Simultaneous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi

/-! From mixed traces to increments, geometric and circle cases. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Limits SharedCat Germ MeasureTheory P4 Invariant Delta Relative Common
open scoped TensorProduct ENNReal

namespace Tallies
open Potential Preadditive

section
variable {C : Type*} [Category* C] [Abelian C] {L : Len C ℝ≥0∞}
variable {X Y Z : ℤ → C} {a : Acts X} {b : Acts Y} {c : Acts Z} {x y z : ℝ}

private lemma add
    (hy : HasEuler L b y) (hz : HasEuler L c z) (hx : HasEuler L a x)
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (s : ∀ i, IsSES (f i) (g i))
    (hf : ∀ i, a i ≫ f i = f i ≫ b i)
    (hg : ∀ i, b i ≫ g i = g i ≫ c i)
    (hb : ∀ i, b i ≫ b i = b i) :
    y = z + x := by
  rw [add_comm]
  refine hy.unique ((hx.add hz).congr fun i => ?_)
  have := (s i).mono
  have := (s i).epi
  rw [← proj_rk L (s i).toExactPair (hb i), ← hf, hg, L.rk_comp_mono,L.rk_epi_comp]
  rw [hg,← Category.assoc,(s i).zero,zero_comp]

private lemma two (hx : 0 ≤ x) (h : L.rk (a 2) = ENNReal.ofReal x)
    (hz : ∀ i, i ≠ 2 → IsZero (X i)) :
    HasEuler L a x := by
  have ht : L.rk (a 2) < ∞ := by rw [h]; exact ENNReal.ofReal_lt_top
  have := HasEuler.of_single (a := a) 2 ht (fun i hi => (hz i hi).eq_of_src ..)
  rwa [h, ENNReal.toReal_ofReal hx, show (-1:ℝ) ^ (2:ℤ) = 1 by norm_num, one_mul] at this

end

variable {Y : Primary} {p : Nat.Primes} {N : Mask} {J : Type*} [Ring J]
variable {b : ℂ ⊗[ℤ] J} {E : Euler Nat.Primes} {r : J →+* End Y.obj}
variable {S : Finset Nat.Primes} {i : Precision.Index}

variable {B : Basin} [Algebra ℚ_[p] ℂ]
variable (d : Datum B) (hs : Guarded S) (hp : p ∉ S) (hy : Entry S Y)
variable {φ φ' : ℂ → ℝ}

private lemma euler (h : Tallies Y p r b E) (t : N.Fits Y p) (i : Precision.Index) (D : Disk) :
    HasEuler LengthInf.chosen (diskMap i D (weft (localPair d S hs p hp) hy r b).coeHom)
      (2 * d.degree * Branch.weight E p D) :=
  two (mul_nonneg (mul_nonneg (by norm_num) d.degree_nonneg) (Branch.weight_nonneg ..))
    (h.mass d hs hp hy t i D) (local_vanish d S hs p hp i D _)

private lemma natural {P : Probe} [P.Saturated] {s t : Set Nat.Primes}
    {A : Entries s ⥤ Pairs P} [A.Additive] {B : Entries t ⥤ Pairs P} [B.Additive]
    {hy : Entry s Y} {hz : Entry t Y} {D : Disk} {n : ℤ}
    {f : diskObj i D (A.obj ⟨_,hy⟩) n ⟶ diskObj i D (B.obj ⟨_,hz⟩) n}
    (h : ∀ (z : ℂ) x, (coho i D n).map (z • onOp Y A hy x) ≫ f =
      f ≫ (coho i D n).map (z • onOp Y B hz x)) :
    diskMap i D (weft A hy r b).coeHom n ≫ f =
      f ≫ diskMap i D (weft B hz r b).coeHom n := by
  unfold diskMap
  induction b with
  | add _ _ ha hb =>
    rw [map_add, map_add, End.coeHom_add, End.coeHom_add, Functor.map_add,
      Functor.map_add, add_comp, ha, hb, comp_add]
  | tmul z a => rw [weft_tmul, weft_tmul]; exact h ..

include hp in
lemma increment (h : Tallies Y p r b E) (t : N.Fits Y p)
    (ha : Plots i (weft (analyticY d S hs) hy r b).coeHom φ)
    (ha' : Plots i (weft (analyticY d (insert p S) (hs.subset (Finset.subset_insert ..)))
      (hy.subset (Finset.subset_insert ..)) r b).coeHom φ') :
    φ' =ᵐ[volume] fun z => φ z + 2 * d.degree * Real.log ‖E.D p z‖ := by
  obtain ⟨_,c,w⟩ := Branch.measure h.monic
  refine ha'.eq_add ha ((Behavior.D_growth p h.monic).2.smul _) (c.smul (2 * d.degree)) ?_
  intro D x y hx hy'
  rw [Mass.eval_smul, w]
  let q := New.insert p hp
  let U : Entries S := ⟨_,hy⟩
  let e := Finset.subset_insert p S
  let s := Delta.closure d S hs (insert p S) (hs.subset e) e i D
  let f (x : Y.obj ⟶ Y.obj) : U ⟶ U := (enter hy (End.coeEnd x)).coeHom
  refine add hx hy' (h.euler d hs hp hy t i D) (s.ses_of_insert hp U) ?_ ?_ ?_
  · intro n; exact natural (fun z x => s.enter_natural q z (f x) n)
  · intro n; exact natural (fun z x => s.close_natural z (f x) n)
  · intro n
    rw [← CategoryTheory.Functor.map_comp, ← End.coeHom_mul, ← map_mul,h.idem.eq]

end Tallies

namespace Geo
open Hodge

variable (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)

def r : End Y →+* End Y.primary.obj where
  toFun a := End.coeEnd a.coeHom.cof
  map_one' := GS.NatHom.id_cof
  map_mul' _ _ := GS.NatHom.comp_cof _ _
  map_zero' := GS.NatHom.zero_cof
  map_add' _ _ := GS.NatHom.add_cof _ _

-- As in `Common.GS.vpCofIsoAt_cof`, keeping dependencies light
private lemma naturality (a : Y ⟶ Y) :
    a.cof.atPrimeV p p ≫ (Y.vpCofIsoAt p p).hom =
      (Y.vpCofIsoAt p p).hom ≫ (a.bc (algebraMap ℚ ℚ_[p])).onVpRep p := by
  refine CRep.hom_ext fun x => ?_
  rw [CRep.hom_comp, CRep.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    Coeff.Hom.atPrimeV_apply]
  unfold GS.vpCofIsoAt
  rw [GS.vpCofIsoOver_apply, GS.vpCofIsoOver_apply, a.vpCofIso_cof_apply]
  exact GS.resVp_natural ..

private def equ : Period Y.primary p ≃ₗ[ℚ_[p]] Cris (base p) (Y.localVpRep p) :=
  D.mapIso .cris (base p) (Y.vpCofIsoAt p p)

private lemma equ_op (a : End Y) (x) :
    equ Y p (ro Y.primary p (r Y a) x) =
      Y.mapCris p a.coeHom (equ Y p x) := by
  exact LinearMap.congr_fun
    (congrArg (D.map .cris (base p)) (naturality Y p a.coeHom)) x

private lemma equ_phi (n : ℕ) (x) :
    equ Y p ((phi Y.primary p ^ n) x) = (Y.phi p ^ n) (equ Y p x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    exact (Cris.phi_map _ _ _).symm

private lemma mixed [Algebra ℚ_[p] ℂ] (hc : Y.CrisCompatible p) (n : ℕ) (a : End Y) :
    Y.mixedTrace p n (1 ⊗ₜ a) = algebraMap ℚ_[p] ℂ (LinearMap.trace _ _
      (ro Y.primary p (r Y a) * phi Y.primary p ^ n)) := by
  have he : Y.mapCris p a.coeHom * Y.phi p ^ n =
      (equ Y p).conj (ro Y.primary p (r Y a) * phi Y.primary p ^ n) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, Module.End.mul_apply, Module.End.mul_apply,
      equ_op, equ_phi, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ (equ Y p), ← he]
  exact hc.mixed ..

variable {Y p}

lemma weft_eq {P : Probe} [P.Saturated] {s : Set Nat.Primes}
    (A : Entries s ⥤ Pairs P) [A.Additive] (hy : Entry s Y.primary) (b) :
    (weft A hy (r Y) b).coeHom = entryProj A hy b := by
  induction b with
  | add _ _ ha hb => rw [map_add,map_add,End.coeHom_add, ha,hb]
  | tmul z a => rw [weft_tmul,entryProj_tmul]; rfl

lemma tallies [Algebra ℚ_[p] ℂ] {σ : ℝ} {b : ℂ ⊗[ℤ] End Y}
    (he : Y.EulerCompatible σ) (hc : Y.CrisCompatible p) (hb : IsIdempotentElem b) :
    Tallies Y.primary p (r Y) b (Y.projEuler b) :=
  ⟨hb,(he.proj_good hb).monic p,Y.mixedTrace p,he.proj_tr hb p,mixed Y p hc,he.mixed_rat p⟩

open Polynomial

lemma fits (hc : Y.CrisCompatible p) :
    ∃ N : Mask, N.Fits Y.primary p ∧ N.P.Separable := by
  let e := (equ Y p).conjAlgEquiv ℚ_[p]
  have he : e (phi Y.primary p) = Y.phi p := by
    refine LinearMap.ext fun x => ?_
    change equ Y p (phi Y.primary p ((equ Y p).symm x)) = _
    simpa using equ_phi Y p 1 ((equ Y p).symm x)
  obtain ⟨P,hp,h⟩ := hc.semisimple
  obtain ⟨N,t,s⟩ := Mask.exists_fits (Y := Y.primary) (p := p) hp.ne_zero
    (e.injective (by rw [← aeval_algHom_apply, he,h,map_zero]))
  exact ⟨N,t,s hp⟩

end Geo

namespace Circ

open Polynomial

variable {p : Nat.Primes}

lemma fits (p : Nat.Primes) :
    ∃ N : Mask, N.Fits Primary.tate.gauss p ∧ N.P.Separable := by
  have h : aeval (Rose.phi p) ((X - C (Rose.root p)).map (algebraMap ℚ ℚ_[p])) = 0 := by
    rw [Polynomial.map_sub, map_X,map_C, _root_.map_sub, aeval_X,aeval_C,
      Rose.phi_eq,Algebra.smul_def,mul_one,sub_eq_zero]
    rfl
  obtain ⟨N,t,s⟩ := Mask.exists_fits (Y := Primary.tate.gauss) (p := p)
    (monic_X_sub_C _).ne_zero h
  exact ⟨N,t,s separable_X_sub_C⟩

private def single (v : ℂ) : ℂ ⊗[ℤ] ℤ →ₗ[ℂ] ℂ :=
  (liftCoeff (Int.castRingHom ℂ)).toLinearMap.smulRight v

private lemma one (v : ℂ) : single v 1 = v := by simp [single]

private lemma int (v : ℂ) (a : ℤ) :
    single v (1 ⊗ₜ a) = a • v := by simp [single,liftCoeff_tmul]

lemma tallies [Algebra ℚ_[p] ℂ] (hodd : p.val ≠ 2)
    (E : Euler Nat.Primes) (he : E p = X - C ((ZMod.χ₄ p.val : ℂ) / p.val)) :
    Tallies Primary.tate.gauss p (Int.castRingHom _) 1 E := by
  have ht (n : ℕ) : E.tr p n = (Rose.root p : ℂ) ^ n := by
    rw [Euler.tr, he, roots_X_sub_C]
    simp [Rose.root]
  have tr (n : ℕ) : E.tr p n = algebraMap ℚ_[p] ℂ
      (LinearMap.trace _ _ (phi Primary.tate.gauss p ^ n)) := by
    rw [ht, show phi _ _ = Rose.phi _ from rfl,Rose.trace p hodd,_root_.map_pow,map_ratCast]
  refine ⟨.one, by rw [he]; exact monic_X_sub_C _,fun n => single (E.tr p n),
    fun n => (one _).symm,fun n a => ?_,fun n a => ?_⟩
  · rw [int,tr,Int.coe_castRingHom,map_intCast,← zsmul_eq_mul,map_zsmul,map_zsmul]
  · exact ⟨a * Rose.root p ^ n, by rw [int,ht,zsmul_eq_mul]; push_cast; rfl⟩

end Circ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
