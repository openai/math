module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Lefschetz linear algebra: Weyl operator for a bounded sl₂ triple.
Conjugation calculation, formula on primitive vectors by extracting one
weight, then a commutator identity by applying this also to the adjoint
action on all endomorphisms. No finite-dimensionality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Finset
open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Nilpotent exponential. -/
public def opExp (e : End ℂ M) : End ℂ M :=
  letI := Module.compHom M (Rat.castHom ℂ)
  IsNilpotent.exp e

public lemma opExp_apply {e : End ℂ M} (he : IsNilpotent e) (v : M)
    {n : ℕ} (hn : (e ^ n) v = 0) :
    opExp e v = ∑ j ∈ range n, (j.factorial : ℂ)⁻¹ • (e ^ j) v := by
  let := Module.compHom M (Rat.castHom ℂ)
  have h := IsNilpotent.exp_smul_eq_sum (m := v) (k := n) hn he
  refine h.trans <| sum_congr rfl fun j _ ↦ ?_
  change ((↑((j.factorial : ℚ)⁻¹)):ℂ) • (e ^ j) v = _
  push_cast
  rfl

public lemma opExp_sum {e : End ℂ M} {n : ℕ} (hn : e ^ n = 0) (v : M) :
    opExp e v = ∑ j ∈ range n, (j.factorial : ℂ)⁻¹ • (e ^ j) v :=
  opExp_apply ⟨_,hn⟩ v (by rw [hn]; rfl)

private lemma inv_left {e : End ℂ M} (he : IsNilpotent e) :
    opExp (-e) * opExp e = 1 :=
  letI := Module.compHom M (Rat.castHom ℂ)
  he.exp_neg_mul_exp_self

private lemma inv_right {e : End ℂ M} (he : IsNilpotent e) :
    opExp e * opExp (-e) = 1 := by
  simpa using inv_left he.neg

private lemma opExp_add {e f : End ℂ M} (hc : Commute e f)
    (he : IsNilpotent e) (hf : IsNilpotent f) :
    opExp (e+f) = opExp e * opExp f :=
  letI := Module.compHom M (Rat.castHom ℂ)
  IsNilpotent.exp_add_of_commute hc he hf

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

private lemma natural {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    {e : End ℂ M} {e' : End ℂ N} (he : IsNilpotent e) (he' : IsNilpotent e')
    (g : F) (h : ∀ v, g (e v) = e' (g v)) (v : M) :
    g (opExp e v) = opExp e' (g v) := by
  obtain ⟨n,hn⟩ := he
  obtain ⟨m,hm⟩ := he'
  have hp (j : ℕ) : g ((e^j) v) = (e'^j) (g v) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]
  rw [opExp_sum (pow_eq_zero_of_le (le_max_left n m) hn),
    opExp_sum (pow_eq_zero_of_le (le_max_right n m) hm),map_sum]
  let := Module.compHom M (Rat.castHom ℂ)
  let := Module.compHom N (Rat.castHom ℂ)
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hp, show (j.factorial:ℂ)⁻¹ = ↑((j.factorial:ℚ)⁻¹) by push_cast; rfl]
  exact map_rat_smul g ((j.factorial:ℚ)⁻¹) _

public structure Triple (e f h : End ℂ M) : Prop where
  ef : e*f - f*e = h
  he : h*e - e*h = (2 : ℂ) • e
  hf : h*f - f*h = -(2 : ℂ) • f
  nil_e : IsNilpotent e
  nil_f : IsNilpotent f

@[expose] public def weyl (e f : End ℂ M) : End ℂ M :=
  opExp e * (opExp (-f) * opExp e)

public lemma natural_weyl {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    {e f : End ℂ M} {e' f' : End ℂ N} (he : IsNilpotent e) (hf : IsNilpotent f)
    (he' : IsNilpotent e') (hf' : IsNilpotent f')
    (g : F) (h1 : ∀ v, g (e v) = e' (g v)) (h2 : ∀ v, g (f v) = f' (g v)) (v : M) :
    g (weyl e f v) = weyl e' f' (g v) := by
  have h2' v : g ((-f) v) = (-f') (g v) := by simp [h2]
  simp only [weyl,Module.End.mul_apply,natural he he' g h1,natural hf.neg hf'.neg g h2']

namespace Triple

variable {e f h : End ℂ M}

public lemma neg (t : Triple e f h) : Triple (-e) (-f) h where
  ef := by rw [neg_mul_neg,neg_mul_neg,t.ef]
  he := by rw [smul_neg,← t.he]; noncomm_ring
  hf := by rw [smul_neg,← t.hf]; noncomm_ring
  nil_e := t.nil_e.neg
  nil_f := t.nil_f.neg

public lemma weyl_inv (t : Triple e f h) :
    weyl (-e) (-f) * weyl e f = 1 := by
  simp only [weyl,neg_neg,mul_assoc]
  rw [← mul_assoc (opExp (-e)) (opExp e),inv_left t.nil_e,one_mul,
    ← mul_assoc (opExp f),inv_right t.nil_f,one_mul,inv_left t.nil_e]

private def ad (x : End ℂ M) : End ℂ (End ℂ M) :=
  LinearMap.mulLeft ℂ x + LinearMap.mulRight ℂ (-x)

private lemma ad_apply (x y : End ℂ M) : ad x y = x*y - y*x := by
  change x*y + y*(-x) = _
  rw [mul_neg,sub_eq_add_neg]

private lemma ad_neg (x : End ℂ M) : ad (-x) = -ad x := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.neg_apply,ad_apply,ad_apply]
  noncomm_ring

private lemma left_zero (x : End ℂ M) {n : ℕ} (hn : x^n=0) :
    LinearMap.mulLeft ℂ x ^ n = 0 := by
  rw [LinearMap.pow_mulLeft,hn]; ext; simp

private lemma right_zero (x : End ℂ M) {n : ℕ} (hn : x^n=0) :
    LinearMap.mulRight ℂ x ^ n = 0 := by
  rw [LinearMap.pow_mulRight,hn]; ext; simp

private lemma ad_nil {x : End ℂ M} (hx : IsNilpotent x) : IsNilpotent (ad x) := by
  obtain ⟨m,hm⟩ := hx.neg
  obtain ⟨n,hn⟩ := hx
  exact (LinearMap.commute_mulLeft_right ..).isNilpotent_add
    ⟨_,left_zero x hn⟩ ⟨_,right_zero (-x) hm⟩

private lemma ad_exp {x : End ℂ M} (hx : IsNilpotent x) (y : End ℂ M) :
    opExp (ad x) y * opExp x = opExp x * y := by
  obtain ⟨m,hm⟩ := hx.neg
  obtain ⟨n,hn⟩ := id hx
  have l z : opExp (LinearMap.mulLeft ℂ x) z = opExp x * z := by
    apply LinearMap.ext; intro v
    rw [opExp_sum (left_zero _ hn),Module.End.mul_apply,opExp_sum hn]
    simp [LinearMap.pow_mulLeft]
  have r z : opExp (LinearMap.mulRight ℂ (-x)) z = z * opExp (-x) := by
    apply LinearMap.ext; intro v
    rw [opExp_sum (right_zero _ hm),Module.End.mul_apply,opExp_sum hm]
    simp [LinearMap.pow_mulRight]
  rw [ad, opExp_add (LinearMap.commute_mulLeft_right ..) ⟨_,left_zero _ hn⟩
    ⟨_,right_zero _ hm⟩,Module.End.mul_apply,l,r,mul_assoc,mul_assoc,inv_left hx,mul_one]

private lemma ad_weyl (t : Triple e f h) (y : End ℂ M) :
    weyl (ad e) (ad f) y * weyl e f = weyl e f * y := by
  simp only [weyl,Module.End.mul_apply,← ad_neg]
  rw [← mul_assoc, ad_exp t.nil_e,mul_assoc, ← mul_assoc _ (opExp (-f)), ad_exp t.nil_f.neg,
      mul_assoc, ad_exp t.nil_e]
  simp only [mul_assoc]

private lemma ad_br (x y : End ℂ M) :
    ad x * ad y - ad y * ad x = ad (x*y - y*x) := by
  apply LinearMap.ext; intro z
  simp only [LinearMap.sub_apply,Module.End.mul_apply,ad_apply]
  noncomm_ring

private lemma ad_smul (c : ℂ) (x : End ℂ M) : ad (c • x) = c • ad x := by
  apply LinearMap.ext; intro z
  rw [LinearMap.smul_apply,ad_apply,ad_apply,smul_sub,smul_mul_assoc,mul_smul_comm]

private lemma adjoint (t : Triple e f h) : Triple (ad e) (ad f) (ad h) where
  ef := by rw [ad_br,t.ef]
  he := by rw [ad_br,t.he,ad_smul]
  hf := by rw [ad_br,t.hf,ad_smul]
  nil_e := ad_nil t.nil_e
  nil_f := ad_nil t.nil_f

private lemma exp_on {a : End ℂ M} (ha : IsNilpotent a) {x y z : M}
    (hx : a x = y) (hy : a y = z) (hz : a z = 0) :
    opExp a x = x + y + (2:ℂ)⁻¹ • z := by
  rw [opExp_apply (n:=3) ha x (by rw [pow_succ,sq]; simp [hx,hy,hz])]
  norm_num [sum_range_succ, Nat.factorial, sq, hx,hy]

private lemma ad_h (t : Triple e f h) :
    weyl (ad e) (ad f) h = -h := by
  have ee : ad e e = 0 := by rw [ad_apply,sub_self]
  have eh : ad e h = -(2:ℂ) • e := by rw [ad_apply,neg_smul,← t.he]; abel
  have ff : (-ad f) f = 0 := by rw [LinearMap.neg_apply,ad_apply,sub_self,neg_zero]
  have fh : (-ad f) h = -(2:ℂ) • f := by rw [LinearMap.neg_apply,ad_apply,← t.hf]; abel
  have fe : (-ad f) e = h := by rw [LinearMap.neg_apply,ad_apply,← t.ef]; abel
  have x : opExp (ad e) h = h - (2:ℂ) • e := by
    rw [exp_on t.adjoint.nil_e eh (z:=0) (by rw [map_smul,ee,smul_zero]) (map_zero _)]
    module
  have y : opExp (-ad f) (h - (2:ℂ) • e) = -h - (2:ℂ) • e := by
    rw [exp_on t.adjoint.nil_f.neg (y:= -(2:ℂ) • f - (2:ℂ) • h) (z:=(4:ℂ) • f)
      (by rw [map_sub,map_smul,fh,fe])
      (by rw [map_sub,map_smul,map_smul,ff,fh]; module) (by rw [map_smul,ff,smul_zero])]
    module
  have z : opExp (ad e) e = e := by
    rw [exp_on t.adjoint.nil_e ee (map_zero _) (map_zero _)]
    module
  rw [weyl,Module.End.mul_apply,Module.End.mul_apply,x,y,map_sub,map_neg,map_smul,x,z]
  abel

public lemma flip_h (t : Triple e f h) :
    h * weyl e f = -(weyl e f * h) := by
  rw [← t.ad_weyl, t.ad_h,neg_mul,neg_neg]

public lemma wt_weyl (t : Triple e f h) {v : M} {r : ℂ} (hv : h v = r • v) :
    h (weyl e f v) = -r • weyl e f v := by
  rw [← Module.End.mul_apply,t.flip_h, LinearMap.neg_apply,Module.End.mul_apply,hv,map_smul,neg_smul]

public lemma wt_pow {a : End ℂ M} {r : ℂ} (ha : h * a - a * h = r • a)
    {v : M} {s : ℂ} (hv : h v = s • v) (k : ℕ) :
    h ((a ^ k) v) = (s + k * r) • (a^k) v := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,← Module.End.mul_apply h,sub_eq_iff_eq_add.mp ha,
      LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,ih,map_smul]
    push_cast
    module

private lemma weight_proj (h : End ℂ M) (s : ℂ) :
    ∃ p : End ℂ M, (∀ v, h v = s • v → p v = v) ∧
      (∀ r, r ≠ s → ∀ v, h v = r • v → p v = 0) := by
  obtain ⟨q,leq,hq⟩ := (h.eigenspaces_iSupIndep s).symm.exists_isCompl
  refine ⟨Submodule.projection _ _ hq.symm,
    fun v hv ↦ Submodule.projection_apply_left _ ⟨v,Module.End.mem_eigenspace_iff.mpr hv⟩,
    fun r hrs v hv ↦ ?_⟩
  have le : h.eigenspace r ≤ q := (le_iSup₂ (f := fun i (_ : i ≠ s) ↦ h.eigenspace i) r hrs).trans leq
  exact Submodule.projection_apply_right _ ⟨v, le (Module.End.mem_eigenspace_iff.mpr hv)⟩

private lemma proj_exp {a : End ℂ M} (ha : IsNilpotent a)
    (v : M) (p : End ℂ M) (hv : ∀ k : ℕ, p ((a ^ (k+1)) v) = 0) :
    p (opExp a v) = p v := by
  obtain ⟨n,hn⟩ := ha
  rw [opExp_sum (show a^(n+1)=0 from by rw [pow_succ,hn,zero_mul]),map_sum,sum_range_succ']
  simp [hv]

/-- Weyl formula on primitive vectors. -/
public theorem primitive (t : Triple e f h) {v : M} (k : ℕ) (hv : h v = -(k:ℂ) • v)
    (hp : (e^(k+1)) v = 0) :
    weyl e f v = (k.factorial : ℂ)⁻¹ • (e^k) v := by
  obtain ⟨p,yes,no⟩ := weight_proj h k
  let w := weyl e f v
  have wt : h w = (k:ℂ) • w := by simpa using t.wt_weyl hv
  have pe : p (opExp (-e) w) = w := by
    rw [proj_exp t.nil_e.neg w p,yes w wt]
    intro j
    refine no _ ?_ _ (wt_pow t.neg.he wt (j+1))
    norm_cast
    omega
  have pf {j : ℕ} (hj : j ≤ k) : p (opExp (-f) ((e^j) v)) = p ((e^j) v) := by
    apply proj_exp t.nil_f.neg
    intro n
    refine no _ ?_ _ (wt_pow t.neg.hf (wt_pow t.he hv j) (n+1))
    norm_cast
    omega
  have top : p ((e^k) v) = (e^k) v := by
    apply yes
    rw [wt_pow t.he hv, show -(k:ℂ) + k * 2 = k by ring]
  have swap : opExp (-e) w = opExp (-f) (opExp e v) := by
    unfold w
    rw [← Module.End.mul_apply,weyl, ← mul_assoc, inv_left t.nil_e,one_mul]
    rfl
  rw [← show w = weyl e f v from rfl, ← pe, swap, opExp_apply t.nil_e v hp,
    map_sum,map_sum,sum_range_succ,map_smul,map_smul,pf le_rfl,top]
  rw [sum_eq_zero,zero_add]
  intro j hj
  replace hj := mem_range.mp hj
  have low : p ((e^j) v) = 0 := by
    refine no _ ?_ _ (wt_pow t.he hv j)
    norm_cast
    omega
  rw [map_smul,map_smul,pf hj.le,low,smul_zero]

public lemma raise (t : Triple e f h) :
    e * weyl e f = -(weyl e f * f) := by
  have ee : ad e e = 0 := by rw [ad_apply,sub_self]
  have ef : ad e f = h := by rw [ad_apply,t.ef]
  have eh : ad e h = -(2:ℂ) • e := by rw [ad_apply,neg_smul,← t.he]; abel
  have p := t.adjoint.primitive (v:=f) 2 (by norm_num; rw [ad_apply,t.hf,neg_smul])
    (by rw [pow_succ,sq]; simp [ef,eh,ee])
  rw [sq,Module.End.mul_apply,ef,eh] at p
  have eq : weyl (ad e) (ad f) f = -e := by
    rw [p]
    norm_num [Nat.factorial]
    module
  rw [← t.ad_weyl,eq,neg_mul,neg_neg]

public lemma bridge (t : Triple e f h) (a b : End ℂ M)
    (eb : e*b - b*e = a) (ea : e*a = a*e)
    (hb : h*b - b*h = -b) :
    a * weyl e f = weyl e f * b := by
  have y : ad e b = a := by rw [ad_apply,eb]
  have z := t.adjoint.primitive (v:=b) 1 (by rw [ad_apply,hb]; simp)
    (by rw [show 1+1=2 from rfl,sq,Module.End.mul_apply,y,ad_apply,ea,sub_self])
  simp [y] at z
  rw [← t.ad_weyl,z]

/-- Highest-weight-one commutator identity. -/
public theorem trick (t : Triple e f h) (a : End ℂ M)
    (he : e*a = a*e) (hh : h*a - a*h = a) :
    a * weyl e f = weyl e f * (f*a - a*f) := by
  have x : ad e a = 0 := by rw [ad_apply,he,sub_self]
  have y : ad h a = a := by rw [ad_apply,hh]
  have b : ad e (ad f a) = a := by
    rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp t.adjoint.ef,
      LinearMap.add_apply,y,Module.End.mul_apply,x,map_zero,add_zero]
  have wt : ad h (ad f a) = -(1:ℂ) • ad f a := by
    rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp t.adjoint.hf,LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply,y]
    module
  rw [← ad_apply]
  exact t.bridge _ _ (by rw [← ad_apply,b]) he (by rw [← ad_apply,wt]; simp)

/-- Lefschetz injectivity. -/
public lemma inject (t : Triple e f h) {v : M} (k : ℕ) (hv : h v = -(k:ℂ) • v)
    (hp : (e^k) v = 0) : v = 0 := by
  have w := t.primitive k hv (by rw [pow_succ',Module.End.mul_apply,hp,map_zero])
  rw [hp,smul_zero] at w
  rw [← Module.End.one_apply (R:=ℂ) v,← t.weyl_inv,Module.End.mul_apply,w,map_zero]


public lemma unique (t : Triple e f h) (b : End ℂ M)
    (eb : e*b - b*e = h) (hb : h*b - b*h = -(2:ℂ) • b) :
    b = f := by
  have wt : ad h (b - f) = -(2:ℂ) • (b - f) := by
    rw [map_sub,ad_apply,ad_apply,hb,t.hf,smul_sub]
  apply sub_eq_zero.mp
  apply t.adjoint.inject 2 (by simpa using wt)
  rw [sq,Module.End.mul_apply,map_sub (ad e),ad_apply _ b,ad_apply _ f,eb,t.ef,sub_self,map_zero]

public lemma centralizes (t : Triple e f h) (a : End ℂ M)
    (ea : e*a = a*e) (ha : h*a = a*h) :
    f*a = a*f := by
  have wa := t.adjoint.primitive (v:=a) 0 (by rw [ad_apply,ha]; simp)
    (by rw [zero_add,pow_one,ad_apply,ea,sub_self])
  simp only [pow_zero,Module.End.one_apply,Nat.factorial_zero,Nat.cast_one,
    inv_one,one_smul] at wa
  have m : weyl e f * a = a * weyl e f := by rw [← t.ad_weyl,wa]
  have wf : weyl e f * f = -(e * weyl e f) := by rw [t.raise,neg_neg]
  have k : weyl e f * (f * a) = weyl e f * (a * f) := by
    rw [← mul_assoc, wf,neg_mul,mul_assoc,m,← mul_assoc e,ea,mul_assoc a,t.raise,
      mul_neg,neg_neg, ← mul_assoc,← m,mul_assoc]
  replace k := congrArg (fun z ↦ weyl (-e) (-f) * z) k
  simpa only [← mul_assoc,t.weyl_inv,one_mul] using k

public lemma equiv (t : Triple e f h) {e' f' h' : End ℂ N} (t' : Triple e' f' h')
    {σ τ : ℂ →+* ℂ} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (g : M ≃ₛₗ[σ] N)
    (ge : ∀ x, g (e x) = e' (g x)) (gh : ∀ x, g (h x) = h' (g x)) (x) :
    g (f x) = f' (g x) := by
  let c := g.conjRingEquiv
  have ce : c e = e' := by
    apply LinearMap.ext; intro y
    change g (e (g.symm y)) = _
    rw [ge,g.apply_symm_apply]
  have ch : c h = h' := by
    apply LinearMap.ext; intro y
    change g (h (g.symm y)) = _
    rw [gh,g.apply_symm_apply]
  have cf : c f = f' :=
    t'.unique _
      (by rw [← ce,← map_mul,← map_mul,← map_sub,t.ef,ch])
      (by rw [← ch,← map_mul,← map_mul,← map_sub,t.hf]
          simp only [neg_smul,two_smul,map_neg,map_add])
  rw [← cf]
  change _ = g (f (g.symm (g x)))
  rw [g.symm_apply_apply]

end Triple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
