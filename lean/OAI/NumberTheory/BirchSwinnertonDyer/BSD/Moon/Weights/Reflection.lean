module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Plunge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Music

/-! The duality functional equation via the Ext calculations of `Mirror`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

section

variable {L R S : Type} [Field L] [AddCommGroup R] [Module L R]
    [AddCommGroup S] [Module L S] {a : Module.End L R} {b : Module.End L S}

lemma Matches.trace (h : Matches a b) :
    LinearMap.trace L _ a = LinearMap.trace L _ b := by
  obtain ⟨e,h⟩ := h
  exact DG.trace_inter e (fun _ => (h _).symm)

private lemma transpose [Module.Finite L R] (a : Module.End L R) (n : ℕ) :
    LinearMap.trace L _ ((a.dualMap : Module.End _ _) ^ n) = LinearMap.trace L _ (a ^ n) := by
  let v := Module.finBasis L R
  rw [LinearMap.trace_eq_matrix_trace L v.dualBasis, LinearMap.trace_eq_matrix_trace L v,
    ← LinearMap.toMatrix_pow, LinearMap.dualMap_def, LinearMap.toMatrix_transpose,
    ← Matrix.transpose_pow, Matrix.trace_transpose, LinearMap.toMatrix_pow]

end

section

variable (p : Nat.Primes) (x : (spec k).Pt) {A B C : Box (spec k)}

/-- Ordinary alternating trace of Frobenius powers (on an object over the base). -/
def dive (A : Box (spec k)) (n : ℕ) :=
  (V p x A).supertrace ℚ_[p] (phi p x A ^ n)

private lemma dive_eq (A : Box (spec k)) (n : ℕ) :
    dive p x A n = schi p x ((show End A from frEnd A) ^ n) := by
  rw [dive,schi_eq,vm_pow,phi_eq]

private lemma frc (u : A ⟶ B) (n : ℕ) :
    u ≫ ((show End B from frEnd B) ^ n) = ((show End A from frEnd A) ^ n) ≫ u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',End.mul_def,End.mul_def,
      ← Category.assoc,ih,Category.assoc,Category.assoc,frEnd_nat]

lemma dive_zero (hz : Limits.IsZero A) (n : ℕ) : dive p x A n = 0 := by
  rw [dive_eq,hz.eq_of_src ((show End A from frEnd A)^n) 0,map_zero]

variable {p x}

lemma dive_triangle (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H)
    (hc : Cofin p (C.stalk x).H)
    {u : A ⟶ B} {v : B ⟶ C} {w : C ⟶ A} (s : Triangle u v w) (n : ℕ) :
    dive p x B n = dive p x A n + dive p x C n := by
  simp only [dive_eq]
  exact s.schi ha hb hc (frc ..) (frc ..) (frc ..)

private lemma piece_sum (ha : Cofin p (A.stalk x).H)
    {t : Module.End ℚ_[p] (V p x A)} (g : DG.Graded _ _ t) (n : ℕ) :
    (V p x A).supertrace ℚ_[p] (t ^ n) =
      ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _ ((g.slice i : Module.End _ _) ^ n)) := by
  have h : DG.Graded _ _ (t ^ n : Module.End _ _) := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ n ih => rw [pow_succ']; exact fun _ _ h => g (ih h)
  have := ha.v_finite
  rw [DG.supertrace_slice h]
  refine finsum_congr fun i => ?_
  congr 2
  exact LinearMap.ext fun _ => Subtype.ext (g.coe_slice_pow ..).symm

lemma dive_slice (ha : Cofin p (A.stalk x).H) (n : ℕ) :
    dive p x A n = ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _ (phiN p x A i ^ n)) := by
  exact piece_sum ha (phi_graded ..) n

lemma dive_twist (v : (spec k).Inv p) (ha : Cofin p (A.stalk x).H) (d n : ℕ) :
    dive p x A n = (Nat.card k : ℚ_[p]) ^ (d*n) * dive p x (twist v d A) n := by
  rw [dive,dive,pow_mul,← smul_eq_mul,← map_smul,← smul_pow]
  refine DG.supertrace_iso (vtwist_graded v d ha.primary) (vtwist_bijective v d ha.primary) ?_
  intro y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih,
      LinearMap.smul_apply,phi_vtwist v d ha.primary,smul_smul,zpow_neg,zpow_natCast,
      mul_inv_cancel₀,one_smul]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end

namespace Mirror

variable {x : (spec k).Pt} (M : Mirror f x)

/-- In the alternating trace, the local duality calculation holds globally. -/
structure Gleam (p : Nat.Primes) (d : ℕ) (A : Box X) : Prop where
  fin : TearFinite p M.a A
  alt : ∀ n : ℕ, dive p x (K! f A) n =
    (Nat.card k : ℚ_[p]) ^ (d*n) * plunge p M.hr A n

private lemma gleam_zero (hz : Limits.IsZero A) : M.Gleam p d A := by
  have h (i) : Subsingleton (Tear p M.a A i) := by
    have := M.silent (p:=p) (i:=i) hz
    unfold Tear
    infer_instance
  refine ⟨⟨fun i => by have := h i; infer_instance, by simp [h]⟩, fun n => ?_⟩
  rw [dive_zero _ _ (isZero_K hz _)]
  simp [plunge,fun i => drip_zero p M.hr (h i)]

private def rev (d : ℕ) : ℤ ≃ ℤ :=
  ⟨(2*d - ·),(2*d - ·),fun _ => sub_sub_cancel ..,fun _ => sub_sub_cancel ..⟩

private lemma tw_rev (i : ℤ) (z : ℚ_[p]) : tw (rev d i) z = tw i z := by
  change tw (2*d - i) z = _
  simp [tw,Int.even_sub,even_two]

variable {M} {v : (spec k).Inv p}
variable (g : M.Glint v d A)
variable (cf : Cofin p ((twist v d (K! f A)).stalk x).H)
include g cf

private lemma glint_finite : TearFinite p M.a A where
  fin i := by
    have := cf.v_slice_finite (2*d-i)
    obtain ⟨e,-⟩ := g i
    exact Module.Finite.equiv e.symm
  support := by
    have := cf.v_finite
    have h := (V p x (twist v d (K! f A))).finite_active ℚ_[p]
    refine (h.preimage (rev d).injective.injOn).subset fun i hi hz => hi ?_
    obtain ⟨e,-⟩ := g i
    change (V p x (twist v d (K! f A))).Vanishes (2*d-i) at hz
    have := hz.subsingleton
    exact e.injective.subsingleton

private lemma glint_dive (n : ℕ) :
    plunge p M.hr A n = dive p x (twist v d (K! f A)) n := by
  rw [dive_slice cf]
  refine finsum_eq_of_bijective _ (rev d).bijective (fun i => ?_)
  have := cf.v_slice_finite (2*d-i)
  rw [drip,((g i).pow n).trace,transpose,tw_rev]
  rfl

omit cf

private lemma glint_gleam (ca : Cofin p ((K! f A).stalk x).H) :
    M.Gleam p d A := by
  have t : Cofin p ((twist v d (K! f A)).stalk x).H := (cofin_Tate v d x).tensor ca
  refine ⟨glint_finite g t, fun n => ?_⟩
  rw [glint_dive g t]
  exact dive_twist v ca d n

omit g

variable (M v)
include v in
lemma gleam (hd : SmoothOfRelativeDimension d f.scm) (hf : Compact f) :
    M.Gleam p d (U p X) := by
  have sm : SM f := hd.smooth
  have co {A} (ha : Adic p A) := (ha.K v hf).cofin x
  refine M.induct v sm hf (d = ·) ?_ (M.Gleam p d) (fun hz => gleam_zero M hz) ?_ ?_
  · intro y
    obtain ⟨Y,j,hj,hy,ch,-⟩ := dim_chart hd y
    exact ⟨Y,j,d,hj,hy,ch,rfl⟩
  · intro A B C u z w ha hb hc s i j
    refine ⟨finite_triangle p s i.fin j.fin, fun n => ?_⟩
    rw [dive_triangle (co ha) (co hb) (co hc) (s.km f),
        plunge_triangle _ _ s i.fin j.fin,i.alt,j.alt,mul_add]
  · rintro Y t e _ rfl ha g
    exact glint_gleam g (co ha)

end Mirror

section

variable (p : Nat.Primes) (x : (spec k).Pt) (C : Box (spec k))

def reverse (n : ℕ) :=
  (V p x C).supertrace ℚ_[p] ((vm p x (inv (frEnd C)) : Module.End _ _) ^ n)

variable {p x C}

private lemma reverse_slice (cf : Cofin p (C.stalk x).H) (n : ℕ) :
    reverse p x C n = ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _ (back p x C i ^ n)) := by
  exact piece_sum cf ((deg_frEnd C).inv₀.vm_graded p x) n

end

lemma duality (v : (spec k).Inv p) (hd : SmoothOfRelativeDimension d f.scm)
    (hp : Proper f) (x : (spec k).Pt) (n : ℕ) :
    dive p x (K! f (U p X)) n = (Nat.card k : ℚ_[p]) ^ (d*n) * reverse p x (K! f (U p X)) n := by
  obtain ⟨M⟩ := mirror hp.ft x
  rw [(M.gleam v hd hp.compact).alt,reverse_slice ((Music.unit.adic.K v hp.compact).cofin x)]
  congr 1
  exact finsum_congr (fun i => congrArg (tw i) ((M.full v hp i).pow n).trace)

open Polynomial in
private lemma reciprocal {R : Type} [AddCommGroup R] [Module ℂ R] [Module.Finite ℂ R]
    {a b : Module.End ℂ R} (ab : a*b = 1) (nz : 0 ∉ a.charpoly.roots) :
    b.charpoly.roots = a.charpoly.roots.map (·⁻¹) := by
  have hc : IsCoprime Polynomial.X a.charpoly := by
    rw [Polynomial.irreducible_X.coprime_iff_not_dvd, Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero]
    exact mt (mem_roots a.charpoly_monic.ne_zero).mpr nz
  obtain ⟨P, Q, h⟩ := hc
  have he : aeval a P * a = 1 := by
    simpa [LinearMap.aeval_self_charpoly] using congrArg (aeval a) h
  rw [← left_inv_eq_right_inv he ab, Common.roots_charpoly_aeval]
  apply Multiset.map_congr rfl
  intro x hx
  have hz : a.charpoly.eval x = 0 := isRoot_of_mem_roots hx
  apply eq_inv_of_mul_eq_one_left
  simpa [hz] using congrArg (eval x) h

variable [Algebra ℚ_[p] ℂ] {x : (spec k).Pt} {C : Box (spec k)}

lemma back_evals (cf : Cofin p (C.stalk x).H) (i : ℤ) :
    evals (back p x C i) = (roots p x C i).map (·⁻¹) := by
  have := cf.v_slice_finite i
  rw [roots,evals.eq,evals.eq]
  apply reciprocal
  · rw [← LinearMap.baseChange_mul,back_spec,LinearMap.baseChange_one]
  · rw [← evals.eq]; exact zero_not_mem_roots p x C i

lemma reverse_roots (cf : Cofin p (C.stalk x).H) (n : ℕ) :
    algebraMap ℚ_[p] ℂ (reverse p x C n) =
      ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((roots p x C i).map (fun z => z⁻¹ ^ n)).sum := by
  have := cf.v_finite
  rw [reverse,supertrace_pow ((deg_frEnd C).inv₀.vm_graded p x)]
  refine finsum_congr fun i => ?_
  erw [back_evals cf i,Multiset.map_map,sign_complex]
  rfl

lemma roots_dual (v : (spec k).Inv p) (hd : SmoothOfRelativeDimension d f.scm)
    (hp : Proper f) (x : (spec k).Pt) (n : ℕ) :
    let r := roots p x (K! f (U p X))
    ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((r i).map (· ^ n)).sum =
      (Nat.card k : ℂ) ^ (d*n) * ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((r i).map (fun z => z⁻¹ ^ n)).sum := by
  have cf := (Music.unit.adic.K v hp.compact).cofin x
  dsimp only
  rw [← reverse_roots cf,← roots_supertrace_pow _ _ _ cf,
      ← dive, duality v hd hp,map_mul,map_pow,map_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights
