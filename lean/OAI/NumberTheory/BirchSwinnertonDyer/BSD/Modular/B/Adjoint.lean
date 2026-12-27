module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Algebra

/-!
# The adjoint representation in residual characteristic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.B

open Nat (Primes)

open Common Function

/-- Traceless matrices. -/
def sl (p : Primes) : Submodule (ZMod p) (Mat (ZMod p)) where
  carrier := {x | x.trace = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

namespace Ad

variable {p : Primes} {A B C : Mat (ZMod p)} (h2 : (2 : ZMod p) ≠ 0)

/-- Traceless matrix with given entries. -/
def pack (a b c : ZMod p) : sl p :=
  ⟨!![a,b;c,-a], show Matrix.trace _ = 0 by simp [Matrix.trace_fin_two]⟩

@[simp] lemma trace (x : sl p) : x.val.trace = 0 := x.property

lemma pack_eq (x : sl p) : pack (x.val 0 0) (x.val 0 1) (x.val 1 0) = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  exact neg_eq_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using trace x)

def coord : sl p ≃+ (Fin 3 → ZMod p) where
  toFun x := ![x.val 0 0,x.val 0 1,x.val 1 0]
  invFun f := pack (f 0) (f 1) (f 2)
  left_inv := pack_eq
  right_inv _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

lemma card : Nat.card (sl p) = p.val ^ 3 := by
  rw [Nat.card_congr coord.toEquiv, Nat.card_fun]; simp

lemma killed : KilledBy p.val (sl p) := by
  intro x
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

def test (A : Mat (ZMod p)) : sl p →+ ZMod p where
  toFun x := (A*x.val).trace
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

lemma scalar_of_test (h : ∀ x, test A x = 0) : A.IsScalar := by
  have h₁ := h (pack 0 0 1)
  have h₂ := h (pack 0 1 0)
  have h₃ := h (pack 1 0 0)
  simp [test,pack,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    ← sub_eq_add_neg, sub_eq_zero] at h₁ h₂ h₃
  refine ⟨A 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃]

lemma test_onto (h : ¬ A.IsScalar) : Surjective (test A) := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt scalar_of_test h)
  exact onto_mod _ hx

lemma card_test (h : ¬ A.IsScalar) : Nat.card (test A).ker = p.val^2 := by
  have e := size_onto _ (test_onto h)
  rw [card,(cyclic_mod p).card,pow_succ'] at e
  exact Nat.eq_of_mul_eq_mul_left p.2.pos e.symm

/-- Trace pairing. -/
def pair : sl p →+ sl p →+ ZMod p where
  toFun x := test x.val
  map_zero' := by ext; simp [test]
  map_add' := by intros; ext; simp [test,add_mul]

variable {x y : sl p}

include h2

lemma nonscalar (hx : x ≠ 0) : ¬ x.val.IsScalar := by
  rintro ⟨t,e⟩
  have h := trace x
  rw [e] at h
  simp [h2] at h
  exact hx (Subtype.ext (by simp [e,h]))

lemma pair_bij : Bijective (pair (p := p)) := by
  have : Finite (sl p →+ ZMod p) := Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.bijective_iff_injective_and_card, (cyclic_mod p).card_hom killed,
    and_iff_left rfl, injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  exact nonscalar h2 ne (scalar_of_test fun _ => DFunLike.congr_fun hx _)

lemma split (A : Mat (ZMod p)) : ∃ (x : sl p) (a : ZMod p), A = x.val + a • 1 := by
  let a := A.trace / 2
  exact ⟨⟨A - a • 1, show Matrix.trace _ = 0 by simp [a,div_mul_cancel₀ _ h2]⟩,
    a, (sub_add_cancel ..).symm⟩

omit h2 in
private lemma anti (x y : sl p) :
    x.val * y.val + y.val * x.val = pair x y • (1 : Mat (ZMod p)) := by
  simpa [pair,test] using Mat.polar x.val y.val

lemma commuting (hx : x ≠ 0) (h : Commute x.val y.val) :
    ∃ a : ZMod p, y = a • x := by
  obtain ⟨z,hz⟩ := test_onto (nonscalar h2 hx) 1
  change pair x z = 1 at hz
  have e : x.val * y.val = (pair x y / 2) • (1 : Mat (ZMod p)) := by
    apply smul_right_injective _ h2
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ h2,two_smul]
    simpa [← h.eq] using anti x y
  refine ⟨pair z y, Subtype.ext ?_⟩
  change y.val = _ • x.val
  calc
    _ = (x.val*z.val + z.val*x.val) * y.val := by rw [anti,hz,one_smul,one_mul]
    _ = x.val * (z.val*y.val + y.val*z.val) := by
      rw [add_mul,mul_add,mul_assoc,mul_assoc, ← mul_assoc _ _ z.val,
        e,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    _ = _ := by rw [anti,mul_smul_comm,mul_one]

lemma central (h : ¬ A.IsScalar) :
    ∃ x : sl p, x ≠ 0 ∧ ∀ y : sl p, Commute A y.val → ∃ a : ZMod p, y = a • x := by
  obtain ⟨x,a,rfl⟩ := split h2 A
  have hx : x ≠ 0 := by rintro rfl; exact h ⟨a, by simp⟩
  refine ⟨x,hx,fun y hy => commuting h2 hx ?_⟩
  simpa using hy.sub_left ((Commute.one_left y.val).smul_left a)

lemma trans (h : ¬ A.IsScalar) (hb : Commute A B) (hc : Commute A C) : Commute B C := by
  obtain ⟨y,b,rfl⟩ := split h2 B
  obtain ⟨z,c,rfl⟩ := split h2 C
  obtain ⟨x,-,hx⟩ := central h2 h
  obtain ⟨m,rfl⟩ := hx y (by simpa using hb.sub_right ((Commute.one_right A).smul_right b))
  obtain ⟨n,rfl⟩ := hx z (by simpa using hc.sub_right ((Commute.one_right A).smul_right c))
  refine Commute.add_left ?_ ((Commute.one_left _).smul_left _)
  refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
  exact ((Commute.refl x.val).smul_left m).smul_right n

variable {T : Type*}

lemma central_le (h : ¬ A.IsScalar) (f : T → sl p) (hi : Injective f)
    (c : ∀ t, Commute A (f t).val) : Nat.card T ≤ p.val := by
  obtain ⟨x,-,hx⟩ := central h2 h
  choose g hg using fun t => hx _ (c t)
  exact (Nat.card_le_card_of_injective g (fun a b e => hi (by rw [hg a,hg b,e]))).trans
    (cyclic_mod p).card.le

end Ad

variable {p : Primes} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : GRep G (ZMod p))

omit [IsTopologicalGroup G] in
lemma act_trace (g : G) (x : sl p) :
    (r g * x.val * r (g⁻¹)).trace = 0 := by
  rw [Matrix.trace_mul_comm,← mul_assoc,← map_mul, inv_mul_cancel,map_one,one_mul,Ad.trace]

/-- Adjoint representation on traceless matrices. -/
abbrev ad : CRep ℤ G :=
  intRep (fun g (x : sl p) => ⟨r g * x.val * r (g⁻¹), act_trace r g x⟩)
    (fun x => Subtype.ext (by simp))
    (fun g h x => Subtype.ext (by simp [mul_assoc]))
    (fun g x y => Subtype.ext (by simp [mul_add,add_mul]))
    (fun x => by fun_prop)

namespace Ad

lemma val_ρ (g : G) (x : sl p) :
    ((ad r).ρ g x).val = r g * x.val * r (g⁻¹) := rfl

lemma vals_ρ (g : G) (x : sl p) :
    ((ad r).ρ g x).val * r g = r g * x.val := by
  rw [val_ρ,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

lemma fixed (g : G) (x : sl p) : (ad r).ρ g x = x ↔ Commute (r g) x.val := by
  constructor
  · intro h
    simpa only [h,Commute,SemiconjBy] using (vals_ρ r g x).symm
  · intro h
    exact Subtype.ext (by rw [val_ρ,h.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one])

lemma pair_move (g : G) (x y : sl p) :
    pair ((ad r).ρ g x) y = pair x ((ad r).ρ (g⁻¹) y) := by
  change (((ad r).ρ g x).val * y.val).trace = (x.val * ((ad r).ρ _ y).val).trace
  rw [val_ρ,val_ρ,inv_inv,mul_assoc,mul_assoc,Matrix.trace_mul_comm]
  simp [mul_assoc]

lemma pair_smul (a : ZMod p) (x y : sl p) : pair (a • x) y = a * pair x y := by
  simp [pair,test]

section

variable {q : Primes} {r : GRep (Gq q) (ZMod p)} (h2 : (2 : ZMod p) ≠ 0)
    (hc : r.Cyclo p)

def Exceptional (r : GRep G (ZMod p)) (x : sl p) : Prop :=
  ∀ g, (r g).det • (r g * x.val) = x.val * r g

include h2 hc

lemma exceptional {x : sl p} (hx : pair x ∈ recip p (ad r) (ZMod p)) :
    Exceptional r x := by
  intro g
  suffices h : (r g).det • (show sl p from (ad r).ρ g x) = x by
    rw [← vals_ρ r g x, ← smul_mul_assoc, ← Submodule.coe_smul_of_tower, h]
  apply (pair_bij h2).injective
  ext y
  rw [pair_smul,pair_move,hc,← Algebra.smul_def]
  refine (hx g _).symm.trans ?_
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl

lemma recip_subsingleton (h : ∀ x, Exceptional r x → x = 0) :
    Subsingleton (recip p (ad r) (ZMod p)) := by
  have e : ∀ t : recip p (ad r) (ZMod p), t = 0 := by
    rintro ⟨f,hf⟩
    obtain ⟨x,rfl⟩ := (pair_bij h2).surjective f
    exact Subtype.ext (by simp [h x (exceptional h2 hc hf)])
  exact ⟨fun a b => (e a).trans (e b).symm⟩

end

variable {q : Primes} (r : GRep (Gq q) (ZMod p))

lemma card_z :
    Nat.card (ad r).Z1 =
      p.val ^ (if q=p then 6 else 3) * Nat.card (recip p (ad r) (ZMod p)) :=
  euler_mod _ p killed 3 card

instance : Finite (ad r).Z1 :=
  Nat.finite_of_card_ne_zero (by
    rw [card_z]
    exact mul_ne_zero (pow_ne_zero _ p.2.ne_zero) Nat.card_pos.ne')

lemma smooth (h2 : (2 : ZMod p) ≠ 0) (hc : r.Cyclo p)
    (h : ∀ x, Exceptional r x → x = 0) :
    Nat.card (ad r).Z1 = p.val ^ (if q=p then 6 else 3) := by
  have := recip_subsingleton h2 hc h
  simp [card_z]

end Ad
end BSD.Modular.B

/-!
## Lifted representations and their derivatives
-/

namespace BSD.Modular.B

open Nat (Primes)

open Common

variable {p : Primes} {R S : Type*} [CommRing R] [CommRing S]

def conjugate (u : (Mat R)ˣ) : Mat R →+* Mat R where
  toFun x := u.val * x * u⁻¹.val
  map_one' := by simp
  map_mul' := by intros; simp [mul_assoc]
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,add_mul]

lemma conjugate_apply (u : (Mat R)ˣ) (x) : conjugate u x = u.val * x * u⁻¹.val := rfl

lemma conjugate_trace (u : (Mat R)ˣ) (x) : (conjugate u x).trace = x.trace := by
  rw [conjugate_apply,Matrix.trace_mul_comm]
  simp

lemma conjugate_det (u : (Mat R)ˣ) (x) : (conjugate u x).det = x.det := by
  rw [conjugate_apply,Matrix.det_mul,mul_comm,← Matrix.det_mul]
  simp

abbrev mapUnit [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) :
    (Mat R)ˣ →* (Mat S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

def frame [TopologicalSpace R] [IsTopologicalRing R] (ρ : GRep G R) (u : (Mat R)ˣ) :
    GRep G R where
  __ := (conjugate u).toMonoidHom.comp ρ.toMonoidHom
  continuous_toFun := (continuous_const.mul ρ.continuous).mul continuous_const

section
variable [TopologicalSpace R] [IsTopologicalRing R] (ρ : GRep G R) (u : (Mat R)ˣ) (g : G)

lemma frame_apply : frame ρ u g = conjugate u (ρ g) := rfl

lemma frame_move : frame ρ u g * u.val = u.val * ρ g := by
  simp [frame_apply,conjugate_apply]

@[simp] lemma frame_tr : (frame ρ u).tr g = ρ.tr g := conjugate_trace ..

@[simp] lemma frame_one : frame ρ 1 = ρ := by
  apply DFunLike.ext; intro g; simp [frame_apply,conjugate_apply]

end

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]

lemma map_conjugate (f : R →ₐ[ℤ_[p]] S) (u : (Mat R)ˣ) (x) :
    f.mapMatrix (conjugate u x) = conjugate (mapUnit f u) (f.mapMatrix x) := by
  rw [conjugate_apply,map_mul,map_mul]
  rfl

variable {k : Residue p R}

lemma Residue.Local.unit (hk : k.Local) {x : Mat R} (h : IsUnit (k.mapMatrix x)) :
    IsUnit x := by
  rw [Matrix.isUnit_iff_isUnit_det,← AlgHom.map_det] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (hk h.ne_zero)

namespace Tangent

variable (d : Tangent k)

def mat : Mat R →+ Mat (ZMod p) := d.val.mapMatrix

lemma mat_entry (x : Mat R) (i j : Fin 2) : d.mat x i j = d (x i j) := rfl

lemma mat_mul (x y : Mat R) :
    d.mat (x*y) = d.mat x * k.mapMatrix y + k.mapMatrix x * d.mat y := by
  ext i j
  simp [mat_entry, Matrix.mul_apply, mul]
  exact add_add_add_comm ..

@[simp] lemma mat_one : d.mat 1 = 0 := by simpa using d.mat_mul 1 1

@[simp] lemma mat_natCast (n : ℕ) : d.mat n = 0 := by rw [← nsmul_one,map_nsmul,mat_one,smul_zero]

@[simp] lemma mat_intCast (n : ℤ) : d.mat n = 0 := by rw [← zsmul_one,map_zsmul,mat_one,smul_zero]

lemma mat_det (x : Mat R) : d x.det = (d.mat x * (k.mapMatrix x).adjugate).trace := by
  simp [Matrix.det_fin_two,mul,Matrix.adjugate_fin_two,Matrix.trace_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two,mat_entry]
  ring

lemma mat_trace (x : Mat R) : d x.trace = (d.mat x).trace := by
  simp [Matrix.trace_fin_two,mat_entry]

@[simp] lemma mat_zero_apply (x : Mat R) : (0 : Tangent k).mat x = 0 := by ext; rfl

@[simp] lemma mat_add_apply (e : Tangent k) (x : Mat R) :
    (d+e).mat x = d.mat x + e.mat x := by ext; rfl

def Quiet [TopologicalSpace R] (ρ : GRep G R) : Prop := ∀ g, d.mat (ρ g) = 0

end Tangent

lemma Residue.Local.unitLift (hk : k.Local) (v : (Mat (ZMod p))ˣ) :
    ∃ u : (Mat R)ˣ, mapUnit k u = v ∧ ∀ d : Tangent k, d.mat u.val = 0 := by
  let x : Mat R := .of fun i j => (v.val i j).val
  have e : k.mapMatrix x = v.val := by
    ext i j
    change k (v.val i j).val = _
    rw [map_natCast,ZMod.natCast_zmod_val]
  have h : IsUnit x := hk.unit (by rw [e]; exact v.isUnit)
  refine ⟨h.unit,Units.ext e,fun d => ?_⟩
  ext i j
  exact d.natCast _

variable [TopologicalSpace R]

lemma Tangent.Quiet.of_frame [IsTopologicalRing R]
    {d : Tangent k} {ρ : GRep G R} {u : (Mat R)ˣ}
    (h : d.Quiet (frame ρ u)) (hu : d.mat u.val = 0) : d.Quiet ρ := by
  intro g
  have e := congrArg d.mat (frame_move ρ u g)
  rw [d.mat_mul,d.mat_mul,h,hu,zero_mul,mul_zero,zero_mul,add_zero,zero_add] at e
  exact (u.isUnit.map k.mapMatrix).mul_right_eq_zero.mp e.symm

variable {K : Type} [Field K]

/-- A lift with cyclotomic determinant. -/
structure Lift (k : Residue p R) (r : GRep (GalAbs K) (ZMod p)) (ρ : GRep (GalAbs K) R) :
    Prop where
  cyclo : ρ.Cyclo p
  red (g) : k.mapMatrix (ρ g) = r g

namespace Lift

variable {r : GRep (GalAbs K) (ZMod p)} {ρ : GRep (GalAbs K) R}
    (h : Lift k r ρ)

include h

lemma entry (g) (i j : Fin 2) : k (ρ g i j) = r g i j := by rw [← h.red]; rfl

lemma tr (g) : k (ρ.tr g) = r.tr g := by
  simp [GRep.tr,Matrix.trace_fin_two,h.entry]

lemma residual : r.Cyclo p := by
  intro g; rw [← h.red,← AlgHom.map_det,h.cyclo,AlgHom.commutes]

lemma reframe [IsTopologicalRing R] (u : (Mat R)ˣ) :
    Lift k (frame r (mapUnit k u)) (frame ρ u) where
  cyclo g := (conjugate_det ..).trans (h.cyclo g)
  red g := by rw [frame_apply, map_conjugate,h.red]; rfl

omit h in
lemma localize {r : GRep Gℚ (ZMod p)} {ρ : GRep Gℚ R} (h : Lift k r ρ) (q : Primes) :
    Lift k (r.loc q) (ρ.loc q) :=
  ⟨h.cyclo.loc _,fun _ => h.red _⟩

variable (d : Tangent k)

lemma trace_zero (g) : (d.mat (ρ g) * r (g⁻¹)).trace = 0 := by
  have e := d.mat_det (ρ g)
  have adj : (r g).adjugate = (r g).det • r (g⁻¹) := by
    simpa [mul_assoc,← map_mul] using
      congrArg (· * r (g⁻¹)) (Matrix.adjugate_mul (r g))
  rw [h.cyclo,d.algebraMap_eq,h.red,adj,mul_smul_comm,Matrix.trace_smul] at e
  have u : IsUnit (r g).det := (Matrix.isUnit_iff_isUnit_det _).mp (Group.isUnit g |>.map r)
  exact u.mul_right_eq_zero.mp e.symm

variable [T2Space R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]

def cocycle : (ad r).Z1 :=
  CRep.Z1.mk (fun g => ⟨d.mat (ρ g) * r (g⁻¹), h.trace_zero d g⟩)
    (((ρ.continuous.matrix_map d.continuous).mul (r.continuous.comp continuous_inv)).subtype_mk _)
    (fun g g' => Subtype.ext (by
      change d.mat _ * _ = d.mat _ * _ + r _ * (d.mat _ * _) * _
      rw [map_mul,d.mat_mul,h.red,h.red,mul_inv_rev,map_mul,add_mul]
      congr 1
      · rw [mul_assoc,← mul_assoc (r g'),← map_mul,mul_inv_cancel,map_one,one_mul]
      · simp only [mul_assoc]))

def diff : Tangent k →+ (ad r).Z1 where
  toFun z := h.cocycle z
  map_zero' := CRep.Z1.ext fun _ => Subtype.ext (by simp [cocycle])
  map_add' _ _ := CRep.Z1.ext fun _ => Subtype.ext (by simp [cocycle,add_mul])

lemma diff_val (g) : (h.diff d g).val = d.mat (ρ g) * r (g⁻¹) := rfl

lemma diff_mat (g) : d.mat (ρ g) = (h.diff d g).val * r g := by
  rw [diff_val,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

lemma diff_trace (g) : d (ρ.tr g) = Ad.test (r g) (h.diff d g) := by
  rw [GRep.tr,d.mat_trace,h.diff_mat,Matrix.trace_mul_comm]
  rfl

lemma quiet (hz : h.diff d = 0) : d.Quiet ρ := by
  intro g
  rw [h.diff_mat,hz]
  simp

lemma quiet_of_unram_at {g} (he : ρ g = 1) : h.diff d g = 0 :=
  Subtype.ext (by rw [diff_val,he,d.mat_one,zero_mul];rfl)

/-- If the derivative image is small, a short list of variables detects it. -/
lemma probes [Finite (ad r).Z1] {n : ℕ} (bd : Nat.card h.diff.range ≤ p.val^n) :
    ∃ x : Fin n → R, (∀ i, x i ∈ k.ker) ∧
      ∀ d : Tangent k, (∀ i, d (x i) = 0) → d.Quiet ρ := by
  let f (x : GalAbs K × Fin 2 × Fin 2) : h.diff.range →+ ZMod p :=
    { toFun := fun z => ((z.val x.1).val * r x.1) x.2.1 x.2.2
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  have pd z (hz : ∀ x, f x z = 0) : z = 0 :=
    Subtype.ext (CRep.Z1.ext fun g => Subtype.ext
      (((Group.isUnit g).map r).mul_left_eq_zero.mp (Matrix.ext fun i j => hz (g,i,j))))
  obtain ⟨x,hx⟩ := cut (· = (0 : h.diff.range)) rfl (fun _ => f) (fun _ => pd) bd
  refine ⟨fun i => k.center (ρ (x i).1 (x i).2.1 (x i).2.2),
    fun _ => k.center_mem _, fun d hd => h.quiet d ?_⟩
  refine congrArg Subtype.val (hx ⟨_,d,rfl⟩ (fun i => ?_))
  specialize hd i
  rw [Tangent.center, ← Tangent.mat_entry, h.diff_mat] at hd
  exact hd

end Lift
end BSD.Modular.B

end OAI.NumberTheory.BirchSwinnertonDyer
