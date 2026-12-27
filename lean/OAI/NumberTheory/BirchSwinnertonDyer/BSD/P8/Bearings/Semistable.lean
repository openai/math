module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteCalculation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Semistable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Semistable inertia

The toric part is orthogonal under the Weil pairing to the invariants, by weights.
Under semistability the dimensions add to twice the genus, so the toric part
is the full annihilator. Inertia acts trivially modulo the toric part; hence also
modulo the invariants.

We also record the global determinant character (via good places and density).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Module Function

def Semistable (A : AV ℚ) (q : Nat.Primes) :=
  (A.locAV (ratPlace q)).special.neutral.IsSemiAV

section residue

variable {k : Type} [Field k] [Finite k] (p : Nat.Primes) [NeZero (p.val : k)]

open GS

private lemma toric (T : GS k) [T.IsTorus] :
    finrank ℚ_[p] (T.Vp p) = T.dim ∧
    ∃ n : ℕ, 0 < n ∧ T.ρV p (ffArith k ^ n) =
      ((Nat.card k : ℚ_[p]) ^ n) • (1 : Module.End ℚ_[p] (T.Vp p)) := by
  obtain ⟨d,⟨b⟩⟩ := TorusBasis.nonempty_some T
  obtain ⟨n,hn,h⟩ := b.pow_matrix
  refine ⟨by rw [finrank_eq_card_basis (b.basis p), b.dim], n, hn, ?_⟩
  apply (LinearMap.toMatrix (b.basis p) (b.basis p)).injective
  rw [map_pow, ← LinearMap.toMatrix_pow, ffArith_ρV,
    show NatHom.onVp T.frob p = onVpEnd p T.frob from rfl,
    b.toMatrix_mat, TorusMatrix.rational, ←map_pow, ←map_pow,h,
    ← Nat.cast_pow, map_natCast, map_natCast,map_smul,LinearMap.toMatrix_one,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,nsmul_one]

open Polynomial in
private lemma lang (Y : GS k) [Y.IsSemiAV] {n : ℕ} (hn : 0 < n) :
    Surjective (Y.ρV p (ffArith k ^ n) - 1 : Module.End ℚ_[p] (Y.Vp p)) := by
  obtain ⟨P,d,h,-⟩ := Y.exists_finiteFactor
  have cp : IsCoprime P (X ^ n - 1) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro z
    by_contra! he
    have unit : z ^ n = 1 := by simpa [sub_eq_zero] using he.2
    have one : 1 < (Nat.card k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := k))
    have lt : ‖z‖ < 1 := by
      rcases (h.weight he.1).1 with e|e <;> rw [e] <;> apply inv_lt_one_of_one_lt₀
      · simpa using Real.sqrt_lt_sqrt zero_le_one one
      · exact one
    exact (pow_lt_one₀ (norm_nonneg z) lt hn.ne').ne (by rw [← norm_pow,unit,norm_one])
  have cp' := cp.map (mapRingHom (algebraMap ℚ ℚ_[p]))
  have cp'' : IsCoprime (Y.ffGeo p).charpoly (X ^ n - 1) := by
    rw [h.charpoly]
    simpa using cp'

  obtain ⟨a,b,e⟩ := cp''
  apply_fun aeval (Y.ffGeo p) at e
  rw [map_add,map_mul,LinearMap.aeval_self_charpoly,mul_zero,zero_add,map_mul,
    map_sub,map_pow, aeval_X, map_one] at e
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have fixed : (Y.ffGeo p ^ n) x = x := by
    change Y.ρV p _ x - x = 0 at hx
    nth_rw 1 [← sub_eq_zero.mp hx]
    rw [← Module.End.mul_apply,ffGeo,←map_pow,←map_mul,inv_pow,inv_mul_cancel,map_one]
    rfl
  calc x = (1 : Module.End ℚ_[p] (Y.Vp p)) x := rfl
       _ = 0 := by rw [← e]; simp [fixed]

private lemma piece (Y : GS k) [h : Y.IsSemiAV] :
    ∃ U : Submodule ℚ_[p] (Y.Vp p), finrank ℚ_[p] U + finrank ℚ_[p] (Y.Vp p) = 2*Y.dim ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ U, Y.ρV p (ffArith k ^ n) x = (Nat.card k : ℚ_[p]) ^ n • x := by
  obtain ⟨T,A,i,j,_,e⟩ := h.exists_extension
  obtain ⟨rank,n,hn,pow⟩ := toric p T
  refine ⟨LinearMap.range (i.onVp p), ?_, n, hn, ?_⟩
  · have r := (j.onVp p).finrank_range_add_finrank_ker
    have ri := LinearMap.finrank_range_of_inj (e.injective_onVp p)
    rw [LinearMap.range_eq_top.mpr (e.surjective_onVp p),
      finrank_top, GS.finrank_Vp, (e.exact_onVp p).linearMap_ker_eq] at r
    rw [e.dim, ← r, ri, rank]
    omega
  · rintro _ ⟨x,rfl⟩
    rw [← onVp_intertwines,pow,LinearMap.smul_apply,Module.End.one_apply,map_smul]

end residue

private lemma monodromy {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F) [A.special.neutral.IsSemiAV] (p : Nat.Primes) [NeZero (p.val : LocalRes F)]
    (hp : ‖(p.val : F)‖ = 1) {g} (hg : g ∈ localInertia F) (x) :
    A.ρV p g x - x ∈ inertiaSpace (A.ρV p) (localInertia F) := by
  obtain ⟨b,-,sim⟩ := A.exists_symplectic p
  let r := A.neutralRealization p
  let X := A.special.neutral
  let f := r.map.dualMap ∘ₗ b.toLinearMap
  have fixed y : A.ρV p g (r.map y) = r.map y :=
    (show r.map y ∈ inertiaSpace (A.ρV p) (localInertia F) from
      r.range_eq.le ⟨y,rfl⟩) ⟨g,hg⟩
  have comm (m : ℕ) (y) : A.ρV p (localFrob F ^ m) (r.map y) =
      r.map (X.ρV p (ffArith (LocalRes F) ^ m) y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,ih]
      exact (r.arith _).symm
  obtain ⟨U,rank,n,hn,pow⟩ := piece p X
  have eq : U.map r.map = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun z => ?_
      change b (r.map y) (r.map z) = 0
      obtain ⟨z,rfl⟩ := lang p X hn z
      rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,map_sub,sub_eq_zero]
      have h := sim (localFrob F ^ n) (r.map y) (r.map z)
      rw [comm,comm,pow y hy,map_pow (cyc F p), Units.val_pow_eq_pow_val,
        cyc_localFrob hp,map_pow (algebraMap _ _),
        map_natCast,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
      exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) h
    · have surj : Surjective f :=
        (LinearMap.dualMap_surjective_of_injective r.injective).comp b.surjective
      have d := f.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr surj,finrank_top,Subspace.dual_finrank_eq,
        A.finrank_Vp, ← A.dim_special_neutral] at d
      rw [← (Submodule.equivMapOfInjective r.map r.injective U).finrank_eq]
      exact add_left_cancel (((add_comm ..).trans rank).trans d.symm)
  have : A.ρV p g x - x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    have h := sim g x (r.map y)
    rw [fixed,cyc_localInertia hp hg,Units.val_one,map_one,one_mul] at h
    change b (A.ρV p g x - x) (r.map y) = 0
    rw [map_sub,LinearMap.sub_apply,h,sub_self]
  rw [← eq] at this
  rw [← r.range_eq]
  obtain ⟨y,-,hy⟩ := this
  exact ⟨y,hy⟩

variable {A : AV ℚ} {q p : Nat.Primes}

lemma resNZ (h : p ≠ q) :
    NeZero (p.val : LocalRes (ratPlace q).Completion) := by
  have := (ratPlace q).charP_localRes
  refine ⟨?_⟩
  rw [Ne,CharP.cast_eq_zero_iff _ (ratPlace q).p,Nat.prime_dvd_prime_iff_eq (ratPlace q).p.2 p.2]
  exact fun e => h (Subtype.ext e.symm)

lemma Semistable.mono (h : Semistable A q) (hp : p ≠ q) {g}
    (hg : g ∈ (ratPlace q).inertia) (x) :
    A.ρV p g x - x ∈ inertiaSpace (A.ρV p) (ratPlace q).inertia := by
  let v := ratPlace q
  have n : ‖(p.val : v.Completion)‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := q.val)).mpr
      ((Nat.coprime_primes p.2 q.2).mpr (fun e => hp (Subtype.ext e))).symm
  let e := A.resVp p v.prolong
  have c g y : e (A.ρV p (v.loc g) y) = (A.locAV v).ρV p g (e y) := e.comm _ _
  have := resNZ hp
  unfold Semistable at h
  obtain ⟨g,hg,rfl⟩ := hg
  rintro ⟨_,k,hk,rfl⟩
  change A.ρV p (v.loc k) (A.ρV p (v.loc g) x - x) = A.ρV p (v.loc g) x - x
  apply (show Injective e from e.toLinearEquiv.injective)
  rw [c,map_sub,c]
  exact monodromy (A.locAV v) p n hg (e x) ⟨k,hk⟩

lemma Semistable.monoC (h : Semistable A q) (hp : p ≠ q) [Algebra ℚ_[p] ℂ] {g}
    (hg : g ∈ (ratPlace q).inertia) (x) :
    A.ρVC p g x - x ∈ inertiaSpace (A.ρVC p) (ratPlace q).inertia := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y ix iy => rw [map_add,add_sub_add_comm]; exact add_mem ix iy
  | tmul c x =>
    rw [GS.ρVC_tmul, ← TensorProduct.tmul_sub]
    intro k
    have t : A.ρV p k (A.ρV p g x - x) = A.ρV p g x - x := h.mono hp hg x k
    exact (GS.ρVC_tmul p k.val _ _).trans (by rw [t])

private lemma det_same {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (f : End k X) (g : End k Y) (e : X ≃ₗ[k] Y) (h : ∀ x, e (f x) = g (e x)) :
    LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  exact LinearMap.ext fun y => (h _).trans (congrArg _ (e.apply_symm_apply y))

private lemma good_det (h : A.GoodAt (ratPlace q)) (hp : p ≠ q) :
    LinearMap.det (A.ρV p (ratPlace q).arithFrob) = ((ratPlace q).q : ℚ_[p]) ^ A.dim := by
  have := resNZ hp
  let v := ratPlace q
  let B := A.locAV v
  let r := B.specialRealization p
  have : B.special.IsAV := h.isAV
  have bij : Bijective r.map :=
    ⟨r.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [GS.finrank_Vp, GS.finrank_Vp, B.dim_special])).mp r.injective⟩
  let e := A.resVp p v.prolong
  rw [det_same (A.ρV p (ratPlace q).arithFrob) (B.ρV p (localFrob _)) e.toLinearEquiv (e.comm (localFrob _)),
    ← det_same (B.special.ρV p (ffArith _)) _ (LinearEquiv.ofBijective _ bij) r.arith,
    GS.ffArith_ρV]
  obtain ⟨d⟩ := B.special.nonempty_avWeil
  change LinearMap.det (GS.onVpEnd p B.special.arith) = _
  rw [(d.isRealization_Vp p).det d.toAVDegree,d.deg_arith,map_pow,map_natCast,B.dim_special,
    v.card_localRes,show B.dim=A.dim from A.dim_bc _]

open scoped BSD.ModuleTop in
lemma determinant (A : AV ℚ) (p : Nat.Primes) (g : GalAbs ℚ) :
    LinearMap.det (A.ρV p g) = algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p g).val ^ A.dim := by
  apply Modular.of_frob (P := fun g => LinearMap.det (A.ρV p g) =
    algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p g).val ^ A.dim) _ _ g
  · apply isClosed_eq
    · let b := finBasis ℚ_[p] (A.Vp p)
      simp_rw [← LinearMap.det_toMatrix b]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [LinearMap.toMatrix_apply]
      exact ((b.coord i).continuous_of_finiteDimensional.comp
        (show Continuous (fun g => (A.VpRep p).ρ g (b j)) from
          CRep.continuous_ρ continuous_id continuous_const))
    · exact ((continuous_algebraMap ℤ_[p] ℚ_[p]).comp
        (Units.continuous_val.comp (cyc_continuous ℚ p))).pow _
  · have good : ∀ᶠ q in Filter.cofinite, A.GoodAt (ratPlace q) := A.eventually_goodAt
    filter_upwards [good,Filter.eventually_cofinite_ne p] with q h hp u
    rw [map_mul,map_mul LinearMap.det,mul_comm,←map_mul,←map_mul,inv_mul_cancel_left,
      map_mul (cyc ℚ p),mul_comm (cyc ℚ p _),←map_mul,inv_mul_cancel_left]
    change LinearMap.det (A.ρV p (ratPlace q).arithFrob) =
      algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p (ratPlace q).arithFrob).val ^ A.dim
    rw [good_det h hp.symm,cyc_arithFrob _ hp,map_natCast]

lemma determinant_geo (A : AV ℚ) {q p : Nat.Primes} [Algebra ℚ_[p] ℂ] (h : p ≠ q) :
    LinearMap.det (A.ρVC p (ratPlace q).arithFrob⁻¹) = ((q.val : ℂ) ^ A.dim)⁻¹ := by
  change LinearMap.det ((A.ρV p (ratPlace q).arithFrob⁻¹).baseChange ℂ) = _
  rw [LinearMap.det_baseChange]
  have ht : LinearMap.det (A.ρV p (ratPlace q).arithFrob) = (q.val : ℚ_[p]) ^ A.dim := by
    rw [determinant,cyc_arithFrob _ h.symm,map_natCast]
    rfl
  apply eq_inv_of_mul_eq_one_left
  rw [← map_natCast (algebraMap ℚ_[p] ℂ), ←map_pow,←ht,←map_mul,←map_mul,←map_mul,
    inv_mul_cancel,map_one,map_one,map_one]

open scoped LocalNorm in
lemma small_square {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F) (p : Nat.Primes) [NeZero (p.val : LocalRes F)] (hp : ‖(p.val : F)‖ = 1) :
    ∃ S : Subgroup (localInertia F), IsOpen (S : Set (localInertia F)) ∧
      ∀ a ∈ S, ∀ b ∈ S, (A.ρV p a - 1) * (A.ρV p b - 1) = 0 := by
  let : NontriviallyNormedField (AlgebraicClosure F) := .mk (by
    obtain ⟨x,hx⟩ := NormedField.exists_lt_norm F 1
    exact ⟨algebraMap _ _ x,by rwa [norm_algebraMap']⟩)
  obtain ⟨E,_,_,_⟩ := A.potential_semistable (AlgebraicClosure F)
  have := AV.LocalAVImpl.residue_ne p (NeZero.ne (p.val : LocalRes F)) E
  have pn : ‖(p.val : E)‖ = 1 := by
    rw [← map_natCast (algebraMap F E)]
    exact (norm_algebraMap' E _).trans hp
  let i := GalAbs.lift F E
  refine ⟨(GalAbs.restrict i).range.subgroupOf _, ?_, ?_⟩
  · exact (GalAbs.isOpen_range_restrict i).preimage continuous_subtype_val
  · let B := A.bc (algebraMap F E)
    let e := A.resVp p i
    have c g x : e (A.ρV p ((GalAbs.restrict i) g) x) = B.ρV p g (e x) := e.comm _ _
    rintro ⟨g,hg⟩ ⟨a,rfl⟩ ⟨h,hh⟩ ⟨b,rfl⟩
    refine LinearMap.ext fun x => (show Injective e from e.toLinearEquiv.injective) ?_
    rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      LinearMap.zero_apply,map_zero]
    erw [c a]
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub]
    erw [c b]
    exact sub_eq_zero.mpr (monodromy B p pn ((restrict_mem_localInertia i b).mp hh)
      (e x) ⟨a,(restrict_mem_localInertia i a).mp hg⟩)

lemma potential_square (h : p ≠ q) :
    ∃ S : Subgroup (localInertia (ratPlace q).Completion),
      IsOpen (S : Set (localInertia (ratPlace q).Completion)) ∧
      ∀ a ∈ S, ∀ b ∈ S,
        (A.ρV p ((ratPlace q).loc a) - 1) * (A.ρV p ((ratPlace q).loc b) - 1) = 0 := by
  let v := ratPlace q
  have n : ‖(p.val : v.Completion)‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := q.val)).mpr
      ((Nat.coprime_primes p.2 q.2).mpr (fun e => h (Subtype.ext e))).symm
  have := resNZ h
  obtain ⟨S,s,t⟩ := small_square (A.locAV v) p n
  let e := A.resVp p v.prolong
  have c g y : e (A.ρV p ((ratPlace q).loc g) y) = (A.locAV v).ρV p g (e y) := e.comm _ _
  refine ⟨S,s,fun a ha b hb => LinearMap.ext fun x =>
    (show Injective e from e.toLinearEquiv.injective) ?_⟩
  rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    LinearMap.zero_apply,map_zero,c,LinearMap.sub_apply,Module.End.one_apply,map_sub,c]
  exact DFunLike.congr_fun (t a ha b hb) (e x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings
