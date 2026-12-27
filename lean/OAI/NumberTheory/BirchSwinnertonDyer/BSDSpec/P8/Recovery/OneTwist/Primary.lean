module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Track
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Primary elements and spread of eigenvalues
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open Filter Topology
open BSD BSD.Common Abelian

variable {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
  {ℓ : Nat.Primes}

def Primary (ℓ : Nat.Primes) (g : H) : Prop :=
  Tendsto (fun n : ℕ => g ^ (ℓ.val ^ n)) atTop (𝓝 1)

namespace Primary

lemma map (f : H →* D) (h : Continuous f) {g} (a : Primary ℓ g) : Primary ℓ (f g) := by
  simpa [Function.comp_def, Primary] using (h.tendsto 1).comp a

lemma reflection [CompactSpace H] [T2Space D] (f : H →* D)
    (h : Continuous f) (i : Injective f) {g} (a : Primary ℓ (f g)) : Primary ℓ g := by
  apply (h.isClosedEmbedding i).isEmbedding.tendsto_nhds_iff.mpr
  simpa [Function.comp_def, Primary] using a

def Keeps (ℓ : Nat.Primes) (g x : H) : Prop :=
  ∀ s : Set H, IsClosed s → (∀ n : ℕ, n ≡ 1 [MOD ℓ.val] → g ^ n ∈ s) → x ∈ s

theorem isolate [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (ℓ : Nat.Primes) (g : H) : ∃ x, Keeps ℓ g x ∧ Primary ℓ x := by
  let J := {m : ℕ // ℓ.val.Coprime m}
  let u : J := ⟨1, Nat.coprime_one_right _⟩
  have : Nonempty J := ⟨u⟩
  let f (m : J) := closure {x | ∃ n, n ≡ 1 [MOD ℓ.val] ∧ m.val ∣ n ∧ x = g ^ n}
  have fm {m k : J} (d : m.val ∣ k.val) : f k ⊆ f m :=
    closure_mono (by rintro _ ⟨n,h,v,rfl⟩; exact ⟨n,h,d.trans v,rfl⟩)
  have ne : (⋂ m, f m).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed f ?_ ?_
      (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
    · intro m k
      exact ⟨⟨_, m.property.mul_right k.property⟩,
        fm (dvd_mul_right _ _), fm (dvd_mul_left _ _)⟩
    · intro m
      obtain ⟨n,h,v⟩ := Nat.chineseRemainder m.property 1 0
      exact ⟨g ^ n, subset_closure ⟨n,h,Nat.modEq_zero_iff_dvd.mp v,rfl⟩⟩
  obtain ⟨x,hx⟩ := ne

  rw [Set.mem_iInter] at hx
  refine ⟨x, fun s hs h => closure_minimal ?_ hs (hx u), ?_⟩
  · rintro _ ⟨n,v,_,rfl⟩
    exact h n v
  rw [Primary, tendsto_nhds]
  intro s hs h
  obtain ⟨U,le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h
  have nz : U.toSubgroup.index ≠ 0 := U.finiteIndex_of_finite_quotient.1
  obtain ⟨b,m,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz _ ℓ.prop.ne_one
  filter_upwards [eventually_ge_atTop b] with n hn
  apply le
  exact closure_minimal (by
    rintro _ ⟨d,_,hd,rfl⟩
    change (g ^ d) ^ (ℓ.val ^ n) ∈ U
    have dvd : U.toSubgroup.index ∣ d * (ℓ.val ^ n) :=
      by rw [e,mul_comm _ m]; exact mul_dvd_mul hd (pow_dvd_pow _ hn)
    obtain ⟨k,hk⟩ := dvd
    rw [← pow_mul, hk, pow_mul]
    exact U.pow_mem (U.pow_index_mem g) k)
    (U.isClosed.preimage (continuous_id'.pow (ℓ.val ^ n)))
    (hx ⟨m,ℓ.prop.coprime_iff_not_dvd.mpr nd⟩)

lemma Keeps.wt [IsTopologicalGroup H] {g x : H} (k : Keeps ℓ g x)
    (χ : H →* ℂ) (o : IsOpen (SetLike.coe χ.ker)) (p : χ g ^ ℓ.val = 1) :
    χ x = χ g := by
  have : g⁻¹ * x ∈ χ.ker := by
    let U : OpenSubgroup H := ⟨χ.ker,o⟩
    apply k _ (U.isClosed.preimage (continuous_const.mul continuous_id'))
    intro n hn
    change χ (g⁻¹ * g ^ n) = 1
    rw [map_mul, map_pow, pow_eq_pow_mod n p, hn, ← pow_eq_pow_mod 1 p, pow_one,
      ← map_mul, inv_mul_cancel, map_one]
  calc
    χ x = χ (g * (g⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = χ g := by rw [map_mul, show χ (g⁻¹ * x) = 1 from this, mul_one]

end Primary

section
variable {q : Nat.Primes}
  {U : Type} [AddCommGroup U] [_root_.Finite (ntors U q.val)]

lemma Primary.tate (ne : ℓ ≠ q) (ρ : Representation ℤ H U)
    (cont : ∀ x, ∀ᶠ g in 𝓝 (1 : H), ρ g x = x)
    {g : H} (t : Primary ℓ g) :
    ∃ k : ℕ, Tate.rep (p := q) ρ (g ^ (ℓ.val ^ k)) = 1 := by
  have kill : ∀ᶠ k : ℕ in atTop, ∀ x : ntors U q.val, ρ (g ^ (ℓ.val ^ k)) x.val = x.val :=
    eventually_all.mpr fun x => (show Tendsto _ _ _ from t).eventually (cont x.val)
  obtain ⟨k,h⟩ := kill.exists
  let y := g ^ (ℓ.val ^ k)
  refine ⟨k, LinearMap.ext fun v => Tate.ext fun n => ?_⟩
  change ρ y (v n) = v n
  induction n with
  | zero => simp
  | succ n ih =>
    let b := ρ y (v (n+1)) - v (n+1)
    have qb : q.val • b = 0 := by
      rw [show b = _ from rfl, smul_sub, ← map_nsmul, v.step, ih, sub_self]
    have hb : ρ y b = b := h ⟨b,ntors.mem_iff.mpr qb⟩

    have step (m : ℕ) : ρ (y ^ m) (v (n+1)) = m • b + v (n+1) := by
      induction m with
      | zero => simp
      | succ m a =>
        rw [pow_succ', map_mul, End.mul_apply, a, map_add, map_nsmul, hb, succ_nsmul, add_assoc,
          show b + v (n+1) = ρ y (v (n+1)) from sub_add_cancel _ _]
    obtain ⟨m,le,fix⟩ := ((eventually_ge_atTop k).and
      ((show Tendsto _ _ _ from t).eventually (cont (v (n+1))))).exists
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add, pow_mul, step, add_eq_right] at fix
    have co := (Nat.coprime_primes ℓ.prop q.prop).mpr (Subtype.coe_injective.ne ne)
    have : addOrderOf b ∣ 1 := (co.pow_left d).gcd_eq_one ▸ Nat.dvd_gcd
      (addOrderOf_dvd_of_nsmul_eq_zero fix) (addOrderOf_dvd_of_nsmul_eq_zero qb)
    apply sub_eq_zero.mp
    change b = 0
    simpa [Nat.eq_one_of_dvd_one this] using addOrderOf_nsmul_eq_zero b

end

variable {K : Type} [Field K] [CharZero K] {q : Nat.Primes}

lemma Primary.finite (ne : ℓ ≠ q) (A : AV K) [Algebra ℚ_[q] ℂ]
    {g} (t : Primary ℓ g) :
    ∃ n : ℕ, (A.ρVC q g) ^ (ℓ.val ^ n) = 1 := by
  obtain ⟨n,h⟩ : ∃ n : ℕ, A.ρT q (g ^ (ℓ.val ^ n)) = 1 :=
    t.tate ne _ A.gal_eventually_smul
  refine ⟨n,?_⟩
  rw [← map_pow]
  change ((A.ρT q _).baseChange ℚ_[q]).baseChange ℂ = _
  rw [h, LinearMap.baseChange_one, LinearMap.baseChange_one]

lemma eigen_not_one {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : End ℂ V} (h : T ≠ 1) {n : ℕ} (nz : n ≠ 0) (hp : T ^ n = 1) :
    ∃ α ≠ 1, T.HasEigenvalue α ∧ α ^ n = 1 := by
  let R := LinearMap.range (T - 1)
  have : Nontrivial R :=
    Submodule.nontrivial_iff_ne_bot.mpr (by simpa [R,sub_eq_zero, LinearMap.range_eq_bot] using h)
  have inv : ∀ ⦃x⦄, x ∈ R → T x ∈ R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T x,(map_sub T _ _).symm⟩
  obtain ⟨α,e⟩ := End.exists_eigenvalue (T.restrict inv)
  obtain ⟨y,hy,ne⟩ := e.exists_hasEigenvector
  have hy : T y = α • y.val :=
    congrArg Subtype.val (End.mem_eigenspace_iff.mp hy)
  have ne' : y.val ≠ 0 := fun z => ne (Subtype.ext z)
  have E := hasEV (End.mem_eigenspace_iff.mpr hy) ne'
  refine ⟨α, ?_, E, ?_⟩
  · rintro rfl
    rw [one_smul] at hy
    obtain ⟨x,hx⟩ := y.property
    have step (k : ℕ) : (T ^ k) x = (k:ℂ) • y.val + x := by
      induction k with
      | zero => simp
      | succ k a =>
        rw [pow_succ', End.mul_apply, a, map_add, map_smul, hy, Nat.cast_succ,
          add_smul, one_smul, add_assoc, ← hx]
        rw [LinearMap.sub_apply, End.one_apply, sub_add_cancel]

    simpa [hp,ne',nz] using (step n).symm
  · have := E.pow n
    rw [hp] at this
    obtain ⟨x,hx,ne⟩ := this.exists_hasEigenvector
    exact (smul_left_injective ℂ ne) ((End.mem_eigenspace_iff.mp hx).symm.trans (one_smul ℂ x).symm)

open Polynomial in
lemma frob_root [Algebra ℚ_[q] ℂ] {n : ℕ} (hn : ¬ q.val ∣ n)
    (P : Polynomial ℚ_[q]) {α : ℂ} (p : α ^ n = 1) (z : aeval α P = 0) :
    aeval (α ^ q.val) P = 0 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  let i : AlgebraicClosure ℚ_[q] →ₐ[ℚ_[q]] ℂ := IsAlgClosed.lift
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ_[q]) n
  obtain ⟨d,_,e⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one p
  change (i ζ)^d = α at e
  rw [← map_pow] at e
  subst α
  rw [aeval_algHom_apply, map_eq_zero] at z
  rw [← map_pow, aeval_algHom_apply, map_eq_zero]
  let v := ratPlace q
  have : ∃ g : GalAbs ℚ_[q], g ζ = ζ ^ q.val := by
    have k := cycMod_arithFrob v hn
    rw [FPlace.arithFrob, cycMod_loc] at k
    exact ⟨_, (cycMod_unique_nat _ hζ _).mp k⟩
  obtain ⟨g,f⟩ := this
  rw [pow_right_comm, ← f, ← map_pow, aeval_algHom_apply, z, map_zero]

structure Tune (ℓ q : Nat.Primes) : Prop where
  ne : ℓ ≠ q
  prim : IsPrimitiveRoot (q.val : ZMod ℓ) (ℓ.val - 1)

lemma Tune.orbit (s : Tune ℓ q) {α : ℂ} (ne : α ≠ 1) {n : ℕ} (p : α ^ (ℓ.val ^ n) = 1) :
    Injective (fun i : Fin (ℓ.val - 1) => α ^ (q.val ^ i.val)) := by
  have nz : α ≠ 0 := by rintro rfl; simp [zero_pow (pow_ne_zero _ ℓ.prop.ne_zero)] at p
  let x := Units.mk0 α nz
  have dvd : ℓ.val ∣ orderOf x := by
    have d : orderOf x ∣ ℓ.val ^ n := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [x] using p))
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow ℓ.prop).mp d
    rw [e]
    apply dvd_pow_self
    rintro rfl
    have := pow_orderOf_eq_one x
    rw [e, pow_zero, pow_one] at this
    exact ne (congrArg Units.val this)
  intro i j h
  have h' : x ^ (q.val ^ i.val) = x ^ (q.val ^ j.val) :=
    Units.ext (by simpa [x] using h)
  apply Fin.ext
  apply s.prim.pow_inj i.isLt j.isLt
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact (pow_eq_pow_iff_modEq.mp h').of_dvd dvd

lemma Primary.spread (s : Tune ℓ q) (A : AV K) [Algebra ℚ_[q] ℂ]
    {g} (t : Primary ℓ g) : Spread ℓ (A.ρVC q g) := by
  obtain ⟨n,h⟩ := t.finite s.ne A
  intro hn
  obtain ⟨α,ne,ha,p⟩ := eigen_not_one hn (pow_ne_zero _ ℓ.prop.ne_zero) h
  refine ⟨Finset.univ.map ⟨_, s.orbit ne p⟩, by simp, ?_⟩
  intro β hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hb
  change End.HasEigenvalue (A.ρVC q g) (α ^ (q.val ^ i.val))
  induction i.val with
  | zero => simpa using ha
  | succ j ih =>
    rw [pow_succ, pow_mul]
    change End.HasEigenvalue ((A.ρV q g).baseChange ℂ) _ at ih ⊢
    rw [End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
      Polynomial.IsRoot, Polynomial.eval_map] at ih ⊢
    have nd : ¬ q.val ∣ ℓ.val ^ n := fun d =>
      s.ne.symm (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop ℓ.prop).mp (q.prop.dvd_of_dvd_pow d)))
    exact frob_root nd _ (by rw [pow_right_comm, p, one_pow]) ih

lemma Tune.frequently (ℓ : Nat.Primes) : ∃ᶠ q in cofinite, Tune ℓ q := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at ha
  apply frequently_cofinite_iff_infinite.mpr
  intro h
  apply _root_.Nat.infinite_setOfPred_prime_and_eq_mod a.isUnit
  refine (h.image Subtype.val).subset ?_
  rintro q ⟨p,e⟩
  refine ⟨⟨q,p⟩,⟨?_,?_⟩,rfl⟩
  · intro f
    have f' : ℓ.val = q := congrArg Subtype.val f
    rw [← f', ZMod.natCast_self] at e
    exact a.ne_zero e.symm
  · change IsPrimitiveRoot (q : ZMod ℓ) _
    rw [e, ← ha]
    exact ⟨by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one],
      fun m h => orderOf_dvd_of_pow_eq_one (Units.ext h)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
