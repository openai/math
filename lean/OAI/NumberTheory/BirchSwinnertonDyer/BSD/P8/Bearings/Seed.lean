module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MonodromyImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous

/-!
# Monodromy seed

Obtain a tame logarithm t and square-zero N giving inertia as 1+tN on an open
subgroup. When N = 0 it doesn't matter what t is and we allow 0.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

open Common Module

attribute [local instance] padicComplex acAlg

abbrev DGroup (p : Nat.Primes) := GalAbs (ratPlace p).Completion
abbrev IGroup (p : Nat.Primes) : Subgroup (DGroup p) := localInertia _
abbrev tau (A : AV ℚ) (p : Nat.Primes) :=
  (rep A p).comp (ratPlace p).loc.toMonoidHom

structure Seed (A : AV ℚ) (p : Nat.Primes) where
  N : Module.End ℂ (V A p)
  sq : N * N = 0
  t : IGroup p → ℚ_[ell p]
  additive (g h) : t (g*h) = t g + t h
  continuous : Continuous t
  wild (g) : g.val ∈ localWild (ratPlace p).Completion → t g = 0
  detects : (∀ g, t g = 0) → N = 0
  opens : ∃ S : Subgroup (IGroup p), IsOpen (S : Set (IGroup p)) ∧
    ∀ g ∈ S, tau A p g = 1 + (algebraMap ℚ_[ell p] ℂ (t g)) • N

private lemma cofinal {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (S : Subgroup (localInertia F)) (s : IsOpen (S : Set (localInertia F))) :
    ∃ m : ℕ, 0 < m ∧ ∀ g, g ^ m ∈ S := by
  have : CompactSpace (localInertia F) :=
    isCompact_iff_compactSpace.mp (isClosed_localInertia F).isCompact
  have : S.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr
    (S.quotient_finite_of_isOpen s)
  exact ⟨_,show 0 < S.normalCore.index from Nat.card_pos,fun g => S.normalCore_le (S.normalCore.pow_index_mem g)⟩

private lemma expanded {R : Type} [Ring R] (x : R) (h : (x-1)*(x-1) = 0) (n : ℕ) :
    x^n - 1 = n • (x-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    have t : (x-1)*x = x-1 := by rwa [mul_sub,mul_one,sub_eq_zero] at h
    rw [sub_eq_iff_eq_add.mp ih,add_mul,smul_mul_assoc,t,one_mul]; abel

section
variable {F : Type} [NontriviallyNormedField F] [LocalFld F] {ℓ : Nat.Primes}
local notation "I" => localInertia F

private lemma line (W : CRep ℚ_[ℓ] (GalAbs F))
    [FiniteDimensional ℚ_[ℓ] W] [T2Space W] [ContinuousSMul ℚ_[ℓ] W]
    (D : I → End ℚ_[ℓ] W)
    (add : ∀ g h, D (g*h) = D g + D h)
    (cont : ∀ x, Continuous (fun g => D g x))
    (wild : ∀ g, g.val ∈ localWild F → D g = 0) :
    ∃ t : I → ℚ_[ℓ], ∃ τ : I,
      Continuous t ∧ (∀ g h, t (g*h) = t g + t h) ∧
      (∀ g : I, g.val ∈ localWild F → t g = 0) ∧
      ∀ g, D g = t g • D τ := by
  obtain ⟨a,ha,gen⟩ := exists_tame_generator I le_rfl (isClosed_localInertia _)
  let τ : I := ⟨a,ha⟩
  obtain ⟨x,f,h⟩ : ∃ x : W, ∃ f : Dual ℚ_[ℓ] W,
      D τ = f (D τ x) • D τ := by
    by_cases he : ∀ x, D τ x = 0
    · exact ⟨0,0, by rw [show D τ = 0 from LinearMap.ext he,smul_zero]⟩
    obtain ⟨x,hx⟩ := not_forall.mp he
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℚ_[ℓ] hx
    exact ⟨x,f,by rw [hf,one_smul]⟩
  refine ⟨_,τ,f.continuous_of_finiteDimensional.comp (cont x), fun g k => ?_,fun g hg => ?_,?_⟩
  · simp [add]
  · simp [wild g hg]
  intro g
  refine LinearMap.ext fun y => ?_
  let err : I →* Multiplicative W := MonoidHom.mk'
    (fun g => .ofAdd (D g y - f (D g x) • D τ y)) (fun g k => by
      rw [add,LinearMap.add_apply,LinearMap.add_apply,map_add,add_smul,add_sub_add_comm]
      rfl)
  have mem r : r ∈ err.ker ↔ D r y = f (D r x) • D τ y :=
    (sub_eq_zero (G := W))
  have k : IsClosed (err.ker : Set I) :=
    show IsClosed {r | D r y - f (D r x) • D τ y = 0} from
    isClosed_eq ((cont y).sub ((f.continuous_of_finiteDimensional.comp (cont x)).smul continuous_const))
      continuous_const
  have ha' : τ ∈ err.ker := (mem τ).mpr (DFunLike.congr_fun h y)
  obtain ⟨b,hb,e⟩ := gen (err.ker.map (localInertia F).subtype)
    ((isClosed_localInertia F).isClosedEmbedding_subtypeVal.isClosedMap _ k)
    ⟨_,ha',rfl⟩ (fun a ha => ⟨⟨a,ha.1⟩,(mem _).mpr (by simp [wild ⟨a,ha.1⟩ ha.2]),rfl⟩) g.property
  obtain rfl : b = g := Subtype.ext e
  exact (mem _).mp hb

private lemma logarithm (W : CRep ℚ_[ℓ] (GalAbs F))
    [FiniteDimensional ℚ_[ℓ] W] [T2Space W] [ContinuousSMul ℚ_[ℓ] W]
    (l : (ℓ.val : LocalRes F) ≠ 0)
    (S : Subgroup I) (op : IsOpen (S : Set I))
    (h : ∀ a ∈ S, ∀ b ∈ S, (W.ρ a - 1)*(W.ρ b - 1) = 0) :
    ∃ N : End ℚ_[ℓ] W, ∃ t : I → ℚ_[ℓ], N * N = 0 ∧
      Continuous t ∧ (∀ g k, t (g*k) = t g + t k) ∧
      (∀ g : I, g.val ∈ localWild F → t g = 0) ∧
      ((∀ g, t g = 0) → N = 0) ∧ (∀ g ∈ S, W.ρ g = 1 + t g • N) := by
  obtain ⟨m,mp,pow⟩ := cofinal S op
  let q : I →* (GalAbs F ⧸ localWild F) :=
    (QuotientGroup.mk' _).comp (localInertia F).subtype
  have tame : ∀ g ∈ S, g.val ∈ localWild F → W.ρ g = 1 :=
    fun g hg hw => wild_nil W l _ hw ⟨2, by rw [sq,h g hg g hg]⟩
  let D (g : I) := W.ρ (g^m : I) - 1
  have add g k : D (g*k) = D g + D k := by
    have comm : Commute (q g) (q k) := by
      unfold Commute SemiconjBy
      rw [← map_mul, ← map_mul]
      exact QuotientGroup.eq.mpr (commute_mod_wild g.property k.property)
    have eq : q ((g*k)^m) = q (g^m*k^m) := by simp [comm.mul_pow]
    have e : W.ρ ((g*k)^m : I) = W.ρ (g^m*k^m : I) :=
      Eq.symm (W.ρ.eq_iff.mpr (tame _ (S.mul_mem (S.inv_mem (pow (g*k))) (S.mul_mem (pow g) (pow k)))
        (QuotientGroup.eq.mp eq)))
    have z := h _ (pow g) _ (pow k)
    rw [mul_sub,mul_one,sub_mul,one_mul,sub_eq_zero,sub_eq_iff_eq_add] at z
    unfold D
    rw [e,Subgroup.coe_mul,map_mul,z]
    abel
  have c x : Continuous (fun g => D g x) :=
    (CRep.continuous_ρ (continuous_subtype_val.comp (continuous_id.pow m))
      continuous_const).sub continuous_const
  obtain ⟨t,τ,tc,ta,tw,lin⟩ := line W D add c (fun g hg =>
    sub_eq_zero.mpr (tame _ (pow g) ((localWild F).pow_mem hg m)))
  refine ⟨(m : ℚ_[ℓ])⁻¹ • D τ, t, ?_,tc,ta,tw, fun tv => ?_, fun g hg => ?_⟩
  · have z : D τ * D τ = 0 := h _ (pow τ) _ (pow τ)
    rw [smul_mul_assoc, mul_smul_comm,z,smul_zero,smul_zero]
  · rw [lin τ,tv,zero_smul,smul_zero]
  · rw [smul_comm,←lin,←sub_eq_iff_eq_add',eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr mp.ne')]
    unfold D
    rw [Subgroup.coe_pow,map_pow,expanded _ (h g hg g hg),Nat.cast_smul_eq_nsmul]

end

lemma seed_exists (A : AV ℚ) (p : Nat.Primes) : Nonempty (Seed A p) := by
  let W := (A.VpRep (ell p)).res (ratPlace p).loc
  have l : ell p ≠ p := auxPrime_ne (ratPlace p)
  obtain ⟨S,op,h⟩ := potential_square (A := A) l
  obtain ⟨N,t,s,c,a,w,d,f⟩ := logarithm W (resNZ l).out S op h
  let b := Module.End.baseChangeHom ℚ_[ell p] ℂ W
  refine ⟨⟨b N, ?_, t, a,c,w, fun e => ?_, S, op, fun g hg => ?_⟩⟩
  · show b N * b N = 0
    rw [← map_mul,s,map_zero]
  · rw [d e,map_zero]
  · show b (W.ρ g) = 1 + _ • b N
    rw [f g hg,map_add,map_one,map_smul,algebraMap_smul]

variable {A : AV ℚ} {p : Nat.Primes}

/-- Conjugating by arithmetic Frobenius. -/
abbrev fi (p : Nat.Primes) : MulAut (IGroup p) :=
  MulAut.conjNormal (localFrob (ratPlace p).Completion)

namespace Seed
variable (s : Seed A p)

def z : IGroup p →* Multiplicative ℂ :=
  MonoidHom.mk'
    (fun g => .ofAdd (algebraMap ℚ_[ell p] ℂ (s.t g)))
    (fun g h => by rw [s.additive,map_add];rfl)

abbrev T (g) := (s.z g).toAdd

lemma sees (h : ∀ g, s.T g = 0) : s.N = 0 :=
  s.detects (fun g => (map_eq_zero _).mp
    (show algebraMap ℚ_[ell p] ℂ (s.t g) = 0 from h g))

lemma calm (g) (h : g.val ∈ localWild _) : s.T g = 0 := by
  change algebraMap ℚ_[ell p] ℂ (s.t g) = 0
  rw [s.wild g h,map_zero]

lemma add (g h) : s.T (g*h) = s.T g + s.T h :=
  congrArg Multiplicative.toAdd (map_mul ..)

lemma scale (g) : s.T (fi p g) = p.val • s.T g := by
  have hw : (g^p.val)⁻¹ * fi p g ∈ (localWild _).subgroupOf (IGroup p) := by
    have e := frob_mul_mod_wild g.property
    rw [(ratPlace p).card_localRes] at e
    exact e
  exact congrArg Multiplicative.toAdd <|
    (s.z.eq_iff.mpr (s.calm _ hw)).trans (map_pow ..)

lemma power : ∃ m : ℕ, 0 < m ∧ ∀ g : IGroup p,
    tau A p (g^m : IGroup p) = 1 + (m • s.T g) • s.N := by
  obtain ⟨S,h,f⟩ := s.opens
  obtain ⟨m,hm,e⟩ := cofinal S h
  refine ⟨m,hm,fun g => ?_⟩
  have z : s.T (g^m) = m • s.T g :=
    congrArg Multiplicative.toAdd (map_pow ..)
  rw [← z]
  exact f _ (e g)

private lemma covariance (f : DGroup p) (c : ℂ)
    (hc : ∀ g, s.T (MulAut.conjNormal f g) = c * s.T g) :
    tau A p f * s.N = c • (s.N * tau A p f) := by
  by_cases hz : ∀ g, s.T g = 0
  · rw [s.sees hz,mul_zero,zero_mul,smul_zero]
  obtain ⟨g,hg⟩ := not_forall.mp hz
  obtain ⟨m,hm,h⟩ := s.power
  have t := map_mul (tau A p) ((MulAut.conjNormal f g)^m : IGroup p).val f
  rw [h,hc,mul_comm c, ←smul_mul_assoc, ← map_pow,
    MulAut.conjNormal_apply,inv_mul_cancel_right,map_mul,h] at t
  rw [mul_add,mul_one,add_mul,one_mul,add_right_inj,
    mul_smul_comm,smul_mul_assoc,mul_smul] at t
  exact smul_right_injective _ (smul_ne_zero hm.ne' hg) t

lemma comm (g : IGroup p) : Commute (tau A p g) s.N := by
  rw [Commute,SemiconjBy,s.covariance _ 1 _,one_smul]
  intro h
  rw [one_mul]
  exact congrArg Multiplicative.toAdd
    (show s.z (g*h*g⁻¹) = s.z h by simp [mul_comm _ (s.z h)])

lemma fn : s.N * fro A p = (p.val : ℂ) • (fro A p * s.N) := by
  have h := s.covariance (localFrob _) p.val (fun g =>
    (s.scale g).trans (nsmul_eq_mul ..))
  let F := tau A p (localFrob (ratPlace p).Completion)⁻¹
  have h' := congrArg (fun x => F * x * F) h
  dsimp only [F] at h'
  rw [← mul_assoc, ←map_mul,inv_mul_cancel,map_one,one_mul,mul_smul_comm,smul_mul_assoc,
    mul_assoc,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one] at h'
  have e : fro A p = F := congrArg (rep A p)
    (map_inv ((ratPlace p).loc) _).symm
  rw [e]
  exact h'

/-- The inertia action of the Weil part, paired with `fro`. -/
def w : Representation ℂ (IGroup p) (V A p) where
  toFun g := tau A p g * (1 - s.T g • s.N)
  map_one' := by
    have z : s.T 1 = 0 := congrArg Multiplicative.toAdd (map_one _)
    simp [z]
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,s.add, ←mul_assoc]
    rw [mul_assoc (tau A p g) (1 - _), ←
      ((Commute.one_right _).sub_right ((s.comm h).smul_right (s.T g))).eq,
      ← mul_assoc (tau A p g),mul_assoc _ (1 - _)]
    congr 1
    rw [mul_sub,mul_one,sub_mul,one_mul,smul_mul_assoc,mul_smul_comm,s.sq,smul_zero,smul_zero,
      sub_zero,sub_sub,add_smul]

lemma removes (g : IGroup p)
    (h : tau A p g = 1 + s.T g • s.N) : s.w g = 1 := by
  change tau A p g * (1 - s.T g • s.N) = _
  rw [h,mul_sub,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,s.sq,
    smul_zero,smul_zero,add_zero,add_sub_cancel_right]

lemma open_kernel : IsOpen (s.w.ker : Set (IGroup p)) := by
  obtain ⟨S,h,f⟩ := s.opens
  exact S.isOpen_mono (fun g hg => s.removes _ (f g hg)) h

lemma fw (g) : s.w g * fro A p = fro A p * s.w (fi p g) := by
  have z : tau A p g * fro A p = fro A p * tau A p (fi p g) := by
    have e : fro A p = tau A p (localFrob _)⁻¹ :=
      congrArg (rep A p) (map_inv ((ratPlace p).loc) _).symm
    rw [e,←map_mul,←map_mul,fi,MulAut.conjNormal_apply,←mul_assoc,inv_mul_cancel_left]
  unfold w
  change tau A p g * (1 - s.T g • s.N) * fro A p =
    fro A p * (tau A p (fi p g) * (1 - s.T (fi p g) • s.N))
  rw [←mul_assoc (fro A p), ←z,mul_assoc,mul_assoc]
  congr 1
  rw [s.scale,nsmul_eq_mul,mul_comm _ (s.T g),sub_mul,one_mul,smul_mul_assoc,s.fn,mul_sub,
    mul_one,mul_smul_comm,mul_smul]

lemma wn (g) : Commute (s.w g) s.N :=
  (s.comm g).mul_left ((Commute.one_left _).sub_left ((Commute.refl _).smul_left _))

lemma read (g : IGroup p) :
    tau A p g = s.w g * (1 + s.T g • s.N) := by
  change _ = tau A p g * (1 - s.T g • s.N) * _
  rw [mul_assoc,mul_add,mul_one,sub_mul,one_mul,smul_mul_assoc,mul_smul_comm,s.sq,
    smul_zero,smul_zero,sub_zero,sub_add_cancel,mul_one]

lemma read_wild (g : IGroup p) (hg : g.val ∈ localWild _) : s.w g = tau A p g := by
  rw [s.read,s.calm g hg,zero_smul,add_zero,mul_one]

lemma trivial (hp : Plain A p) (g) : s.w g = 1 := by
  apply s.removes
  obtain ⟨m,hm,h⟩ := s.power
  have nil : (tau A p g - 1)*(tau A p g - 1) = 0 := by
    have hg : (ratPlace p).loc g ∈ (ratPlace p).inertia := ⟨g,g.property,rfl⟩
    exact LinearMap.ext fun x => sub_eq_zero.mpr (hp _ hg x ⟨_,hg⟩)
  have t := expanded _ nil m
  rw [←map_pow, ←Subgroup.coe_pow,h,add_sub_cancel_left,smul_assoc] at t
  simp only [← Nat.cast_smul_eq_nsmul ℂ] at t
  exact sub_eq_iff_eq_add'.mp (smul_right_injective _ (Nat.cast_ne_zero.mpr hm.ne') t.symm)

lemma ker_eq : (LinearMap.ker s.N) ⊓ s.w.invariants = inert A p := by
  ext x
  change (s.N x = 0 ∧ ∀ g, s.w g x = x) ↔ _
  constructor
  · rintro ⟨z,k⟩ ⟨_,g,hg,rfl⟩
    change tau A p g x = x
    rw [s.read ⟨g,hg⟩]
    simp [z,k]
  · intro hx
    have i g : tau A p (g : IGroup p) x = x := hx ⟨_,g,g.property,rfl⟩
    have z : s.N x = 0 := by
      by_contra ne
      obtain ⟨m,hm,h⟩ := s.power
      have n : s.N = 0 := s.sees fun g => by
        have j := i (g^m)
        rw [h,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,
          add_eq_left, smul_eq_zero] at j
        exact (smul_eq_zero.mp (j.resolve_right ne)).resolve_left hm.ne'
      exact ne (by rw [n];rfl)
    refine ⟨z,fun g => ?_⟩
    have j := i g
    rw [s.read] at j
    simpa [z] using j

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings
