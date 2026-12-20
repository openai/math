module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Tube
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Finer

/-!
# The tangent fiber of a tube

Mod w the pair tube becomes tangent. We work with the Hausdorffized
quotient so it remains a good test.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Tube

open Depth
variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {X : Probe p π} (Z : Tube X)

def flatIdeal : Ideal X.T :=
  ⨅ n : ℕ, Ideal.span {Z.w,(p:X.T)^n}

abbrev Fiber := X.T ⧸ Z.flatIdeal
abbrev q : X.T →+* Z.Fiber := Ideal.Quotient.mk _

lemma q_surj : Surjective Z.q := Ideal.Quotient.mk_surjective

lemma q_kernel (x : X.T) :
    Z.q x = 0 ↔ ∀ n : ℕ, ∃ a b : X.T, x = Z.w*a + p^n*b := by
  rw [Ideal.Quotient.eq_zero_iff_mem,flatIdeal,Ideal.mem_iInf]
  apply forall_congr'
  intro n
  simp only [Ideal.mem_span_pair]
  simp [mul_comm,eq_comm]

lemma qw : Z.q Z.w = 0 :=
  (Z.q_kernel _).mpr fun _ => ⟨1,0,by simp⟩

lemma q_reflect {x : X.T} {n : ℕ} (h : (p:Z.Fiber)^n ∣ Z.q x) :
    ∃ a b : X.T, x = Z.w*a + p^n*b := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨y,rfl⟩ := Z.q_surj y
  have : Z.q (x-p^n*y) = 0 := by simp [hy]
  obtain ⟨a,b,e⟩ := (Z.q_kernel _).mp this n
  exact ⟨a,b+y,by rw [mul_add, ← add_assoc, ← e]; simp⟩

lemma fiber_good : GoodTest p Z.Fiber := by
  constructor
  · refine X.good.wc.of_surjective _ Z.q_surj ((ModPower.hausdorff_iff p).mpr ?_)
    intro x y h
    obtain ⟨x,rfl⟩ := Z.q_surj x
    obtain ⟨y,rfl⟩ := Z.q_surj y
    rw [← sub_eq_zero, ← map_sub, q_kernel]
    exact fun n => Z.q_reflect (by rw [map_sub]; exact (ModPower.mk_eq_mk ..).mp (h n))
  rw [← isLeftRegular_iff_isRegular]
  intro x y h
  rw [← sub_eq_zero, ← mul_sub] at h
  apply sub_eq_zero.mp
  obtain ⟨x,hx⟩ := Z.q_surj (x-y)
  rw [← hx,q_kernel]
  have hp : Z.q (p*x) = 0 := by rw [map_mul,map_natCast,hx,h]
  intro n
  obtain ⟨a,b,e⟩ := (Z.q_kernel _).mp hp (n+1)
  have : Z.v * X.ρ a = 0 := by simpa [Z.red,X.kill] using congrArg X.ρ e.symm
  obtain ⟨a,rfl⟩ := X.reduction.eq_zero.mp (Z.rreg (this.trans (mul_zero _).symm))
  exact ⟨a,b,X.good.regular.left (e.trans (by ring))⟩

abbrev Special := ModPower p Z.Fiber 1
abbrev res : Z.Fiber →+* Z.Special := ModPower.mk p 1
lemma reduction : Reduction p Z.res := Reduction.mk_modPower ..

def r : X.S →+* Z.Special :=
  X.reduction.lift (Z.res.comp Z.q) Z.reduction.kill

lemma r_ρ (x : X.T) : Z.r (X.ρ x) = Z.res (Z.q x) := X.reduction.lift_π ..
lemma rv : Z.r Z.v = 0 := by rw [← Z.red,r_ρ,qw,map_zero]

lemma res_q {x : X.T} (h : Z.res (Z.q x) = 0) :
    ∃ b : X.T, Z.w ∣ x-p*b := by
  obtain ⟨a,b,e⟩ := Z.q_reflect ((ModPower.mk_eq_zero ..).mp h)
  exact ⟨b,a,by rw [e,pow_one]; simp⟩

abbrev kiss := Pair.tangent Z.q Z.qw
abbrev kissRed := Pair.tangent Z.r Z.rv

lemma goodDual : GoodTest p Z.Fiber[ε] := by
  have : Module.Free Z.Fiber Z.Fiber[ε] := inferInstanceAs (Module.Free Z.Fiber (Z.Fiber × Z.Fiber))
  exact ⟨Z.fiber_good.wc.dualNumber, OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.regular_flat Z.fiber_good.regular _⟩

variable [Fact p.Prime]

def fiberσ : Z.Fiber →+* Z.Fiber :=
  Ideal.Quotient.lift _ (Z.q.comp X.σ) fun x hx => by
    rw [RingHom.comp_apply,q_kernel]
    intro n
    obtain ⟨a,b,e⟩ := (Z.q_kernel _).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hx) n
    exact ⟨_,_,by rw [e,map_add,map_mul,map_mul,Z.sig',mul_assoc,map_pow,map_natCast]⟩

def kissσ : Z.Fiber[ε] →+* Z.Fiber[ε] :=
  (algebraMap _ _).comp (Z.fiberσ.comp (TrivSqZeroExt.fstHom Z.Fiber _ _).toRingHom)

lemma kissσ_eps : Z.kissσ ε = 0 := by simp [kissσ]

lemma kiss_σ (x : Pair Z.w) : Z.kiss (Z.σ x) = Z.kissσ (Z.kiss x) := by
  ext
  · rfl
  · change Z.q (Z.w^(p-1)*X.σ x.im) = 0
    rw [map_mul,map_pow,qw,zero_pow (Nat.sub_pos_of_lt (Fact.out (p:=p.Prime)).one_lt).ne',zero_mul]

lemma kissFrob : FrobLift p Z.kissσ := by
  intro x
  obtain ⟨x,rfl⟩ := Pair.tangent_surj Z.q_surj Z.qw x
  simpa only [map_natCast,map_sub,kiss_σ,map_pow] using map_dvd Z.kiss (Z.frob x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Tube
