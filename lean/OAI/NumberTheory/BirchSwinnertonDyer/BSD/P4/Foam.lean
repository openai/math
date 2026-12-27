module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Local determinant rule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Coeff

open Hodge ZWeight
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable (V : Coeff) (p : Nat.Primes) {S : Finset Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "W" => MatRep.V (V.localRep p)
local notation "T" => tangent V p
local notation "C" => Cris (base p) W

def credit (S : Finset Nat.Primes) : ℤ :=
  if p ∈ S then 0 else (V.crys p).valuation

variable {I : Type}

def buoyFee (S : Finset Nat.Primes) (b : I → T) (q : Nat.Primes) : ℤ :=
  if q = p then V.credit p S - weight p (V.raftInc p p) (V.bub p ∘ b)
  else - (alog p (V.raft p q) : ℤ)

lemma thaw_eq_fees (S : Finset Nat.Primes)
    {ι : Type} (z : ι → GalAbs ℚ → V.ι → K) (b : I → T) :
    V.thawIx S p z b =
      V.trim p - weight p (V.boatInc p) z - ∑ q ∈ insert p S, V.buoyFee p S b q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self p S),Finset.erase_insert_eq_erase,
    Finset.sum_congr rfl (f := V.buoyFee p S b) (g := fun q => - (alog p (V.raft p q) : ℤ))
      (fun q hq => _root_.ite_eq_right (Finset.mem_erase.mp hq).1),
    Finset.sum_neg_distrib, buoyFee, _root_.ite_eq_left rfl, credit, thawIx]
  abel

abbrev fixedHyp := NoCrisFixed (base p) W

variable {V p}

def aerate (f : V.fixedHyp p) : T ≃ₗ[K] V.sheet p p :=
  (LinearEquiv.ofInjective (V.bub p) f.bkExp_injective).trans (LinearEquiv.ofEq _ _ (V.sheet_self p).symm)

/-- Logarithmic coordinates on the finite condition. -/
def bubble (f : V.fixedHyp p) : V.raft p p →ₛₗ[toK] T :=
  (aerate f).symm.toLinearMap.comp (V.page p p)

variable (f : V.fixedHyp p)

lemma bub_bubble (x) : V.bub p (bubble f x) = V.raftInc p p x :=
  congrArg Subtype.val ((aerate f).apply_symm_apply _)

lemma bub_comp_bubble : (V.bub p).comp (bubble f) = V.raftInc p p :=
  LinearMap.ext (bub_bubble f)

lemma transport_inv {A B C' : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module K B] [AddCommGroup C'] [Module K C']
    {g : A →ₛₗ[toK] C'} (h : InvertsP g) (e : B ≃ₗ[K] C') :
    InvertsP (e.symm.toLinearMap.comp g) where
  surj y := by
    obtain ⟨n,x,k⟩ := h.surj (e y)
    refine ⟨n,x,e.injective ?_⟩
    rw [map_nsmul, ← k]
    exact e.apply_symm_apply _
  ker {x} k := h.ker (e.symm.injective (k.trans (map_zero _).symm))

lemma bubble_inv : InvertsP (bubble f) :=
  transport_inv (V.page_invertsP ..) (aerate f)

include f

lemma raft_rank :
    finrank R (V.raft p p) = finrank K T :=
  (bubble_inv f).finrank.symm

lemma bubble_based (b : Basis I K T) :
    Based p (bubble f) b :=
  letI := V.fg_raft p p
  based (bubble_inv f) b

lemma based_page (b : Basis I K T) :
    Based p (V.raftInc p p) (V.bub p ∘ b) := by
  rw [← bub_comp_bubble f]
  exact (bubble_based f b).comp _ f.bkExp_injective

lemma page_weight [Finite I] (b : Basis I K T) :
    weight p (V.raftInc p p) (V.bub p ∘ b) = weight p (bubble f) b := by
  rw [← bub_comp_bubble f]
  exact (bubble_based f b).weight_comp _ f.bkExp_injective

omit f

section

local notation "Q" => base p
variable [Fintype I] [DecidableEq I] (V p)

def evap : C →ₗ[K] C := 1 - Cris.phi Q W

def polar : C →ₗ[K] T :=
  (Tangent.mk Q W).comp ((Cris.toDR Q W).restrictScalars K)

def diff : C →ₗ[K] C × T :=
  (evap V p).prod (polar V p)

variable {V p}

def cancel {J : Type} [Fintype J] [DecidableEq J] (u : Basis J K C)
    (b : Basis I K T) (a : I → T) : K :=
  (u.prod b).det (Sum.elim (diff V p ∘ u) (fun i => (0, a i)))

def wedge (U : Finset Nat.Primes) (b : Basis I K T) (a : I → T) : K :=
  if p ∈ U then b.det a else cancel (finBasis K _) b a

lemma cancel_eq {J : Type} [Fintype J] [DecidableEq J] (u : Basis J K C)
    (b : Basis I K T) (a : I → T) :
    cancel u b a = LinearMap.det (evap V p) * b.det a := by
  rw [cancel, Basis.det_apply, Basis.det_apply,
    ← LinearMap.det_toMatrix u, ← Matrix.det_fromBlocks_zero₁₂ _
      (LinearMap.toMatrix u b (polar V p))]
  congr 1
  ext (i|i) (j|j) <;>
    simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply, diff]

lemma fixedHyp.evap (h : fixedHyp V p) : Bijective (evap V p) := by
  suffices H : Injective (Coeff.evap V p) from ⟨H, LinearMap.injective_iff_surjective.mp H⟩
  rw [injective_iff_map_eq_zero]
  exact fun x e => h x (sub_eq_zero.mp e).symm

lemma fixedHyp.modulo_range (h : fixedHyp V p) (x : C × T) :
    ∃! y, x - (0, y) ∈ (diff V p).range := by
  obtain ⟨z, hz⟩ := h.evap.2 x.1
  refine ⟨x.2 - polar V p z,
    ⟨z, Prod.ext (hz.trans (sub_zero x.1).symm) (sub_sub_cancel x.2 _).symm⟩, ?_⟩
  rintro y ⟨w, hw⟩
  have e : w = z := h.evap.1
    ((congrArg Prod.fst hw).trans ((sub_zero _).trans hz.symm))
  subst w
  change y = x.2 - polar V p z
  rw [show polar V p z = x.2 - y from congrArg Prod.snd hw, sub_sub_cancel]

lemma crys_ne (h : fixedHyp V p) : LinearMap.det (evap V p) ≠ 0 :=
  (((Module.End.isUnit_iff _).mpr h.evap).map LinearMap.det).ne_zero

lemma val_wedge (h : fixedHyp V p) (U) (b a : Basis I K T) :
    wedge U b a ≠ 0 ∧
    (wedge U b a).valuation = credit V p U - (a.det b).valuation := by
  have hd := crys_ne h
  have ba := (b.isUnit_det a).ne_zero
  have ab := (a.isUnit_det b).ne_zero
  have s : (b.det a).valuation + (a.det b).valuation = 0 := by
    rw [← Padic.valuation_mul ba ab, Basis.det_mul_det, Basis.det_self, Padic.valuation_one]
  rw [wedge, cancel_eq, credit]
  split_ifs
  · exact ⟨ba, by omega⟩
  · rw [Padic.valuation_mul hd ba, show V.crys p = LinearMap.det (V.evap p) from rfl]
    exact ⟨mul_ne_zero hd ba, by omega⟩

include f
/-- Local inverse-determinant exponent: wedge on an integral
basis modulo torsion, via fixed lift or crystalline cancellation,
and *subtracting* torsion length in degree one. -/
lemma wedge_fee (S : Finset Nat.Primes) (b : Basis I K T) :
    Nonempty (CleanBasis p (V.raft p p) I) ∧ ∀ t : CleanBasis p (V.raft p p) I,
      (wedge S b (washedBasis (bubble_inv f) t)).valuation - tors p (V.raft p p) =
        V.buoyFee p S b p := by
  have := V.fg_raft p p
  refine ⟨(bubble_based f b).exists_cleanBasis, fun t => ?_⟩
  rw [(val_wedge f ..).2,buoyFee,_root_.ite_eq_left rfl,page_weight f b,
    weight_det (bubble_inv f) t b]
  omega

end

variable (V p S) in
abbrev Surface :=
  ∀ q : S, V.raft p q

lemma fg_surface : Module.Finite R (Surface V p S) :=
  letI (q : S) := V.fg_raft p q
  inferInstance

variable (V)

abbrev emerge (hp : p ∈ S) : V.raft p p →ₗ[R] Surface V p S :=
  LinearMap.single R (fun q : S => V.raft p q) ⟨p,hp⟩

lemma emerge_inj (hp : p ∈ S) : Injective (V.emerge hp) :=
  LeftInverse.injective (g := fun x => x ⟨p,hp⟩) (fun _ => Pi.single_eq_same ..)

private lemma quotient_single_erase
    (A : Nat.Primes → Type) [∀ q, AddCommGroup (A q)] [∀ q, Module ℤ_[p] (A q)] (hp : p ∈ S) :
    Nonempty (((∀ q : S, A q) ⧸ (LinearMap.single R (fun q : S => A q) ⟨p,hp⟩).range) ≃ₗ[R] (∀ q : S.erase p, A q)) := by
  let g : (∀ q : S, A q) →ₗ[R] (∀ q : S.erase p, A q) :=
    LinearMap.pi fun q => LinearMap.proj (⟨q,Finset.mem_of_mem_erase q.prop⟩ : S)
  refine ⟨Exact.linearEquivOfSurjective (g := g) ?_ ?_⟩
  · intro x
    constructor
    · intro hx
      refine ⟨x ⟨p,hp⟩, ?_⟩
      funext q
      by_cases h : q = ⟨p,hp⟩
      · subst q; exact Pi.single_eq_same ..
      rw [LinearMap.single_apply,Pi.single_eq_of_ne h]
      exact (congrFun hx ⟨q,Finset.mem_erase.mpr
        ⟨fun e => h (Subtype.ext e),q.prop⟩⟩).symm
    · rintro ⟨y,rfl⟩
      funext q
      exact Pi.single_eq_of_ne (fun e => (Finset.mem_erase.mp q.prop).1 (congrArg Subtype.val e)) _

  · intro y
    refine ⟨fun q => if h : q.val ∈ S.erase p then y ⟨q,h⟩ else 0,?_⟩
    funext q
    exact _root_.dite_eq_left q.prop

private lemma single_finite
    (A : Nat.Primes → Type) [∀ q, AddCommGroup (A q)] [∀ q, Module ℤ_[p] (A q)] (hp : p ∈ S)
    (fg : ∀ q, Module.Finite R (A q)) (h : ∀ q ≠ p, Finite (A q)) :
    alog p ((∀ q : S, A q) ⧸ (LinearMap.single R (fun q : S => A q) ⟨p,hp⟩).range) =
      (∑ q ∈ S.erase p, alog p (A q)) ∧
    finrank R (∀ q : S, A q) = finrank R (A p) := by
  let i := LinearMap.single R (fun q : S => A q) ⟨p,hp⟩
  have hi : Injective i :=
    LeftInverse.injective (g := fun x => x ⟨p,hp⟩) (fun _ => Pi.single_eq_same ..)
  have (q : S.erase p) := h q (Finset.mem_erase.mp q.prop).1
  obtain ⟨e⟩ := quotient_single_erase A hp
  constructor
  · rw [alog_congr p e.toEquiv, alog_pi,
      Finset.sum_subtype (p := (· ∈ S.erase p)) (S.erase p) (fun _ => Iff.rfl)]
  · rw [← i.range.finrank_quotient_add_finrank,e.finrank_eq,
      (FGP.finite_iff p _).mp inferInstance,zero_add,LinearMap.finrank_range_of_inj hi]

lemma alog_quotient_emerge (hp : p ∈ S) :
    alog p (Surface V p S ⧸ (V.emerge hp).range) =
      ∑ q ∈ S.erase p, alog p (V.raft p q) :=
  (single_finite _ hp (V.fg_raft p) (fun _ => V.finite_raft_of_ne)).1

abbrev surfaceInc (hp : p ∈ S) : Surface V p S →ₛₗ[toK] (W).H1 :=
  (V.raftInc p p).comp (LinearMap.proj (⟨p,hp⟩ : S))

lemma surface_emerge (hp : p ∈ S) (x) :
    V.surfaceInc hp (V.emerge hp x) = V.raftInc p p x :=
  congrArg (V.raftInc p p) (Pi.single_eq_same (M := fun q : S => V.raft p q) ⟨p,hp⟩ x)

lemma index_inj {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {i : A →ₗ[R] B} {n : ℤ}
    (h : Index i n) (hi : Injective i) :
    (alog p (B ⧸ i.range) : ℤ) = n := by
  rw [← h.val,LinearMap.ker_eq_bot.mpr hi,alog_unique p (⊥ : Submodule R A),Nat.cast_zero,sub_zero]

variable {V} (hp : p ∈ S)
include f hp

lemma surface_rank : finrank R (Surface V p S) = finrank K T :=
  (single_finite _ hp (V.fg_raft p) (fun _ => V.finite_raft_of_ne)).2.trans (raft_rank f)

lemma based_surface (b : Basis I K T) :
    Based p (V.surfaceInc hp) (V.bub p ∘ b) := by
  have k := based_page f b
  refine ⟨fg_surface, ?_, k.indep, fun i => ?_⟩
  · rw [k.card,surface_rank f hp, raft_rank f]
  · exact Submodule.span_mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,V.surface_emerge hp x⟩) (k.spans i)

lemma weight_surface [Finite I] (b : Basis I K T) :
    weight p (V.surfaceInc hp) (V.bub p ∘ b) =
      weight p (V.raftInc p p) (V.bub p ∘ b) + ∑ q ∈ S.erase p, (alog p (V.raft p q) : ℤ) := by
  have v := (based_page f b).index (V.emerge hp) LinearMap.id
    (V.surface_emerge hp) (based_surface f hp b)
  apply sub_eq_iff_eq_add'.mp
  rw [← Nat.cast_sum, ← V.alog_quotient_emerge hp]
  exact (index_inj v (V.emerge_inj hp)).symm

end Coeff
section
open Module hiding Finite Injective

variable {p : Nat.Primes}
local notation "R" => ℤ_[p]

variable {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

def Crisp (N : Submodule R M) : Prop :=
  ∀ ⦃c : R⦄, c ≠ 0 → ∀ ⦃x⦄, c • x ∈ N → x ∈ N

namespace Crisp

variable {L N : Submodule ℤ_[p] M}

lemma finite_le (h : Crisp N) [Finite L] : L ≤ N := by
  have ne : (p : R) ^ alog p L ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  intro x hx
  apply h ne
  have e : (p : R)^alog p L • x = 0 := congrArg Subtype.val (FGP.pow_alog_smul p (A := L) ⟨x,hx⟩)
  exact e.symm ▸ N.zero_mem

lemma of_finite (h : Crisp L) (g : Crisp N) [Finite L] [Finite N] : L = N :=
  le_antisymm g.finite_le h.finite_le

lemma comap (h : Crisp L) {A : Type} [AddCommGroup A] [Module R A] (f : A →ₗ[R] M) :
    Crisp (L.comap f) :=
  fun _ hc _ hx => h hc ((f.map_smul _ _) ▸ (Submodule.mem_comap.mp hx))

lemma of_le (h : Crisp L) [Module.Finite R N] (le : L ≤ N)
    (rank : finrank R L = finrank R N) : L = N := by
  let Q := L.comap N.subtype
  have : Finite (N ⧸ Q) := by
    rw [FGP.finite_iff p]
    have e : finrank R Q = finrank R N :=
      (Submodule.comapSubtypeEquivOfLe le).finrank_eq.trans rank
    have := Q.finrank_quotient_add_finrank
    omega
  have ne : (p : R) ^ alog p (N ⧸ Q) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  refine le_antisymm le (fun x hx => h ne ?_)
  have k := FGP.pow_alog_smul p (Q.mkQ ⟨x,hx⟩)
  rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ] at k
  exact k

end Crisp

lemma Coeff.crisp (V : Coeff) (p q : Nat.Primes) : Crisp (V.raft p q) := by
  intro c hc x hx
  have e : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hc
  rw [raft,Submodule.mem_comap] at *
  rw [LinearMap.map_smulₛₗ] at hx
  exact ((V.sheet p q).smul_mem_iff e).mp hx

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
