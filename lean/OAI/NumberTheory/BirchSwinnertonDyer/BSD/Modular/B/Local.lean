module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Adjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Toric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mode
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Local charts: weights, modes away from p, and reduction at p
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.B

open Nat (Primes)

variable {p q : Primes} {R : Type*} [CommRing R]

namespace Weight

variable {W : Weight R} {x y : R} {m n t : ℕ}

lemma lower (hx : x ∈ W n) (le : t ≤ n) : x ∈ W t := W.anti le hx

lemma product (hx : x ∈ W m) (hy : y ∈ W n) (le : t ≤ m+n) : x*y ∈ W t :=
  lower (W.mul hx hy) le

/-- Slow powers envelope. -/
def slow (I : Ideal R) : Weight R where
  atn n := I ^ ((n+9)/10)
  zero := by simp
  anti _ _ le := Ideal.pow_le_pow_right (by omega)
  mul := by
    intro m n x y hx hy
    have h := Ideal.mul_mem_mul hx hy
    rw [← pow_add] at h
    exact Ideal.pow_le_pow_right (by omega : (m+n+9)/10 ≤ (m+9)/10+(n+9)/10) h

end Weight

variable [Algebra ℤ_[p] R]

/-- Extra generators can be assigned high weight up to 10. -/
structure Plan (k : Residue p R) where
  extra : ℕ → Set R
  valid {n x} : x ∈ extra n → x ∈ k.ker ∧ n ≤ 10

namespace Plan

variable {k : Residue p R} (P : Plan k)

def empty (k : Residue p R) : Plan k := ⟨fun _ => ∅,False.elim⟩

def gen (n : ℕ) : Set R :=
  {x | n = 1 ∧ x ∈ k.ker ∨ n = 2 ∧ x = p ∨ x ∈ P.extra n}

def w : Weight R := Weight.closure P.gen

lemma le_slow (n : ℕ) : P.w n ≤ Weight.slow k.ker n := by
  refine Weight.closure_le _ ?_ n
  intro m x hx
  obtain ⟨hx,hm⟩ : x ∈ k.ker ∧ m ≤ 10 := by
    rcases hx with ⟨rfl,hx⟩ | ⟨rfl,rfl⟩ | hx
    · exact ⟨hx,by decide⟩
    · exact ⟨k.cast_mem,by decide⟩
    · exact P.valid hx
  apply (Weight.slow k.ker).anti hm
  simpa [Weight.slow]

lemma le_pow (n : ℕ) : P.w (10*n) ≤ k.ker^n := by
  refine (P.le_slow _).trans ?_
  change k.ker ^ _ ≤ _
  rw [show (10*n+9)/10 = n from by omega]

lemma one : P.w 1 = k.ker :=
  le_antisymm ((P.le_slow 1).trans (by simp [Weight.slow]))
    (fun _ hx => Weight.subset_closure _ (.inl ⟨rfl,hx⟩))

lemma prime : (p : R) ∈ P.w 2 :=
  Weight.subset_closure _ (.inr (.inl ⟨rfl,rfl⟩))

lemma special {n x} (hx : x ∈ P.extra n) : x ∈ P.w n :=
  Weight.subset_closure _ (.inr (.inr hx))

lemma base {a : ℤ_[p]} (ha : algebraMap ℤ_[p] (ZMod p) a = 0) :
    algebraMap ℤ_[p] R a ∈ P.w 2 := by
  rw [red_eq_zero, PadicInt.norm_lt_one_iff_dvd] at ha
  obtain ⟨t,rfl⟩ := ha
  rw [map_mul,map_natCast]
  exact Ideal.mul_mem_right _ _ P.prime

lemma center (x : R) : k.center x ∈ P.w 1 := by rw [one]; exact k.center_mem x

/-- The anchor covers p and all high-weight generators. -/
def Anchor (C : Chart P.w) : Prop :=
  (p : R) ∈ C.fill 2 ∧ ∀ n, P.extra n ⊆ C.fill n

variable {P}

lemma Anchor.mono {C D : Chart P.w} (h : P.Anchor C) (le : ∀ n, C.fill n ≤ D.fill n) :
    P.Anchor D :=
  ⟨le _ h.1, fun n _ hx => le _ (h.2 n hx)⟩

lemma Anchor.full {C : Chart P.w} (h : P.Anchor C)
    (detect : ∀ d : Tangent k, d.Kills (C.fill 1) → d = 0) :
    C.Full := by
  have h2 : k.ker * k.ker ≤ C.fill 1 := by
    rw [← P.one]
    exact (P.w.mul_le ..).trans (C.le_fill 1)
  have le := k.tangent_detect (Weight.lower h.1 (by decide : 1 ≤ 2)) h2
    ((C.fill_le 1).trans P.one.le) detect
  apply C.full_of_closure (s := P.gen) (fun _ => le_rfl)
  rintro n x (⟨rfl,hx⟩|⟨rfl,rfl⟩|hx)
  · exact le hx
  · exact h.1
  · exact h.2 n hx

end Plan

variable [TopologicalSpace R] {k : Residue p R}

/-- The chart detects derivatives of all local matrix entries. -/
def Sees {P : Plan k} (C : Chart P.w) (ρ : GRep (Gq q) R) : Prop :=
  ∀ d : Tangent k, d.Kills (C.fill 1) → d.Quiet ρ

def Away (P : Plan k) (ρ : GRep (Gq q) R) : Prop :=
  ∃ C : Cover P.w 3, C.Pure ∧ Sees C.toChart ρ

def Here (k : Residue p R) (ρ : GRep (Gq p) R) : Prop :=
  ∃ (P : Plan k) (C : Cover P.w 6), P.Anchor C.toChart ∧ Sees C.toChart ρ

lemma Sees.mono {P : Plan k} {C D : Chart P.w} {ρ : GRep (Gq q) R}
    (h : Sees C ρ) (le : ∀ n, C.fill n ≤ D.fill n) : Sees D ρ :=
  fun d hd => h d fun _ hx => hd _ (le _ hx)

lemma Here.of_frame [IsTopologicalRing R] {ρ : GRep (Gq p) R} (u : (Mat R)ˣ)
    (hu : ∀ d : Tangent k, d.mat u.val = 0) : Here k (frame ρ u) → Here k ρ := by
  rintro ⟨P,C,anchor,sees⟩
  exact ⟨P,C,anchor,fun d hd => (sees d hd).of_frame (hu d)⟩

section
variable [T2Space R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]
    [Module.Finite ℤ_[p] R]

lemma small_chart {r : GRep (Gq q) (ZMod p)} {ρ : GRep (Gq q) R}
    (h : Lift k r ρ) (P : Plan k) {n : ℕ} (bd : Nat.card h.diff.range ≤ p.val^n) :
    ∃ C : Cover P.w n, C.Pure ∧ Sees C.toChart ρ := by
  obtain ⟨x,hx,det⟩ := h.probes bd
  rw [← P.one] at hx
  obtain ⟨C,pureC,hC⟩ := Cover.free (fun _ => 1) x (by simp) hx (Nat.card_fin n).le
  exact ⟨C,pureC,fun d hd => det d fun i => hd _ (hC i)⟩

lemma here_smooth {r : GRep (Gq p) (ZMod p)} {ρ : GRep (Gq p) R}
    (h : Lift k r ρ) (h2 : (2 : ZMod p) ≠ 0)
    (smooth : ∀ x, Ad.Exceptional r x → x = 0) : Here k ρ := by
  have bd : Nat.card h.diff.range ≤ p.val ^ 6 :=
    (Nat.card_le_card_of_injective _ h.diff.range.subtype_injective).trans
      (by rw [Ad.smooth r h2 h.residual smooth, _root_.ite_eq_left rfl])
  obtain ⟨C,pureC,sees⟩ := small_chart h (Plan.empty k) bd
  obtain ⟨D,pD⟩ := Cover.base (by decide) (Plan.empty k).prime
  obtain ⟨A,l,r,-⟩ := D.attach C pureC le_rfl
  exact ⟨_,A,⟨l _ pD,fun _ _ => False.elim⟩,sees.mono r⟩

end

lemma local_cover {S : Finset Primes} (hp : p ∈ S) {e D : ℕ}
    (ρ : (v : S) → GRep (Gq v) R) (x : Fin e → R)
    (detect : ∀ d : Tangent k, (∀ v, d.Quiet (ρ v)) → (∀ i, d (x i) = 0) → d = 0)
    (here : Here k (ρ ⟨p,hp⟩))
    (away : ∀ (P : Plan k) (v : S), v.val ≠ p → Away P (ρ v))
    (budget : 3*S.card + 3 + e ≤ D) :
    ∃ (P : Plan k) (C : Cover P.w D), C.Full := by
  obtain ⟨P,C,anchor,sees⟩ := here
  let inc (v : S.erase p) : S := ⟨v,Finset.mem_of_mem_erase v.2⟩
  choose C₀ pur₀ see₀ using
    fun v : S.erase p => away P (inc v) (Finset.ne_of_mem_erase v.2)
  obtain ⟨B,purB,b⟩ := Cover.combine_all C₀ pur₀ le_rfl
  obtain ⟨A,l,r,-⟩ := C.attach B purB le_rfl
  have a (v : S) : Sees A.toChart (ρ v) := by
    by_cases h : v.val = p
    · rw [show v = ⟨p,hp⟩ from Subtype.ext h]
      exact sees.mono l
    · let w : S.erase p := ⟨v,Finset.mem_erase.mpr ⟨h,v.2⟩⟩
      exact ((see₀ w).mono (b w)).mono r
  obtain ⟨E,purE,hE⟩ := Cover.free (fun _ => 1) _ (by simp)
    (fun i => P.center (x i)) (Nat.card_fin e).le
  have le : 6 + Nat.card (S.erase p) * 3 + e ≤ D := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    have := Finset.card_erase_add_one hp
    omega
  obtain ⟨F,l',r',-⟩ := A.attach E purE le
  refine ⟨P,F,((anchor.mono l).mono l').full fun d hd => detect d
    (fun v => (a v).mono l' d hd) (fun i => ?_)⟩
  rw [← d.center]
  exact hd _ (r' _ (hE i))

end BSD.Modular.B

/-!
## Local chart away from p
-/

namespace BSD.Modular.B

open Nat (Primes)

open Common Function

namespace Away

variable {p q : Primes} {r : GRep (Gq q) (ZMod p)}

section Cocycles

variable (z : (ad r).Z1)

private lemma total (hf : z (Fq q) = 0) (hi : ∀ g ∈ Iq q, z g = 0) : z = 0 :=
  CRep.Z1.ext fun g => GalAbs.local_induction (P := fun g => z g = 0) g hi hf
    (fun _ _ h k => by rw [z.mul,h,k,map_zero,add_zero])
    (isClosed_eq z.continuous continuous_const)

private lemma tame {τ : Gq q} (ht : IsTameGen τ)
    (hw : ∀ w ∈ Wq q, z w = 0) (hz : z τ = 0) :
    ∀ g ∈ Iq q, z g = 0 :=
  ht.le { carrier := {g | z g = 0}
          one_mem' := z.one
          mul_mem' := fun h k => show z _ = 0 by rw [z.mul,h,k,map_zero,add_zero]
          inv_mem' := fun h => show z _ = 0 by rw [z.inv,h,map_zero,neg_zero] }
    (isClosed_eq z.continuous continuous_const) hz (fun _ => hw _)

private lemma wild (hq : q ≠ p) {w : Gq q} (hw : w ∈ Wq q)
    (h : Commute (r w) (z w).val) : z w = 0 := by
  have e (n : ℕ) : z (w^n) = n • z w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',z.mul,ih,map_nsmul,(Ad.fixed ..).mpr h,add_comm,succ_nsmul]
  have t := (z.continuous.tendsto 1).comp (Wq_tendsto hw)
  rw [z.one,nhds_discrete,Filter.tendsto_pure] at t
  obtain ⟨n,hn⟩ := t.exists
  rw [comp_apply,e,← Nat.cast_smul_eq_nsmul (ZMod p),Nat.cast_pow] at hn
  have ne : (q : ZMod p) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p,Nat.prime_dvd_prime_iff_eq p.2 q.2]
    exact fun h => hq (Subtype.ext h.symm)
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n ne)

private lemma tone_I (hq : q ≠ p) (h2 : (2 : ZMod p) ≠ 0)
    (ab : r.AbelianInertia) {τ : Gq q} (ht : IsTameGen τ) (ns : ¬ (r τ).IsScalar)
    (hz : z τ = 0) : ∀ g ∈ Iq q, z g = 0 := by
  refine tame z ht ?_ hz
  intro w hw
  have c := ab τ ht.mem w (Wq_le _ hw)
  apply wild z hq hw
  apply Ad.trans h2 ns c
  apply (Ad.fixed ..).mp
  let a := (τ * w)⁻¹ * (w * τ)
  have ha : τ * w * a = w * τ := mul_inv_cancel_left _ _
  have ra : r a = 1 := by
    apply ((Group.isUnit (τ*w)).map r).mul_left_cancel
    rw [mul_one,← map_mul,ha,map_mul,map_mul,c.eq]
  have za := wild z hq (Iq_comm_mod_wild ht.mem (Wq_le _ hw)) (by rw [ra]; exact Commute.one_left _)
  apply_fun z at ha
  rwa [z.mul,z.mul,za,z.mul,hz,zero_add,map_zero,map_zero,add_zero,add_zero] at ha

private lemma ur_I (hq : q ≠ p) (ur : r.Unram) {τ : Gq q} (ht : IsTameGen τ)
    (hz : z τ = 0) : ∀ g ∈ Iq q, z g = 0 :=
  tame z ht (fun w hw => wild z hq hw
    (by rw [ur w (Wq_le _ hw)]; exact Commute.one_left _)) hz

private lemma commute (hz : ∀ g ∈ Iq q, z g = 0) {τ : Gq q} (ht : τ ∈ Iq q) (g : Gq q) :
    Commute (r τ) (z g).val := by
  apply (Ad.fixed ..).mp
  have hv := hz _ (Subgroup.Normal.conj_mem (G := Gq q) (H := Iq q) inferInstance _ ht g⁻¹)
  have e : τ*g = g * (g⁻¹ * τ * g⁻¹⁻¹) := by group
  apply_fun z at e
  rwa [z.mul,z.mul,hz _ ht,hv,map_zero,zero_add,add_zero] at e

end Cocycles

variable (h2 : (2 : ZMod p) ≠ 0)

include h2 in
private lemma commuting_bound {T : Type*} (f : T → sl p) (inj : Injective f)
    (comm : ∀ x y, Commute (f x).val (f y).val) :
    Nat.card T ≤ p.val := by
  by_cases h : ∀ x, f x = 0
  · have : Subsingleton T := ⟨fun x y => inj (by rw [h,h])⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans p.2.pos
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact Ad.central_le h2 (Ad.nonscalar h2 hx) f inj (comm x)

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    {k : Residue p R} {ρ : GRep (Gq q) R}
    (hq : q ≠ p) (lift : Lift k r ρ) (P : Plan k)

section

variable [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]

include lift h2 in
private lemma two (g s : Gq q) (ns : ¬ (r g).IsScalar)
    (tr : ∀ d : Tangent k, d (ρ.tr g) = 0)
    (comm : ∀ z ∈ lift.diff.range, z g = 0 →
      ∀ y ∈ lift.diff.range, y g = 0 → Commute (z s).val (y s).val)
    (det : ∀ z : (ad r).Z1, z g = 0 → z s = 0 → z = 0) : Away P ρ := by
  apply small_chart lift
  let a t : lift.diff.range →+ sl p := (CRep.Z1.eval t).toAddMonoidHom.comp lift.diff.range.subtype
  have le : (a g).range ≤ (Ad.test (r g)).ker := by
    rintro _ ⟨⟨_,d,rfl⟩,rfl⟩
    exact (lift.diff_trace d g).symm.trans (tr _)
  rw [size (a g),pow_succ,← Ad.card_test ns]
  refine Nat.mul_le_mul (AddSubgroup.card_le_of_le le) ?_
  refine commuting_bound h2 ((a s).comp (a g).ker.subtype) ?_
    (fun x y => comm _ x.val.2 x.2 _ y.val.2 y.2)
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Subtype.ext (Subtype.ext (det _ x.2 hx))

include lift in
private lemma unram (h : ρ.Unram) : Away P ρ := by
  apply small_chart lift
  let f : lift.diff.range →+ sl p :=
    (CRep.Z1.eval (Fq q)).toAddMonoidHom.comp lift.diff.range.subtype
  rw [← Ad.card]
  apply Nat.card_le_card_of_injective f
  rw [injective_iff_map_eq_zero]
  rintro ⟨_,d,rfl⟩ hf
  exact Subtype.ext (total _ hf (fun g hg => lift.quiet_of_unram_at d (h g hg)))

include lift hq h2

private lemma free (na : ¬ r.AbelianInertia) : Away P ρ := by
  have s : ∀ x, Ad.Exceptional r x → x = 0 := by
    intro x e
    by_contra ne
    have h g (hg : g ∈ Iq q) : Commute x.val (r g) := by
      have := e g
      rw [lift.residual.Iq hq hg,one_smul] at this
      exact this.symm
    exact na fun _ hg _ hh => Ad.trans h2 (Ad.nonscalar h2 ne) (h _ hg) (h _ hh)
  exact small_chart lift P
    ((Nat.card_le_card_of_injective _ lift.diff.range.subtype_injective).trans
      (by rw [Ad.smooth r h2 lift.residual s,_root_.ite_eq_right hq]))

private lemma tone {τ : Gq q} {t : ℤ_[p]} (ht : IsTameGen τ) (ns : ¬ (r τ).IsScalar)
    (tr : ρ.tr τ = algebraMap ℤ_[p] R t) : Away P ρ := by
  by_cases ab : r.AbelianInertia
  · refine two h2 lift P τ (Fq q) ns (by simp [tr]) ?_ ?_
    · intro z _ hz y _ hy
      exact Ad.trans h2 ns
        (commute z (tone_I z hq h2 ab ht ns hz) ht.mem _)
        (commute y (tone_I y hq h2 ab ht ns hy) ht.mem _)
    · exact fun z hz hf => total z hf (tone_I z hq h2 ab ht ns hz)
  · exact free h2 hq lift P ab

end

include h2 in
private lemma right_common {A : Mat (ZMod p)} (ns : ¬ A.IsScalar)
    (x y : sl p) (hx : x.val * A = 0) (hy : y.val * A = 0) :
    Commute x.val y.val := by
  have e (z : sl p) (hz : z.val*A = 0) : A*z.val = A.trace • z.val := by
    simpa [hz] using Mat.polar z.val A
  by_cases h : A.trace = 0
  · exact Ad.trans h2 ns (by rw [Commute,SemiconjBy,e x hx,h,hx,zero_smul])
      (by rw [Commute,SemiconjBy,e y hy,h,hy,zero_smul])
  · rw [Commute,SemiconjBy]
    apply smul_right_injective _ h
    dsimp only
    rw [← mul_smul_comm,← e y hy,← mul_smul_comm,← e x hx,
      ← mul_assoc,← mul_assoc,hx,hy,zero_mul,zero_mul]

variable {τ : Gq q} {σ : ℤ} (ur : r.Unram) (ht : IsTameGen τ) (st : ρ.St τ σ)

include lift ur ht st h2 hq in
private lemma st_nonscalar [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R]
    [Module.Finite ℤ_[p] R] (ns : ¬ (r (Fq q)).IsScalar) : Away P ρ := by
  refine two h2 lift P (Fq q) τ ns (by simp [st.trace,Tangent.mul]) ?_
    (fun z hf hz => total z hf (ur_I z hq ur ht hz))
  have e (d) : (lift.diff d τ).val * (r (Fq q) - σ) = 0 := by
    have h := congrArg d.mat st.right
    rwa [Tangent.mat_mul,map_sub,Tangent.mat_one,sub_zero,map_sub,lift.red,map_intCast,
      map_sub,lift.red,map_one, ur τ ht.mem, sub_self,zero_mul,add_zero,map_zero,
      lift.diff_mat,ur τ ht.mem,mul_one] at h
  have ns' : ¬ (r (Fq q) - σ).IsScalar := by
    rintro ⟨a,h⟩
    exact ns ⟨a+σ, by rw [add_smul,← h,Int.cast_smul_eq_zsmul,zsmul_one,sub_add_cancel]⟩
  rintro _ ⟨d,rfl⟩ - _ ⟨f,rfl⟩ -
  exact right_common h2 ns' _ _ (e d) (e f)

omit [TopologicalSpace R] in
private lemma veronese (W : Weight R) (A N : Mat R)
    (hA : ∀ i j, A i j ∈ W 1) (hN : ∀ i j, N i j ∈ W 1)
    (da : A.det = 0) (ta : A.trace ∈ W 2)
    (dn : N.det = 0) (tn : N.trace = 0) (e : N*A = 0) :
    ∃ C : Cover W 3, C.Pure ∧ (∀ i j, A i j ∈ C.fill 1) ∧ ∀ i j, N i j ∈ C.fill 1 := by
  rw [Matrix.trace_fin_two] at tn ta
  rw [Matrix.det_fin_two] at da dn
  have nt : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right tn
  have h (i j) : N i 0 * A 0 j + N i 1 * A 1 j = 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun x => x i j) e
  have h₁ : N 1 0 * A 0 0 + -N 0 0 * A 1 0 = 0 := by rw [← nt,h]
  have h₂ : N 1 0 * A 0 1 + -N 0 0 * A 1 1 = 0 := by rw [← nt,h]
  have r : A 0 0 * A 0 0 - A 0 1 * -A 1 0 ∈ W 3 := by
    convert W.mul (hA 0 0) ta using 1
    linear_combination -da
  have s : N 0 0 * N 0 0 - N 0 1 * -N 1 0 ∈ W 3 := by
    rw [nt] at dn
    convert (W 3).zero_mem using 1
    linear_combination -dn
  have g : A 0 1 * N 0 0 - A 0 0 * N 0 1 ∈ W 3 := by
    convert neg_mem (W.mul (hN 0 1) ta) using 1
    linear_combination h 0 1
  have i : A 0 1 * -N 1 0 - A 0 0 * N 0 0 ∈ W 3 := by
    convert neg_mem (W.mul (hN 0 0) ta) using 1
    linear_combination -h₂
  have j : A 0 0 * N 0 0 - -A 1 0 * N 0 1 ∈ W 3 := by
    convert (W 3).zero_mem using 1
    linear_combination h 0 0
  have k : A 0 0 * -N 1 0 - -A 1 0 * N 0 0 ∈ W 3 := by
    convert (W 3).zero_mem using 1
    linear_combination -h₁
  obtain ⟨C,pureC,x,y,z,a,b,c⟩ := Cover.veronese _ _ _ _ _ _
    (hA _ _) (hA _ _) (neg_mem (hA _ _)) (hN _ _) (hN _ _) (neg_mem (hN _ _)) r s g i j k
  have a11 : A 1 1 ∈ C.fill 1 := by
    simpa using sub_mem (C.le_fill 1 ta) y
  have n11 : N 1 1 ∈ C.fill 1 := by rw [nt]; exact neg_mem b
  rw [neg_mem_iff] at z c
  exact ⟨C,pureC,by intro i j; fin_cases i <;> fin_cases j <;> assumption,
    by intro i j; fin_cases i <;> fin_cases j <;> assumption⟩

variable [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]

include hq lift ur ht st in
private lemma st_scalar (hσ : σ^2 = 1) (sc : (r (Fq q)).IsScalar) : Away P ρ := by
  let A := ρ (Fq q) - (σ : Mat R)
  let N := ρ τ - 1
  have sign : (σ : R)^2 = 1 := by exact_mod_cast congrArg (Int.cast (R := R)) hσ
  have da : A.det = 0 := by
    rw [show A = ρ (Fq q) - (σ : R) • 1 by rw [Int.cast_smul_eq_zsmul,zsmul_one],
      Mat.det_sub_scalar,lift.cyclo.Fq hq,show (ρ (Fq q)).trace = _ from st.trace,
      ← mul_assoc, ← pow_two,sign]
    ring
  have dn : N.det = 0 := by
    rw [show N = ρ τ - (1 : R) • 1 by rw [one_smul],
      Mat.det_sub_scalar, lift.cyclo.Iq hq ht.mem,show (ρ τ).trace = _ from st.unip]
    ring
  have ka : k.mapMatrix A = 0 := by
    obtain ⟨x,hx⟩ := sc
    have e : k.mapMatrix A = (x - σ) • 1 := by
      unfold A; rw [map_sub,lift.red,hx,map_intCast,sub_smul,
        Int.cast_smul_eq_zsmul,zsmul_one]
    apply_fun k at da
    rw [AlgHom.map_det,e,Mat.det_scalar,map_zero] at da
    rw [e,sq_eq_zero_iff.mp da,zero_smul]
  have kn : k.mapMatrix N = 0 := by
    unfold N; rw [map_sub,lift.red,ur τ ht.mem,map_one,sub_self]
  have hA i j : A i j ∈ P.w 1 := by
    rw [P.one]
    exact congrArg (fun x => x i j) ka
  have hN i j : N i j ∈ P.w 1 := by
    rw [P.one]
    exact congrArg (fun x => x i j) kn
  have ta : A.trace ∈ P.w 2 := by
    have e : k A.trace = 0 := by
      have := congrArg Matrix.trace ka
      simpa [Matrix.trace_fin_two] using this
    have t : A.trace = algebraMap ℤ_[p] R (σ * (q.val+1) - σ * 2) := by
      rw [show A = ρ (Fq q) - (σ : R) • 1 by rw [Int.cast_smul_eq_zsmul,zsmul_one],
        Matrix.trace_sub,show (ρ (Fq q)).trace = _ from st.trace, Matrix.trace_smul]
      simp [map_ofNat]
    rw [t,AlgHom.commutes] at e
    rw [t]
    exact P.base e
  have tn : N.trace = 0 := by
    rw [show N = ρ τ - 1 from rfl,Matrix.trace_sub, show (ρ τ).trace = _ from st.unip]
    simp
  obtain ⟨C,pureC,a,b⟩ := veronese _ _ _ hA hN da ta dn tn st.right
  refine ⟨C,pureC,fun d hd => lift.quiet d (total _ ?_ (ur_I _ hq ur ht ?_))⟩
  · have e : d.mat A = 0 := Matrix.ext fun i j => hd _ (a i j)
    unfold A at e
    rw [map_sub,d.mat_intCast,sub_zero] at e
    exact Subtype.ext (by rw [lift.diff_val,e,zero_mul];rfl)
  · have e : d.mat N = 0 := Matrix.ext fun i j => hd _ (b i j)
    unfold N at e
    rw [map_sub,d.mat_one,sub_zero] at e
    exact Subtype.ext (by rw [lift.diff_val,e,zero_mul];rfl)

include h2 hq lift in
/-- Cover in every mode away from p. -/
lemma mode {c : Mode p q} (valid : c.Valid r) (allows : c.Allows ρ) :
    Away P ρ := by
  cases c with
  | free => exact free h2 hq lift P valid
  | ur => exact unram lift P allows
  | tone τ t => exact tone h2 hq lift P valid.1 valid.2 allows
  | st τ σ =>
    obtain ⟨v,t,s⟩ := valid
    by_cases sc : (r (Fq q)).IsScalar
    · exact st_scalar hq lift P v t allows s sc
    · exact st_nonscalar h2 hq lift P v t allows sc

end Away
end BSD.Modular.B

/-!
## Exceptional residual at p: reduction to upper triangular form
-/

namespace BSD.Modular.B

open Nat (Primes)

open Common

variable {p : Primes}

/-- Upper triangular, top left quadratic. -/
structure Upper (r : GRep (Gq p) (ZMod p)) : Prop where
  low (g) : r g 1 0 = 0
  sq (g) : (r g 0 0)^2 = 1

namespace Ad

variable (h2 : (2 : ZMod p) ≠ 0)
    {r : GRep (Gq p) (ZMod p)}
    {x : sl p} (hx : x ≠ 0) (ex : Exceptional r x)

include h2 hx ex

private lemma exc_tame (dx : x.val.det ≠ 0) : r.Tame := by
  intro w hw
  obtain ⟨n,hn⟩ := Wq_pow_discrete r hw
  have d : (r w).det = 1 := by
    rw [← sub_eq_zero]
    apply eq_zero_of_pow_eq_zero (n := p.val^n)
    rw [sub_pow_char_pow, ← Matrix.det_pow,hn,Matrix.det_one,one_pow,sub_self]
  have d' : (r w - 1).det = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p.val^n)
    rw [← Matrix.det_pow,sub_pow_char_pow_of_commute _ _ (.one_right _),
      hn,one_pow,sub_self,Matrix.det_zero]
  have t : (r w - 1).trace = 0 := by
    have e := Mat.det_sub_scalar (r w) 1
    rw [one_smul,d,d'] at e
    rw [Matrix.trace_sub, Mat.trace_one]
    linear_combination e
  let y : sl p := ⟨r w - 1,t⟩
  have c : Commute (r w) x.val := by simpa [d,Commute,SemiconjBy] using ex w
  obtain ⟨a,ha⟩ := commuting h2 hx (y := y) (c.symm.sub_right (.one_right _))
  change y.val.det = 0 at d'
  rw [ha,Submodule.coe_smul_of_tower,Matrix.det_smul] at d'
  have := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d').resolve_right dx)
  rw [this,zero_smul] at ha
  exact sub_eq_zero.mp (congrArg Subtype.val ha)

private lemma minus {σ} (d : (r σ).det = -1) :
    (r σ).trace = 0 ∧ (r σ * x.val).trace = 0 := by
  have e := ex σ
  rw [d,neg_one_smul] at e
  have t := congrArg Matrix.trace e
  rw [Matrix.trace_neg,Matrix.trace_mul_comm x.val] at t
  have t' : (r σ * x.val).trace = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h2
    linear_combination -t
  have u := Mat.polar (r σ) x.val
  rw [← e] at u
  simp [t'] at u
  exact ⟨(smul_eq_zero.mp u.symm).resolve_right (fun h => hx (Subtype.ext h)),t'⟩

omit h2 hx ex in
private lemma center (odd : Odd p.val) (tame : r.Tame)
    {σ : Gq p} (hs : σ ∈ Iq p) (s : (r σ)^2 = 1) (g) :
    Commute (r g) (r σ) := by
  have pow : (r σ)^p.val = r σ := by
    rcases odd with ⟨n,e⟩
    calc
      _ = (r σ)^(2*n+1) := congrArg _ e
      _ = _ := by rw [pow_succ,pow_mul,s,one_pow,one_mul]
  refine GalAbs.local_induction (P := fun g => Commute (r g) (r σ)) g ?_ ?_ ?_ ?_
  · intro w hw
    have e := tame _ (Iq_comm_mod_wild hw hs)
    apply_fun (r (w * σ) * ·) at e
    rw [mul_one,← map_mul,mul_inv_cancel_left,map_mul,map_mul] at e
    exact e.symm
  · simpa only [pow,Commute,SemiconjBy] using tame_conj tame hs
  · intros _ _ h k; rw [map_mul]; exact h.mul_left k
  · exact isClosed_eq (by fun_prop) (by fun_prop)

lemma exc_nil (odd : Odd p.val) (hc : r.Cyclo p) :
    ∃ y : sl p, y ≠ 0 ∧ Exceptional r y ∧ y.val.det = 0 := by
  by_cases dx : x.val.det = 0
  · exact ⟨x,hx,ex,dx⟩
  obtain ⟨σ,hs,cy⟩ := cyc_Iq_surjective p (-1)
  have d : (r σ).det = -1 := by rw [hc,cy]; simp
  obtain ⟨tr,t⟩ := minus h2 hx ex d
  have s : (r σ)^2 = 1 := by rw [Mat.sq,tr,d]; simp
  let y : sl p := ⟨(r σ - 1) * x.val, show Matrix.trace _ = 0 by simp [sub_mul,t]⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · intro h
    have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr dx)
    have e := sub_eq_zero.mp (u.mul_left_eq_zero.mp (congrArg Subtype.val h))
    rw [e,Mat.trace_one] at tr
    exact h2 tr
  · intro g
    have c := center odd (exc_tame h2 hx ex dx) hs s g
    change _ • (r g * ((r σ - 1) * x.val)) = ((r σ - 1) * x.val) * _
    rw [← mul_assoc,(c.sub_right (.one_right _)).eq,mul_assoc,
      ← mul_smul_comm,ex,mul_assoc]
  · have e := Mat.det_sub_scalar (r σ) 1
    simp [d,tr] at e
    exact (Matrix.det_mul ..).trans (by rw [e,zero_mul])

omit h2 ex in
private lemma nil_frame (d : x.val.det = 0) :
    ∃ u : (Mat (ZMod p))ˣ, conjugate u x.val = !![0,1;0,0] := by
  have s : x.val * x.val = 0 := by rw [← pow_two,Mat.sq,d]; simp
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, ∃ i ≠ j, x.val i j ≠ 0 := by
    by_contra! h
    have b := h 1 0 (by decide)
    have c := h 0 1 (by decide)
    have t := trace x
    rw [Matrix.trace_fin_two] at t
    rw [Matrix.det_fin_two,b,zero_mul,sub_zero] at d
    have e : x.val 0 0 = 0 := by
      rcases mul_eq_zero.mp d with h|h
      · exact h
      · simpa [h] using t
    rw [e,zero_add] at t
    exact hx (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> assumption))
  let I : Mat (ZMod p) := 1
  let m : Mat (ZMod p) := .of fun i => ![x.val i j, I i j]
  have detm : m.det ≠ 0 := by
    obtain ⟨i,nz,ne⟩ := hj
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simpa [m,Matrix.det_fin_two,I] using ne
  have e : x.val * m = m * !![0,1;0,0] := by
    ext i k
    fin_cases k
    · simpa [m,Matrix.mul_apply] using congrArg (fun z => z i j) s
    · have := congrArg (fun z => z i j) (mul_one x.val)
      simpa [m,Matrix.mul_apply,I]
  let v := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detm)).unit
  refine ⟨v⁻¹,?_⟩
  change _ * x.val * _ = _
  rw [mul_assoc,inv_inv]
  change x.val * v.val = v.val * _ at e
  rw [e]
  simp

lemma upper_frame (odd : Odd p.val) (hc : r.Cyclo p) :
    ∃ u, Upper (frame r u) := by
  obtain ⟨y,hy,ey,dy⟩ := exc_nil h2 hx ex odd hc
  obtain ⟨u,hu⟩ := nil_frame hy dy
  let t := frame r u
  have e (g) : (t g).det • (t g * !![0,1;0,0]) = !![0,1;0,0] * t g := by
    unfold t
    rw [frame_apply,conjugate_det,← hu,← map_mul,← map_mul]
    have smul (a : ZMod p) b : conjugate u (a • b) = a • conjugate u b := by
      rw [conjugate_apply,conjugate_apply,mul_smul_comm,smul_mul_assoc]
    rw [← smul,ey]
  have h g : t g 1 0 = 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun z => z 0 0) (e g).symm
  refine ⟨u,h,fun g => ?_⟩
  change (t g 0 0)^2 = _
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map t)).ne_zero
  have k : t g 1 1 = (t g).det * t g 0 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun z => z 0 1) (e g).symm
  have l := Matrix.det_fin_two (t g)
  rw [k,h] at l
  apply mul_left_cancel₀ hd
  linear_combination -l

end Ad

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]
    {k : Residue p R} {r : GRep (Gq p) (ZMod p)} {ρ : GRep (Gq p) R}

lemma Here.of_upper (odd : Odd p.val) (h2 : (2 : ZMod p) ≠ 0)
    (hk : k.Local) (lift : Lift k r ρ)
    (bound : ∀ r' ρ', Lift k r' ρ' → Upper r' → Here k ρ') :
    Here k ρ := by
  by_cases smooth : ∀ x, Ad.Exceptional r x → x = 0
  · exact here_smooth lift h2 smooth
  push Not at smooth
  obtain ⟨x,ex,hx⟩ := smooth
  obtain ⟨v,up⟩ := Ad.upper_frame h2 hx ex odd lift.residual
  obtain ⟨u,rfl,hu⟩ := hk.unitLift v
  exact Here.of_frame u hu (bound _ _ (lift.reframe u) up)

end BSD.Modular.B

end OAI.NumberTheory.BirchSwinnertonDyer
