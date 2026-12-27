module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.SingerAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Gelfand

/-!
# Affine group calculations

We work in a representation of GL₂ over Fq; restrict to the affine
group. Averaging over unipotents, and an integral "peak" operator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto Auto.GL2 Module

variable {q : Nat.Primes}

local notation "k" => ZMod q
local notation "G" => GL2 k

def D : kˣ →* G where
  toFun b := diag b 1
  map_one' := diag_one_one
  map_mul' _ _ := by rw [diag_mul,one_mul]

lemma D_upper (b : kˣ) (x : k) :
    D b * upper x = upper (b * x) * D b := by
  change diag b 1 * _ = _ * diag b 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply]

lemma upper_conj {x : k} (hx : x ≠ 0) : IsConj (upper x) (upper 1) := by
  symm
  obtain ⟨b,rfl⟩ := isUnit_iff_ne_zero.mpr hx
  exact isConj_iff.mpr ⟨D b,by rw [D_upper,mul_one,mul_inv_cancel_right]⟩

lemma D_conj' {b : kˣ} (hb : b ≠ 1) (x : k) :
    ∃ y, upper y * D b * (upper y)⁻¹ = D b * upper x := by
  have he : 1 - (b:k) ≠ 0 := sub_ne_zero.mpr fun e => hb (Units.ext e.symm)
  let y := b.val * x / (1 - b.val)
  have h : y - b.val * y = b.val * x := by
    rw [← one_sub_mul]
    exact mul_div_cancel₀ _ he
  rw [D_upper]
  exact ⟨y,by
    rw [mul_assoc, inv_upper,D_upper,mul_neg,← mul_assoc,← upper_add,← sub_eq_add_neg,h]⟩

lemma D_conj {b : kˣ} (hb : b ≠ 1) (x : k) : IsConj (D b * upper x) (D b) := by
  obtain ⟨y,h⟩ := D_conj' hb x
  exact (isConj_iff.mpr ⟨_,h⟩).symm

lemma triangle {g : G} (hg : g 1 0 = 0) :
    ∃ a b x, g = scalar a * (D b * upper x) := by
  have h := g.det.ne_zero
  rw [det_eq,hg,mul_zero,sub_zero,mul_ne_zero_iff] at h
  let c := Units.mk0 _ h.1
  let a := Units.mk0 _ h.2
  refine ⟨a,a⁻¹*c,g 0 1 / g 0 0,?_⟩
  rw [← mul_assoc,← diag_self]
  change g = diag a a * diag _ 1 * _
  rw [diag_mul,mul_inv_cancel_left,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply,hg,a,c,mul_div_cancel₀ _ h.1]

lemma triangle_mul {g h : G} (hg : g 1 0 = 0) (hh : h 1 0 = 0) :
    (g*h) 1 0 = 0 := by simp [mul_apply,hg,hh]

lemma triangle_inv {g : G} (hg : g 1 0 = 0) : (g⁻¹) 1 0 = 0 := by
  rw [inv_eq,Matrix.smul_apply,hg,neg_zero]
  exact smul_zero _

def weyl : G := of 0 1 (-1) 0 (by simp)

lemma D_invert (b : kˣ) : weyl * D b = scalar b * D b⁻¹ * weyl := by
  change weyl * diag b 1 = scalar b * diag b⁻¹ 1 * weyl
  rw [← diag_self,diag_mul,mul_inv_cancel,mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,weyl]

lemma D_inverse_conj (b : kˣ) : IsConj (D b) (scalar b * D b⁻¹) :=
  isConj_iff.mpr ⟨weyl,by rw [D_invert,mul_inv_cancel_right]⟩

section
variable {M : Type*} [Monoid M] (ρ : GL2 (ZMod q) →* M)

def Central : Prop := ∀ a, ρ (scalar a) = 1
def Flat : Prop := ∀ x, ρ (upper x) = 1

variable {ρ}

lemma Flat.lower (h : Flat ρ) (x : k) : ρ (lower x) = 1 := by
  rw [← mul_one (GL2.lower x), ← swap_mul_swap,← mul_assoc, ← swap_upper,
    map_mul,map_mul,h,mul_one,← map_mul,swap_mul_swap,map_one]

lemma Flat.weyl (h : Flat ρ) : ρ weyl = 1 := by
  have e : (L.weyl : G) = upper 1 * GL2.lower (-1) * upper 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L.weyl,mul_apply]
  rw [e,map_mul,map_mul,h,h.lower,one_mul,one_mul]

lemma Flat.square (h : Flat ρ) (hc : Central ρ) (b : kˣ) :
    (ρ (D b))^2 = 1 := by
  have e := congrArg ρ (D_invert b)
  rw [map_mul,h.weyl,one_mul,map_mul,h.weyl,mul_one,map_mul,hc,one_mul] at e
  rw [sq]
  nth_rw 2 [e]
  rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]

lemma Flat.affine (h : Flat ρ) (hc : Central ρ) (g : G) :
    ∃ b, ρ g = ρ (D b) := by
  have ht (a : G) (ha : a 1 0 = 0) : ∃ b, ρ a = ρ (D b) := by
    obtain ⟨s,b,x,rfl⟩ := triangle ha
    exact ⟨b,by rw [map_mul,hc,one_mul,map_mul,h,mul_one]⟩
  by_cases e : g 1 0 = 0
  · exact ht g e
  let x := - g 0 0 / g 1 0
  have he : (L.weyl * (upper x * g) : G) 1 0 = 0 := by
    have ex : x * g 1 0 = - g 0 0 := div_mul_cancel₀ _ e
    simp [L.weyl,mul_apply,ex]
  simpa only [map_mul,h.weyl,h x,one_mul] using ht _ he
end

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The stencil e = ∑ D(b)(1−u₁), pairing with functions. -/
def stamp (f : G → A) : A := ∑ b : kˣ, (f (D b) - f (D b * upper 1))

lemma stamp_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (t : F) (f : G → A) :
    t (stamp f) = stamp (fun g => t (f g)) := by
  simp [stamp]

lemma stamp_offset (f : G → A) (a : A) : stamp (fun g => f g - a) = stamp f := by
  simp [stamp]

lemma stamp_delta (f : G → A) (hf : ∀ x g, f (upper x * g * (upper x)⁻¹) = f g) :
    stamp f = f 1 - f (upper 1) := by
  rw [stamp, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _),map_one,one_mul]
  intro b _ hb
  obtain ⟨y,h⟩ := D_conj' hb 1
  rw [← h,hf,sub_self]

lemma unit_sum (f : k → A) : ∑ x, f x = f 0 + ∑ b : kˣ, f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  symm
  refine Finset.sum_bij (fun b _ => b.val) (fun b _ => by simp)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  exact fun y hy => ⟨Units.mk0 y (Finset.mem_erase.mp hy).1,Finset.mem_univ _,rfl⟩

end

section
variable {R : Type*} [Ring R] (ρ : GL2 (ZMod q) →* R)

def chant := ∑ x, ρ (upper x)

lemma upper_chant (x : k) : ρ (upper x) * chant ρ = chant ρ := by
  rw [chant,Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => by rw [← map_mul,← upper_add]; rfl)

lemma chant_upper (x : k) : chant ρ * ρ (upper x) = chant ρ := by
  rw [chant,Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => by rw [← map_mul,← upper_add]; rfl)

lemma D_chant (b : kˣ) : Commute (ρ (D b)) (chant ρ) := by
  unfold Commute SemiconjBy chant
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ (b:k) b.ne_zero) _ _
    (fun y => by rw [← map_mul,D_upper,map_mul]; rfl)

lemma chant_sq : chant ρ * chant ρ = q.val • chant ρ := by
  nth_rw 1 [chant]
  simp only [Finset.sum_mul,upper_chant,Finset.sum_const,Finset.card_univ,ZMod.card]

lemma chant_stamp : chant ρ * stamp ρ = 0 := by
  rw [stamp,Finset.mul_sum]
  exact Finset.sum_eq_zero fun b _ => by
    rw [mul_sub,map_mul,← mul_assoc, ← (D_chant ρ b).eq, mul_assoc,chant_upper,sub_self]

lemma D_stamp (a : kˣ) : ρ (D a) * stamp ρ = stamp ρ := by
  rw [stamp,Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => by
    rw [mul_sub,← map_mul, ← map_mul ρ, ← mul_assoc, ← map_mul]; rfl

lemma stamp_sq : stamp ρ * stamp ρ = q.val • stamp ρ := by
  calc
    _ = ∑ b : kˣ, (stamp ρ - ρ (upper b) * stamp ρ) := by
      nth_rw 1 [stamp]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [sub_mul,D_stamp,D_upper,mul_one,map_mul,mul_assoc,D_stamp]
    _ = ∑ x : k, (stamp ρ - ρ (upper x) * stamp ρ) := by rw [unit_sum]; simp
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,
        ← Finset.sum_mul, ← chant,chant_stamp,sub_zero]

lemma stamp_detect :
    ∑ x, ρ (upper x) * stamp ρ * ρ ((upper x)⁻¹) = q.val • (1 - ρ (upper 1)) := by
  let F : R →+ R :=
    { toFun := fun a => ∑ x, ρ (upper x) * a * ρ ((upper x)⁻¹)
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add,add_mul,Finset.sum_add_distrib] }
  have hf y g : F (ρ (upper y * g * (upper y)⁻¹)) = F (ρ g) :=
    Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => by
      simp only [Equiv.coe_addRight, upper_add,mul_inv_rev,map_mul,mul_assoc])
  have e (y) : F (ρ (upper y)) = q.val • ρ (upper y) := by
    have h (x) : ρ (upper x) * ρ (upper y) * ρ ((upper x)⁻¹) = ρ (upper y) := by
      rw [← map_mul,← map_mul,← upper_add,inv_upper,← upper_add,add_comm x]
      simp
    simp only [F,AddMonoidHom.coe_mk, ZeroHom.coe_mk,h,
      Finset.sum_const,Finset.card_univ,ZMod.card]
  change F (stamp ρ) = _
  rw [stamp_map,stamp_delta _ hf, ← upper_zero,e,e,smul_sub,upper_zero,map_one]
end

section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : GL2 (ZMod q) →* End R V)

/-- Peak equation. -/
def Peak (f : G → R) (v : V) : Prop :=
  ∀ g, stamp ρ (ρ g v) = f g • v

def Ufix (v : V) : Prop := ∀ x, ρ (upper x) v = v

def Bfix (v : V) : Prop := ∀ g : G, g 1 0 = 0 → ρ g v = v

lemma stamp_apply (v : V) : stamp ρ v = stamp (fun g => ρ g v) := by
  simp [stamp,LinearMap.sum_apply]

lemma stamp_detect_fix (hq : Function.Injective (fun v : V => q.val • v)) (v : V)
    (h : ∀ g, stamp ρ (ρ g v) = 0) (a : G) : Ufix ρ (ρ a v) := by
  have e := congrArg (fun t : End R V => t (ρ a v)) (stamp_detect ρ)
  have z (x) : (ρ (upper x) * stamp ρ * ρ ((upper x)⁻¹)) (ρ a v) = 0 := by
    rw [End.mul_apply, ← End.mul_apply (ρ ((upper x)⁻¹)),← map_mul,End.mul_apply,h,map_zero]
  simp only [LinearMap.sum_apply,z, Finset.sum_const_zero, LinearMap.smul_apply,
    LinearMap.sub_apply,End.one_apply] at e
  have e' : ρ (upper 1) (ρ a v) = ρ a v :=
    (sub_eq_zero.mp (hq (e.symm.trans (smul_zero _).symm))).symm
  intro x
  have hh (n : ℕ) : ρ ((upper 1)^n) (ρ a v) = ρ a v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',map_mul,End.mul_apply,ih,e']
  simpa [← upper_nsmul] using hh x.val

lemma ufix_chant (v : V) : Ufix ρ (chant ρ v) :=
  fun _ => by rw [← End.mul_apply,upper_chant]

variable {ρ} {v : V}

lemma Ufix.chant (h : Ufix ρ v) : chant ρ v = q.val • v := by
  simp only [L.chant,LinearMap.sum_apply, h _, Finset.sum_const,Finset.card_univ,ZMod.card]

lemma Bfix.ufix (h : Bfix ρ v) : Ufix ρ v := fun _ => h _ (by simp)

lemma Bfix.diagonal (h : Bfix ρ v) (b : kˣ) : ρ (D b) v = v :=
  h _ (by change diag b 1 1 0 = _; simp)

lemma Ufix.borel (h : Ufix ρ v) (hc : Central ρ) (hd : ∀ b, ρ (D b) v = v) :
    Bfix ρ v := by
  intro g hg
  obtain ⟨a,b,x,rfl⟩ := triangle hg
  rw [map_mul,hc,one_mul,map_mul, End.mul_apply,h,hd]

end

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (ρ : GL2 (ZMod q) →* End K V)

local notation "tr" => LinearMap.trace K V

def character (g : G) := tr (ρ g)
def bright := (q.val : K)⁻¹ • stamp ρ
def avg := (q.val : K)⁻¹ • chant ρ
def rpeak := rank (bright ρ)
def rU := rank (avg ρ)
def halfTrace (b : kˣ) := tr (ρ (D b) * avg ρ)
def coeff (g : G) := tr (stamp ρ * ρ g)

lemma char_conj {a b} (h : IsConj a b) : character ρ a = character ρ b := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp h
  symm
  rw [character,map_mul,LinearMap.trace_mul_comm, ← map_mul,inv_mul_cancel_left, character]

lemma coeff_stamp (g : G) : coeff ρ g = stamp (fun a => character ρ (a*g)) := by
  simp [coeff,character,stamp,Finset.sum_mul,sub_mul,map_mul]

lemma D_avg (b) : Commute (ρ (D b)) (avg ρ) := (D_chant ρ b).smul_right _

lemma ufix_avg (v) : Ufix ρ (avg ρ v) := by
  intro x
  rw [avg,LinearMap.smul_apply,map_smul,ufix_chant]

variable [CharZero K]

lemma qne (q : Nat.Primes) : (q.val : K) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero

include K in
lemma injq : Function.Injective (fun v : V => q.val • v) := by
  simp only [← Nat.cast_smul_eq_nsmul K]
  exact smul_right_injective _ (qne _)

lemma Ufix.avg {ρ : G →* End K V} {v} (h : Ufix ρ v) : avg ρ v = v := by
  rw [L.avg,LinearMap.smul_apply,h.chant,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (qne _)]

lemma avg_idem : avg ρ * avg ρ = avg ρ := LinearMap.ext fun v => (ufix_avg ρ v).avg

lemma bright_idem : bright ρ * bright ρ = bright ρ := by
  rw [bright,smul_mul_assoc,mul_smul_comm,stamp_sq,← Nat.cast_smul_eq_nsmul K,
    inv_smul_smul₀ (qne _)]

lemma stamp_eq : stamp ρ = (q.val:K) • bright ρ := by rw [bright,smul_inv_smul₀ (qne _)]

lemma half_char {b : kˣ} (hb : b ≠ 1) : halfTrace ρ b = character ρ (D b) := by
  rw [halfTrace, avg, chant,mul_smul_comm,map_smul, Finset.mul_sum,map_sum]
  simp only [← map_mul ρ, ← character.eq_1, (fun x => char_conj ρ (D_conj hb x)), Finset.sum_const,
    Finset.card_univ,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (qne _)]

lemma half_inv (hc : Central ρ) (b : kˣ) : halfTrace ρ b⁻¹ = halfTrace ρ b := by
  by_cases hb : b = 1
  · rw [hb,inv_one]
  rw [half_char ρ (by simpa using hb),half_char ρ hb, char_conj ρ (D_inverse_conj b)]
  rw [character,character,map_mul,hc,one_mul]

variable [FiniteDimensional K V]

omit [CharZero K] in
lemma char_one : character ρ 1 = finrank K V := by
  rw [character,map_one,LinearMap.trace_one]

lemma trace_avg : tr (avg ρ) = rU ρ := trace_rank (avg_idem ρ)

lemma trace_stamp : tr (stamp ρ) = q.val * (rpeak ρ : K) := by
  rw [stamp_eq,map_smul,trace_rank (bright_idem ρ),smul_eq_mul,rpeak]

lemma rpeak_pos (h : ¬ Flat ρ) : 0 < rpeak ρ := by
  rw [rpeak,Nat.pos_iff_ne_zero,Ne,rank_zero]
  intro he
  refine h fun x => LinearMap.ext fun v => ?_
  have hd := stamp_detect_fix ρ (injq (K := K)) v
    (fun _ => by rw [stamp_eq,he,smul_zero]; rfl) 1 x
  simpa using hd

lemma coeff_one : coeff ρ 1 = q.val * (rpeak ρ : K) := by
  rw [coeff,map_one,mul_one,trace_stamp]

lemma char_upper : character ρ (upper 1) = finrank K V - q.val * (rpeak ρ : K) := by
  have e := stamp_map (tr) ρ
  change tr (stamp ρ) = stamp (character ρ) at e
  rw [stamp_delta (character ρ), char_one,trace_stamp] at e
  · rw [e]; ring
  · exact fun x g => char_conj ρ (isConj_iff.mpr ⟨upper x,rfl⟩).symm

lemma dimension : finrank K V = rU ρ + (q.val - 1) * rpeak ρ := by
  have e : tr (chant ρ) = q.val * (rU ρ : K) := by
    rw [← trace_avg,avg,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (qne _)]
  rw [chant,map_sum,unit_sum] at e
  simp only [← character.eq_1, upper_zero, char_one,
    (fun b : kˣ => char_conj ρ (upper_conj b.ne_zero)),Finset.sum_const,Finset.card_univ,
    Fintype.card_units,ZMod.card,nsmul_eq_mul,Nat.cast_sub q.prop.pos,Nat.cast_one,char_upper] at e
  apply Nat.cast_injective (R := K)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub q.prop.pos,Nat.cast_one]
  apply mul_left_cancel₀ (qne q)
  linear_combination e

lemma peak_bright (hr : rpeak ρ = 1) (v : V) : Peak ρ (coeff ρ) (bright ρ v) := by
  intro g
  rw [← End.mul_apply, ← End.mul_apply, stamp_eq,smul_mul_assoc,smul_mul_assoc,
    sandwich (bright_idem ρ) hr,coeff, stamp_eq, smul_mul_assoc,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,smul_eq_mul]

omit [CharZero K] in
lemma exists_bright (hr : rpeak ρ = 1) : ∃ v, bright ρ v ≠ 0 := by
  by_contra! h
  have h0 : rpeak ρ = 0 := rank_zero.mpr (LinearMap.ext h)
  omega

/-- Law in a peak coefficient system, over general coefficient rings. -/
structure Song {R : Type*} [CommRing R] (f : G → R) : Prop where
  one : f 1 = q.val
  scalar (g b) : f (g * GL2.scalar b) = f g
  mix (a b) : stamp (fun g => f (a*g*b)) = f b * f a

lemma song (hc : Central ρ) (hr : rpeak ρ = 1) : Song (coeff ρ) := by
  refine ⟨by rw [coeff_one,hr,Nat.cast_one,mul_one],fun g b => ?_,fun a b => ?_⟩
  · rw [coeff,map_mul ρ,hc,mul_one]; rfl
  obtain ⟨x,hx⟩ := exists_bright ρ hr
  have hk := peak_bright ρ hr x
  apply smul_left_injective K hx
  let i : K →+ V :=
    ⟨⟨(· • bright ρ x), zero_smul ..⟩,fun _ _ => add_smul ..⟩
  dsimp only
  rw [mul_smul,← hk a,← map_smul (stamp ρ),← map_smul (ρ a),← hk b,stamp_apply _ (ρ b _),
    stamp_map (ρ a),stamp_map (stamp ρ)]
  change i _ = _
  rw [stamp_map i]
  congr 1; funext g
  change coeff ρ _ • bright ρ x = _
  rw [← hk,map_mul,map_mul,End.mul_apply,End.mul_apply]

local instance : Fintype G := Fintype.ofFinite _

def halo (f : G → K) (g : G) := ∑ a, f (a⁻¹*g*a)

def recover (f : G → K) (g : G) :=
  q.val * halo f g / stamp (halo f)

lemma recover_coeff [IsAlgClosed K] [Nontrivial V]
    (hs : simple ρ) (hr : rpeak ρ = 1) :
    recover (coeff ρ) = character ρ := by
  let T := ∑ a, ρ a * stamp ρ * ρ a⁻¹
  obtain ⟨z,hz⟩ := hs.schur T (by
    intro g
    unfold Commute SemiconjBy T
    symm
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => by
      rw [Equiv.coe_mulLeft,mul_assoc _ (ρ _) (ρ _),← map_mul,
        mul_inv_rev,mul_assoc a⁻¹,inv_mul_cancel,mul_one,map_mul]
      simp only [mul_assoc])
  have he (g) : halo (coeff ρ) g = z * character ρ g := by
    have ht : halo (coeff ρ) g = tr (T * ρ g) := by
      unfold T
      rw [halo, Finset.sum_mul,map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coeff,map_mul ρ,map_mul ρ,← mul_assoc,LinearMap.trace_mul_comm]
      simp only [mul_assoc]
    rw [ht,hz,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,character]
  have zn : z ≠ 0 := by
    intro h
    have e := he 1
    simp only [halo,mul_one,inv_mul_cancel,coeff_one,hr,Nat.cast_one,Finset.sum_const,
      Finset.card_univ,h,zero_mul,nsmul_eq_mul] at e
    exact mul_ne_zero (NeZero.ne _) (qne q) e
  have hc : stamp (character ρ) = q.val := by
    have h := coeff_stamp ρ 1
    simpa only [coeff_one,hr,Nat.cast_one,mul_one] using h.symm
  have e : stamp (halo (coeff ρ)) = z * q.val := by
    rw [← hc]
    simp only [stamp, he, Finset.mul_sum,mul_sub]
  funext g
  rw [recover,e,he,div_eq_iff (mul_ne_zero zn (qne _))]
  ring

omit [CharZero K] [FiniteDimensional K V] in
lemma half_eq (b) : halfTrace ρ b =
    (q.val : K)⁻¹ * ∑ x, character ρ (D b * upper x) := by
  rw [halfTrace,avg,chant,mul_smul_comm,Finset.mul_sum,map_smul,map_sum]
  simp [character]

omit [FiniteDimensional K V]
variable {ρ} {S : Submodule K V}

section
omit [CharZero K]
lemma Stable.act_stamp (h : Stable ρ S) (v : S) :
    (stamp h.act v).val = stamp ρ v := by
  rw [stamp_apply,stamp_apply]
  exact stamp_map S.subtype _

lemma Stable.act_chant (h : Stable ρ S) (v : S) :
    (chant h.act v).val = chant ρ v := by
  simp [chant,LinearMap.sum_apply,h.act_apply]

lemma Stable.lift_peak (h : Stable ρ S) {f} {v} (hv : Peak h.act f v) : Peak ρ f v.val :=
  fun g => (h.act_stamp _).symm.trans (congrArg Subtype.val (hv g))

lemma Stable.act_bright (h : Stable ρ S) (v : S) :
    (bright h.act v).val = bright ρ v := by
  simp [bright,h.act_stamp]
end

lemma Peak.coeff {f} {x} (hx : Peak ρ f x) (h : Stable ρ S)
    (hs : S ≤ orbit ρ x) [FiniteDimensional K S] (hr : rpeak h.act = 1) :
    f = coeff h.act := by
  have hl : orbit ρ x ≤ (K ∙ x).comap (bright ρ) := orbit_le fun g => by
    rw [Submodule.mem_comap,bright,LinearMap.smul_apply,hx]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
  obtain ⟨y,hy⟩ := exists_bright h.act hr
  have hz : (bright h.act y).val ≠ 0 := fun e => hy (Subtype.ext e)
  have hm : (bright h.act y).val ∈ K ∙ x := by
    rw [h.act_bright]; exact hl (hs y.prop)
  obtain ⟨z,e⟩ := Submodule.mem_span_singleton.mp hm
  funext g
  apply smul_left_injective K hz
  dsimp only
  rw [← h.lift_peak (peak_bright _ hr y) g, ← e,map_smul,map_smul,hx,smul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
