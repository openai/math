module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Length
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Elementary torsion bookkeeping for the leading coefficient calculation. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function AddCommGroup

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {ℓ n : ℕ}

/-- The ℓ^n layer. -/
abbrev layer (ℓ n : ℕ) (X : Type*) [AddCommGroup X] :=
  ((ℓ ^ n) • AddMonoidHom.id X).ker

lemma mem_layer {x : X} : x ∈ layer ℓ n X ↔ ℓ ^ n • x = 0 := Iff.rfl

lemma layer_le_primary : layer ℓ n X ≤ primaryComponent X ℓ :=
  fun _ hx => ⟨n,hx⟩

lemma primary_of_pow {x : X} (h : ℓ ^ n • x ∈ primaryComponent X ℓ) :
    x ∈ primaryComponent X ℓ := by
  obtain ⟨i,h⟩ := h
  exact ⟨i+n,by rwa [pow_add,mul_smul]⟩

lemma primary_map (f : X →+ Y) {x : X} (h : x ∈ primaryComponent X ℓ) :
    f x ∈ primaryComponent Y ℓ := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,by rw [← map_nsmul,h,map_zero]⟩


lemma primary_inj {f : X →+ Y} (hf : Injective f) {x : X} (h : f x ∈ primaryComponent Y ℓ) :
    x ∈ primaryComponent X ℓ := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,hf (by rw [map_nsmul,h,map_zero])⟩

lemma kill_mono {x : X} {m : ℕ} (h : n ≤ m) (hx : ℓ ^ n • x = 0) : ℓ ^ m • x = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,pow_add,mul_smul,hx,smul_zero]

lemma layer_mono {m : ℕ} (h : n ≤ m) : layer ℓ n X ≤ layer ℓ m X :=
  fun _ => kill_mono h

/-- One strict improvement on a torsion annihilator controls all levels. -/
lemma kill_stop {t : ℕ} (lt : t < n)
    (h : ∀ x : X, ℓ ^ n • x = 0 → ℓ ^ t • x = 0)
    {x : X} (hx : x ∈ primaryComponent X ℓ) : ℓ ^ t • x = 0 := by
  obtain ⟨m,hm⟩ := hx
  induction m generalizing x with
  | zero => exact kill_mono (Nat.zero_le _) hm
  | succ m ih =>
    rw [pow_succ,mul_smul] at hm
    apply h
    exact kill_mono (show t + 1 ≤ n from lt) (by rw [pow_succ,mul_smul]; exact ih hm)

/-- Primary lift across maps with finite kernel. -/
lemma primary_lift (f : X →+ Y) [Finite f.ker] (x : X) (hy : f x ∈ primaryComponent Y ℓ) :
    ∃ y ∈ primaryComponent X ℓ, f y = f x := by
  obtain ⟨n,h⟩ := hy
  let a (i : ℕ) : f.ker :=
    ⟨ℓ ^ ((i+1)*n) • x, by
      change f _ = 0
      rw [map_nsmul, Nat.succ_mul,pow_add,mul_smul,h,smul_zero]⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite a
  wlog hij : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨x - ℓ ^ ((d+1)*n) • x, ⟨(i+1)*n,?_⟩, ?_⟩
  · rw [smul_sub,sub_eq_zero,← mul_smul,← pow_add,← add_mul,
      show i+1+(d+1) = i+d+1+1 by omega]
    exact congrArg Subtype.val e
  · rw [map_sub,map_nsmul,Nat.succ_mul,pow_add,mul_smul,h,smul_zero,sub_zero]

variable [Fact ℓ.Prime]

lemma kill_len [Finite X] (hx : len ℓ X ≤ n) {x : X}
    (h : x ∈ primaryComponent X ℓ) : ℓ ^ n • x = 0 := by
  obtain ⟨a,ha⟩ := mem_primaryComponent_iff_addOrderOf.mp h
  have d := addOrderOf_dvd_natCard x
  rw [ha,padicValNat_dvd_iff_le Nat.card_pos.ne'] at d
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ha]
  exact pow_dvd_pow _ (d.trans (Int.ofNat_le.mp hx))

lemma kill_in [Finite (primaryComponent X ℓ)] (hx : len ℓ (primaryComponent X ℓ) ≤ n)
    {x : X} (h : x ∈ primaryComponent X ℓ) : ℓ ^ n • x = 0 :=
  congrArg Subtype.val (kill_len hx (x := ⟨x,h⟩) (primary_inj (AddSubgroup.subtype_injective _) h))

lemma len_primary [Finite X] : len ℓ (primaryComponent X ℓ) = len ℓ X := by
  let P := primaryComponent X ℓ
  rw [len_subgroup _ P]
  suffices hz : len ℓ (X ⧸ P) = 0 by rw [hz,zero_add]
  rw [len, Int.natCast_eq_zero]
  apply padicValNat.eq_zero_of_not_dvd
  let := Fintype.ofFinite (X ⧸ P)
  rw [Nat.card_eq_fintype_card]
  intro hd
  obtain ⟨x,h⟩ := exists_prime_addOrderOf_dvd_card ℓ hd
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective P x
  have hx : ℓ^1 • x ∈ P := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (QuotientAddGroup.mk' P) _ = 0
    rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero,h,pow_one]
  have e : (QuotientAddGroup.mk' P) x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (primary_of_pow hx)
  rw [e,addOrderOf_zero] at h
  exact (Fact.out : ℓ.Prime).ne_one h.symm


/-- Globalize simultaneous primary length identities.
Valuations of a single positive rational ensure finite support. -/
lemma global_card (hx : IsAddTorsion X) (q : ℚ) (hq : 0 < q)
    (h : ∀ p : ℕ, p.Prime → Finite (primaryComponent X p) ∧
      len p (primaryComponent X p) = padicValRat p q) :
    Finite X ∧ (Nat.card X : ℚ) = q := by
  obtain ⟨a,b,ha,hb,rfl⟩ : ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ (a:ℚ)/b = q := by
    have hn := Rat.num_pos.mpr hq
    refine ⟨q.num.toNat,q.den, by omega,q.den_nz,?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]
  have eq (p : ℕ) (hp : p.Prime) :
      len p (primaryComponent X p) =
        (padicValNat p a : ℤ) - padicValNat p b := by
    have : Fact p.Prime := ⟨hp⟩
    rw [(h p hp).2, padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hb)]
    simp
  have : Finite X := by
    by_contra hf
    have : Infinite X := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq X (a+1)
    let H := AddSubgroup.closure (s : Set X)
    have : Finite H := finite_of_fg_isAddTorsion _ (IsAddTorsion.addSubgroup hx H)
    have bound : Nat.card H ≤ a := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero ha)
        ((Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' ha).mp fun p hp => ?_)
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, ← Int.ofNat_le]
      change len p H ≤ _
      have : Fact p.Prime := ⟨hp⟩
      have := (h p hp).1
      let f := (H.subtype.comp (primaryComponent H p).subtype).codRestrict
        (primaryComponent X p) (fun x => primary_map H.subtype x.property)
      have inj : Injective f :=
        fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : primaryComponent X p => z.val) e))
      have t := len_le_inj p inj
      rw [len_primary, eq p hp] at t
      omega
    let i : s → H := fun x => ⟨_, AddSubgroup.subset_closure x.2⟩
    have t := Nat.card_le_card_of_injective i (fun _ _ hx => Subtype.ext (congrArg (fun z : H => z.val) hx))
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at t
    omega
  refine ⟨this,(eq_div_iff (by exact_mod_cast hb)).mpr ?_⟩
  rw [← Nat.cast_mul]
  congr 1
  refine Nat.eq_of_factorization_eq (mul_ne_zero Nat.card_pos.ne' hb) ha (fun p => ?_)
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,padicValNat.mul Nat.card_pos.ne' hb]
    have t := eq p hp
    rw [len_primary,len] at t
    omega
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
