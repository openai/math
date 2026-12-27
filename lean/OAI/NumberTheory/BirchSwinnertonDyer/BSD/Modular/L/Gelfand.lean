module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Multiplicity and missing characters

Some tools on irreducible representations and their restrictions to a
cyclic group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Module

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

def simple (ρ : G →* End K V) : Prop :=
  ∀ x : V, x ≠ 0 → ∀ S : Submodule K V, (∀ g, ρ g x ∈ S) → ∀ y, y ∈ S

def orbit (ρ : G →* End K V) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun g => ρ g x)

def Stable (ρ : G →* End K V) (S : Submodule K V) : Prop :=
  ∀ g, ∀ ⦃x⦄, x ∈ S → ρ g x ∈ S

variable {ρ : G →* End K V} {S : Submodule K V} {x : V}

def Stable.act (h : Stable ρ S) : G →* End K S where
  toFun g := (ρ g).restrict (h g)
  map_one' := LinearMap.ext fun x => Subtype.ext (show ρ 1 _ = _ from by rw [map_one]; rfl)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext
    (show ρ (a*b) _ = _ from by rw [map_mul]; rfl)

lemma Stable.act_apply (h : Stable ρ S) (g) (x) :
    (h.act g x).val = ρ g x := rfl

lemma orbit_le (h : ∀ g, ρ g x ∈ S) : orbit ρ x ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨_,rfl⟩; apply h)

lemma Stable.orbit_le (h : Stable ρ S) (hx : x ∈ S) : orbit ρ x ≤ S :=
  L.orbit_le (fun g => h g hx)

lemma mem_orbit (ρ : G →* End K V) (x) : x ∈ orbit ρ x :=
  Submodule.subset_span ⟨1, by simp⟩

lemma stable_orbit (ρ : G →* End K V) (x) : Stable ρ (orbit ρ x) :=
  fun g => show orbit ρ x ≤ (orbit ρ x).comap (ρ g) from
    orbit_le fun a => Submodule.subset_span (s := Set.range _) ⟨g*a,by dsimp only; rw [map_mul]; rfl⟩

lemma simple_sub [Finite G] (ρ : G →* End K V) (hx : x ≠ 0) :
    ∃ (S : Submodule K V) (h : Stable ρ S), S ≤ orbit ρ x ∧ Nontrivial S ∧
      FiniteDimensional K S ∧ simple h.act := by
  let w := measure (fun y => finrank K (orbit ρ y))
  let A := {y | y ∈ orbit ρ x ∧ y ≠ 0}
  have hn : A.Nonempty := ⟨x,mem_orbit _ _,hx⟩
  let y := w.wf.min A hn
  have hy : y ∈ A := w.wf.min_mem _ _
  let U := orbit ρ y
  have hu : Stable ρ U := stable_orbit _ _
  have hl : U ≤ orbit ρ x := (stable_orbit _ _).orbit_le hy.1
  have hf : FiniteDimensional K U :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine ⟨U,hu,hl,⟨⟨y,mem_orbit _ _⟩,0,fun e => hy.2 (congrArg Subtype.val e)⟩,hf,?_⟩
  intro z hz T hT b
  have hA : z.val ∈ A := ⟨hl z.prop,fun e => hz (Subtype.ext e)⟩
  have he : orbit ρ z.val = U :=
    Submodule.eq_of_le_of_finrank_le (hu.orbit_le z.prop) (not_lt.mp (w.wf.not_lt_min A hA))
  have hm : U ≤ T.map U.subtype := by
    nth_rw 1 [← he]
    exact orbit_le fun g => ⟨_,hT g,rfl⟩
  obtain ⟨c,hc,e⟩ := hm b.prop
  rwa [← show c = b from Subtype.ext e]

def rank (F : End K V) := finrank K F.range

lemma eigen [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] (T : End K V) :
    ∃ (z : K) (x : V), x ≠ 0 ∧ T x = z • x := by
  obtain ⟨z,h⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  exact ⟨z,x,hx.2,hx.apply_eq_smul⟩

section
variable [IsAlgClosed K] [FiniteDimensional K V]

lemma simple.schur [Nontrivial V] (hs : simple ρ) (T : End K V)
    (h : ∀ g, Commute T (ρ g)) : ∃ z : K, T = z • 1 := by
  obtain ⟨z,x,hx,e⟩ := eigen T
  refine ⟨z,LinearMap.ext fun y => ?_⟩
  change T y = z • y
  rw [← End.mem_eigenspace_iff]
  refine hs x hx _ (fun g => ?_) y
  rw [End.mem_eigenspace_iff,← End.mul_apply,(h g).eq,End.mul_apply,e,map_smul]

lemma simple.corner (hs : simple ρ) (P : End K V)
    (h : ∀ a b, P * ρ a * P * ρ b * P = P * ρ b * P * ρ a * P) : rank P ≤ 1 := by
  cases subsingleton_or_nontrivial P.range
  · exact finrank_le_one 0 fun _ => ⟨0,Subsingleton.elim ..⟩
  have scale (a : G) : ∃ z : K, ∀ y, P (ρ a (P y)) = z • P y := by
    obtain ⟨z,t,ht,e⟩ := eigen ((P * ρ a).restrict (p := P.range) (q := P.range)
      fun x _ => ⟨ρ a x,rfl⟩)
    obtain ⟨u,hu⟩ := t.prop
    have ee : P (ρ a (P u)) = z • P u := by rw [hu]; exact congrArg Subtype.val e
    refine ⟨z,fun y => ?_⟩
    rw [← End.mul_apply, ← End.mem_eigenspace_iff]
    refine hs t.val (fun h0 => ht (Subtype.ext h0))
      (((P * ρ a).eigenspace z).comap P) ?_ y
    intro b
    rw [Submodule.mem_comap,End.mem_eigenspace_iff,← hu]
    have m := congrArg (fun F : End K V => F u) (h a b)
    simp only [End.mul_apply] at m ⊢
    rw [m,ee,map_smul,map_smul]
  obtain ⟨t,ht⟩ := exists_ne (0 : P.range)
  apply finrank_le_one t
  intro y
  rw [← Submodule.mem_span_singleton]
  obtain ⟨v,hv⟩ := y.prop
  rw [← show P.rangeRestrict v = y from Subtype.ext hv]
  refine hs t.val (fun h0 => ht (Subtype.ext h0))
    ((Submodule.span K {t}).comap P.rangeRestrict) (fun g => ?_) v
  obtain ⟨u,hu⟩ := t.prop
  obtain ⟨z,e⟩ := scale g
  rw [Submodule.mem_comap,Submodule.mem_span_singleton]
  exact ⟨z,Subtype.ext (show z • t.val = P (ρ g t.val) from by rw [← hu,e])⟩
end

local notation "tr" => LinearMap.trace K V

section
variable [FiniteDimensional K V] {P : End K V}

lemma rank_zero : rank P = 0 ↔ P = 0 := by
  rw [rank,finrank_eq_zero_iff_of_free,Submodule.subsingleton_iff_eq_bot,LinearMap.range_eq_bot]

lemma trace_rank (hp : P*P=P) : tr P = rank P :=
  (LinearMap.IsIdempotentElem.isProj_range P hp).trace

/-- A rank-one sandwich. -/
lemma sandwich (hp : P*P=P) (hr : rank P = 1) (T : End K V) :
    P*T*P = (tr (P*T)) • P := by
  have : Nontrivial P.range := Module.nontrivial_of_finrank_pos
    (R := K) (by rw [← rank,hr]; decide)
  obtain ⟨x,hx⟩ := exists_ne (0 : P.range)
  have spans := (finrank_eq_one_iff_of_nonzero x hx).mp hr
  have scale (v) : ∃ z : K, z • x.val = P v := by
    obtain ⟨z,e⟩ := Submodule.mem_span_singleton.mp (show P.rangeRestrict v ∈ K ∙ x by
      rw [spans]; trivial)
    exact ⟨z,congrArg Subtype.val e⟩
  obtain ⟨z,hz⟩ := scale (T x)
  have he : P*T*P = z • P := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a,ha⟩ := scale v
    rw [End.mul_apply,End.mul_apply,LinearMap.smul_apply,← ha,map_smul,map_smul,
      ← hz,smul_comm a z]
  have ht := congrArg (tr) he
  rw [LinearMap.trace_mul_comm,← mul_assoc,hp,map_smul,trace_rank hp,hr,Nat.cast_one,
    smul_eq_mul,mul_one] at ht
  rw [he,ht]

end

variable {m : ℕ} [NeZero m] {z : Kˣ}

def phases (K : Type*) [Field K] (m : ℕ) [NeZero m] : Finset Kˣ :=
  (show (rootsOfUnity m K : Set Kˣ).Finite from inferInstanceAs (_root_.Finite (rootsOfUnity m K))).toFinset

lemma mem_phases : z ∈ phases K m ↔ z^m=1 := by
  rw [phases,Set.Finite.mem_toFinset]; rfl

section
variable [IsAlgClosed K] [CharZero K]

lemma phases_card : (phases K m).card = m := by
  rw [phases,← Set.ncard_eq_toFinset_card _ _,← Nat.card_coe_set_eq]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity K m

private lemma sum_zero {j : ℕ} (hj : ¬ m ∣ j) :
    ∑ z ∈ phases K m, z.val ^ j = 0 := by
  obtain ⟨ξ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  obtain ⟨w,rfl⟩ := h.isUnit (NeZero.ne m)
  have e : w^m=1 := Units.ext h.pow_eq_one
  have hn : w.val^j-1 ≠ 0 := sub_ne_zero.mpr (mt (h.dvd_of_pow_eq_one _) hj)
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  rw [sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft w) (fun a => ?_) (fun a _ => ?_)
  · rw [Equiv.coe_mulLeft,mem_phases,mem_phases,mul_pow,e,one_mul]
  · rw [Equiv.coe_mulLeft,Units.val_mul,mul_pow]

private lemma sum_zero_inv {j : ℕ} (hj : ¬ m ∣ j) :
    ∑ z ∈ phases K m, (z⁻¹).val ^ j = 0 := by
  refine Eq.trans ?_ (sum_zero (K := K) hj)
  exact Finset.sum_equiv (Equiv.inv _) (fun a => by simp [mem_phases,inv_pow]) (fun _ _ => rfl)

end

/-- Cyclic character projector. -/
def beam (m : ℕ) (T : End K V) (z : Kˣ) : End K V :=
  (m : K)⁻¹ • ∑ i ∈ Finset.range m, ((z⁻¹).val • T)^i

variable {T : End K V}

lemma beam_left (h : T^m=1) (hz : z ∈ phases K m) :
    T * beam m T z = z.val • beam m T z := by
  let R := (z⁻¹).val • T
  have hr : R^m=1 := by
    rw [smul_pow,h,← Units.val_pow_eq_pow_val,inv_pow,mem_phases.mp hz]
    simp
  have s : R * beam m T z = beam m T z := by
    have e := mul_geom_sum R m
    rw [hr,sub_self,sub_mul,one_mul,sub_eq_zero] at e
    rw [beam,mul_smul_comm,e]
  conv_rhs => rw [← s]
  rw [← smul_mul_assoc,smul_smul,z.mul_inv,one_smul]

lemma beam_comm (m : ℕ) (z : Kˣ) {U : End K V} (h : Commute U T) :
    Commute U (beam m T z) := by
  unfold beam
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ fun _ _ => (h.smul_right _).pow_right _

lemma beam_left_pow (h : T^m=1) (hz : z ∈ phases K m) (j : ℕ) :
    T^j * beam m T z = z.val^j • beam m T z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih,mul_smul_comm,beam_left h hz,smul_smul,pow_succ]

lemma beam_right_pow (h : T^m=1) (hz : z ∈ phases K m) (j : ℕ) :
    beam m T z * T^j = z.val^j • beam m T z := by
  rw [← (beam_comm m z ((Commute.refl T).pow_left j)).eq,beam_left_pow h hz]

variable [CharZero K]

lemma beam_idem (h : T^m=1) (hz : z ∈ phases K m) :
    beam m T z * beam m T z = beam m T z := by
  have e (i : ℕ) : ((z⁻¹).val • T)^i * beam m T z = beam m T z := by
    rw [smul_pow,smul_mul_assoc,beam_left_pow h hz,smul_smul,← mul_pow,z.inv_mul,
      one_pow,one_smul]
  nth_rw 1 [beam]
  rw [smul_mul_assoc,Finset.sum_mul]
  simp only [e,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (NeZero.ne _)]

variable [IsAlgClosed K]

lemma beam_sum (T : End K V) :
    ∑ z ∈ phases K m, beam m T z = 1 := by
  simp only [beam,smul_pow,← Finset.smul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (NeZero.pos _))]
  · simp only [pow_zero,one_smul,Finset.sum_const,phases_card]
    rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (NeZero.ne _)]
  intro j hj hj0
  have hj' : ¬ m ∣ j := fun hd =>
    (Finset.mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd)
  rw [← Finset.sum_smul,sum_zero_inv hj',zero_smul]

variable [FiniteDimensional K V]

lemma beam_trace (h : T^m=1) (j : ℕ) :
    tr (T^j) = ∑ z ∈ phases K m, z.val^j * rank (beam m T z) := by
  rw [← mul_one (T^j),← beam_sum (m := m) T,Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl fun z hz => by
    rw [beam_left_pow h hz,map_smul,smul_eq_mul,trace_rank (beam_idem h hz)]

lemma simple.multiplicity (hs : simple ρ) {g : G} (h : (ρ g)^m=1) (hz : z ∈ phases K m)
    (s : G → G) (hm : ∀ a b, s (a*b) = s b * s a)
    (hc : ∀ a, ∃ j : ℕ, s a * g^j = g^j * a) :
    rank (beam m (ρ g) z) ≤ 1 := by
  let P := beam m (ρ g) z
  have hp : P*P=P := beam_idem h hz
  have sw (a) : P * ρ a * P = P * ρ (s a) * P := by
    obtain ⟨j,e⟩ := hc a
    have h₁ : z.val^j • P = P * (ρ g)^j := (beam_right_pow h hz j).symm
    have h₂ : z.val^j • P = (ρ g)^j * P := (beam_left_pow h hz j).symm
    apply smul_right_injective _ (pow_ne_zero j z.ne_zero)
    dsimp only
    rw [← smul_mul_assoc,← smul_mul_assoc,h₁,← mul_smul_comm,h₂,← map_pow,
      mul_assoc P,← map_mul,← e,map_mul]
    simp only [mul_assoc]
  refine hs.corner P fun a b => ?_
  calc
    _ = P * ρ (s b) * P * ρ (s a) * P := by
      have expand (c d) : P * ρ c * P * ρ d * P =
          (m : K)⁻¹ • ∑ j ∈ Finset.range m,
            (z⁻¹).val^j • (P * ρ (c*g^j*d) * P) := by
        nth_rw 2 [show P = _ from beam.eq_1 m (ρ g) z]
        simp only [smul_pow,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
          map_mul,map_pow,mul_assoc]
      rw [expand,expand]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨i,e⟩ := hc (g^j)
      have f : s (g^j) = g^j := mul_right_cancel (e.trans (Commute.pow_pow_self ..).eq)
      rw [sw,hm,hm,f,← mul_assoc]
    _ = _ := by
      have dup (c d) : P * ρ c * P * ρ d * P = P * ρ c * P * (P * ρ d * P) := by
        simp only [mul_assoc]
        rw [← mul_assoc P P, hp]
      rw [dup,dup b,← sw,← sw]

/-- Multiplicity-free with a prescribed set of missing characters:
if the dimension saturates the bound, get a character formula. -/
lemma beam_bound (h : T^m=1) (hr : ∀ z ∈ phases K m, rank (beam m T z) ≤ 1)
    (A : Finset Kˣ) (ha : A ⊆ phases K m)
    (h0 : ∀ z ∈ A, ∀ x, T x = z.val • x → x = 0) :
    finrank K V + A.card ≤ m ∧
    (finrank K V + A.card = m → ∀ j, ¬ m ∣ j →
      tr (T^j) = - ∑ z ∈ A, z.val^j) := by
  classical
  let B := phases K m \ A
  have hc := Finset.card_sdiff_add_card_eq_card ha
  rw [phases_card] at hc
  change B.card + _ = _ at hc
  have ht (j : ℕ) : tr (T^j) = ∑ z ∈ B, z.val^j * rank (beam m T z) := by
    rw [beam_trace h,← Finset.sum_sdiff ha,add_eq_left]
    refine Finset.sum_eq_zero fun z hz => ?_
    have e : beam m T z = 0 := LinearMap.ext fun x =>
      h0 z hz _ (congrArg (fun t : End K V => t x) (beam_left h (ha hz)))
    rw [rank_zero.mpr e,Nat.cast_zero,mul_zero]
  have hd : finrank K V = ∑ z ∈ B, rank (beam m T z) := by
    have e := ht 0
    simp only [pow_zero,one_mul,LinearMap.trace_one] at e
    exact_mod_cast e
  have hl : ∀ z ∈ B, rank (beam m T z) ≤ 1 := fun z hz => hr z (Finset.mem_sdiff.mp hz).1
  constructor
  · have hi : finrank K V ≤ B.card := by simpa [hd] using Finset.sum_le_sum hl
    omega
  intro he j hj
  have hb := (Finset.sum_eq_sum_iff_of_le hl).mp (by rw [← hd]; simp; omega)
  have hz : tr (T^j) = ∑ z ∈ B, z.val^j := by
    rw [ht]
    exact Finset.sum_congr rfl fun z h₁ => by rw [hb z h₁,Nat.cast_one,mul_one]
  rw [hz,eq_neg_iff_add_eq_zero,Finset.sum_sdiff ha,sum_zero hj]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
