module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.VectorField
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Filtration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

/-! Order of vanishing in an essentially smooth local ring. -/

open IsLocalRing

variable {R S : Type} [CommRing R] [CommRing S]

def vord (R : Type) [CommRing R] [IsLocalRing R] (I : Ideal R) : ℕ∞ :=
  ⨆ n : ℕ, ⨆ (_ : I ≤ maximalIdeal R ^ n), (n : ℕ∞)

section

variable [IsLocalRing R] [IsLocalRing S] {I J : Ideal R}

lemma en_le {a b : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ a → (n : ℕ∞) ≤ b) : a ≤ b := by
  induction a with
  | top => exact (ENat.eq_top_iff_forall_ge.mpr (fun n => h n le_top)).ge
  | coe => exact h _ le_rfl

lemma en_small {a : ℕ∞} {n : ℕ} : a ≤ n ↔ ¬ ((n+1:ℕ) : ℕ∞) ≤ a := by
  induction a with
  | top => simp
  | coe => simp only [_root_.ENat.natCast_le_natCast]; omega

lemma le_vord {n : ℕ} : n ≤ vord R I ↔ I ≤ maximalIdeal R ^ n := by
  refine ⟨fun h => ?_,fun e => le_iSup₂_of_le n e le_rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨m,t⟩ := lt_iSup_iff.mp (show (n : ℕ∞) < vord R I from
      (_root_.ENat.natCast_lt_natCast.mpr n.lt_succ_self).trans_le h)
    obtain ⟨e,t⟩ := lt_iSup_iff.mp t
    exact e.trans (Ideal.pow_le_pow_right (_root_.ENat.natCast_lt_natCast.mp t))

lemma vord_anti (h : I ≤ J) : vord R J ≤ vord R I :=
  en_le fun _ e => le_vord.mpr (h.trans (le_vord.mp e))

lemma vord_zero : vord R I = 0 ↔ I = ⊤ := by
  rw [← nonpos_iff_eq_zero,← _root_.ENat.natCast_zero,en_small,le_vord,
    show (0:ℕ)+1=1 from rfl,pow_one]
  exact ⟨fun h => not_ne_iff.mp (fun e => h (le_maximalIdeal e)),fun e h =>
    Ideal.IsPrime.ne_top' (top_unique (e.symm.trans_le h))⟩

@[simp] lemma vord_one : vord R 1 = 0 := vord_zero.mpr (by simp)

lemma vord_top [IsNoetherianRing R] : vord R I = ⊤ ↔ I = ⊥ := by
  simp only [ENat.eq_top_iff_forall_ge,le_vord,← le_iInf_iff]
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', le_bot_iff]

lemma vord_map_le (p : R →+* S) [IsLocalHom p] : vord R I ≤ vord S (I.map p) := by
  refine en_le fun n h => le_vord.mpr ((Ideal.map_mono (le_vord.mp h)).trans ?_)
  rw [Ideal.map_pow]
  apply pow_le_pow_left'
  rw [Ideal.map_le_iff_le_comap]
  exact fun x hx => show ¬ IsUnit (p x) from fun e => hx ((isUnit_map_iff p x).mp e)

lemma vord_sup : vord R (I ⊔ J) = min (vord R I) (vord R J) := by
  refine le_antisymm (le_min (vord_anti le_sup_left) (vord_anti le_sup_right)) (en_le fun n => ?_)
  simp only [le_min_iff,le_vord,sup_le_iff,imp_self]

end

variable (k : Type) [Field k]

class Fine (k R : Type) [Field k] [CommRing R] [Algebra k R] : Prop
    extends Algebra.FormallySmooth k R, Algebra.EssFiniteType k R

variable [CharZero k] [IsLocalRing R] [Algebra k R] [Fine k R]

lemma clean_max : Clean k (maximalIdeal R) := by
  let f := IsScalarTower.toAlgHom k R (ResidueField R)
  have := Algebra.EssFiniteType.of_surjective f residue_surjective
  rw [← ker_residue]
  exact (clean_ker_iff (p := f) residue_surjective).mpr inferInstance

/-- A vector field detecting a nonzero initial form of positive degree. -/
lemma detect {x} {a : ℕ} (h : x ∈ maximalIdeal R ^ (a+1))
    (ne : x ∉ maximalIdeal R ^ ((a+1)+1)) :
    ∃ d : VF k R, d x ∉ maximalIdeal R ^ (a+1) := by
  by_contra! e
  exact ne ((clean_max k).high (Ideal.pow_le_self (Nat.succ_ne_zero _) h) e)

/-- An element leading in degree a acts injectively on each graded piece. -/
private def Injects (x : R) (a : ℕ) : Prop :=
  ∀ (b : ℕ) (y : R), y ∈ maximalIdeal R ^ b →
    x*y ∈ maximalIdeal R ^ (a + b + 1) → y ∈ maximalIdeal R ^ (b+1)

omit [Fine k R] in
/-- If the derivative's leading form acts injectively, cancel one x from
any power times any y at the level of symbols, by differentiating.
Induction on the degree of y, since `x^(n+1) y = 0` in symbols implies
`x^(n+2) dy = 0`. -/
private lemma cancel_one (d : VF k R) {x} {a : ℕ}
    (hx : x ∈ maximalIdeal R ^ (a+1)) (inj : Injects (d x) a)
    (n b : ℕ) (y : R) (hy : y ∈ maximalIdeal R ^ b)
    (hz : x^(n+1) * y ∈ maximalIdeal R ^ ((n+1)*(a+1) + b + 1)) :
    x^n * y ∈ maximalIdeal R ^ (n*(a+1) + b + 1) := by
  let I := maximalIdeal R
  have pow (r) : x^r ∈ I ^ (r*(a+1)) := by
    rw [Nat.mul_comm,pow_mul]
    exact Ideal.pow_mem_pow hx r
  induction b using Nat.strong_induction_on generalizing n y with
  | h b ih =>
    let w := (n+1)*(a+1) + b
    have t : x^(n+1) * d y + y * ((n+1:R) * x^n * d x) ∈ I ^ w := by
      have t := d.low hz
      rw [d.mul,d.pow] at t
      exact t
    have s : x^(n+1) * d y ∈ I ^ w := by
      cases b with
      | zero => exact Ideal.mul_mem_right _ _ (pow (n+1))
      | succ b =>
        refine ih b b.lt_succ_self (n+1) _ (d.low hy) ?_
        rw [show x^(n+1+1) * d y =
          x * (x^(n+1) * d y + y * ((n+1:R) * x^n * d x)) -
          (n+1:R) * (d x * (x^(n+1) * y)) by ring]
        apply sub_mem
        · rw [show (n+1+1)*(a+1)+b+1 = (a+1) + w by dsimp [w]; ring, pow_add]
          exact Ideal.mul_mem_mul hx t
        · rw [show (n+1+1)*(a+1)+b+1 = a + (w+1) by dsimp [w]; ring, pow_add]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (d.low hx) hz)
    apply inj
    · rw [pow_add]; exact Ideal.mul_mem_mul (pow n) hy
    have unit : IsUnit (n+1 : R) := by
      simpa using ((Nat.cast_ne_zero (R:=k)).mpr (Nat.succ_ne_zero n)).isUnit.map (algebraMap k R)
    rw [← Ideal.unit_mul_mem_iff_mem _ unit, show a+(n*(a+1)+b)+1 = w by dsimp [w]; ring,
      show (n+1:R) * (d x * (x^n * y)) =
        (x^(n+1) * d y + y * ((n+1:R) * x^n * d x)) - x^(n+1) * d y by ring]
    exact sub_mem t s

include k in
private lemma injects_of_exact {x} {a : ℕ} (h : x ∈ maximalIdeal R ^ a)
    (ne : x ∉ maximalIdeal R ^ (a+1)) : Injects x a := by
  induction a generalizing x with
  | zero =>
    have : IsUnit x := by simpa [mem_maximalIdeal] using ne
    intro _ _ _ e
    rwa [zero_add, Ideal.unit_mul_mem_iff_mem _ this] at e
  | succ a ih =>
    obtain ⟨d,hd⟩ := detect k h ne
    intro b y hy e
    simpa using cancel_one k d h (ih (d.low h) hd) 0 b y hy (by simpa using e)

include k
omit [IsLocalRing R] [CharZero k] in
lemma noeth : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R

lemma vord_mul (I J : Ideal R) : vord R (I * J) = vord R I + vord R J := by
  have := noeth (R:=R) k
  cases a : vord R I with
  | top => simp [vord_top, vord_top.mp a]
  | coe n =>
    cases b : vord R J with
    | top => simp [vord_top, vord_top.mp b]
    | coe m =>
      have h := le_vord.mp a.ge
      have g := le_vord.mp b.ge
      rw [← _root_.ENat.natCast_add]
      refine le_antisymm (en_small.mpr fun e => ?_) (le_vord.mpr ?_)
      · obtain ⟨x,hx,u⟩ := Set.not_subset.mp (mt le_vord.mpr (en_small.mp a.le))
        refine en_small.mp b.le (le_vord.mpr fun y hy =>
          injects_of_exact k (h hx) u _ y (g hy) (le_vord.mp e (Ideal.mul_mem_mul hx hy)))
      · rw [pow_add]; exact Ideal.mul_mono h g

lemma vord_pow (I : Ideal R) (m : ℕ) : vord R (I ^ m) = m • vord R I := by
  induction m with
  | zero => simp [vord_zero]
  | succ m ih => rw [pow_succ,vord_mul k,ih,succ_nsmul]

lemma domain : IsDomain R := by
  have := noeth (R:=R) k
  have : NoZeroDivisors R := ⟨fun {x y} e => by
    have h := vord_mul k (Ideal.span {x}) (Ideal.span {y})
    rw [Ideal.span_singleton_mul_span_singleton, e,
      Ideal.span_singleton_eq_bot.mpr rfl,vord_top.mpr rfl] at h
    simpa [ENat.add_eq_top,vord_top,Ideal.span_singleton_eq_bot] using h.symm⟩
  exact NoZeroDivisors.to_isDomain R

lemma vord_delta {I : Ideal R} {n : ℕ} (hn : 0 < n) :
    n ≤ vord R (delta k I) ↔ ((n+1:ℕ) : ℕ∞) ≤ vord R I := by
  rw [le_vord,le_vord]
  exact (clean_max k).delta_high hn

lemma vord_delta_iter {I : Ideal R} {n : ℕ} (hn : 0 < n) (m : ℕ) :
    n ≤ vord R ((delta k)^[m] I) ↔ ((n+m:ℕ) : ℕ∞) ≤ vord R I := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',vord_delta _ hn,ih (Nat.succ_pos _),
      show n+1+m=n+(m+1) by omega]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
