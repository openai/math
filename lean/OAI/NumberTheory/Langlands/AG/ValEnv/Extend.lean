module

public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.Langlands.AG.ValEnv.Dominate

/-!
# Extending to an algebraically closed valued field

Also a criterion: a map between two real valuation rings induces
a value-preserving extension as soon as the value matches on a
single nonunit (nonzero on both sides).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.ValEnv
open CategoryTheory IsLocalRing

variable {k : Type} [CommRing k]
  {A B C : ValEnv k}

namespace Ext
variable (e : A.Ext B)

lemma ne_r {x : A.R} (hx : x ≠ 0) : e.r x ≠ 0 := by
  apply B.ι_eq_zero.not.mp
  rw [e.comm]
  exact (map_ne_zero e.j.hom).mpr (A.ι_eq_zero.not.mpr hx)

lemma inj_r : Function.Injective e.r.hom :=
  (injective_iff_map_eq_zero e.r.hom).mpr fun _ => not_imp_not.mp (fun h => e.ne_r h)

lemma val_r {x : A.R} (hx : x ≠ 0) : B.val (B.ι (e.r x)) = A.val (A.ι x) := by
  rw [e.comm, e.val (A.ι_eq_zero.not.mpr hx)]

lemma isLocal_r : IsLocalHom e.r.hom.toRingHom := by
  constructor
  intro x h
  have hx : x ≠ 0 := fun hh => h.ne_zero (by rw [hh, map_zero])
  rw [← A.val_eq_zero_iff (A.ι_eq_zero.not.mpr hx), ← e.val_r hx]
  exact B.val_isUnit h

def thenExt (f : B.Ext C) : A.Ext C where
  r := e.r ≫ f.r
  j := e.j ≫ f.j
  comm x := (f.comm _).trans (congrArg f.j (e.comm x))
  val hx := (f.val ((map_ne_zero e.j.hom).mpr hx)).trans (e.val hx)

end Ext

namespace Calibrate
variable (A)

lemma div {x y : A.K} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.val (x/y) = A.val x - A.val y := by
  rw [div_eq_mul_inv, A.val_mul hx (inv_ne_zero hy), A.val_inv hy, sub_eq_add_neg]

lemma pow {x : A.K} (hx : x ≠ 0) (n : ℕ) :
    A.val (x^n) = n • A.val x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, A.val_mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

lemma zpow {x : A.K} (hx : x ≠ 0) (n : ℤ) :
    A.val (x^n) = n • A.val x := by
  cases n with
  | ofNat n => change A.val (x ^ (n : ℤ)) = (n : ℤ) • _;rw [zpow_natCast, natCast_zsmul, pow A hx]
  | negSucc n =>
    rw [zpow_negSucc, A.val_inv (pow_ne_zero _ hx), pow A hx, negSucc_zsmul]

lemma divides_power {x t : A.R} (hx : x ≠ 0) (ht : t ≠ 0) (hp : 0 < A.val (A.ι t)) :
    ∃ n : ℕ, x ∣ t^n := by
  obtain ⟨n, hn⟩ := Archimedean.arch (A.val (A.ι x)) hp
  have hx := A.ι_eq_zero.not.mpr hx
  have ht := A.ι_eq_zero.not.mpr ht
  obtain ⟨a, ha⟩ := (A.mem (div_ne_zero (pow_ne_zero n ht) hx)).mp
    (by rw [div A (pow_ne_zero n ht) hx, pow A ht]; exact sub_nonneg.mpr hn)
  refine ⟨n, a, A.inj ?_⟩
  rw [A.ι_mul, ha, mul_div_cancel₀ _ hx]
  exact map_pow A.ι.hom _ _

variable {A}

lemma aligned_le (j : A.K →ₐ[k] B.K)
    (h : ∀ x, x ≠ 0 → 0 ≤ A.val x → 0 ≤ B.val (j x))
    {t : A.K} (ht : t ≠ 0) (hp : 0 < A.val t) (he : B.val (j t) = A.val t)
    {x} (hx : x ≠ 0) : A.val x ≤ B.val (j x) := by
  by_contra! hh
  obtain ⟨n, hn⟩ := Archimedean.arch (A.val t) (sub_pos.mpr hh)
  rw [smul_sub] at hn
  obtain ⟨m, hm, hm'⟩ := (existsUnique_sub_zsmul_mem_Ico hp (n • A.val x) 0).exists
  have a := h (x^n / t^m) (div_ne_zero (pow_ne_zero _ hx) (zpow_ne_zero _ ht))
    (by rw [div A (pow_ne_zero _ hx) (zpow_ne_zero _ ht), pow A hx, zpow A ht];exact hm)
  have hjx := (map_ne_zero j).mpr hx
  have hjt := (map_ne_zero j).mpr ht
  rw [map_div₀, map_pow, map_zpow₀, div B (pow_ne_zero _ hjx) (zpow_ne_zero _ hjt),
    pow B hjx, zpow B hjt, he] at a
  rw [zero_add] at hm'
  exact (hm'.trans_le hn).not_ge (sub_le_sub_left (sub_nonneg.mp a) _)

lemma yieldsExt (r : A.R ⟶ B.R) {t : A.R} (ht : t ≠ 0) (hp : 0 < A.val (A.ι t))
    (hn : r t ≠ 0) (he : B.val (B.ι (r t)) = A.val (A.ι t)) :
    ∃ e : A.Ext B, e.r = r := by
  have hi : Function.Injective r.hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    obtain ⟨n, hd⟩ := divides_power A h ht hp
    have := map_dvd r.hom hd
    rw [hx, map_pow, zero_dvd_iff] at this
    exact pow_ne_zero _ hn this
  have hi' : Function.Injective (B.ι.hom.comp r.hom) := B.inj.comp hi
  let j : A.K →ₐ[k] B.K := IsFractionRing.liftAlgHom hi'
  have comm (x) : B.ι (r x) = j (A.ι x) := (IsFractionRing.lift_algebraMap hi' x).symm
  refine ⟨⟨r, CommAlgCat.ofHom j, comm, ?_⟩, rfl⟩
  have h (x) (hx : x ≠ 0) (h : 0 ≤ A.val x) : 0 ≤ B.val (j x) := by
    apply (B.mem ((map_ne_zero j).mpr hx)).mpr
    obtain ⟨a, rfl⟩ := (A.mem hx).mp h
    exact ⟨_, comm a⟩
  intro x hx
  rw [comm] at he
  have hle {x} := aligned_le j h (A.ι_eq_zero.not.mpr ht) hp he (x := x)
  refine le_antisymm ?_ (hle hx)
  have := hle (inv_ne_zero hx)
  rw [map_inv₀, A.val_inv hx, B.val_inv ((map_ne_zero j).mpr hx)] at this
  exact neg_le_neg_iff.mp this

def trivialField (K : Type) [Field K] [Algebra k K] : ValEnv k where
  R := CommAlgCat.of k K
  K := CommAlgCat.of k K
  ι := 𝟙 _
  field := Field.toIsField K
  inj := Function.injective_id
  val _ := 0
  val_mul _ _ := (zero_add _).symm
  mem _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => le_rfl⟩

end Calibrate

theorem extend_algClosed (A : ValEnv k) :
    ∃ B, Nonempty (A.Ext B) ∧ IsAlgClosed B.K := by
  by_cases h : ∀ x, x ≠ 0 → A.val x = 0
  · let K := AlgebraicClosure A.K
    let B : ValEnv k := Calibrate.trivialField K
    let j : A.K ⟶ B.K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.K K)
    exact ⟨B, ⟨⟨A.ι ≫ j, j, fun _ => rfl, fun hx => (h _ hx).symm⟩⟩,
      @IsAlgClosed.of_ringEquiv K _ B.K B.instFieldCarrierK (.refl _) _⟩
  push Not at h
  obtain ⟨x, hx, hv⟩ := h
  obtain ⟨y, hy, hp⟩ : ∃ y ≠ 0, 0 < A.val y := by
    rcases lt_or_gt_of_ne hv with hl|hg
    · exact ⟨_, inv_ne_zero hx, by rw [A.val_inv hx]; exact neg_pos.mpr hl⟩
    exact ⟨_, hx, hg⟩
  obtain ⟨t, rfl⟩ := (A.mem hy).mp hp.le
  have ht := A.ι_eq_zero.not.mp hy
  obtain ⟨B, r, hB, hn, he⟩ := prescribe (A := A.R) (t := t)
    (fun h => hp.ne' (A.val_isUnit h)) (mt isNilpotent_iff_eq_zero.mp ht) hp
  obtain ⟨e, -⟩ := Calibrate.yieldsExt r ht hp (B.ι_eq_zero.not.mp hn) he
  exact ⟨B, ⟨e⟩, hB⟩

end OAI.NumberTheory.Langlands.AG.ValEnv
