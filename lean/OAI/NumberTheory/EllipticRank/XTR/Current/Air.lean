module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

abbrev base := SlackN 700000000
abbrev root := SlackS 700000000

/-- A log-cardinality manageable type. -/
class Air (I : NSA.Obj.{0}) : Prop where
  finite : HFinite I
  size : ∃ n : ℕˢ, root.Mod n ∧ hcard I ≤ 2^n

namespace Air

private theorem exp_bound (i n : ℕˢ) (h : i ≤ 2^n) : (i : ℝˢ) ≤ hexp n := by
  standardize with h
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact le_trans (show (i:ℝ) ≤ 2 ^ n by exact_mod_cast h)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)

theorem log (I : NSA.Obj.{0}) [Air I] : root.Mod (hlog (hcard I)) := by
  obtain ⟨n,m,h⟩ := Air.size (I := I)
  have b (i : ℕˢ) (e : (i:ℝˢ) ≤ hexp n) : 0 ≤ hlog i ∧ hlog i ≤ n := by
    standardize with e
    cases i with
    | zero => simp
    | succ _ => exact ⟨Real.log_nonneg (by simp), (Real.log_le_iff_le_exp (by positivity)).mpr e⟩
  trop only [m,b _ (exp_bound _ _ h)]

end Air

scoped instance (priority := 10) (I : NSA.Obj.{0}) [Air I] : Testable I := by
  have := Air.finite (I := I)
  obtain ⟨n,m,h⟩ := Air.size (I := I)
  have b : (n:ℝˢ) ≤ Slack 1 := by unfold root at *; trop
  have d : hexp n ≤ Cloud 1 := by unfold Cloud; standardize with b; exact Real.exp_le_exp.mpr b
  rw [testable_iff_card]
  trop [Air.exp_bound _ _ h]

variable {I J : NSA.Obj.{0}}

instance (priority := low) [root.Small I] : Air I :=
  ⟨root.small_hFinite I, hcard I,root.small_mod I, by
    standardize; exact (Nat.lt_two_pow_self).le⟩

instance [Air I] [Air J] : Air (I ×ᵢ J) := by
  obtain ⟨m,r,b⟩ := Air.size (I := I)
  obtain ⟨n,s,d⟩ := Air.size (I := J)
  refine ⟨inferInstance,m+n,by push_cast; trop,?_⟩
  standardize with b d
  rw [Nat.card_prod,pow_add]; gcongr

instance [root.Small I] [Air J] : Air (I ⟶ᵢ J) := by
  obtain ⟨n,s,d⟩ := Air.size (I := J)
  refine ⟨inferInstance,n*hcard I,by push_cast; trop [root.small_mod I],?_⟩
  have i : HFinite I := inferInstance
  have j : HFinite J := inferInstance
  standardize with d i j
  rw [Nat.card_fun,pow_mul]; gcongr

instance [root.Small I] : Air (HFinset I) := by
  have i : HFinite I := inferInstance
  refine ⟨by standardize with i; let := Fintype.ofFinite I; infer_instance, hcard I, root.small_mod I,?_⟩
  standardize with i
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem pen (I : Type) [Finite I] : Nat.card (I ≃ I) ≤ 2^(Nat.card I)^2 := by
  calc
    _ ≤ Nat.card (I → I) := Nat.card_le_card_of_injective _ DFunLike.coe_injective
    _ ≤ (2 ^ Nat.card I)^Nat.card I := by rw [Nat.card_fun]; gcongr; exact Nat.lt_two_pow_self.le
    _ = 2^(Nat.card I)^2 := by rw [← pow_mul]; ring_nf

instance [root.Small I] : Air (HPerm I) := by
  have i : HFinite I := inferInstance
  refine ⟨by standardize with i; infer_instance, (hcard I)^2,
    by push_cast; trop [root.small_mod I],?_⟩
  standardize with i
  exact pen I

/-- Growth scale containing root. -/
class Breeze (G : Scale) : Prop where
  le : root ≤ G

/- Not instance (could loop). -/
theorem lift_small (G : Scale) [b : Breeze G] (I : NSA.Obj.{0}) [root.Small I] : G.Small I :=
  ⟨inferInstance,(root.small_mod I).mono b.le⟩
