module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.GW

/-!
# Linear bounds
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer LaurentSeries
variable {p : ℕ} {A R : Type} [CommRing A] [CommRing R]

lemma order_bound {S : Subring A} (x : Weak p S) (f : A →+* LaurentSeries R)
    (h : ∀ a ∈ S, HasOrder (f a) 0) :
    ∃ c : ℕ, ∀ n, ∃ a,
      Weak.reduce p S n x = ModPower.mk p n a ∧ HasOrder (f a) (-(c*n : ℤ)) := by
  obtain ⟨y,hy,rfl⟩ := Weak.exists_series x
  obtain ⟨s,hs,hdeg⟩ := hy
  obtain ⟨b,hb⟩ := (hs.image (fun a => (f a).order)).bddBelow
  let c := (-b).toNat
  have e {n : ℕ} {a} (ha : Deg S s n a) : HasOrder (f a) (-(c*n : ℤ)) := by
    induction ha with
    | const hm => exact (h _ hm).mono (neg_nonpos.mpr (by positivity))
    | @step n z _ hz _ ih =>
      rw [map_mul, Nat.cast_add, Nat.cast_one, mul_add_one, add_comm, neg_add]
      exact ((hasOrder_order (f z)).mono
        (le_trans (show -(c:ℤ) ≤ b by dsimp [c]; omega) (hb ⟨_,hz,rfl⟩))).mul ih
    | add _ _ ih jh => rw [map_add]; exact ih.add jh
  refine ⟨c, fun n => ⟨Digits.cut p y n, ?_, e (Digits.cut_deg p y hdeg n)⟩⟩
  exact Weak.reduce_series p (show Growth S y from ⟨s, hs, hdeg⟩) n

variable [Fact p.Prime]

lemma GW.order (x : GW p) (v : Bool) :
    ∃ c : ℕ, ∀ n, HasOrder (ι v (rGWn p n x)) (-(c*n : ℤ)) := by
  obtain ⟨c,h⟩ := order_bound (p := p) (S := ⊥) (A := LaurentPolynomial ℤ) x (ι v) (by
    intro a ha
    obtain ⟨z,rfl⟩ := Subring.mem_bot.mp ha
    rw [map_intCast, ← map_intCast (HahnSeries.C : ℤ →+* LaurentSeries ℤ)]
    exact hasOrder_C _)
  refine ⟨c, fun n => ?_⟩
  obtain ⟨a,e,ha⟩ := h n
  erw [rGWn, weakReduce, RingHom.comp_apply, e, ModPower.factor_mk, ← Lmap_ι, Lmap_eq]
  exact ha.mapHom _

/-- Modulo pⁿ, support in the closed interval with endpoints ±cn. -/
def GW.Support (x : GW p) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (i : ℤ), c*n < i.natAbs → (rGWn p n x).coeff i = 0

lemma GW.Support.dvd {x : GW p} {c} (h : x.Support c)
    {n : ℕ} {i : ℤ} (hl : c*n < i.natAbs) : (p:ℤ_[p])^n ∣ x.coeff i := by
  rw [← ModPower.mk_eq_zero, ← coeff_rGWn]
  exact h _ _ hl

lemma GW.Support.mono {x : GW p} {c d} (h : x.Support c) (le : c ≤ d) :
    x.Support d := fun n i hl => h n i (lt_of_le_of_lt (Nat.mul_le_mul_right _ le) hl)

lemma GW.exists_support (x : GW p) : ∃ c, x.Support c := by
  obtain ⟨c,hc⟩ := x.order false
  obtain ⟨d,hd⟩ := x.order true
  refine ⟨max c d, fun n i hi => ?_⟩
  rcases le_total i 0 with h|h
  · have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (le_max_left c d)) hi
    have l : i < -(c*n : ℤ) := by rw [← Nat.cast_mul]; omega
    simpa [coeff_ι, sgn] using (hc n).coeff_eq_zero l
  · have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (le_max_right c d)) hi
    have l : -i < -(d*n : ℤ) := by rw [← Nat.cast_mul]; omega
    simpa [coeff_ι, sgn] using (hd n).coeff_eq_zero l

lemma GW.exists_support_uniform {I : Sort*} [Finite I] (x : I → GW p) :
    ∃ c, ∀ i, (x i).Support c := by
  choose c h using fun i => (x i).exists_support
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, fun i => (h i).mono (hb ⟨i,rfl⟩)⟩

lemma GW.exists_support_matrix {I J : Type*} [Finite I] [Finite J] (x : Matrix I J (GW p)) :
    ∃ c, ∀ i j, (x i j).Support c := by
  obtain ⟨c,h⟩ := exists_support_uniform (fun t : I × J => x t.1 t.2)
  exact ⟨c, fun i j => h (i,j)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
