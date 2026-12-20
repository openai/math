module
public import OAI.NumberTheory.BSD.C02.LA.Portfolio
public import OAI.NumberTheory.BSD.C02.LA.Warm
public import OAI.NumberTheory.BSD.C02.Tent.Cloth

/-!
# Energy under Bell equivalence

If the tensors are equivalent as bells, we get the same asymptotic
expansion. In particular our emission criterion follows from Bell
equivalence after shear.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter
open scoped Classical RankCircuits
open RankCircuits (Cp)
open RankCircuits.Bose

namespace Silk

variable {p : Nat.Primes}

private lemma bill_pure {t : ℕ+} (P : Bell.Rate p t) (x : Bell.Dev (Cp p)) :
    P.bill (.pure LinearMap.id) x = x.price P.P :=
  Device.price_eq P.P (.punitProd _) (fun _ _ _ h => h.2) (fun _ => rfl) (fun _ => zero_add _)

variable {x y : ℕ+ → Silk Arena2 (Cp p)}

lemma warm_le_of_bell_le (h : bell p x ≤ bell p y)
    (hx : ∀ t, (x t).val ≠ 0) (hy : ∀ t, (y t).val ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in divF, ∀ P : Bell.Rate p t, (x t).warm P ≤ (y t).warm P + ε := by
  filter_upwards [Bell.mk_le.mp h ε hε] with t ht P
  specialize ht P (.pure LinearMap.id)
  rw [bill_pure, bill_pure] at ht
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_warm P (hx _), coe_warm P (hy _)]
  exact ht

lemma warm_near_of_bell_eq (h : bell p x = bell p y)
    (hx : ∀ t, (x t).val ≠ 0) (hy : ∀ t, (y t).val ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in divF, ∀ P : Bell.Rate p t, |(x t).warm P - (y t).warm P| ≤ ε := by
  filter_upwards [warm_le_of_bell_le h.le hx hy hε, warm_le_of_bell_le h.ge hy hx hε]
    with t ht kt P
  exact abs_le.mpr (by constructor <;> linarith only [ht P, kt P])

end Silk

namespace Note
variable {p : Nat.Primes} {M : Scale} {A : Row ℕ+} {x y x' y' : Note p A} {D E : ℝ}

/-- Energy is invariant under bell equivalence in either argument,
including the left thanks to translation equivariance. -/
lemma Energy.congr_bell (h : Energy M x y D)
    (hx : x.Fits) (hy : y.Fits) (hx' : x'.Fits) (hy' : y'.Fits)
    (ex : ∀ᶠ n in divF, ∀ d, Silk.bell p (x n d) = Silk.bell p (x' n d))
    (ey : ∀ᶠ n in divF, ∀ d, Silk.bell p (y n d) = Silk.bell p (y' n d)) :
    Energy M x' y' D := by
  apply h.congr
  filter_upwards [ex, ey] with n ex ey d H _ ε hε
  have eq : Silk.bell p (fun t => Silk.cross H (x n d t) (y n d t)) =
            Silk.bell p (fun t => Silk.cross H (x' n d t) (y' n d t)) := by
    rw [Silk.bell_cross, Silk.bell_cross, ex, ey]

  filter_upwards [Silk.warm_near_of_bell_eq eq
    (fun t => (hx.free n d t).cross_ne_zero (hy.free n d t) H)
    (fun t => (hx'.free n d t).cross_ne_zero (hy'.free n d t) H)
    hε] with t ht P
  unfold contrast
  rw [sub_sub_sub_cancel_right]
  exact ht P

lemma Tilt.energy {e : Row.Iso A A} (h : x.Tilt e) (hx : x.Funded M D) :
    Energy M x (x.reindex e) 0 :=
  hx.self.congr_bell hx.fits hx.fits hx.fits (hx.fits.reindex e)
    (.of_forall fun _ _ => rfl) (h.mono fun _ hn d => (hn d).symm)

open HeckeWeil.Ent in
lemma emits_of_tilt {U V : Reg M.ent} {x : Note p (letter U)} {y : Note p (letter V)}
    {f : Value U V} (hx : x.Funded M D) (hy : y.Funded M E)
    (h : (x.prod y).Tilt (Gate.shear f)) :
    x.Emits f y :=
  h.energy (hx.prod hy)

end Note

/-! ### Origins -/

open ExtendedRiemannHypothesis Transcendence.Tensor

namespace Silk

lemma warm_cross_record {p : Nat.Primes} {t : ℕ+} (P : Bell.Rate p t)
    (U : Slot) (H : ℝ) :
    (cross H (record (Cp p) U 0) (record (Cp p) U 0)).warm P =
      |H| * Real.log (Nat.card U) := by
  let a := BSD.C02.loc (wall H)
  let b := BSD.C02.loc 0
  rw [warm, cross, offset, send_join, send_record, zero_add, send_record, send_record]
  change (P.P.sector (Layout.wire a b U) (fun _ => 0 + 0)
    (fun i => ∑ j, (if i.1 = j then 1 else 0) * (if i.2 = j then 1 else 0))).toReal = _
  have e : (fun i : U × U => ∑ j, (if i.1 = j then 1 else 0) * (if i.2 = j then 1 else 0))
      = wire U (Cp p) := by
    funext ⟨i,j⟩
    simp [wire]
  have hwire : wire U (Cp p) ≠ 0 := by
    intro h
    obtain ⟨u⟩ := U.ne
    simpa [wire] using congrFun h (u,u)
  rw [e, add_zero, P.P.sector_zero_score _ hwire, EReal.toReal_coe]
  rw [Layout.wire, P.P.real_pair, P.metric]
  rw [rho_loc, dist_zero_right, LinearIsometry.norm_map, Real.norm_eq_abs]

end Silk

namespace Note

variable (p : Nat.Primes) (A : Row ℕ+) (M : Scale)

lemma energy_origin : Energy M (origin p A) (origin p A) 0 := by
  refine ⟨fun _ => 0, by simp, 0, .of_forall fun n => ⟨le_rfl, fun d H hH => ?_⟩⟩
  refine ⟨0, ?_, by simp⟩
  intro ε hε
  exact .of_forall fun t P => by
    unfold contrast origin
    rw [Silk.warm_cross_record, abs_of_pos hH, sub_self, sub_zero, abs_zero]
    exact hε

lemma funded_origin : (origin p A).Funded M 0 :=
  ⟨fits_origin .., energy_origin .., energy_origin .., energy_origin ..⟩

lemma bell_staff_zero (n d : ℕ+) :
    Silk.bell p (origin p A n d) = Silk.bell p (staff p A 0 n d) := by
  unfold origin staff
  rw [Silk.bell_record, Silk.bell_staff, mul_zero, zero_div, map_zero]
  simp only [mul_zero, neg_zero, zero_div, Bell.cash_zero, mul_one]
  exact (Bell.stock_record ..).idem.symm

lemma funded_staff_zero : (staff p A 0).Funded M 0 := by
  have ho := fits_origin p A
  have hs := fits_staff p A 0
  have e := energy_origin p A M
  have h := Eventually.of_forall (f := divF) (bell_staff_zero p A)
  exact ⟨hs, e.congr_bell ho ho hs hs h h,
    e.congr_bell ho ho hs ho h (.of_forall fun _ _ => rfl),
    e.congr_bell ho ho ho hs (.of_forall fun _ _ => rfl) h⟩

end Note
end OAI.NumberTheory.BSD.C02
