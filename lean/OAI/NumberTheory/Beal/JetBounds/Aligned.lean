module

public import OAI.NumberTheory.Beal.JetBounds.Jet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}

namespace Strip
open Profile MeasureTheory

/-- Supported on the band with at least the given energy there. -/
def High (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  g.On D ∧ ∀ r ∈ D, t ≤ r * g r

theorem High.mono (h : g.High D t) {v : ℝ} (hle : v ≤ t) : g.High D v :=
  ⟨h.1, fun r hr => hle.trans (h.2 r hr)⟩

theorem tilt_energy (g : Strip b) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    r * g.tilt t r = max 0 (r * g r - t) := by
  rw [tilt_apply g ht hr, mul_max_of_nonneg _ _ hr.le, mul_zero,
    mul_sub, mul_div_cancel₀ _ hr.ne']

theorem High.tilt {v : ℝ} (h : g.High D (v+t)) (ht : 0 ≤ t) :
    (g.tilt t).High D v := by
  refine ⟨h.1.of_le (g.tilt_le t), fun r hr => ?_⟩
  rw [tilt_energy g ht (D.mem_pos hr)]
  exact le_max_of_le_right (le_sub_iff_add_le.mpr (h.2 r hr))

theorem On.area_eq (h : g.On D) :
    g.area = ∫ r in D, g r ∂logHaar :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

theorem On.area_sub (h : g.On D) (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  rw [h.area_eq, hf.area_eq,
    integral_sub g.integral.integrableOn f.integral.integrableOn]

theorem area_sub_tilt_le (h : g.On D) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area ≤ t * D.width := by
  rw [h.area_sub (h.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_mono_on (g.integral.sub (g.tilt t).integral).integrableOn
    (D.integrable_inv.const_mul _) D.measurableSet ?_
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht (D.mem_pos hr), ← div_eq_mul_inv, sub_le_comm]
  exact le_max_right ..

theorem area_sub_tilt_eq (h : g.High D t) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area = t * D.width := by
  rw [h.1.area_sub (h.1.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr), max_eq_right (sub_nonneg.mpr
    ((div_le_iff₀' (D.mem_pos hr)).mpr (h.2 r hr))), sub_sub_cancel, div_eq_mul_inv]

end Strip

variable {S : Finset α} {σ : α → Slot p K} {a : P.R}

namespace Prism

variable (P)

/-- Loss parameter associated with a coefficient. -/
def charge (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : ℝ :=
  j * ∑ i ∈ S, P.w (σ i) a

theorem charge_nonneg (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) :
    0 ≤ P.charge j S σ a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)

variable [LinearOrder α]

/-- Sum of pair contacts (the order indicates where to evaluate). -/
def contacts (S : Finset α) (σ : α → Slot p K) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))

theorem contacts_nonneg (S : Finset α) (σ : α → Slot p K) :
    0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..

@[simp] theorem contacts_empty (σ : α → Slot p K) :
    P.contacts ∅ σ = 0 := by simp [contacts]

theorem contacts_insert (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) :
    P.contacts (insert x S) σ =
      P.contacts S σ + ∑ i ∈ S, P.w (σ i) (P.eta (σ x)) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [contacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, contacts,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]

theorem contacts_charge (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) (j : ℕ) :
    (j:ℝ)^2 * P.contacts (insert x S) σ =
      (j:ℝ)^2 * P.contacts S σ + P.charge j S σ (P.eta (σ x)^j) := by
  rw [P.contacts_insert σ h, charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  rw [mul_add, sq, mul_assoc (j:ℝ) _ (∑ i ∈ S, _)]

end Prism

namespace Frame

/-- Several jets aligned under a single profile. -/
def joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) j g

theorem joint_le (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    T.joint I j S σ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le ..

theorem stable_joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    (T.joint I j S σ g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem loss_jet_le (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (ha : P.ev s a ≠ 0)
    (hg : g.On D) : T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss, T.cap_jet I hs hj]
  refine (sub_le_sub_left (T.le_cap_star_jet I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

theorem loss_joint_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.joint I j S σ g) ≤ D.width * P.charge j S σ a := by
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => T.loss_jet_le I (hs i hi) hj (ha i hi) hg)

/-- Clear a scalar simultaneously modulo every branch power. -/
theorem exists_complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.charge j S σ a + P.charge j S σ c = j * (S.card * P.charge j S σ a) ∧
      ∀ g, T.C.star (a*c) (T.joint I j S σ g) =
        T.joint I j S σ (g.tilt (P.charge j S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j ∣ z - a*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => P.eta (σ i)) hi) j).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (by omega : j ≠ 0)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul S.card, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact hw _
  · intro g
    rw [joint, Coeff.star_finset_sup, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.star_congr I (hs i hi) hj (dvd i hi), T.jet_teich I _ _ hz hn, hw, Prism.charge]

/-- Suppose we know joint capacity on high profiles. Then, on higher
profiles, the scalar loss bound is attained. -/
theorem loss_joint_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.charge j S σ a)) :
    T.C.loss a (T.joint I j S σ g) = D.width * P.charge j S σ a := by
  obtain ⟨c, hc, eq, star⟩ := T.exists_complement I hs hj₀ hj ha
  have hn := P.charge_nonneg j S σ a
  apply (T.loss_joint_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.charge j S σ c)
  calc
    _ = T.C.loss (a*c) (T.joint I j S σ g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (T.stable_joint I _ _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_joint_le I hs hj hc hg.1))

theorem peel [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hj : j ≤ 2) (S : Finset α) (g : Strip b) :
    (T.joint I j (insert x S) σ g).cap =
      (T.C.star (P.eta (σ x)^j) (T.joint I j S σ g)).cap + j * g.area := by
  have he : T.joint I j (insert x S) σ g =
      T.jet I (σ x) j g ⊔ T.joint I j S σ g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^j), T.C.ker_interval ?_ (T.joint_le ..),
    ← T.jet_eq_ker I hx hj, T.cap_jet I hx hj, he,
    Coeff.star_sup, T.kill_jet I hx hj, bot_sup_eq]
  rw [he, ← T.jet_eq_ker I hx hj]
  exact le_sup_left

variable [LinearOrder α]

/-- Joint capacity on a high enough profile. -/
theorem cap_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ)) :
    (T.joint I j S σ g).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ) := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.contacts_charge σ hx j] at hg ⊢
    have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
    rw [T.peel I (hs x mx) hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
      Finset.card_insert_of_notMem nx, Nat.cast_add, Nat.cast_one]
    ring

/-- Joint capacity including scalar pull. -/
theorem cap_star_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a)) :
    (T.C.star a (T.joint I j S σ g)).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a) := by
  have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
  rw [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj pos
    (fun _ => T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    mul_add, sub_add_eq_sub_sub]

end Frame
end OAI.NumberTheory.Beal.Jets
