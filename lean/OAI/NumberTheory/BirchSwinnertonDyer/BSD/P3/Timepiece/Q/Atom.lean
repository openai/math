module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Products

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
open Set Filter Topology MeasureTheory
open Cyc Common.Hodge WeilGroup

variable {p : Nat.Primes}

/-! ### Sampling a halo -/

section

variable (A : Chart p)

structure Halo (j : WeilGroup p) (K : ℝ) (U : Set (WeilGroup p)) : Prop where
  clopen : IsClopen U
  ne : U.Nonempty
  stable : A.Stable (· ∈ U)
  deg : ∀ i ∈ U, i.deg = j.deg
  near : ∀ i ∈ U, ↑K ≤ v (i.hatTilt A.t - j.hatTilt A.t)

namespace Halo

variable {A} {j : WeilGroup p} {K : ℝ} {U : Set (WeilGroup p)}
    (h : Halo A j K U)
include h

lemma compact : IsCompact U := (isCompact_deg _).of_isClosed_subset h.clopen.isClosed h.deg

lemma pos : 0 < volume.real U :=
  ENNReal.toReal_pos (h.clopen.isOpen.measure_pos volume h.ne).ne' h.compact.measure_lt_top.ne

/-- The profile of total mass c (if nonnegative), supported and constant on U. -/
def profile (c : ℝ) : EdgeProfile p :=
  (EdgeProfile.constant p j.deg (c / volume.real U)).restrict ⟨U,h.clopen⟩


variable {c : ℝ}

lemma inside (hc : 0 ≤ c) {i} (hi : i ∈ U) :
    h.profile c i = c / volume.real U := by
  rw [profile, EdgeProfile.restrict_mem _ hi, EdgeProfile.constant_apply, _root_.ite_eq_left (h.deg i hi),
    max_eq_left (div_nonneg hc h.pos.le)]

lemma outside {i} (hi : i ∉ U) : h.profile c i = 0 :=
  EdgeProfile.restrict_notMem _ hi

lemma support : (h.profile c).support ⊆ U :=
  fun _ hi => by_contra fun hh => hi (h.outside hh)

lemma stable_profile (hc : 0 ≤ c) : A.Stable (h.profile c) := by
  intro g hg i
  have e := iff_of_eq (h.stable g hg i)
  by_cases hi : i ∈ U
  · rw [h.inside hc hi, h.inside hc (e.mpr hi)]
  · rw [h.outside hi, h.outside (hi ∘ e.mp)]

lemma tendsto_size (hc : 0 ≤ c) :
    Tendsto (fun s => s.labels.card * A.beta s.n)
      (A.sampling (h.profile c)) (𝓝 (c / scale p j.deg)) := by
  have hm : moment (h.profile c) (fun _ => 1) = c / scale p j.deg := by
    have e : (fun i => rho (h.profile c) i * 1) =
        U.indicator (fun _ => c / volume.real U / scale p j.deg) := by
      ext i
      by_cases hi : i ∈ U <;> simp [rho, hi, h.inside hc, h.deg, h.outside]
    rw [moment, e, integral_indicator h.clopen.isOpen.measurableSet, setIntegral_const, smul_eq_mul]
    have := h.pos
    field_simp
  rw [← hm]
  simpa [Chart.emp, ms_const, mul_comm] using
    A.test _ (A.degree_test (fun _ => 1))


end Halo

lemma exists_halo (j : WeilGroup p) (K : ℝ) :
    ∃ U, j ∈ U ∧ Halo A j K U := by
  let f (i : WeilGroup p) := trunc p K (i.hatTilt A.t)
  have loc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
    filter_upwards [((continuous_hatTilt A.t).tendsto i).eventually (eventually_v_sub K _)]
      with i' hi'
    exact trunc_eq_iff.mpr hi'
  let U := {i | i.deg = j.deg} ∩ {i | f i = f j}
  have hj : j ∈ U := ⟨rfl,rfl⟩
  refine ⟨U,hj,.mk ?_ ⟨_,hj⟩ ?_ (fun _ hi => hi.1) (fun _ hi => trunc_eq_iff.mp hi.2)⟩
  · exact (EdgeProfile.fiber p j.deg).isClopen.inter (loc.isClopen_fiber _)
  · intro g hg i
    simp [U, f, hg.1, hatTilt_mul, RingAut.mul_apply, (A.hat_self_iff g).mpr hg]
end

/-! ### Factoring the products -/

section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Turning mod-p identities into identities. -/
private lemma lift_pow {x y : R} (hn : (p : R)^n = 0) (h : (p : R) ∣ x - y)
    (k : ℕ) (hk : n ≤ k+1) : x ^ ((p:ℕ)^k) = y ^ ((p:ℕ)^k) := by
  have hd := (pow_dvd_pow (p : R) hk).trans (dvd_sub_pow_of_dvd_sub h k)
  rwa [hn, zero_dvd_iff, sub_eq_zero] at hd

/-- Close roots give close Teichmüller coordinates with a mesh-independent loss. -/
private lemma lift_close (hn : (p : R)^n = 0) (f : AInf p →+* R) {x y z : TiltInt p}
    (h : z ∣ x - y) :
    f (AInf.teich z) ∣ f (AInf.teich x)^((p:ℕ)^n) - f (AInf.teich y)^((p:ℕ)^n) := by
  have d : (p : R) ∣ (f (AInf.teich x) - f (AInf.teich (x-y))) - f (AInf.teich y) := by
    rw [← map_natCast f, ← map_sub, ← map_sub]
    apply map_dvd
    rw [← AInf.red_eq_zero]
    simp
  rw [← lift_pow hn d n (by omega)]
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw [sub_sub_cancel]
  exact map_dvd f (map_dvd _ h)


variable (A : Chart p) (D : Axes p R) (hn : (p : R)^n = 0)

/-- Error divisor: x-axis scalar of a fixed tilt at refined mesh. -/
private def err (n L : ℕ) (m : ℤ) := D.x (AInf.teich (root (m+n) (A.t^L)))

include hn in
private lemma dvd_error (L : ℕ) {i j : WeilGroup p}
    (h : ↑(L * A.wt) ≤ v (i.hatTilt A.t - j.hatTilt A.t)) (m) :
    err A D n L m ∣ A.factor D false m j - A.factor D false m i := by
  rw [Chart.factor, Chart.factor, sub_sub_sub_cancel_left]
  have h' : A.t^L ∣ i.hatTilt A.t - j.hatTilt A.t := by
    rwa [← v_le_iff_dvd, Cyc.v_pow A.v_t]
  have h'' := map_dvd (root (m+n)) h'
  rw [map_sub] at h''
  have hd := lift_close hn D.x h''
  simp only [← map_pow D.x, ← map_pow AInf.teich, root_add] at hd
  simpa [Chart.input, hat_root, err] using hd

private lemma error_nil {N L : ℕ} (hx : D.x (AInf.z p)^N = 0)
    (m : ℤ) (gap : ℕ) (h : N ≤ (gap * A.beta m) * (L * scale p n)) :
    err A D n L m ^ gap = 0 := by
  have dv : pFlat p ^ N ∣ root (m+n) (A.t^L) ^ gap := by
    rw [← v_le_iff_dvd, Cyc.v_pow (r := 1) Cyc.v_pFlat, map_pow (root _),
      Cyc.v_pow (Cyc.v_pow (A.v_root _) _), WithTop.coe_le_coe, mul_one]
    simp only [Chart.beta, scale_add] at *
    exact h.trans_eq (by ring)
  have hd := map_dvd D.x (map_dvd AInf.teich dv)
  rw [map_pow, map_pow] at hd
  unfold AInf.z at hx
  rw [hx, zero_dvd_iff, map_pow, map_pow] at hd
  exact hd

private lemma dvd_aux {α : Type*} (f : α → R) (s t : Multiset α) (g c : R)
    (h : ∀ i ∈ s, ∀ j ∈ t, g ∣ f i - f j)
    (hn : c * g^(s.card-t.card) = 0) : mp t f ∣ c * mp s f := by
  induction s using Multiset.induction_on generalizing t c with
  | empty => simp [show c = 0 by simpa using hn]
  | cons i s ih =>
    obtain hcard|hcard := le_or_gt (i ::ₘ s).card t.card
    · rw [Nat.sub_eq_zero_of_le hcard, pow_zero, mul_one] at hn
      simp [hn]
    induction t using Multiset.induction_on
    case empty => simp
    rename_i j t _
    simp only [Multiset.card_cons] at hcard hn
    obtain ⟨d,hd⟩ := h i (by simp) j (by simp)
    rw [mp_cons (a:=i), show c * (f i * mp s f) = f j * (c * mp s f) + (c * g * d) * mp s f by
      rw [sub_eq_iff_eq_add.mp hd]; ring]
    apply dvd_add
    · rw [mp_cons]
      exact mul_dvd_mul_left _ (ih _ _ (fun _ ha _ hb => h _ (by simp [ha]) _ (by simp [hb]))
        (by simpa using hn))
    · apply ih _ _ (fun _ ha => h _ (by simp [ha]))
      rw [show s.card + 1 - (t.card+1) = 1 + (s.card-(t.card+1)) by omega,
        pow_add, pow_one, ← mul_assoc] at hn
      rw [mul_right_comm, Multiset.card_cons, hn, zero_mul]

include hn in
theorem product_dvd {N : ℕ} (hx : D.x (AInf.z p)^N = 0) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (m : ℤ) (s t : Multiset (WeilGroup p)),
    t.card * A.beta m + c ≤ s.card * A.beta m →
    (∀ i ∈ s, ∀ j ∈ t, ↑K ≤ v (j.hatTilt A.t - i.hatTilt A.t)) →
    mp t (A.factor D false m) ∣ mp s (A.factor D false m) := by
  have hs := scale_pos (p:=p) (n:ℤ)
  obtain ⟨L,hL⟩ := exists_nat_gt (N / (c * scale p n))
  rw [div_lt_iff₀ (mul_pos hc hs)] at hL
  refine ⟨L * A.wt, fun m s t hgap h => ?_⟩
  rw [← one_mul (mp s _)]
  apply dvd_aux _ _ _ (err A D n L m) _ (fun i hi j hj =>
    dvd_error A D hn L (h i hi j hj) m)
  rw [one_mul]
  apply error_nil _ _ hx
  have ht : t.card ≤ s.card := by
    have h' : (t.card : ℝ) ≤ s.card :=
      le_of_mul_le_mul_right (by linarith) (A.beta_pos m)
    exact_mod_cast h'
  rw [Nat.cast_sub ht]
  rw [mul_left_comm (L:ℝ) c] at hL
  exact le_trans hL.le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

def atom (j : WeilGroup p) (k : ℤ) (w : ℕ) := A.factor D false k j ^ w

include hn in
lemma atom_root (j : WeilGroup p) {w : ℕ} (hw : (p:ℕ)^(n-1) ∣ w)
    {k m : ℤ} (hm : k ≤ m) :
    ∃ t : Multiset (WeilGroup p), (∀ i ∈ t, i = j) ∧
      mp t (A.factor D false m) = atom A D j k w ∧
      t.card * A.beta m = w * A.beta k := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = k + r := ⟨(m-k).toNat, by omega⟩
  refine ⟨Multiset.replicate ((p:ℕ)^r * w) j, fun _ h => (Multiset.mem_replicate.mp h).2, ?_, ?_⟩
  · rw [mp_rep, pow_mul, atom]
    obtain ⟨u,rfl⟩ := hw
    rw [pow_mul, pow_mul (A.factor D false k j)]
    congr 1
    apply lift_pow hn _ _ (by omega)
    let q := Ideal.Quotient.mk (Ideal.span {(p : R)})
    have hp : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rw [map_natCast] at hp
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
        map_pow, Chart.map_factor, Chart.map_factor]
    apply Chart.factor_raise _ _ _ hp
  · rw [Multiset.card_replicate, Nat.cast_mul, Nat.cast_pow]
    rw [Chart.beta, Chart.beta, scale_add, scale, scale]
    have hp := zero_lt_one.trans (p_gt p)
    rw [zpow_neg _ (r:ℤ), zpow_natCast]
    field_simp
end

/-! ### The count gap -/

section

variable {R : Type*} [CommRing R]
variable (A : Chart p) (j : WeilGroup p) (k : ℤ) (w : ℕ)

def weight := w * A.beta k * scale p j.deg

lemma weight_nonneg : 0 ≤ weight A j k w :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (A.beta_pos k).le) (scale_pos _).le

variable (D : Axes p R) {n N : ℕ}
    (hn : (p : R)^n = 0) (hx : D.x (AInf.z p)^N = 0) (hw : (p:ℕ)^(n-1) ∣ w)
include hn hx hw
variable {c : ℝ}

lemma eventually_upper (hc : 0 ≤ c) (hlt : c < weight A j k w) :
    ∃ K, ∀ U (h : Halo A j K U), ∀ᶠ s in A.sampling (h.profile c),
      A.product D false s ∣ atom A D j k w := by
  rw [weight, ← div_lt_iff₀ (scale_pos (p:=p) _)] at hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨K,hK⟩ := product_dvd A D hn hx (sub_pos.mpr hb')
  refine ⟨K, fun U h => ?_⟩
  filter_upwards [A.eventually_on _, (A.mesh _).eventually (eventually_ge_atTop k),
      (h.tendsto_size hc).eventually (gt_mem_nhds hb)] with s hs hm hg
  obtain ⟨t,ht,e,hcard⟩ := atom_root A D hn j hw hm
  rw [← e, Chart.product]
  refine hK _ _ _ (by rw [hcard]; linarith) ?_
  rintro i hi i' hi'
  rw [ht _ hi]
  exact h.near _ (h.support (hs _ hi'))

lemma eventually_lower (hlt : weight A j k w < c) :
    ∃ K, ∀ U (h : Halo A j K U), ∀ᶠ s in A.sampling (h.profile c),
      atom A D j k w ∣ A.product D false s := by
  have hc := (weight_nonneg ..).trans hlt.le
  rw [weight, ← lt_div_iff₀ (scale_pos (p:=p) _)] at hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨K,hK⟩ := product_dvd A D hn hx (sub_pos.mpr hb)
  refine ⟨K, fun U h => ?_⟩
  filter_upwards [A.eventually_on _, (A.mesh _).eventually (eventually_ge_atTop k),
      (h.tendsto_size hc).eventually (lt_mem_nhds hb')] with s hs hm hg
  obtain ⟨t,ht,e,hcard⟩ := atom_root A D hn j hw hm
  rw [← e, Chart.product]
  refine hK _ _ _ (by rw [hcard]; linarith) ?_
  rintro i hi i' hi'
  rw [ht _ hi', ← neg_sub, AddValuation.map_neg]
  exact h.near _ (h.support (hs _ hi))
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
