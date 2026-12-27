module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Propagate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Quill.Quill

/-!
# Pier chips

Piers are endpoints for the analytic steps of a gate: fixed ordinary
posts, or moving by a quill near the cusp.

Endpoint scalar primitives (`tap`, a power of the coordinate or
a jet of a regular function) are encoded in meromorphic Laurent
series (`chip`) in a common parameter, with ribbon cost bounds
and conjugation identifying the geometric evaluation after a
stock deck change (`toll`).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Common.TruncPath RS Laurent Radius Filter _root_.Topology Topology Real

inductive Pier (B : Latch) (t : Tip B.U)
  | city (p : Post B t)
  | cusp (w : Quill)

variable {B : Latch} {t : Tip B.U}

namespace Pier

/-- Geometric location. -/
@[expose] def loc (k : ℕ) (τ : ℂ) : Pier B t → Univ t.base
  | city p => p.pt
  | cusp w => t.mark ((w.short k).loc τ)

@[expose] def Still (σ : ℂ →+* ℂ) : Pier B t → Prop
  | city p => σ p.coord = p.coord
  | cusp w => Keeps σ w.unit

lemma hush_still (P : Pier B t) : ∀ᶠ σ in hush, P.Still σ := by
  cases P with
  | city p => exact hush_fixed.mpr p.known
  | cusp w => exact w.hush_unit

lemma still_signet (P : Pier B t) : ∀ᶠ g in 𝓝 (1 : B.G), P.Still (signet g.1) :=
  (B.hush_iff.mp P.hush_still).mono fun _ h => h _ (charter_signet _)

end Pier
namespace Stock
variable (S : Stock B t)

abbrev Knob := Option S.X.S

@[expose] def tap (u : Univ t.base) : S.Knob → ℕ → ℂ
  | none, j => Line.z u ^ j
  | some s, j => S.jet u s j

abbrev tune (g : S.G) : S.Knob → S.Knob := Option.map (S.deck g)

lemma tune_one (s) : S.tune 1 s = s := by cases s <;> simp [tune,S.deck_one]

lemma tune_mul (g h s) : S.tune (g*h) s = S.tune g (S.tune h s) := by
  cases s <;> simp [tune,S.deck_mul]

lemma tap_smul (γ : Loop t.base) (u s j) :
    S.tap (γ • u) s j = S.tap u (S.tune (S.mon γ)⁻¹ s) j := by
  cases s
  · exact congrArg (· ^ j) (Line.z_smul γ u)
  · exact S.jet_smul ..

variable (k : ℕ)

/-- Point on phase circle. Turn index sign chosen to give
`mon^n * gal` at the cusp. -/
@[expose] def note (τ : ℂ) (n : ℤ) := qexp ((τ - n) / (S.size:ℕ))

@[expose] def chip : Pier B t → S.Knob → ℕ → ℂ → ℂ
  | .city p, s => fun j _ => S.tap p.pt s j
  | .cusp w, some s => fun j z => S.staff .cusp s j (z * w.skein k S.size z)
  | .cusp w, none => fun j z => ((z * w.skein k S.size z)^(S.size:ℕ))^j

variable (P : Pier B t)

lemma chip_zero : ∀ j, S.chip k P (some 0) j = 0 := by
  have h (u j) : S.jet u 0 j = 0 := by
    simp [jet,Function.iterate_fixed (map_zero S.X.D)]
  intro j
  cases P <;> exact funext fun _ => h _ _

lemma chip_region :
    ∃ δ, 0 < δ ∧ ∀ (T : Stock B t) k s j z, z ≠ 0 → ‖z‖ ^ (T.size:ℕ) < δ →
      AnalyticAt ℂ (T.chip k P s j) z := by
  cases P with
  | city => exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ => analyticAt_const⟩
  | cusp w =>
    obtain ⟨δ,hd,h⟩ := w.skein_region t.radius_pos
    refine ⟨δ,hd,fun T k s j z hn hz => ?_⟩
    obtain ⟨ha,hb⟩ := h k _ z hz
    have hx := analyticAt_id.mul ha
    cases s with
    | none => exact (hx.pow _).pow _
    | some s =>
      exact (T.staff_cusp_analytic s j (mul_ne_zero hn (w.skein_ne _ _ _)) hb).comp
        (f := id * w.skein k T.size) hx

lemma chip_mero (s j) : MeromorphicAt (S.chip k P s j) 0 := by
  cases P with
  | city => exact .const _ _
  | cusp w =>
    have hw := w.skein_analytic k S.size
    cases s with
    | none => exact (((analyticAt_id.mul hw).pow _).pow _).meromorphicAt
    | some s =>
      simpa only [pow_one] using! mero_unit (S.staff_mero .cusp s j) Nat.one_pos hw

@[expose] def shiftBy (g : B.G) (σ : ℂ →+* ℂ) : Pier B t → S.G
  | .city p => S.bell p σ
  | .cusp _ => S.chime g

@[expose] def toll (g : B.G) (n : ℤ) : Pier B t → S.G
  | .city p => S.bell p (signet g.1)
  | .cusp _ => S.mon t.turn ^ n * S.chime g

lemma coeff_chip_map {g : B.G} {σ} (hc : Charter g.1 σ) (hp : P.Still σ) (s j n) :
    σ (coeff n (S.chip k P s j)) =
      coeff n (S.chip k P (S.tune (S.shiftBy g σ P) s) j) := by
  cases P with
  | city p =>
    rw [chip,chip, coeff_const, coeff_const]
    split
    · cases s with
      | none =>
        have e : σ (Line.z p.pt) = Line.z p.pt := hp
        simp [tap,tune,e]
      | some => exact S.jet_bell p hc hp _ _
    · exact map_zero _
  | cusp w =>
    have hk := w.keeps_skein k S.size hp
    cases s with
    | none =>
      change σ (coeff n (S.chip k _ none j)) = coeff n (S.chip k _ none j)
      have h := ((hk (((S.size:ℕ)*j:ℕ))).shift (((S.size:ℕ)*j:ℕ))) n
      unfold shift at h
      simpa only [chip, ← pow_mul, mul_pow, zpow_natCast] using! h
    | some s =>
      refine map_coeff_single
        (S.staff_mero .cusp s j) (S.staff_mero .cusp (S.deck (S.chime g) s) j)
        (fun n => ?_) (w.skein_analytic ..) (w.skein_ne _ _ _) hk n
      rw [S.staff_eq,S.staff_eq,map_smul,map_smul (coeff n),smul_eq_mul,smul_eq_mul,map_mul,
        S.coeff_cusp_map hc, S.deck_D_iter,map_inv₀,map_natCast]

lemma hush_chip :
    ∀ᶠ σ in hush, ∀ s j, Keeps σ (S.chip k P s j) := by
  have e : ∀ᶠ g in 𝓝 (1:B.G), ∀ σ, Charter g.1 σ → S.shiftBy g σ P = 1 := by
    cases P with
    | city p => exact B.hush_iff.mp (S.hush_bell p)
    | cusp =>
      have h : Tendsto (B.tangent t) (𝓝 1) (𝓝 1) := by
        simpa using (B.continuous_tangent t).tendsto 1
      filter_upwards [h.eventually S.continuous] with g hg _ _ using hg
  rw [B.hush_iff]
  filter_upwards [B.hush_iff.mp P.hush_still, e] with g hp he σ hc s j n
  rw [S.coeff_chip_map k P hc (hp _ hc), he _ hc, S.tune_one]

private lemma cusp_note (w : Quill) (s j τ)
    (h : t.floor < ((w.short k).loc τ).im) :
    S.chip k (.cusp w) s j (qexp (τ/(S.size:ℕ))) =
      S.tap (t.mark ((w.short k).loc τ)) s j := by
  have e : (S.size:ℕ) * ((w.short k).loc τ / (S.size:ℕ)) = (w.short k).loc τ :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr S.size.ne_zero)
  cases s with
  | none =>
    simp only [chip, tap,w.skein_qexp]
    rw [← qexp_nat_mul,e,Line.z,t.proj_mark h]
  | some =>
    simp only [chip,tap,w.skein_qexp]
    rw [S.staff_qexp _ _ _ (by rwa [e]),e]

lemma chip_note :
    ∀ᶠ τ in high, ∀ (T : Stock B t) k g n s j,
      T.chip k P (T.tune (T.shiftBy g (signet g.1) P) s) j (T.note τ n) =
      T.tap (P.loc k τ) (T.tune (T.toll g n P) s) j := by
  cases P with
  | city => exact Eventually.of_forall (by intros; rfl)
  | cusp w =>
    filter_upwards [w.short_loc_high (high_im t.floor)] with τ h T k g n s j
    rw [note,sub_eq_add_neg, ← Int.cast_neg]
    have e := (w.short k).loc_add_int τ (-n)
    have hx : t.floor < ((w.short k).loc (τ + ((-n:ℤ):ℂ))).im := by rw [e]; simpa using h k
    rw [T.cusp_note _ _ _ _ _ hx, e,t.mark_add_int (h k),T.tap_smul,map_zpow,zpow_neg,
      inv_inv, ← T.tune_mul]
    rfl

/-! ## Total ribbon costs -/

private lemma city_budget (p : Post B t) (T : Stock B t) :
    ∃ b, 0 ≤ b ∧ ∀ (S : Stock B t), S.Over T →
      ∀ a ≥ S.weight • b, ∀ k s, Ribbon S.size a (S.chip k (.city p) s) := by
  obtain ⟨c,hc,hp⟩ := cash_cover p.known
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop c).and (budget (.city p) T)).exists
  refine ⟨b,hc.trans hb,fun S hs a ha k s => ?_⟩
  have ca : c ≤ a := hb.trans ((le_smul_of_one_le_left (hc.trans hb) S.weight_one).trans ha)
  have an (v) : 0 ≤ a v := (hc.trans ca) v
  cases s with
  | none =>
    rw [chip]
    refine ribbon_const (b := 0) le_rfl (fun j v g => ?_)
    rw [Tax,tap,map_pow,Finsupp.coe_zero,Pi.zero_apply,zero_add]
    refine (pow_le_pow_left₀ (AbsoluteValue.nonneg ..) (hp v g) j).trans ?_
    rw [← exp_nat_mul,mul_comm _ (c v),exp_le_exp]
    exact mul_le_mul (ca v) (by linarith) (by positivity) (an v)
  | some s =>
    obtain ⟨u,hu,he⟩ := h S hs a ha s
    rw [chip]
    refine ribbon_const hu (fun j v g => ?_)
    rw [tap, ← S.coeff_city]
    refine (he.tax v g j).mono ?_
    simpa [ram] using add_le_add (le_refl (u v))
      (mul_le_mul_of_nonneg_left (by linarith : (j:ℝ) ≤ 2*j) (an v))

private lemma pier_budget (T : Stock B t) :
    ∃ C : ℝ, ∀ (k : ℕ) (S : Stock B t), S.Over T →
      ∃ d, 0 ≤ d ∧ fee d ≤ C * (S.weight + log (k+2)^2) ∧
        ∀ a ≥ d, ∀ s, Ribbon S.size a (S.chip k P s) := by
  cases P with
  | city p =>
    obtain ⟨b,hb,h⟩ := city_budget p T
    refine ⟨fee b,fun k S hs => ⟨_,smul_nonneg (zero_le_one.trans S.weight_one) hb,
      ?_, fun a ha => h S hs a ha k⟩⟩
    rw [map_smul,smul_eq_mul,mul_comm]
    gcongr
    · exact fee_nonneg hb
    · exact le_add_of_nonneg_right (sq_nonneg _)
  | cusp w =>
    obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop 0).and (budget .cusp T)).exists
    obtain ⟨C,hC⟩ := w.wind_skein
    refine ⟨fee b + 6 + |C|,fun k S hs => ?_⟩
    obtain ⟨c,hc,hfee,hw⟩ := hC k
    have hw0 := S.weight_one
    have hw := hw S.size
    have ht := smul_nonneg (zero_le_one.trans hw0) hb
    have hu : 0 ≤ (2:ℝ) • duty S.size := smul_nonneg (by norm_num) (duty_nonneg _)
    refine ⟨S.weight • b + (c + (4:ℝ) • spike + (2:ℝ) • duty S.size),
      add_nonneg ht (add_nonneg (add_nonneg hc (smul_nonneg (by norm_num) spike_nonneg)) hu),
      ?_,fun a ha s => ?_⟩
    · simp
      have hl : log S.size.val ≤ S.weight := le_add_of_nonneg_left zero_le_one
      have hn := sq_nonneg (log (k+2))
      linarith only [hw0,hfee,hl,hn, mul_le_mul_of_nonneg_right (le_abs_self C) hn,
        mul_nonneg (fee_nonneg hb) hn, mul_nonneg (abs_nonneg C) (zero_le_one.trans hw0)]
    have sp : (2:ℝ) • spike ≤ c + (4:ℝ) • spike :=
      le_trans (smul_le_smul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) spike_nonneg)
        (le_add_of_nonneg_left hc)
    have hlo := le_trans (le_add_of_nonneg_left ht) ha
    have hwind := hw a hlo
    have hex := le_trans (add_le_add_left sp _) hlo
    have hv := le_trans (le_add_of_nonneg_right hu) hex
    have hv' := le_trans (le_smul_of_one_le_left spike_nonneg (by norm_num : (1:ℝ) ≤ 2)) hv
    cases s with
    | none => exact hwind.pitch hv' (w.skein_analytic ..)
    | some s =>
      have hsub : S.weight • b ≤ a - (2:ℝ) • spike :=
        le_sub_iff_add_le.mpr (le_trans (add_le_add_right
          (le_trans sp (le_add_of_nonneg_right hu)) _) ha)
      exact ribbon_jet (f := S.verse .cusp s)
        (fun j n => S.coeff_staff .cusp s j n) (fun j => S.staff_mero .cusp s j)
        hex (cushion fun c hc => h S hs c (hsub.trans hc) s)
        (w.skein_analytic ..) (w.skein_ne _ _ _) hwind

/-- A menu of piers: common slope of total cost
O(log(S.size+1) + log(k+2)^2) in base units. -/
lemma chip_budget (T : Stock B t) {M : Set (Pier B t)} (hf : M.Finite) :
    ∃ C : ℝ, ∀ (k : ℕ) (S : Stock B t), S.Over T →
      ∃ a, spike ≤ a ∧ fee a ≤ C * (S.weight + log (k+2)^2) ∧
        ∀ P ∈ M, ∀ s, Ribbon S.size a (S.chip k P s) := by
  have := hf.fintype
  choose C h using fun i : M => pier_budget i.1 T
  refine ⟨1 + ∑ i, C i, fun k S hs => ?_⟩
  choose d dn db dr using fun i => h i k S hs
  refine ⟨spike + ∑ i, d i,
    le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => dn i)),?_,?_⟩
  · rw [map_add,map_sum,fee_spike,add_mul,one_mul,Finset.sum_mul]
    exact add_le_add (S.weight_one.trans (le_add_of_nonneg_right (sq_nonneg _)))
      (Finset.sum_le_sum fun i _ => db i)
  · intro P hP
    exact dr ⟨P,hP⟩ _ (le_trans
      (Finset.single_le_sum (f:=d) (fun i _ => dn i) (Finset.mem_univ _))
      (le_add_of_nonneg_left spike_nonneg))

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
