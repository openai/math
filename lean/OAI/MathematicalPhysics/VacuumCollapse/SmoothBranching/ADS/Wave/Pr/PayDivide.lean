module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayMint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Dividing the wave bill at dormant satellites

ADS iprice. Preliminary to paying the exterior wave bill: divide the
bill components by satellite powers. We will need the quotient at
dormant satellites as well, in fact also at potential new satellite
settings. But this isn't division with analytic continuation in
signed occupations. We work locally near the given amplitudes,
and after division we still have a function of amplitudes.

* `Quote.divide`: regular division with price control.
* `discount`: if new satellites are activated, the divided bill at the
  old setting still correctly estimates the bill at the new one.
  In particular it's immaterial whether the number of switched-on
  satellites is finite. For this we use twists (phase shifts
  accomplishing the required sign changes).
* The Ward and width conditions on the actual bill also pass
  well to the quotient (`Bill.fits`, `Bill.covers`).
* `activate`: combine with the activation solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra Set

section

variable [Request] [Design] [Block] [Loom]
  {φ : Phase} {z z' : Dial}

namespace Twist

theorem dot (h : Twist φ z z') (i : Site) (w : Word) :
    φ i ⬝ᵥ w = φ i 0 * w 0 :=
  Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj => by
    rw [h.other i j hj, zero_mul]

theorem symm (h : Twist φ z z') : Twist φ z' z where
  other := h.other
  sat i := by
    rcases h.sat i with e | e | e
    · exact .inl e.symm
    · exact .inr (.inl ⟨e.1, e.2.symm⟩)
    · exact .inr (.inr ⟨e.1, by rw [e.2, neg_neg]⟩)

private theorem parity_even {w : Word} (hw : IntK (w 0 / 2)) :
    KC.phase (K.pi * w 0) = 1 := by
  rw [show K.pi * w 0 = w 0 / 2 * (2 * K.pi) by ring]
  exact KC.phase_int_mul_two_pi hw

private theorem parity {w : Word} (hw : IntWord w) :
    KC.phase (K.pi * w 0) = (-1) ^ satDeg w := by
  by_cases he : IntK (w 0 / 2)
  · rw [parity_even he, (even_satDeg.mpr he).neg_one_pow]
  have ho := (half_int_sub_one (hw 0)).mpr he
  rw [show K.pi * w 0 = (w 0 - 1)/2 * (2*K.pi) + K.pi by ring,
      KC.phase_add, KC.phase_int_mul_two_pi ho, one_mul, KC.phase_pi,
      satDeg_eq_one.mpr he, pow_one]

theorem phase_pow (h : Twist φ z z') (i : Site) {w : Word} (hw : IntWord w) :
    KC.phase (φ i ⬝ᵥ w) * ↑(z i ^ satDeg w) = ↑(z' i ^ satDeg w) := by
  rw [h.dot]
  rcases h.sat i with e | e | e
  · rw [e.1, e.2]
    by_cases a : satDeg w = 0
    · rw [satDeg_eq_zero.mp a, mul_zero, KC.phase_zero, one_mul]
    rw [zero_pow a, KC.ofK_zero, mul_zero]
  · rw [e.1, e.2, zero_mul, KC.phase_zero, one_mul]
  · rw [e.1, parity hw, KC.ofK_pow, KC.ofK_pow, ← mul_pow, neg_one_mul, e.2, KC.ofK_neg]

theorem zero_iff (h : Twist φ z z') (i : Site) : z i = 0 ↔ z' i = 0 := by
  rcases h.sat i with e | e | e
  · exact iff_of_true e.1 e.2
  · rw [e.2]
  · rw [e.2, neg_eq_zero]

private theorem spike (z : Dial) (i : Site) (a x y : K)
    (h : (x = 0 ∧ y = 0) ∨ (a = K.pi ∧ y = -x)) :
    Twist (Phase.single i (Pi.single 0 a)) (Function.update z i x) (Function.update z i y) where
  other j _ hc := by
    by_cases hj : j = i
    · rw [hj, Phase.single_same, Pi.single_eq_of_ne hc]
    · rw [Phase.single_ne hj]; rfl
  sat j := by
    by_cases hj : j = i
    · rw [hj, Function.update_self, Function.update_self, Phase.single_same, Pi.single_eq_same]
      exact h.imp_right Or.inr
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Phase.single_ne hj]
      exact .inr (.inl ⟨rfl, rfl⟩)

end Twist
end

namespace Bid

/-! ## Analytic tools -/

section
variable [Zoom] [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] {f : K → A} {p : ℝ}

private theorem arc_shift_iterate (n : ℕ) {f : K → K → A}
    (hf : ∀ t ∈ delta, Arc (f t))
    (hg : ∀ u ∈ delta, Arc (fun t => f t u))
    {r : K → K} (hr : Arc r) (hd : MapsTo r delta delta) :
    Arc (fun t => shiftZ^[n] (f t) (r t)) := by
  induction n generalizing f with
  | zero =>
    exact arc_diag (fun t u => f t (r u)) (fun t ht => (hf t ht).comp hr hd)
      (fun u hu => hg _ (hd hu))
  | succ n ih =>
    refine ih (f := fun t => shiftZ (f t)) (fun t ht => (hf _ ht).shift) ?_
    exact fun u hu =>
      arc_slopeZ (x := fun _ => 0) (v := fun _ => 1) (f := f)
        (by simpa using hf) (by simpa using hg)
        (.const u) (fun _ _ => hu)

private theorem price_shift_iterate (n : ℕ) (hf : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t)) :
    ∀ t ∈ delta, Price p (shiftZ^[n] f t) := by
  induction n generalizing f with
  | zero => exact hp
  | succ n ih => exact ih hf.shift (hf.price_shift hp)

omit [ArcTheory] [Arcs A] [Cart A] in
private theorem odd_shift {t : K} (ht : t ≠ 0) (e : f (-t) = f t) :
    -shiftZ f (-t) = shiftZ f t := by
  apply smul_right_injective A ht
  dsimp only
  rw [smul_neg, ← neg_smul, smul_shiftZ, smul_shiftZ, e]

private theorem odd_zero (hf : Arc f) (he : ∀ t ∈ delta, f (-t) = f t) :
    shiftZ f 0 = 0 := by
  have h : Arc (fun t => -shiftZ f (-t)) :=
    .neg (hf.shift.comp (.neg .id) (fun _ ht => High.neg ht))
  have h₀ := Degree.eq_at_zero_of_pos h hf.shift zero_lt_one
    (fun t ht htp => odd_shift htp.ne' (he t (ht.price.high zero_lt_one)))
  have h₂ : (2 : K) • shiftZ f 0 = 0 := by
    rw [neg_zero] at h₀
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h₀.symm
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

private theorem restore (hf : Arc f) (n : ℕ) (hn : n ≤ 2)
    (hz : n ≠ 0 → f 0 = 0)
    (he : n = 2 → ∀ t ∈ delta, f (-t) = f t)
    (t : K) :
    t ^ n • shiftZ^[n] f t = f t := by
  match n with
  | 0 => simp
  | 1 =>
    rw [pow_one, Function.iterate_one, smul_shiftZ, hz (by decide), sub_zero]
  | 2 =>
    change t^2 • shiftZ (shiftZ f) t = _
    rw [pow_two, mul_smul, smul_shiftZ, odd_zero hf (he rfl), sub_zero,
      smul_shiftZ, hz (by decide), sub_zero]
  | _ + 3 => omega

private theorem rebate (hf : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    {r : ℝ} (hr : 0 < r) (he : f (-mon r) = f (mon r)) :
    Price (p + 2*r) (f (mon r) - f 0) := by
  have ht := Price.mon r
  have h := hf.shift.price_sub (hf.price_shift hp)
    (ht.high hr) (ht.neg.high hr) (ht.sub ht.neg)
  rw [sub_eq_add_neg, odd_shift (mon_pos r).ne' he, ← two_smul K] at h
  have hp2 : Price 0 (2⁻¹ : K) := by
    rw [← map_ofNat K.real 2, ← map_inv₀]
    exact .real _
  have h' := hp2.smul h
  rw [inv_smul_smul₀ two_ne_zero, zero_add] at h'
  rw [← smul_shiftZ, show p+2*r = r+(p+r) by ring]
  exact ht.smul h'

end

/-! ## Open dial domain -/

variable [Request] [Design] [Block] [Loom] [Dress]

local notation "a" => (s 831 : ℝ)

structure Vox (z : Dial) : Prop where
  lifts : Lifts z
  high (i) : High a (z i - Dress.z₀ i)

namespace Vox

variable {z z' : Dial}

theorem vol (hz : Vox z) : Vol z :=
  ⟨hz.lifts, fun i => (hz.high i).price⟩

theorem center [DressBasic] : Vox Dress.z₀ :=
  ⟨DressBasic.vol.lifts, fun i => by rw [sub_self]; exact .zero⟩

theorem add (hz : Vox z) (hl : Lifts z') (hg : ∀ i, High a (z' i)) :
    Vox (z + z') :=
  ⟨hz.lifts.add hl, fun i => by
    rw [Pi.add_apply, add_sub_right_comm]
    exact (hz.high i).add (hg i)⟩

theorem update (hz : Vox z) {i : Site} {t : K} (ht : High a (t - Dress.z₀ i)) :
    Vox (Function.update z i t) :=
  ⟨Degree.lifts_update hz.lifts i t, fun j => by
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact ht
    rw [Function.update_of_ne hj]
    exact hz.high j⟩

end Vox

variable {i : Site}

omit [Dress] in
theorem arc_update {z : K → Dial} (hz : Arc z) (i : Site) {x : K → K} (hx : Arc x) :
    Arc (fun t => Function.update (z t) i (x t)) :=
  fun j => by
    by_cases hj : j = i
    · simpa only [hj, Function.update_self] using hx
    · simpa only [Function.update_of_ne hj] using hz j

/-! ## The division problem -/

structure Quote (F : Dial → Bank) (T : ℝ) : Prop where
  price {z} : Vox z → Price (T - s 842) (F z)
  hol : Hol F {z | Vox z}
  support {z} : Vox z → ∀ i w, ¬ IntWord w → F z i w = 0
  twist {z z' φ} : Vox z → Vox z' → Twist φ z z' →
    ∀ i w, F z' i w = KC.phase (φ i ⬝ᵥ w) • F z i w

structure Division (F : Dial → Bank) (T : ℝ) (B : Dial → Bank) : Prop where
  price {z} : Vox z → Price (T - s 843) (B z)
  hol : Hol B {z | Vox z}
  inflate {z} : Vox z → Bank.inflate z (B z) = F z

variable {F : Dial → Bank} {T : ℝ} {w : Word}

namespace Quote

variable (h : Quote F T)
include h

private theorem spike_zero {z : Dial} (hz : Vox (Function.update z i 0)) (hn : satDeg w ≠ 0) :
    F (Function.update z i 0) i w = 0 := by
  have e := Twist.spike z i (K.pi / w 0) 0 0 (.inl ⟨rfl,rfl⟩)
  have eq := h.twist hz hz e i w
  rw [e.dot, Phase.single_same, Pi.single_eq_same,
      div_mul_cancel₀ _ (satDeg_eq_zero.not.mp hn), KC.phase_pi, neg_one_smul] at eq
  funext x j
  exact neg_eq_self.mp (congrFun (congrFun eq.symm x) j)

private theorem spike_even {z : Dial} {x : K}
    (hp : Vox (Function.update z i x))
    (hm : Vox (Function.update z i (-x))) (hq : satDeg w = 2) :
    F (Function.update z i (-x)) i w = F (Function.update z i x) i w := by
  have e := Twist.spike z i K.pi x (-x) (.inr ⟨rfl,rfl⟩)
  rw [h.twist hp hm e, e.dot, Phase.single_same, Pi.single_eq_same,
    Twist.parity_even (satDeg_eq_two.mp hq).2, one_smul]

variable [ArcTheory]

private theorem divide_row (i : Site) (w : Word) (x : Pack.Sp) :
    ∃ f : Dial → Pack.Hel, Hol f {z | Vox z} ∧
      ∀ z, Vox z →
        Price (T - s 843) (f z) ∧ (z i ^ satDeg w) • f z = F z i w x := by
  let g z := F z i w x
  have hg : Hol g {z | Vox z} := ((h.hol.apply i).apply w).apply x
  have gp {z} (hz : Vox z) : Price (T - s 842) (g z) := h.price hz i w x
  have cost : T - s 843 ≤ satDeg w * (-a) + (T - s 842) := calc
    _ ≤ 2 * (-a) + (T - s 842) := by price []
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonpos_right (by exact_mod_cast satDeg_le w) (by price [])) le_rfl
  by_cases hi : High a (Dress.z₀ i)
  case neg =>
    -- Non-vanishing case.
    have lo {z} (hz : Vox z) : Low a (z i) := by
      simpa only [add_sub_cancel] using (show Low a (Dress.z₀ i) from hi).add (hz.high i)
    refine ⟨fun z => ((z i)⁻¹ ^ satDeg w) • g z, ?_, fun z hz =>
      ⟨(((lo hz).inv.pow _).smul (gp hz)).mono cost, ?_⟩⟩
    · intro Z hZ d
      have hz : Vox (Z 0) := d zero_mem_delta
      refine ((Arc.inv_of_price_sub (hZ i) (fun t ht => ?_) (lo hz)).pow _).smul (hg.arc hZ d)
      exact ((show Vox (Z t) from d ht).high i).price.sub_trans (hz.high i).price.sub_symm
    · dsimp only
      rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ (lo hz).ne_zero)]
  -- We can vary this dial component over an entire disc about zero.
  -- On doing that the necessary low-order zeros follow from twists
  -- acting just at this site.
  let u (z : Dial) (t : K) := Function.update z i (mon a * t)
  let r (z : Dial) := (mon a)⁻¹ * z i
  let G z t := g (u z t)
  have umem {z t} (hz : Vox z) (ht : t ∈ delta) : Vox (u z t) :=
    hz.update ((show High a _ from by
      simpa only [add_zero] using (Price.mon a).mul_high (mem_delta.mp ht)).sub hi)
  have rmem {z} (hz : Vox z) : r z ∈ delta := by
    have hz' : High a (z i) := by
      simpa only [sub_add_cancel] using (hz.high i).add hi
    simpa only [mem_delta, r, neg_add_cancel] using (ExactPrice.mon a).low.inv.mul_high hz'
  have garc {z} (hz : Vox z) : Arc (G z) :=
    hg.arc (arc_update (.const z) i (.mul (.const _) .id)) (fun _ => umem hz)
  refine ⟨fun z => ((mon a)⁻¹ ^ satDeg w) • shiftZ^[satDeg w] (G z) (r z), ?_, fun z hz =>
    ⟨?_, ?_⟩⟩
  · intro Z hZ d
    refine .smul (.const _) (arc_shift_iterate _ (f := fun t => G (Z t))
      (fun _ ht => garc (d ht)) ?_ (.mul (.const _) (hZ i)) (fun _ ht => rmem (d ht)))
    exact fun t ht => hg.arc (arc_update hZ _ (.const _)) (fun _ hs => umem (d hs) ht)
  · exact ((((ExactPrice.mon a).low.inv).pow _).smul (price_shift_iterate _ (garc hz)
      (fun _ ht => gp (umem hz ht)) _ (rmem hz))).mono cost
  · dsimp only
    rw [← mul_smul, ← mul_pow, mul_comm (z i)]
    rw [restore (garc hz) _ (satDeg_le _)]
    · have eq : u z (r z) = z := by
        unfold u r
        rw [mul_inv_cancel_left₀ (mon_pos a).ne', Function.update_eq_self]
      change g (u z (r z)) = _
      rw [eq]
    · intro hn
      have hmem := umem hz zero_mem_delta
      unfold G u g
      unfold u at hmem
      rw [mul_zero] at hmem ⊢
      rw [h.spike_zero hmem hn]; rfl
    · intro he t ht
      have hmem := umem hz (High.neg ht)
      unfold G u g
      unfold u at hmem
      rw [mul_neg] at hmem ⊢
      rw [h.spike_even (umem hz ht) hmem he]

theorem divide : ∃ B, Division F T B := by
  choose f hf hp using h.divide_row
  exact ⟨fun z i w x => f i w x z, fun hz i w x => (hp i w x _ hz).1,
    fun _ hZ d i w x => (hf i w x).arc hZ d,
    fun hz => funext fun i => funext fun w => funext fun x => (hp i w x _ hz).2⟩

end Quote

/-! ## Activating satellites -/

namespace Division

variable {B : Dial → Bank}
  (b : Division F T B)
  (h : Quote F T)
include b h

/-- Twist-invariance of the quotient insofar as needed for reinflation.
Avoids having to check the quotient at zeros for this. -/
theorem twist {z z' : Dial} (hz : Vox z) (hz' : Vox z')
    {φ : Phase} (ht : Twist φ z z') :
    Bank.inflate z' (B z) = F z' := by
  funext i w
  rw [Bank.inflate_apply, Sheaf.inflate_apply]
  have e : (z i ^ satDeg w) • B z i w = F z i w :=
    congrFun (congrFun (b.inflate hz) i) w
  by_cases hw : IntWord w
  · rw [h.twist hz hz' ht, ← e]
    funext x j
    change z' i ^ satDeg w • B z i w x j =
      KC.phase (φ i ⬝ᵥ w) * (z i ^ satDeg w • B z i w x j)
    rw [KC.smul_def, KC.smul_def, ← mul_assoc, ht.phase_pow i hw]
  · rw [h.support hz i w hw] at e
    rw [h.support hz' i w hw]
    by_cases hi : z i = 0
    · rw [(ht.zero_iff i).mp hi, ← hi]
      exact e
    · rw [(smul_eq_zero.mp e).resolve_left (pow_ne_zero _ hi), smul_zero]

theorem discount [ArcTheory] [DressBasic]
    (hT : 2 * (s 930 : ℝ) ≤ T)
    {z : Dial} (hz : Vox z) (hp : Price 0 z)
    (hm : Price (T / 2 - s 844) (z - Dress.z₀))
    {φ : Phase} (ht : Twist φ z (Dress.z₀ - (z - Dress.z₀))) :
    Price (2 * T - s 845) (F z - Bank.inflate z (B Dress.z₀)) := by
  let r := T / 2 - s 844 - s 831
  have hr : 0 < r := by unfold r; price [hT]
  let v : Dial := (mon r)⁻¹ • (z - Dress.z₀)
  have lv : Lifts v := .smul (.const ((mon r)⁻¹)) (hz.lifts.sub DressBasic.vol.lifts)
  have pv : Price a v := ((ExactPrice.mon r).low.inv.smul hm).mono (by
    unfold r; ring_nf; exact le_rfl)
  let y (t : K) := Dress.z₀ + t • v
  have mem {t} (h : t ∈ delta) : Vox (y t) :=
    Vox.center.add (.smul (.const t) lv) fun i => by
      simpa only [zero_add] using ((mem_delta.mp h).smul_price pv).apply i
  -- Use *fixed* reinflation. Only need twist at the plus/minus
  -- activations: at both points f is exactly the desired bill.
  let f t := Bank.inflate z (B (y t))
  have af : Arc f :=
    Bank.arc_inflate (.const _) (b.hol.arc (show Arc y from fun _ => .line ..) (fun _ => mem))
  have pf {t} (h : t ∈ delta) : Price (T - s 843) (f t) :=
    Bank.price_inflate hp (b.price (mem h))
  have e : mon r • v = z - Dress.z₀ := smul_inv_smul₀ (mon_pos _).ne' _
  have plus : f (mon r) = F z := by
    unfold f y
    rw [e, add_sub_cancel, b.inflate hz]
  have even : f (-mon r) = f (mon r) := by
    have m : y (-mon r) = Dress.z₀ - (z - Dress.z₀) := by
      unfold y
      rw [neg_smul, e, sub_eq_add_neg Dress.z₀]
    rw [plus]
    exact b.twist h (mem ((Price.mon r).neg.high hr)) hz (m.symm ▸ ht.symm)
  have est : Price (T - s 843 + 2 * r) (f (mon r) - f 0) :=
    fun i w x => rebate (af i w x) (fun _ ht => pf ht i w x) hr
      (congrArg (fun p : Bank => p i w x) even)
  have e₀ : f 0 = Bank.inflate z (B Dress.z₀) := by
    simp only [f, y, zero_smul, add_zero]
  rw [plus, e₀] at est
  exact est.mono (by unfold r; price [])

end Division

/-! ## Ward and width conditions -/

/-- The additional conditions on the bill. It can be read at every
usable tier, with the corresponding width; and pairs to zero against
the symmetry directions. -/
structure Bill (plate : Tray) (v : Boat) (F : Dial → Bank) (T : ℝ) : Prop extends Quote F T where
  place {z p} : Vox z → DialTier p z →
    Bank.MatchGrid v.grid (plate.trim p) true p (F z)
  phase {z} : Vox z →
    ∀ φ, Bank.pair (F z) (Bank.rPhase φ (Bank.inflate z v.x)) = 0
  time {z} : Vox z →
    Bank.pair (F z) (Bank.rTime v.grid (Bank.inflate z v.x)) = 0
  turn {z} : Vox z → ∀ e, cross3 e v.actual.Ω = 0 →
    Bank.pair (F z) (Bank.rTurn e (Bank.inflate z v.x)) = 0

variable {plate : Tray} {v : Boat} {B : Dial → Bank} {p : ℝ} {z : Dial}

private theorem Division.nearer [ArcTheory] (b : Division F T B)
    {g : K → Dial} (ag : Arc g) (mg : ∀ t ∈ delta, Vox (g t)) (p : ℝ) :
    ∃ t ∈ delta, 0 < t ∧ Price p (B (g 0) - B (g t)) := by
  obtain ⟨r, hr⟩ := exists_gt (max 0 (p - (T - s 843)))
  have ht := (Price.mon r).high (max_lt_iff.mp hr).1
  refine ⟨_, ht, mon_pos r, Price.sub_symm (fun i w x => ?_)⟩
  have af := b.hol.arc ag (fun _ => mg _) i w x
  exact (af.price_sub (fun _ hs => b.price (mg _ hs) i w x) ht zero_mem_delta
    (by rw [sub_zero]; exact Price.mon r)).mono
      (sub_le_iff_le_add'.mp ((max_lt_iff.mp hr).2.le))

/-- Wiggle at a single available site. -/
private theorem wiggle (hz : Vox z) (hp : DialTier p z) (hi : Dress.width i ≤ p) :
    ∃ g : K → Dial, g 0 = z ∧ Arc g ∧ (∀ t ∈ delta, Vox (g t)) ∧
      (∀ t, DialTier p (g t)) ∧ ∀ t ≠ 0, g t i ≠ 0 := by
  by_cases h : z i ≠ 0
  · exact ⟨_, rfl, .const z, fun _ _ => hz, fun _ => hp, fun _ _ => h⟩
  have h0 := not_not.mp h
  refine ⟨fun t => Function.update z i (mon a * t), ?_,
    arc_update (.const _) i (.mul (.const _) .id), ?_, ?_, ?_⟩ <;> dsimp only
  · rw [mul_zero, ← h0, Function.update_eq_self]
  · intro t ht
    apply hz.update
    simpa only [h0, zero_add, sub_eq_add_neg] using
      (show High a (mon a * t) from by
        simpa only [add_zero] using (Price.mon a).mul_high (mem_delta.mp ht)).add (hz.high i)
  · intro t
    refine ⟨hp.lo, hp.hi, fun j hj => ?_⟩
    rw [Function.update_of_ne (show j ≠ i from fun e => hi.not_gt (e ▸ hj))]
    exact hp.zero j hj
  · intro t ht
    rw [Function.update_self]
    exact mul_ne_zero (mon_pos a).ne' ht

local notation "thin" => 1 + 3 * a₁ / 5
local notation "wide" => 1 + a₁

open Screen

namespace Bill

variable [OptNorm] [SecNorm] [Beacon] [Tidy] [Draw] (h : Bill plate v F T)
    (ok : Coin plate v) (b : Division F T B)

variable [FitTheory] [ArcTheory]
include h ok b

/-- Width control on each row whose satellite the tier can accommodate. -/
private theorem local_tight (hz : Vox z) (hp : DialTier p z)
    (hi : Dress.width i ≤ p) :
    Sheaf.Tight (plate.trim p i) (true && decide (i = 0)) p (B z i) := by
  obtain ⟨g, rfl, ag, mg, tg, dg⟩ := wiggle hz hp hi
  apply (Sheaf.solid_tight ((h.place hz hp).ready _ (ok.present i))).closed
  intro r
  obtain ⟨t, ht, htp, hb⟩ := b.nearer ag mg r
  refine ⟨B (g t) i, ?_, hb i⟩
  have hx := ((h.place (mg t ht) (tg t)).tight.site i).inflate ((g t i)⁻¹)
  rwa [← b.inflate (mg t ht), Bank.inflate_apply, ← Sheaf.inflate_mul,
    inv_mul_cancel₀ (dg _ htp.ne'), Sheaf.inflate_one] at hx

variable [DressBasic]

private theorem plain (hz : Vox z) (i : Site) : Sheaf.Plain (B z i) :=
  (h.local_tight ok b hz (.top _) (DressBasic.width i)).plain
    ((h.place hz (.top _)).ready _ (ok.present i))

/-- At the broad width we can wiggle *all* satellites.
Thus the quotient is liftable at least at the central dial. -/
private theorem tight :
    Bank.Tight plate true wide (B Dress.z₀) := by
  have hz : Vox Dress.z₀ := .center
  apply Bank.Tight.untrim
  apply (Bank.solid_tight (fun i => (h.place hz (.top _)).ready _ (ok.present i))).closed
  intro r
  let g (t : K) : Dial := Dress.z₀ + fun _ => mon a * t
  have eg : g 0 = Dress.z₀ := funext fun _ => by
    dsimp only [g, Pi.add_apply]
    rw [mul_zero, add_zero]
  have ag : Arc g := fun _ => .add (.const _) (.mul (.const _) .id)
  have mg (t) (ht : t ∈ delta) : Vox (g t) :=
    hz.add (.const _) fun _ => by
      simpa only [add_zero] using (Price.mon a).mul_high (mem_delta.mp ht)
  obtain ⟨t, ht, htp, hb⟩ := b.nearer ag mg r
  rw [eg] at hb
  refine ⟨_, ?_, hb⟩
  have hn (i) : g t i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (ok.nonneg i) (mul_pos (mon_pos a) htp)).ne'
  have hi : Lifts (g t)⁻¹ := (mg t ht).lifts.inv (fun i _ => hn i)
  have hx := (h.place (mg t ht) (.top _)).tight.inflate hi
  have eq : (g t)⁻¹ * (g t) = 1 := funext fun i => inv_mul_cancel₀ (hn i)
  rwa [← b.inflate (mg t ht), ← Bank.inflate_mul, eq, Bank.inflate_one] at hx

/-- Usable as a load for the activation solve. -/
theorem fits : Bank.Fits plate true thin (B Dress.z₀) := by
  have t := h.tight ok b
  refine ⟨fun i => ?_, t.lifts⟩
  have ti := t.site i
  refine ⟨ti.shot, ti.odd, ti.flip, ?_, ti.lifts⟩
  intro w p hp hf
  rcases le_total wide p with le | le
  · exact (ti.tube w).mono le
  have hp' : DialTier p Dress.z₀ :=
    ⟨hp, le, fun j hj => DressBasic.tier.zero j (hp.trans_lt hj)⟩
  rcases hf with hw | hi
  · have ht := ((h.place .center hp').tight.untrim.site i).tube w
    rwa [← b.inflate .center, Bank.inflate_apply, Sheaf.inflate_neutral _ _ hw] at ht
  · exact (h.local_tight ok b .center hp' ((ok.fits i p hp).mp hi)).untrim.tube w

theorem covers [SiteTheory] [Degree.PairTheory] (hz : Vox z) :
    Bank.Covers v.grid v.actual.Ω (z ^ 2) (B z) v.x where
  time := by
    rw [← Bank.pair_inflate, ← ok.plain.rTime_inflate, b.inflate hz]
    exact h.time hz
  turn e he := by
    rw [← Bank.pair_inflate, ← ok.plain.rTurn_inflate, b.inflate hz]
    exact h.turn hz e he
  phaseTap i j := by
    obtain ⟨g, rfl, ag, mg, _, dg⟩ := wiggle hz (.top _) (DressBasic.width i)
    have atap : Arc (fun t => phaseTap ((g t ^ 2) i) (B (g t) i) (v.x i) j) :=
      arc_phaseTap (fun _ ht => h.plain ok b (mg _ ht) i)
        (fun _ _ => ok.plain.site i) (b.hol.arc ag (fun _ => mg _) i) (.const _) ((ag i).pow 2) j
    refine Degree.eq_at_zero_of_pos atap (.const 0) zero_lt_one (fun t ht ht' => ?_)
    have hg := mg t (ht.price.high zero_lt_one)
    have e := h.phase hg (Phase.single i (Pi.single j 1))
    rw [← b.inflate hg, Bank.rPhase_inflate, Bank.pair_inflate,
      Bank.costPair_rPhase_site, budPair_rPhase_single] at e
    exact (mul_eq_zero.mp e).resolve_left (by
      split
      · exact pow_ne_zero 2 (dg _ ht'.ne')
      · exact one_ne_zero)

end Bill

/-! ## Paying the station bill -/

variable [OptNorm] [SecNorm] [Beacon] [Tidy] [Portal] [Draw]

/-- The station part of paying the wave bill.
After activation the station error, including the bill, is of
quadratically better order. -/
structure Liquid (plate : Tray) (v : Boat) (F : Dial → Bank) (T : ℝ)
    (z : Dial) (χ : Signal) (w : Boat) : Prop where
  vox : Vox z
  amplitude : Price (T / 2 - s 844) (z - Dress.z₀)
  admit : w.Admit (drawHelm χ) plate true wide
  speed : w.actual = Dress.speed
  near : w.Near (v.inflate z) (T - s 844)
  control : Price (T - s 844) ((drawHelm χ).effective - Draw.χ)
  gradient : Price (2 * T - s 845) (w.G (drawHelm χ) + F z)

theorem activate [Mint] [DressBasic] [FitTheory] [ArcTheory] [SiteTheory] [Degree.PairTheory]
    (hT : 2 * (s 930 : ℝ) ≤ T) :
    ∃ (plate : Tray) (v : Boat), Coin plate v ∧
      ∀ F, Bill plate v F T → ∃ z χ w, Liquid plate v F T z χ w := by
  obtain ⟨plate, v, ok, claim⟩ := Mint.claim
  refine ⟨plate, v, ok, fun F h => ?_⟩
  obtain ⟨B, b⟩ := h.divide
  obtain ⟨z, award⟩ := claim T hT _ (h.fits ok b) (b.price .center) (h.covers ok b .center)
  obtain ⟨φ, t⟩ := award.twist
  have tw : Twist φ z (Dress.z₀ - (z - Dress.z₀)) := by
    simpa only [one_smul, add_sub_cancel] using t 1
  have hz : Vox z := ⟨award.lifts, (award.price.high (by price [hT])).apply⟩
  have pz : Price 0 z := by
    simpa only [sub_add_cancel] using
      (hz.vol.near.mono (show 0 ≤ a from by price [])).add ok.price
  obtain ⟨χ, w, admit, speed, near, control, grad⟩ := award.stock
  refine ⟨z, χ, w, hz, award.price, admit, speed, near, control, ?_⟩
  let y := Bank.inflate z (B Dress.z₀)
  have d := b.discount h.toQuote hT hz pz award.price tw
  rw [← add_sub_cancel y (F z), ← add_assoc]
  exact (grad.mono (by price [])).add d

end Bid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
