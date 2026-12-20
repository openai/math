module

public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
import OAI.NumberTheory.BSD.C02.Courier.Ledger
import OAI.NumberTheory.BSD.C02.Courier.Shell
import OAI.NumberTheory.BSD.C02.Courier.Slope

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier

open RankCircuits Momentum Spectrum MeasureTheory Filter
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {S : Set Plane}

/-! ## Spectral bit copying -/

section Bit
open Bell

/-- A bounded interval of positive displacement slopes suffices to copy a bit.

The range of slopes is bounded because we put the two shots for the
Newton decoder at *opposite* displacements. The lower endpoint h gives
a tolerance for the depth tests in the source model.
-/
public lemma bit [Timbre] [Charges] (F : Frame scene) (w : F.M)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∃ a : ℝ, ∀ {p : Nat.Primes} {α : Type} [Finite α]
      (z : α → Bool) (b : Bell p (α → Cp p)) (x : Plane),
      b.Absorbs (record p z (loc x)) →
      (∀ q, ⟪w, q⟫ ∈ Set.Icc h a → ∃ U, IsCell U ∧ q ∈ U ∧
        ‖(Timbre.model b x).act.e F U (Timbre.val b x (fun j => if z j then 1 else 0))‖ ≤
          Real.exp (h - ⟪w, q⟫)) →
      b * record p z (shift x (F.site w)) ≤ b * cash ε := by
  let D := rho (F.site w) (F.site (-w))
  have t : Tendsto (fun a : ℝ => D * Real.log ((a - 2 * -h)/(a - -h))) atTop (nhds 0) := by
    have t₁ : Tendsto (fun a : ℝ => h / (a - -h)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    have t₂ : Tendsto (fun a : ℝ => (a - 2 * -h)/(a - -h)) atTop (nhds 1) := by
      rw [← add_zero (1 : ℝ)]
      apply (t₁.const_add 1).congr'
      filter_upwards [eventually_gt_atTop (-h)] with a ha
      have ne := (sub_pos.mpr ha).ne'
      rw [one_add_div ne]
      congr 1
      ring
    simpa only [Real.log_one, mul_zero] using (t₂.log one_ne_zero).const_mul D
  obtain ⟨a, price, ha⟩ :=
    ((t.eventually (gt_mem_nhds he)).and (eventually_gt_atTop (-h))).exists
  refine ⟨a, ?_⟩
  intro p α _ z b x held tests
  let up : Shot := ⟨shift x (F.site (-w)), a⟩
  let down : Shot := ⟨shift x (F.site w), -h⟩
  let f : α → Cp p := fun j => if z j then 1 else 0
  have neg := neg_lt_zero.mpr hh
  have zero : b.Absorbs (tap p f (loc x) 0) := by
    apply held.mono
    apply tap_le_record
    · intro i j e; simp [f, e]
    · intro i; by_cases g : z i <;> simp [f, g]

  have absorb : b.Absorbs (mask p f up down) := by
    rw [Bell.Absorbs]
    conv_rhs => rw [← mul_one b, ← cash_zero, ← integral_zero (μ := Λ F.M) _ ℝ]
    refine Timbre.mask_cost F (-w) w ha zero neg ?_ (integrable_zero ..) ?_
    · use max a (-h)
      rintro _ ⟨q, rfl⟩
      rcases le_total 0 ⟪w, q⟫ with g | g
      · refine min_le_of_left_le (le_max_of_le_left (add_le_of_nonpos_left ?_))
        rwa [inner_neg_left, neg_nonpos]
      · exact min_le_of_right_le (le_max_of_le_right (add_le_of_nonpos_left g))
    · refine .of_forall fun q => ⟨le_rfl, fun r hr => ?_⟩
      simp only [sub_zero, lt_min_iff, inner_neg_left] at hr
      rcases le_or_gt r 0 with hr' | hr'
      · exact .inl hr'
      · have high := hr'.trans hr.1
        rw [add_comm, ← sub_eq_add_neg, sub_pos] at high
        obtain ⟨U, c, hq, bnd⟩ := tests q ⟨(sub_pos.mp (hr'.trans hr.2)).le, high.le⟩
        refine .inr ⟨U, c, hq, bnd.trans (Real.exp_le_exp.mpr ?_)⟩
        rw [← neg_sub, neg_le_neg_iff]
        exact hr.2.le
  refine (mul_le_mul_right
    (Charges.decode_bit p z (u := up) (d := down) ha neg.le) b).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' absorb.le (cash_le ?_)
  simpa only [up, down, rho_shift] using price.le

end Bit

/-! ## From a shell to all halfspaces -/

private lemma open_shell (hS : Shell p S) : IsOpen S := by
  obtain ⟨a, _, e, rfl⟩ := hS
  apply IsOpen.preimage e.continuous
  exact isOpen_Ioo.preimage (show Continuous (fun q : Plane => |q.fst|) by fun_prop)

private lemma costed (hS : Shell p S) (d : Plane) :
    Costed (S.indicator fun q => ⟪d, q⟫) :=
  ((integrable_indicator_iff hS.measurableSet).mpr (hS.integrableOn_inner d)).pos_part

open Cart
variable [Timbre] {α : Type} [Finite α] {x y d : Plane}

private lemma cell [SenseFacts] {b : Bell p (α → Cp p)} (h : b.Retains x (.id ..))
    (f : α → Ainf p) (k : ℕ) {U : Set Plane} (c : IsCell U) (z : 0 ∉ U) (a : ℝ) :
    b.Absorbs (digit x f k (U.indicator fun _ => a)).run ↔
      W.Deep k a ((b.world x _ h).proj baseFrame U f) := by
  simpa only [Bell.send_id] using SenseFacts.digit_cell h f k c z a

variable [Charge]

private lemma readSlope [SenseFacts] (hS : Shell p S)
    {b : Bell p (α → Cp p)} (h : b.Retains x (.id ..))
    (f : α → ℤ) (k : ℕ)
    (probe : b.Absorbs (digit x (fun a => (f a : Ainf p)) k
      (S.indicator fun q => ⟪d, q⟫)).run) :
    Slope (b.world x _ h).M baseFrame d k
      ((b.world x _ h).x.wval (fun a => (f a : Ainf p))) := by
  intro a ha
  let F : α → Ainf p := fun i => f i
  let U := half (-d) (-a)
  have mem (q) : q ∈ U ↔ a < ⟪d, q⟫ := by simp [U, inner_neg_left]
  have cu : IsCell U := isCell_half _ (neg_ne_zero.mpr ha.ne')
  have zu : 0 ∉ U := by simp [mem, ha.le]
  change W.Deep _ _ ((b.world x _ h).proj baseFrame U F)
  rw [← SenseFacts.digit_cell h F k cu zu]
  refine Cart.Persists.absorbs (h := h) (SenseFacts.digit_persists x _ F k
    (SenseFacts.costed_cell cu zu a) ?_)
  filter_upwards [hS.ae_exists_scale] with q hq
  intro r hr
  by_cases qU : q ∈ U
  swap
  · have rr := hr.2
    rw [Set.indicator_of_notMem qU] at rr
    exact (hr.1.not_gt rr).elim
  obtain ⟨j, hj⟩ := hq
  let t := (p.val : ℝ)^j
  refine ⟨U ∩ ((t • ·) ⁻¹' S), inter_mem ?_
    (((open_shell hS).preimage (show Continuous (fun v : Plane => t • v) by fun_prop)).mem_nhds hj),
    fun V vc vz sub => ?_⟩
  · exact cu.isOpen.mem_nhds qU
  rw [← cell h F k vc vz]
  apply probe.mono
  conv_rhs => rw [(Charge.digit_frob x F k _ j).eq]
  rw [show (fun a => W.phi (-j) (F a)) = F from funext fun a => map_intCast _ _]
  refine (Charge.digit_mono x F k
    ((Charge.costed_frob p _ j).mpr (costed hS d))
    (SenseFacts.costed_cell vc vz r) ?_).le
  have ra := hr.2
  rw [Set.indicator_of_mem qU] at ra
  have ht : 0 < t := by have := p.property.pos; unfold t; positivity
  refine .of_forall fun v => ?_
  by_cases hv : v ∈ V
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (show t • v ∈ S from (sub hv).2),
      real_inner_smul_right, zpow_neg, inv_mul_cancel_left₀ ht.ne']
    exact (ra.trans ((mem _).mp (sub hv).1)).le.trans (le_posPart _)
  · rw [Set.indicator_of_notMem hv]
    exact posPart_nonneg _

omit [Charge] in
private lemma worldCut {b : Bell p (α → Cp p)} (h : b.Retains x (.id ..))
    (F : Frame scene) {U} (c : IsCell U) (f : α → Cp p) :
    (b.world x _ h).N ((Word.leaf f).cut F U c) =
      ‖(Timbre.model b x).act.e F U (Timbre.val b x f)‖ := by
  rw [World.N, Model.Symbol.eval, Model.Symbol.eval, Bell.world_val, AlgHom.id_apply]
  rfl

omit [Charge] in
private lemma slopeBit [Bell.Charges] {b : Bell p (α → Cp p)} (h : b.Retains x (.id ..))
    (F : Frame scene) (d : F.M) (f : α → ℤ) (k : ℕ)
    (hx : Slope (b.world x _ h).M F d k ((b.world x _ h).x.wval (fun i => (f i : Ainf p))))
    (z : α → Bool) (hz : ∀ i j, f i ≡ f j [ZMOD (p.val : ℤ)^k] → z i = z j) :
    b.Absorbs (Bell.record p z (C02.shift x (F.site d))) := by
  refine Bell.le_of_cash fun ε he => ?_
  obtain ⟨_, H⟩ := bit F d (h := 2) (by norm_num) he
  refine H z b x ?_ ?_
  · simpa only [Bell.send_id] using h.obs z
  intro q hq
  let r := ⟪d, q⟫ - 1
  have rp : 0 < r := sub_pos.mpr (one_lt_two.trans_le hq.1)
  let U := half (-d) (-r)
  have c : IsCell U := isCell_half _ (neg_ne_zero.mpr rp.ne')
  have mem (v) : v ∈ U ↔ r < ⟪d, v⟫ := by simp [U, inner_neg_left]
  refine ⟨U, c, (mem _).mpr (sub_lt_self _ zero_lt_one), ?_⟩
  rw [← neg_sub, ← worldCut h F c]
  exact digit_readout (w := b.world x _ h) (d := d) f
    hx z hz c (fun v hv =>
      (sub_le_sub_left one_lt_two.le _).trans ((mem v).mp hv).le)

variable [RunFacts]
section Forward
variable [SenseFacts] [Bell.Charges]

private lemma copyBit (hS : Shell p S)
    (C : Cart p α) (full : C.Gives (hold p x id))
    (f : α → ℤ) (k : ℕ)
    (hx : C.Gives (digit x (fun a => (f a : Ainf p)) k
      (S.indicator fun q => ⟪y - x, q⟫)))
    (z : α → Bool) (hz : ∀ i j, f i ≡ f j [ZMOD (p.val : ℤ)^k] → z i = z j) :
    C.Gives (hold p y z) := by
  have h : C.run.Retains x (.id ..) := by
    rw [Bell.Retains, Bell.send_id, ← run_hold]
    exact full.absorbs
  rw [gives_iff, run_hold]
  let d := y - x
  have sy : C02.shift x (baseFrame.site d) = loc y := by
    change C02.shift x (loc (y-x)) = _
    rw [shift_loc, sub_add_cancel]
  rw [← sy]
  exact slopeBit h baseFrame d f k (readSlope hS h f k hx.absorbs) z hz

private lemma copyFull (hS : Shell p S)
    (C : Cart p α) (full : C.Gives (hold p x id))
    (f : α → ℤ) (k : ℕ)
    (hx : C.Gives (digit x (fun a => (f a : Ainf p)) k
      (S.indicator fun q => ⟪y - x, q⟫))) :
    C.Gives (hold p y (fun a => (f a : ZMod (p.val^k)))) := by
  let g i := (f i : ZMod (p.val^k))
  let z (i j) := decide (g i = g j)
  have bits : C.Gives (hold p y z) := by
    refine .held_pi fun j => copyBit hS C full f k hx _ (fun i i' e => ?_)
    have eq : g i = g i' := by rwa [ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
    simp [z, eq]
  refine bits.held fun i j e => ?_
  simpa [z] using congrFun e j

private lemma copyForward (hS : Shell p S)
    (f : α → ℤ) (k : ℕ) :
    (hold p x f +
      digit x (fun a => (f a : Ainf p)) k (S.indicator fun q => ⟪y - x, q⟫)).Gives
      (hold p y (fun a => (f a : ZMod (p.val^k)))) := by
  let g : Set.range f → ℤ := Subtype.val
  have := (Set.finite_range f).to_subtype
  have H := copyFull (x := x) (y := y) hS (hold p x g + _)
    (.inl (hold_id Subtype.val_injective).gives) g k .right
  simpa only [pull_add, pull_hold, pull_digit] using! H.pull (Set.rangeFactorization f)

end Forward

/-! ## Conversely, residue copies give shell probes -/

private lemma copyBack (hS : Shell p S) (f : α → ℤ) (k : ℕ) :
    (hold p x f + hold p y (fun a => (f a : ZMod (p.val^k)))).Gives
      (digit x (fun a => (f a : Ainf p)) k (S.indicator fun q => ⟪y - x, q⟫)) := by
  let g (i : α) : ℤ := (f i : ZMod (p.val^k)).val
  let g' (i : α) : Ainf p := g i
  let h (i : α) : Ainf p := (f i - g i : ℤ)
  have hd (i) : (p.val : Ainf p)^k ∣ h i := by
    have e : (p.val : ℤ)^k ∣ f i - g i := by
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [g]
    simpa [h] using map_dvd (Int.castRingHom (Ainf p)) e
  rw [show (fun i => (f i : Ainf p)) = h + g' by
    funext i; simp [h, g']]
  refine Gives.trans (.join ?_ ?_) (Charge.digit_add x h g' k _)
  · exact .trans (Gives.left.held (fun i j e => by simp [h, g, e]))
      (Charge.digit_dvd x h k hd _).given
  · refine Gives.trans (.join ?_ (.held .left (fun i j e => by simp [g', g, e])))
      (Charge.digit_transport y x g' k Costed.zero (costed hS _) ?_)
    · exact .trans (.held .right (fun i j e => by simp [g', g, e]))
        (Charge.digit_zero y g' k).given
    · simp only [Pi.zero_apply, posPart_zero, zero_add]
      exact .of_forall fun _ => Set.indicator_apply_le' (fun _ => le_posPart _)
        (fun _ => posPart_nonneg _)

public lemma copy [SenseFacts] [Bell.Charges] (hS : Shell p S) (x y : Plane)
    (f : α → ℤ) (k : ℕ) :
    (hold p x f +
      digit x (fun a => (f a : Ainf p)) k (S.indicator fun q => ⟪y - x, q⟫)).Equiv
    (hold p x f + hold p y (fun a => (f a : ZMod (p.val^k)))) :=
  .of (.join .left (copyForward hS _ _)) (.join .left (copyBack hS _ _))

end OAI.NumberTheory.BSD.C02.Courier
