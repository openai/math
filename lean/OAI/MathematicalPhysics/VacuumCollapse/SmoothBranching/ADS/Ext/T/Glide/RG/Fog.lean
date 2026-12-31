module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG.RG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift

/-!
# Near-identity coordinate changes for RG

Background for ADS Re-Gaussianization (`RG.Theory`). We solve
directly for a coordinate change in Gaussian gauge, on a sleeve
of price-width w. The displacement will be written
`n • a`, where n is the normal coordinate, and a is well behaved
(`Mist`: equivariant, regular and high above price zero).

* A fixed point principle for this setting. Price gains will
  be uniform only on thinner sleeves; we need liftability on
  the whole sleeve.
* Obtaining also the inverse change, given **any** mist.
  Rather than just a contraction to undo the displacement
  (we need not have a uniform gain of price even on thinner
  sleeves), we again factor out n before doing the iteration.
* A tool for averaging a mist along n. Multiplying this average
  by n gives an antiderivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Matrix Set Function Filter
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

variable [Zoom]

variable {w v q p : ℝ} {a b : Change} {x y : KV 4}

theorem mem : x ∈ sleeve w ↔ High w (x 2) := Iff.rfl

theorem sleeve_anti (h : w ≤ v) : sleeve v ⊆ sleeve w :=
  fun _ hx => (mem.mp hx).mono h

theorem narrower (hx : x ∈ sleeve w) : ∃ v, w < v ∧ x ∈ sleeve v := by
  obtain ⟨v, h, c⟩ := mem.mp hx
  obtain ⟨r, hr, hr'⟩ := exists_between h
  exact ⟨r, hr, c.high hr'⟩

theorem room (hx : x ∈ sleeve w) : disc w x ⊆ sleeve w := by
  intro y hy
  apply mem.mpr
  simpa only [Pi.sub_apply, sub_add_cancel] using ((mem_disc.mp hy).apply 2).add (mem.mp hx)

theorem width : WideZ (sleeve w) := ⟨w, fun _ => room⟩

def sign : KV 4 := ![-1, -1, 1, -1]

theorem mirror (x : KV 4) (i) : flip x i = sign i * x i := by
  fin_cases i <;> simp [flip, sign]

def revL : KV 4 →ₗ[K] KV 4 where
  toFun := flip
  map_add' x y := by ext; simp only [mirror, Pi.add_apply, mul_add]
  map_smul' t x := by
    ext; simp only [mirror, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm t]

theorem rev_n (x : KV 4) : revL x 2 = x 2 := rfl

def Shift (v : KV 4) : Prop := (∃ t z, v = ![t, z, 0, 0]) ∨ Deck v

theorem Shift.n {v} (h : Shift v) : v 2 = 0 :=
  h.elim (by rintro ⟨_, _, rfl⟩;rfl) fun d => d.2.2.1

theorem Shift.add {v} (h : Shift v) (hx : x ∈ sleeve w) : x + v ∈ sleeve w := by
  rw [mem, Pi.add_apply, h.n, add_zero]
  exact hx

theorem rev_mem (hx : x ∈ sleeve w) : revL x ∈ sleeve w := hx

/-- Bounds for displacement divided by n. -/
structure Mist (w : ℝ) (a : Change) : Prop extends Adapted w (sleeve w) a where
  tiny {x : KV 4} : x ∈ sleeve w → High 0 (a x)
  even {x v : KV 4} : x ∈ sleeve w → Shift v → a (x + v) = a x
  rev {x : KV 4} : x ∈ sleeve w → a (revL x) = revL (a x)

theorem Mist.zero : Mist w 0 :=
  ⟨.const _, fun _ => .zero, fun _ _ => rfl, fun _ => (map_zero _).symm⟩

/-! ## Contraction lemma -/

def Close {S : Type} [Prices S] [Sub S] (v p : ℝ) (f g : KV 4 → S) : Prop :=
  ∀ ⦃x⦄, x ∈ sleeve v → Price p (f x - g x)

theorem Close.refl {S : Type} [Prices S] [AddCommGroup S] [PriceGroup S] (f : KV 4 → S) :
    Close v p f f :=
  fun _ _ => by simp

abbrev Op := Change → Change

structure Contract (w : ℝ) (F : Op) : Prop where
  mist {a : Change} : Mist w a → Mist w (F a)
  gain {a b : Change} {v q : ℝ} : Mist w a → Mist w b → w ≤ v →
    Close v q a b → Close v (q + (v-w)) (F a) (F b)

def seq (F : Op) (n : ℕ) : Change := F^[n] 0

open Classical in
/-- Pointwise limit, when it exists. -/
@[no_expose] def fix (F : Op) : Change := fun x =>
  if h : ∃ y, Convs (fun n => seq F n x) y then h.choose else 0

theorem seq_succ (F : Op) (n : ℕ) : seq F (n+1) = F (seq F n) :=
  iterate_succ_apply' _ _ _

namespace Contract

variable {F G : Op}

theorem mist_seq (h : Contract w F) (n : ℕ) : Mist w (seq F n) := by
  induction n with
  | zero => exact Mist.zero
  | succ n ih => rw [seq_succ]; exact h.mist ih

theorem decays (h : Contract w F) (e : w ≤ v) (n i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) :
    Close v (n*(v-w)) (seq F i) (seq F j) := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    intro x hx
    have hx' := sleeve_anti e hx
    exact (((h.mist_seq _).tiny hx').sub ((h.mist_seq _).tiny hx')).price
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.cast_succ, add_mul, one_mul, seq_succ, seq_succ]
        exact h.gain (h.mist_seq _) (h.mist_seq _) e
          (ih _ _ (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))

theorem tail (h : Contract w F) (e : w < v) (p : ℝ) :
    ∃ n, ∀ i ≥ n, ∀ j ≥ n, Close v p (seq F i) (seq F j) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (p / (v-w))
  exact ⟨n, fun i hi j hj _ hx => (h.decays e.le n i j hi hj hx).mono
    ((div_lt_iff₀ (sub_pos.mpr e)).mp hn).le⟩

theorem conv (h : Contract w F) (hx : x ∈ sleeve w) :
    Convs (fun n => seq F n x) (fix F x) := by
  obtain ⟨v, e, hx⟩ := narrower hx
  have hc : PriceCauchy (fun n => seq F n x) := fun p =>
    (h.tail e p).imp fun _ hg i hi j hj => hg i hi j hj hx
  rw [fix, dite_eq_left hc.complete]
  exact hc.complete.choose_spec

theorem uniform (h : Contract w F) (e : w < v) (p : ℝ) :
    ∀ᶠ n in atTop, Close v p (seq F n) (fix F) := by
  obtain ⟨m, hm⟩ := h.tail e p
  exact (eventually_ge_atTop m).mono fun j hj _ hx =>
    ((h.conv (sleeve_anti e.le hx)).sub_price
      ((eventually_ge_atTop m).mono fun i hi => hm i hi j hj hx)).sub_symm

theorem lifts_narrow (h : Contract w F) (e : w < v) : LiftsOn (fix F) (sleeve v) :=
  LiftsOn.limit fun p =>
    let ⟨n, hn⟩ := (h.uniform e p).exists
    ⟨_, (h.mist_seq n).lifts.mono (sleeve_anti e.le), hn⟩

theorem lifts (h : Contract w F) : LiftsOn (fix F) (sleeve w) := by
  let I := {r : ℚ // w < (r : ℝ)}
  have : Nonempty I := (exists_rat_gt w).elim fun r hr => ⟨r, hr⟩
  apply LiftsOn.glue (fun r : I => fun x => High (r.1 : ℝ) (x 2))
  · exact fun _ => .highK (.apply .id 2) _
  · intro x hx
    obtain ⟨v, e, hx⟩ := narrower hx
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn e
    exact ⟨⟨r, hr⟩, sleeve_anti hr'.le hx⟩
  · exact fun r => (h.lifts_narrow r.2).mono fun _ hx => hx.2

theorem mist_fix [ArcTheory] (h : Contract w F) : Mist w (fix F) where
  lifts := h.lifts
  hol _ hx _ ha hm := arc_of_convs (fun n => (h.mist_seq n).hol _ hx ha hm)
    (fun _ ht => h.conv (room hx (hm ht)))
  tiny hx := by
    obtain ⟨n, hn⟩ := ((h.conv hx).limZ.high 0).exists
    simpa only [sub_sub_cancel] using ((h.mist_seq n).tiny hx).sub hn
  even hx hv := (h.conv (hv.add hx)).uniq ((h.conv hx).limZ.congr
    (Eventually.of_forall fun n => ((h.mist_seq n).even hx hv).symm)).convs
  rev hx := (h.conv (rev_mem hx)).uniq (((h.conv hx).limZ.linear revL).congr
    (Eventually.of_forall fun n => ((h.mist_seq n).rev hx).symm)).convs

theorem fixed [ArcTheory] (h : Contract w F) (hx : x ∈ sleeve w) :
    fix F x = F (fix F) x := by
  apply ((h.conv hx).limZ.comp (tendsto_add_atTop_nat 1)).convs.uniq
  obtain ⟨v, e, hx⟩ := narrower hx
  intro p
  apply (h.uniform e p).mono
  intro n hn
  change Price p (seq F (n+1) x - _)
  rw [seq_succ]
  exact (h.gain (h.mist_seq _) h.mist_fix e.le hn hx).mono
    (le_add_of_nonneg_right (sub_nonneg.mpr e.le))

/-- Comparison by parallel iterations. -/
theorem compare (h : Contract w F) (k : Contract w G)
    (step : ∀ a b, Mist w a → Mist w b → Close w p a b → Close w p (F a) (G b)) :
    Close w p (fix F) (fix G) := by
  have all n : Close w p (seq F n) (seq G n) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [seq_succ, seq_succ]
      exact step _ _ (h.mist_seq _) (k.mist_seq _) ih
  intro x hx
  exact ((h.conv hx).limZ.sub (k.conv hx).limZ).convs.price
    (Eventually.of_forall fun n => all n hx)

theorem at_zero (h : Contract w F) (he : EqOn (F 0) 0 (sleeve w)) :
    EqOn (fix F) 0 (sleeve w) := by
  intro x hx
  apply eq_of_price
  intro p
  have all n : Close w p (seq F n) 0 := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      intro y hy
      rw [seq_succ, ← he hy]
      simpa only [sub_self, add_zero] using h.gain (h.mist_seq _) .zero le_rfl ih hy
  exact (h.conv hx).sub_price (Eventually.of_forall fun n => all n hx)

end Contract

/-! ## From mist to coordinate change -/

def chart (a : Change) (x : KV 4) : KV 4 := x + x 2 • a x

theorem Close.high_chart (h : Close w p a b) (hx : x ∈ sleeve w) :
    High (p+w) (chart a x - chart b x) := by
  rw [chart, chart, add_sub_add_left_eq_sub, ← smul_sub, add_comm p]
  exact (mem.mp hx).smul_price (h hx)

abbrev unit (i : Fin 4) : KV 4 := Pi.single i 1

theorem price_unit (i) : Price 0 (unit i) := by
  intro j
  rw [unit, Pi.single_apply]
  split
  · exact .one
  · exact .zero

namespace Mist

theorem val (h : Mist w a) (hx : x ∈ sleeve w) : Price 0 (a x) :=
  (h.tiny hx).price

theorem mono (h : Mist w a) (e : w ≤ v) : Mist v a :=
  ⟨(h.toAdapted.mono e).restrict (sleeve_anti e),
    fun hx => h.tiny (sleeve_anti e hx), fun hx => h.even (sleeve_anti e hx),
    fun hx => h.rev (sleeve_anti e hx)⟩

theorem ad (h : Mist w a) : Adapted w (sleeve w) (chart a) :=
  .add .id (.smul (.apply .id 2) h.toAdapted)

theorem small (h : Mist w a) (hx : x ∈ sleeve w) : chart a x ∈ disc w x := by
  apply add_mem_disc
  simpa only [add_zero] using (mem.mp hx).smul_price (h.val hx)

theorem into (h : Mist w a) (hx : x ∈ sleeve w) : chart a x ∈ sleeve w :=
  room hx (h.small hx)

theorem maps_disc (h : Mist w a) (hx : x ∈ sleeve w) :
    MapsTo (chart a) (disc w x) (disc w (chart a x)) :=
  fun _ hy => ((mem_disc.mp (h.small (room hx hy))).sub_trans hy).sub_trans
    (mem_disc.mp (h.small hx)).sub_symm

theorem move (h : Mist w a) (hx : x ∈ sleeve w) {u} (hu : Shift u) :
    chart a (x + u) = chart a x + u := by
  rw [chart, chart, h.even hx hu, Pi.add_apply, hu.n, add_zero, add_right_comm]

theorem reverse_chart (h : Mist w a) (hx : x ∈ sleeve w) :
    chart a (revL x) = revL (chart a x) := by
  rw [chart, chart, h.rev hx, rev_n, map_add, map_smul]

variable [ArcTheory]

theorem has_chart (h : Mist w a) (hx : x ∈ sleeve w) (u : KV 4) :
    HasDifZ (chart a) x u (u + (u 2 • a x + x 2 • difZ a x u)) :=
  .add .id (.smul (.apply .id 2) ((h.atZ hx).hasDifZ _))

theorem price_dif (h : Mist w a) (hx : x ∈ sleeve w) (j) :
    Price (-w) (difZ a x (unit j)) := by
  simpa only [add_zero, zero_sub] using (h.hol _ hx).price_difZ_disc
    (fun _ hy => h.val (room hx hy)) mem_disc_self (price_unit j)

theorem derivative (h : Mist w a) (hx : x ∈ sleeve w) :
    High 0 (jac (chart a) x - 1) := by
  refine high_matrix_iff.mpr fun i j => ?_
  have e : (1 : KMat 4 4) i j = unit j i := by rw [one_apply, unit, Pi.single_apply]
  rw [Matrix.sub_apply, jac, of_apply, ((h.has_chart hx (unit j)).apply i).difZ, e, Pi.add_apply,
    add_sub_cancel_left]
  apply High.apply
  apply High.add
  · simpa only [add_zero] using ((price_unit j) 2).smul_high (h.tiny hx)
  · simpa only [add_neg_cancel] using (mem.mp hx).smul_price (h.price_dif hx j)

theorem nice (h : Mist w a) : Nice w (chart a) where
  toAdapted := h.ad
  fixing hx := by rw [chart, hx, zero_smul, add_zero]
  into := h.into
  tiny hx := h.small hx
  derivative := h.derivative
  toric hx t z := h.move hx (.inl ⟨t, z, rfl⟩)
  periodic hx hv := h.move hx (.inr hv)
  rev hx := h.reverse_chart hx

end Mist

theorem close_comp [ArcTheory] {S : Type}
    [AddCommGroup S] [Module K S] [Prices S] [Arcs S] [Cart S]
    {f g : KV 4 → S}
    (hol : ∀ x ∈ sleeve w, Hol f (disc w x))
    (val : ∀ x ∈ sleeve w, Price 0 (f x))
    (ha : Mist w a) (hb : Mist w b)
    (e : w ≤ v) (h : Close v q a b)
    (k : Close v (q + (v-w)) f g) :
    Close v (q + (v-w)) (f ∘ chart a) (g ∘ chart b) := by
  intro x hx
  have hx' := sleeve_anti e hx
  refine Price.sub_trans ?_ (k ((hb.mono e).into hx))
  simpa only [Function.comp_apply, zero_add, add_sub_assoc] using (hol _ hx').price_sub_disc
    (fun _ hy => val _ (room hx' hy)) (ha.small hx') (hb.small hx') (h.high_chart hx).price

/-! ## Inverse change -/

theorem ad_inv [ArcTheory] {f : KV 4 → K} (h : Adapted w (sleeve w) f)
    (hp : ∀ x ∈ sleeve w, ExactPrice 0 (f x)) :
    Adapted w (sleeve w) (fun x => (f x)⁻¹) :=
  ⟨h.lifts.inv (fun _ hx => (hp _ hx).ne_zero), fun _ hx =>
    (h.hol _ hx).inv (fun _ hy => hp _ (room hx hy))⟩

theorem inv_cost {c : K} (hc : ExactPrice 0 c) : Price 0 c⁻¹ := by
  simpa only [neg_zero] using hc.low.inv

theorem inv_diff {c d : K} (hc : ExactPrice 0 c) (hd : ExactPrice 0 d)
    (h : Price p (c-d)) : Price p (c⁻¹ - d⁻¹) := by
  rw [inv_sub_inv' hc.ne_zero hd.ne_zero]
  simpa only [zero_add, add_zero] using ((inv_cost hc).mul h.sub_symm).mul (inv_cost hd)

theorem scale_diff {c d : K} (hc : Price 0 c) (hy : Price 0 y)
    (h : Price p (c-d)) (hxy : Price p (x-y)) :
    Price p (c • x - d • y) := by
  refine Price.sub_trans (b := c • y) ?_ ?_
  · rw [← smul_sub]
    simpa only [zero_add] using hc.smul hxy
  · rw [← sub_smul]
    simpa only [add_zero] using h.smul hy

/-- On the sleeve with `Mist` bounds: at x, write y = chart a x. Then x = y + y₂ • correct a x.
Hence solve b = correct a ∘ chart b for the inverse change. -/
def correct (a : Change) (x : KV 4) : KV 4 :=
  - ((1 + a x 2)⁻¹ • a x)

def back (a : Change) : Change := fix (fun b => correct a ∘ chart b)

namespace Mist

theorem comp (ha : Mist w a) (hb : Mist w b) : Mist w (a ∘ chart b) where
  toAdapted := ha.toAdapted.comp_of_disc hb.ad (fun _ => hb.into) (fun _ => hb.maps_disc)
  tiny hx := ha.tiny (hb.into hx)
  even hx hv := by
    rw [Function.comp_apply, hb.move hx hv, ha.even (hb.into hx) hv]
    rfl
  rev hx := by
    rw [Function.comp_apply, hb.reverse_chart hx, ha.rev (hb.into hx)]
    rfl

theorem den (ha : Mist w a) (hx : x ∈ sleeve w) :
    ExactPrice 0 (1 + a x 2) :=
  ExactPrice.one.add ((ha.tiny hx).apply 2)

variable [ArcTheory]

theorem mist_correct (ha : Mist w a) : Mist w (correct a) where
  toAdapted := ((ad_inv (.add (.const 1) (ha.apply 2)) (fun _ => ha.den)).smul ha.toAdapted).neg
  tiny hx := by
    simpa only [correct, add_zero] using ((inv_cost (ha.den hx)).smul_high (ha.tiny hx)).neg
  even hx hv := by rw [correct, ha.even hx hv]; rfl
  rev hx := by rw [correct, correct, ha.rev hx, rev_n, map_neg, map_smul]

theorem contract (ha : Mist w a) : Contract w (fun b => correct a ∘ chart b) :=
  ⟨fun hb => ha.mist_correct.comp hb, fun hb hb' e h =>
    close_comp ha.mist_correct.hol (fun _ => ha.mist_correct.val) hb hb' e h (.refl _)⟩

theorem mist_back (ha : Mist w a) : Mist w (back a) :=
  ha.contract.mist_fix

theorem compare_back (ha : Mist w a) (hb : Mist w b) (h : Close w p a b) :
    Close w p (back a) (back b) := by
  have he : Close w p (correct a) (correct b) := by
    intro x hx
    rw [correct, correct, ← neg_sub' _ _]
    apply Price.neg
    refine scale_diff (inv_cost (ha.den hx)) (hb.val hx)
      (inv_diff (ha.den hx) (hb.den hx) ?_) (h hx)
    rw [add_sub_add_left_eq_sub]
    exact h hx 2
  apply ha.contract.compare hb.contract
  intro _ _ hc hd he'
  rw [← add_zero p, ← sub_self w]
  apply close_comp ha.mist_correct.hol (fun _ => ha.mist_correct.val) hc hd le_rfl he'
  rwa [sub_self, add_zero]

omit [ArcTheory] in
private theorem cancel (d y : KV 4) (hne : 1 + d 2 ≠ 0) :
    let x := y + y 2 • (- ((1+d 2)⁻¹ • d))
    x + x 2 • d = y := by
  dsimp only
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

theorem right_inv (ha : Mist w a) (hy : y ∈ sleeve w) :
    chart a (chart (back a) y) = y := by
  let d := a (chart (back a) y)
  have he : back a y = - ((1+d 2)⁻¹ • d) := ha.contract.fixed hy
  change chart (back a) y + chart (back a) y 2 • d = y
  rw [chart, he]
  exact cancel d y (ha.den (ha.mist_back.into hy)).ne_zero

theorem left_inv (ha : Mist w a) (hx : x ∈ sleeve w) :
    chart (back a) (chart a x) = x := by
  rw [← ha.mist_back.right_inv hx, ha.right_inv (ha.mist_back.mist_back.into hx)]

end Mist

/-! ## Averaging along n -/

def along (x : KV 4) (z : K) : KV 4 := x + (z - x 2) • normalRow

theorem along_n (x : KV 4) (z : K) : along x z 2 = z := by
  simp [along, normalRow]

def toward (x : KV 4) (t : K) : KV 4 := along x (x 2 * t)

def average (a : Change) (x : KV 4) : KV 4 :=
  ∫ᶻ t in (0 : K)..1, a (toward x t)

theorem toward_disc (hx : x ∈ sleeve w) {t} (ht : t ∈ (boxZ (0 : K) 1).set) :
    toward x t ∈ disc w x := by
  rw [boxZ_set_k, uIcc_of_le zero_le_one] at ht
  have ht' := Price.one.of_le ht.1 ht.2
  apply add_mem_disc
  simpa only [add_zero, unit, normalRow] using
    (High.sub (by simpa only [add_zero] using (mem.mp hx).mul_price ht' :
      High w (x 2 * t)) (mem.mp hx)).smul_price (price_unit 2)

theorem toward_mem (hx : x ∈ sleeve w) {t} (ht : t ∈ (boxZ (0 : K) 1).set) :
    toward x t ∈ sleeve w :=
  room hx (toward_disc hx ht)

theorem mass_one : Price 0 (boxZ (0 : K) 1).mass := by
  rw [boxZ_mass_k, sub_zero]
  exact .one

theorem Mist.lifts_toward (ha : Mist w a) (hx : x ∈ sleeve w) :
    LiftsOn (fun t => a (toward x t)) (boxZ (0 : K) 1).set := by
  apply ha.lifts.comp _ (fun _ ht => toward_mem hx ht)
  exact .add (.const _) (.smul (.sub (.mul (.const _) .id) (.const _)) (.const _))

theorem rev_normal : revL normalRow = normalRow := by
  ext i
  change flip _ i = _
  rw [mirror, normalRow, Pi.single_apply]
  split
  · subst i; exact one_mul _
  · exact mul_zero _

variable [IntegrationTheory]

theorem Mist.avg [GenericTheory] (ha : Mist w a) : Mist w (average a) where
  lifts := by
    apply liftsOn_boxZ (.const _) (.const _)
    apply ha.lifts.comp _ (fun z hz => toward_mem hz.1 hz.2)
    exact .add (.fst .id) (.smul
      (.sub (.mul (.apply (.fst .id) 2) (.snd .id)) (.apply (.fst .id) 2))
      (.const _))
  hol _ hx _ hr hm := by
    refine arc_integralZ_finite (fun t ht => ?_) (fun _ hs => ha.lifts_toward (room hx (hm hs)))
    refine ha.hol _ hx ?_ (fun _ hs => disc_subset (hm hs) (toward_disc (room hx (hm hs)) ht))
    exact hr.add ((((hr.apply 2).mul (.const _)).sub (hr.apply 2)).smul (.const _))
  tiny hx := by
    have h := high_integralZ_finite mass_one (ha.lifts_toward hx)
      (fun _ ht => ha.tiny (toward_mem hx ht))
    rwa [add_zero] at h
  even {x v} hx hv := by
    refine integralZ_congr' (fun t ht => ?_)
    have e : toward (x + v) t = toward x t + v := by
      simp only [toward, along, Pi.add_apply, hv.n, add_zero]; rw [add_right_comm]
    rw [e, ha.even (toward_mem hx ht) hv]
  rev {x} hx := by
    rw [average, average, map_integralZ]
    refine integralZ_congr' (fun t ht => ?_)
    have e : toward (revL x) t = revL (toward x t) := by
      simp only [toward, along, map_add, map_smul, rev_n, rev_normal]
    rw [e, ha.rev (toward_mem hx ht)]

theorem Close.avg [GenericTheory] (h : Close w p a b) (ha : Mist w a) (hb : Mist w b) :
    Close w p (average a) (average b) := by
  intro x hx
  rw [average, average, ← integralZ_sub]
  have k := price_integralZ_finite mass_one ((ha.lifts_toward hx).sub (hb.lifts_toward hx))
    (fun _ ht => h (toward_mem hx ht))
  rwa [zero_add] at k

omit [IntegrationTheory] in
private theorem span {z : K} (hz : High w z) :
    uIcc 0 z ⊆ {t | High w t} := by
  intro t ht
  apply hz.of_abs_le
  rcases mem_uIcc.mp ht with h|h
  · rw [abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self _)
  · rw [abs_of_nonpos h.2]
    exact (neg_le_neg h.1).trans (neg_le_abs _)

theorem Mist.dif_avg (ha : Mist w a) (hx : x ∈ sleeve w) :
    HasDifZ (fun y => y 2 • average a y) x normalRow (a x) := by
  let D := {z : K | High w z}
  have lift : LiftsOn (fun z => a (along x z)) D := by
    refine ha.lifts.comp (.add (.const x) (.smul (.sub .id (.const _)) (.const _))) ?_
    intro z hz
    rwa [mem, along_n]
  have near : NearZ (x 2) D := by
    refine ⟨w, fun z hz => ?_⟩
    have h := (mem_disc.mp hz).add (mem.mp hx)
    rwa [sub_add_cancel] at h
  have h := hasDifZ_primitive lift (span (mem.mp hx)) near
  rw [show along x (x 2) = x by simp [along]] at h
  apply h.congr_line
  refine ⟨w, fun t ht => ?_⟩
  have ht' := mem_disc.mp ht
  rw [sub_zero] at ht'
  simp only [mem_ofPred]
  rw [smul_eq_mul, mul_one, average]
  have en : (x + t • normalRow) 2 = x 2 + t := by simp [normalRow]
  rw [en]
  have l : LiftsOn (fun z => a (along x z))
      (boxZ ((x 2 + t) • (0 : K)) ((x 2 + t) • (1 : K))).set := by
    rw [smul_zero, smul_eq_mul, mul_one, boxZ_set_k]
    exact lift.mono (span ((mem.mp hx).add ht'))
  have scale := boxZ_scale l
  have card : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α := Unit)
  rw [smul_zero, smul_eq_mul, mul_one, card, pow_one] at scale
  rw [← scale]
  congr 1
  refine integralZ_congr' (fun z _ => congrArg a ?_)
  simp only [smul_eq_mul, toward, en, along]
  rw [add_assoc, ← add_smul]
  rw [show t + ((x 2+t) * z - (x 2+t)) = (x 2+t) * z - x 2 by abel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG
