module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly

/-!
# Decoder stability and correctness

Application of the leading calculus to the D/P reset circuit (Cp4–5).
The scalar stamped-bit polynomial is critical in the aligned state.
Arbitrary inputs need a reset to enter alignment. Thus we pair
resets for a strict stability gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.LocalTactic Ultra.UPar

section

open Ultra CPU CPU.Spec Param Cal Leading

@[upar_def] def weak : Hy ℝ := 0.25*ι
@[upar_def] def strong : Hy ℝ := 0.8*ι

section
variable [UIdx]

def stampedAt (y : ℕ) (bits : ℤ → Bool) (j : ℕ) : Spec1 :=
  stamped y (stampM j) bits

lemma stampedAt_zero (y bits) : stampedAt y bits 0 = stamped y stampOrder bits := by
  rw [stampedAt, stampM, pow_zero, mul_one]

def directMsg (y j : ℕ) (k : Mode) (f : Spec1) : Spec1 := fun q =>
  4/3 * stampCoeff (stampM j * 12) k *
    mode k (grid.wide y q) (grid.fine y q) * f q

def loopMsg (y j : ℕ) (f : Spec1) : Spec1 := fun q =>
  4/3 * (stampAt y (stampM j) q : ℂ)^12 * f q - 1/3 * abs4 (f q)

lemma sumMsg (y j) (f : Spec1) :
    (fun q => -1/3 * abs4 (f q)) + ∑ k ∈ modes j, directMsg y j k f = loopMsg y j f := by
  funext q
  simp only [loopMsg, Pi.add_apply, Finset.sum_apply, directMsg]
  rw [← Finset.sum_mul]
  simp only [mul_assoc (4/3 : ℂ), ← Finset.mul_sum, modes, sum_stampModes]
  rw [stampAt, ← stamp_pow, Complex.ofReal_pow, neg_div, neg_mul, add_comm, sub_eq_add_neg]

end

variable [Scale]

/-- D gate slots cast through cost `a` to a common scalar `f`. -/
def Aligned (d : Hy Decoder) (j : Hy ℕ) (a : Hy ℝ)
    (x : Hy Slots) (f : Hy Spec1) : Prop :=
  ∀ s : Hy (Fin 4), Cast a .S (d.tag (some (.d j,s))) (x s) f

abbrev Near (d : Hy Decoder) (y : Hy ℕ) (bits : Hy (ℤ → Bool))
    (j : Hy ℕ) (a : Hy ℝ) (x : Hy Slots) :=
  Aligned d j a x (stampedAt y bits j)

lemma stamped_pool (y : Hy ℕ) (bits : Hy (ℤ → Bool)) (j : Hy ℕ) :
    Pool (stampedAt y bits j) :=
  ⟨.of_forall (Stamps.stamped_mb ..), Stamps.stamped_ok _ _ _⟩

variable {y : Hy ℕ} {d : Hy Decoder} {a : Hy ℝ}

lemma mkNear {bits : Hy (ℤ → Bool)} {x : Hy Slots} {j : Hy ℕ}
    (hx : ∀ s : Hy (Fin 4), SignalOK 0 (x s))
    (he : ∀ (s : Hy (Fin 4)) (c : Hy Chan), Ev (c ∈ channels) → ∀ q : Hy ℝ,
      Cost a (x s c q - d.tag (some (.d j,s)) c * stampedAt y bits j q)) :
    Near d y bits j a x :=
  fun s => ⟨hx s, stamped_pool .., (by simp [ev_const]), he s⟩

lemma Start.near_zero {bits : Hy (ℤ → Bool)} {x : Hy Slots}
    (h : Start y d bits x) : Near d y bits 0 weak x := by
  refine mkNear h.unit fun s c hc q => ?_
  simp only [stampedAt_zero]
  exact h.near s c hc q

lemma take_congr [Device] [Shapes] {ap : Hy Aperture} {t : Hy Tag} {u : Hy Signal}
    {f g : Hy Spec1} (h : Take a y ap t u f) (he : Ev (f = g)) : Take a y ap t u g :=
  ((show Local YY (Take a y ap t u) from by show_local).congr he).mp h

omit [Scale] in
lemma stage_std {j : Hy ℕ} (hj : Ev (j ≤ cpOrder)) : Std YY j :=
  std_cp.of_le hj

omit [Scale] in
lemma modes_std {j : Hy ℕ} (hj : Ev (j < cpOrder)) : Std YY (modes j) :=
  (std_modes' hj).mono (by decide)

variable [Device]

structure Valid [Shapes] (d : Hy Decoder) (y : Hy ℕ) (gain : Hy ℂ) : Prop where
  year : AliveYear y
  ok : OK d
  cal : Calibrated d gain
  unit : Cost 0 gain

variable [Fact Scale.Ok]

lemma direct_delay (hy : AliveYear y) {k : Hy Mode} (hk : Std YY k) :
    Cost σR (cal.h y * grid.stampRate y k) := by
  have ha := (Cost.std (hk.map (fun k => (k.1 : ℝ)))).div (exactRadius hy)
  have hb := (Cost.std (hk.map (fun k => (2*k.2:ℝ)))).div (exactWidth hy)
  have hh : Cost 1 (cal.h y) := by simpa only [Real.rpow_one] using (exactH hy (.const 1)).cost
  exact (hh.mul ((Cost.const Real.pi).mul_left ((ha.mono (by upar)).add hb))).mono (by upar)

lemma out_delay (hy : AliveYear y) :
    Cost σR (cal.h y * grid.heteroRate y) := by
  have hh : Cost 1 (cal.h y) := by simpa only [Real.rpow_one] using (exactH hy (.const 1)).cost
  exact (hh.mul ((Cost.const Real.pi).div
    ((ExactCost.const zero_lt_two).mul (exactWidth hy)))).mono (by upar)

/-! ## Reset comparison -/

section
variable [Shapes]

namespace Valid

variable {g : Hy ℂ} (v : Valid d y g)
include v

omit [Fact Scale.Ok] in
lemma dual {x : Hy Dot} (hx : Ev (x ∈ dots)) :
    Dual (d.joinCoeff x) (fun s => d.tag (some (x,s))) :=
  ⟨v.cal.join x hx,
    fun _ => v.ok.tag _ (hx.mono fun h => (some_mem _).mpr h), v.cal.normed x hx⟩

variable [DeviceOK] [ShapesOK] [KernelsAPI] [SpecTheory]

omit [Fact Scale.Ok] in
lemma pass {op : Hy Op} (ho : Ev (op ∈ ops)) (hf : Cost 0 (op.factor g))
    (ht : Cost σR (op.delay y)) (ha : Ev (a ≤ strong))
    {x : Hy Slots} {f z : Hy Spec1}
    (h : Drop a y (fun _ => op.src.ap) (d.joinCoeff op.src) x f)
    (he : Ev (∀ q, op.factor g * modulation y (grid.point y 0) op q * f q = z q)) :
    Take a y (portAp op.dst) (d.tag op.dst) (d.act y op x) z := by
  have r := rule_play v.year v.year (fun _ => op.src.ap)
    (v.cal.join _ (ho.mono src_mem)) (v.ok.tag _ (ho.mono dst_mem))
    hf.bound_one .zero ht.real (v.cal.approx op ho)
  refine take_congr (r.pass ha h) ?_
  filter_upwards [he, v.year.pos] with _ h p
  funext q
  rw [send, add_zero, div_one, modulation_delay p, h]

variable {x : Hy Slots} {f : Hy Spec1} {j : Hy ℕ}

lemma reset_drop (ha : Ev (a ≤ strong)) (hj : Ev (j < cpOrder))
    (h : Drop a y (fun _ => .S) (d.joinCoeff (.d j)) x f) :
    Aligned d (j+1) a ((d.act y).reset j x) (finish y .S (loopMsg y j f)) := by
  have up (s : Hy (Fin 4)) :
      Take a y .I (d.tag (some (.p j,s))) ((d.act y).halfway j x s) f :=
    v.pass (op := .rise j s) (hj.mono (rise_mem _ _).mpr) (Cost.const 1) Cost.zero ha h
      (.of_forall (by intro _ q; simp only [Op.factor, modulation, Pi.one_apply, one_mul]))
  have half : Drop a y (fun _ => .I) (d.joinCoeff (.p j)) ((d.act y).halfway j x)
      (fun q => abs4 (f q)) :=
    drop_cast v.year ha (v.dual (x := .p j) (hj.mono (p_mem _).mpr))
      (f := fun _ => f) (fun s => (up s).cast)
  intro s
  have down := v.pass (op := .fall j s) (z := fun q => -1/3 * abs4 (f q))
    (hj.mono (fall_mem _ _).mpr) (Cost.const (-1/3)) Cost.zero ha half
    (.of_forall (by intro _ q; simp only [Op.factor, modulation, Pi.one_apply, mul_one]))
  have byp : Take a y .S (d.tag (some (.d (j+1),s))) ((d.act y).bypass j x s)
      (∑ k ∈ modes j, directMsg y j k f) := by
    refine Take.sum v.year (modes_std hj) fun k hk => ?_
    have hs := element_std (modes_std hj) hk
    have hf : Cost 0 ((4/3 : ℂ) * stampCoeff (stampM j * 12) k) :=
      Cost.std ((Stamps.stampM_std (stage_std (hj.mono le_of_lt))).map₂ hs
        (fun m k => 4/3 * stampCoeff (m*12) k))
    exact v.pass (op := .direct j s k) ((hj.and hk).mono (direct_mem _ _ _).mpr)
      hf (direct_delay v.year hs) ha h (.of_forall (fun _ => rfl))
  exact (take_congr (down.add v.year byp) (.of_forall (sumMsg ..))).cast

lemma reset_aligned (ha : Ev (a ≤ strong)) (hj : Ev (j < cpOrder))
    (h : Aligned d j a x f) :
    Aligned d (j+1) a ((d.act y).reset j x) (leadReset y (kernels y) j f) :=
  v.reset_drop ha hj (drop_cast (f := fun _ => f) (aps := fun _ => .S) v.year ha
    (v.dual (x := .d j) (hj.mono fun h => (d_mem _).mpr h.le)) h)

lemma reset_arbitrary (hj : Ev (j < cpOrder)) (hx : ∀ s : Hy (Fin 4), SignalOK 0 (x s)) :
    ∃ f : Hy Spec1, Aligned d (j+1) strong ((d.act y).reset j x) f :=
  ⟨_, v.reset_drop (.of_forall le_rfl) hj
    (drop_dip v.year (.of_forall (by simp))
      (v.cal.join (.d j) (hj.mono fun h => (d_mem _).mpr h.le)) hx strong)⟩

lemma exit_aligned (ha : Ev (a ≤ strong))
    (h : Aligned d cpOrder a x f) :
    Cast a .F (d.tag none) (d.act y .out x) (leadExit y (kernels y) g f) := by
  have dr := drop_cast (f := fun _ => f) (aps := fun _ => .S) v.year ha
    (v.dual (x := .d cpOrder) (.of_forall ((d_mem _).mpr le_rfl))) h
  let z : Hy Spec1 := fun q =>
    g * hetero (grid.fine y q) * abs4 (spread (kernels y).lift f q)
  exact (v.pass (op := .out) (z := z) (.of_forall out_mem) v.unit
    (out_delay v.year) ha dr (.of_forall (fun _ => rfl))).cast

variable {bits : Hy (ℤ → Bool)}

omit [DeviceOK] [ShapesOK] [KernelsAPI] [SpecTheory] in
lemma align_back {b : Hy ℝ} (ha : Ev (b ≤ a)) (hj : Ev (j ≤ cpOrder))
    (h : Aligned d j a x f)
    (he : ∀ q : Hy ℝ, Cost b (f q - stampedAt y bits j q)) :
    Near d y bits j b x := by
  have dual := v.dual (x := .d j) (hj.mono (d_mem _).mpr)
  refine mkNear (fun s => (h s).unit) fun s c hc q =>
    ((Cost.of_bound ((h s).near c hc q)).mono ha).tri ?_
  exact ((Cost.of_one (dual.tag s c hc)).mul_left (he q)).congr (.of_forall (mul_sub ..))

lemma reset_near (ha : Ev (a ≤ strong)) (hj : Ev (j < cpOrder))
    (h : Near d y bits j a x) :
    Near d y bits (j+1) a ((d.act y).reset j x) :=
  v.align_back (.of_forall le_rfl) hj (v.reset_aligned ha hj h) fun q =>
    (Cost.of_bound (Stamps.reset_exact v.year (kernels_ok v.year)
      (stage_std (hj.mono le_of_lt)) bits q)).mono (by upar [ha])

omit [DeviceOK] [ShapesOK] [KernelsAPI] [SpecTheory] in
lemma unique_scalar {b : Hy ℝ} (ha : Ev (b ≤ a)) (hj : Ev (j ≤ cpOrder))
    (h : Aligned d j a x f) {z : Hy Spec1} (k : Aligned d j b x z) (q : Hy ℝ) :
    Cost b (f q - z q) := by
  let t : Hy (Fin 4 → Tag) := fun s => d.tag (some (.d j,s))
  let u : Hy Join := d.joinCoeff (.d j)
  have du : Dual u t := v.dual (hj.mono (d_mem _).mpr)
  suffices hc : Cost b (∑ i ∈ inputs, (u i * quad (fun s => t s (i s))) * (f q - z q)) from
    hc.congr (du.normed.mono fun h => by rw [← Finset.sum_mul, h, one_mul])
  refine Cost.sum std_inputs fun i hi => ?_
  have hm (s : Hy (Fin 4)) := input_valid hi s
  have h0 : Cost b (t 0 (i 0) * (f q - z q)) :=
    ((((Cost.of_bound ((h 0).near _ (hm 0) q)).mono ha).symm).tri
      (Cost.of_bound ((k 0).near _ (hm 0) q))).of_eq (.of_forall (mul_sub ..))
  have ht (s : Hy (Fin 4)) : Cost 0 (t s (i s)) := Cost.of_one (du.tag s _ (hm s))
  refine ((Cost.of_one (du.join i hi)).mul_left (((h0.mul_right (ht 1)).mul_right
    (ht 2).conj).mul_right (ht 3).conj)).congr (.of_forall ?_)
  intro
  unfold quad
  ring

/-- A pair of resets puts a whole weak ball into a much smaller ball. -/
lemma reset_twice (hj : Ev (j+1 < cpOrder))
    (h : Near d y bits j weak x) :
    Near d y bits (j+2) (weak + weak)
      ((d.act y).reset (j+1) ((d.act y).reset j x)) := by
  have w : Ev (weak ≤ strong) := by upar
  have hj' := hj.mono (lt_trans (Nat.lt_succ_self _))
  obtain ⟨f,hf⟩ := v.reset_arbitrary hj' (fun s => (h s).unit)
  have near := v.unique_scalar w hj' hf (v.reset_near w hj' h)
  refine v.align_back (by upar) hj
    (v.reset_aligned (.of_forall le_rfl) hj hf) (fun q => ?_)
  let p := (hf 0).pool
  exact Cost.of_bound (Stamps.reset v.year (kernels_ok v.year)
    (stage_std hj') p.mb p.bound
    (v.year.ok.rpow_le (by upar)) (v.year.ok.rpow_le (by upar))
    (((ExactCost.base weak).mul (ExactCost.base weak)).upper)
    (fun q => (near q).bound) q)

/-- Throughout the full chain. -/
lemma stage (ha : Ev (a ≤ strong)) (h : Near d y bits 0 a x) (hj : Ev (j ≤ cpOrder)) :
    Near d y bits j a ((d.act y).stage x j) := by
  have l : Local YY (fun j : Hy ℕ =>
      Ev (j ≤ cpOrder) → Near d y bits j a ((d.act y).stage x j)) := by
    show_local
  refine l.induction ?_ ?_ _ (stage_std hj) hj
  · simpa only [Runner.stage] using fun _ => h
  · intro n _ ih hn
    simpa only [Runner.stage] using
      v.reset_near ha hn (ih (hn.mono Nat.le_of_succ_le))

lemma run (h : Near d y bits 0 strong x) {c : Hy Chan} (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    Cost strong (d.run y x c q - d.tag none c * exitTarget y (kernels y) g bits q) := by
  have w : Ev (strong ≤ strong) := .of_forall le_rfl
  have ex := v.exit_aligned w (v.stage w h (.of_forall le_rfl))
  have tag := Cost.of_one (v.ok.tag none (.of_forall none_mem) c hc)
  refine (Cost.of_bound (ex.near c hc q)).tri ?_
  have t := (Cost.of_bound (Stamps.exit_exact v.year (kernels_ok v.year)
    v.unit.bound_one bits q)).mono (by upar : Ev (strong ≤ 2*ι))
  exact (tag.mul_left t).congr (.of_forall (mul_sub ..))

end Valid
end

end

section

open Ultra CPU CPU.Spec Param Cal

/-! ## Polynomiality

Compact and full rules use linear lifts of the convolutions, so
they are polynomial even when tables are fed outside the calibrated
and integrable regime.
-/

lemma closed_apoly : Closed (Z := ℝ) APoly :=
  ⟨by show_local; decide, APoly.zero, APoly.add⟩

lemma ap_lm {f : Hy (ℝ → Spec1)} (h : APoly f) (L : Hy (Spec1 →ₗ[ℂ] Spec1)) :
    APoly (fun t => L (f t)) :=
  h.map (L.restrictScalars ℝ)

lemma ap_product {f : Hy (ℝ → Quad)} (hf : ∀ s : Hy (Fin 4), APoly (fun t => f t s)) :
    APoly (fun t q => quad fun s => f t s q) :=
  APoly.pi fun q =>
    ((((hf 0).apply q).mul ((hf 1).apply q)).mul
      ((hf 2).apply q).conj).mul ((hf 3).apply q).conj

lemma ap_blur {K f : Hy (ℝ → Spec1)} (hK : APoly K) (hf : APoly f) :
    APoly (fun t => blur (K t) (f t)) := by
  refine APoly.pi fun q => ?_
  simp only [blur_apply]
  exact (APoly.pi fun z => ((hK.apply _).mul (hf.apply z))).map
    ((Micro.hintegral MeasureTheory.volume).restrictScalars ℝ)

variable [Device] {y : Hy ℕ}

lemma ap_compactK (y : Hy ℕ) (H : Hy ℝ) {m : Hy (ℝ → Spec1)} (hm : APoly m) :
    APoly (fun t => compactK y H (m t)) :=
  APoly.pi fun _ =>
    (APoly.const _).mul ((APoly.const _).mul ((ap_lm hm (proj 1)).apply _))

lemma ap_full (y : Hy ℕ) (d : Hy Decoder) (op : Hy Op) :
    Preserves APoly (fun _ : ℝ => fullRule d y) op := by
  intro c _ i _ p _ f hf
  refine ap_lm (ap_lm ((APoly.const _).mul ?_) _) _
  exact ap_product (fun s => ap_lm (hf s) _)

lemma ArcOK.cut {d : Hy (ℝ → Decoder)} (hd : ArcOK d) (y : Hy ℕ) (x : Hy ℝ)
    (op : Hy Op) (ho : Ev (op ∈ ops)) :
    Preserves APoly (fun t => cutRule (d t) y x) op := by
  intro c hc i hi p hp f hf
  have hm := hd.table op ho c hc i hi p hp
  refine ap_blur (ap_compactK _ _ hm.fst)
    ((APoly.const _).mul ((APoly.const _).mul ?_))
  exact ap_product (fun s => ap_lm (hf s) _)

lemma ArcOK.packet {d : Hy (ℝ → Decoder)} (hd : ArcOK d) (y : Hy ℕ)
    {c : Hy Chan} (hc : Ev (c ∈ channels)) (q x : Hy ℝ) :
    APoly (fun t => packet (d t) y c q x) :=
  (closed_apoly.run (hd.cut y x)
    (fun s c hc => (hd.tag s c hc).smul (APoly.const (paint y x))) c hc).apply q

lemma ArcOK.coeff {d : Hy (ℝ → Decoder)} (hd : ArcOK d) (y : Hy ℕ)
    {c : Hy Chan} (hc : Ev (c ∈ channels)) (i j : Hy ℕ) :
    APoly (fun t => pCoeff y (Decoder.packet (d t) y c) i j) := by
  unfold pCoeff Decoder.coeff pMoment
  refine APoly.sum ?_
  intro n hn
  refine (APoly.const _).mul (APoly.sum ?_)
  intro k hk
  exact ((APoly.const _).mul (hd.packet _ hc _ _)).mul (APoly.const _)

end

section

open Ultra CPU CPU.Spec Param Cal

variable [Scale] {a b : Hy ℝ} {y : Hy ℕ} {d : Hy Decoder} {x x' : Hy Slots}
  {j : Hy ℕ} {bits : Hy (ℤ → Bool)}

/-- Size estimate on slots. -/
def Size (a : Hy ℝ) (x : Hy Slots) : Prop := ∀ s : Hy (Fin 4), SignalOK a (x s)

lemma size_mk {x : Hy Slots} (h : Size 0 x) (he : ∀ (s : Hy (Fin 4)) (c : Hy Chan),
    Ev (c ∈ channels) → ∀ q : Hy ℝ, Cost a (x s c q)) : Size a x :=
  fun s c hc => {h s c hc with bound := he s c hc}

namespace Near

lemma unit (h : Near d y bits j a x) : Size 0 x := fun s => (h s).unit

variable [SpecTheory] [Fact Scale.Ok]

lemma diff (h : Near d y bits j a x) (k : Near d y bits j a x') :
    Size a (x-x') :=
  size_mk (fun s => (h.unit s).sub (k.unit s)) (fun s c hc q =>
    (Cost.of_bound ((h s).near c hc q)).tri (Cost.of_bound ((k s).near c hc q)).symm)

lemma add (h : Near d y bits j weak x) (k : Size weak x') :
    Near d y bits j weak (x+x') := by
  refine mkNear (fun s => (h.unit s).add ((k s).mono (by upar))) fun s c hc q => ?_
  change Cost weak (x s c q + x' s c q - _)
  simp only [add_sub_right_comm]
  exact (Cost.of_bound ((h s).near c hc q)).add (Cost.of_bound ((k s c hc).bound q))

end Near

variable [Device] [SpecTheory] [Fact Scale.Ok]

/-! ## Contraction on each pair -/

def twice [UIdx] (d : Decoder) (y j : ℕ) (x : Slots) : Slots :=
  (d.act y).reset (j+1) ((d.act y).reset j x)

omit [Scale] [SpecTheory] [Fact Scale.Ok] in
lemma ap_twice (d : Hy Decoder) (y : Hy ℕ) (hj : Ev (j+1 < cpOrder))
    {f : Hy (ℝ → Slots)} (hf : All APoly f) :
    All APoly (fun t => d.twice y j (f t)) := by
  have st := closed_apoly.reset (fun op _ _ => ap_full y d op) hf
    (hj.mono (lt_trans (Nat.lt_succ_self _)))
  exact closed_apoly.reset (fun op _ _ => ap_full y d op) st hj

namespace Valid

variable [Shapes] [ShapesOK] [DeviceOK] [KernelsAPI] {g : Hy ℂ} (v : Valid d y g)
include v

/-- Strict contraction by polynomial interpolation from ball improvement. -/
lemma gain (hj : Ev (j+1 < cpOrder))
    (hx : Near d y bits j weak x) (hk : Near d y bits j weak x')
    (ha : Std YY a) (h : Ev (weak ≤ a)) (he : Size a (x-x')) :
    Size (a + weak) (d.twice y j x - d.twice y j x') := by
  let r : Hy ℝ := hh ^ (a-weak)
  have er : ExactCost (a-weak) r := .base _
  have tr : Arc r := by
    filter_upwards [v.year.ok.pos, v.year.ok.lt_one, er.pos, h] with _ h p g i
    rw [abs_of_pos g]
    exact Real.rpow_le_one h.le p.le (sub_nonneg.mpr i)
  let f : Hy (ℝ → Slots) := fun t => x' + (↑(t*r⁻¹) : ℂ) • (x-x')
  have pf : All APoly f := fun _ _ _ =>
    (APoly.const _).add ((APoly.id.mul (APoly.const _)).ofReal.smul (APoly.const _))
  have nf (t : Hy ℝ) (ht : Arc t) : Near d y bits j weak (f t) :=
    hk.add (fun s => ((he s).smul (ha.map₂ (by upar) (fun u v => -(u-v)))
      ((Cost.of_real_one (ht.bound sub)).mul_left er.inv.cost).ofReal.bound).mono
        (.of_forall (by intro; linarith)))
  have fr : Ev (f r = x) := by
    filter_upwards [er.pos] with _ p
    simp [f, p.ne']
  refine size_mk (fun s => ((v.reset_twice hj hx).unit s).sub ((v.reset_twice hj hk).unit s))
    fun s c hc q => ?_
  let z : Hy ℂ := d.twice y j x' s c q
  have ap := ((ap_twice d y hj pf s c hc).apply q).sub (APoly.const z)
  have bnd (t : Hy ℝ) (ht : Arc t) : Cost (weak + weak) (d.twice y j (f t) s c q - z) :=
    (((v.reset_twice hj (nf t ht)).diff (v.reset_twice hj hk)) s c hc).bound q
  have e := ap.diff_bound level_le_sub (fun t ht => (bnd t ht).bound) tr
  have m := (er.mul (.base (weak+weak))).shift (b := a + weak) (.of_forall (by intro; ring))
  refine (Cost.of_bound (e.trans m.upper)).congr ?_
  filter_upwards [fr] with _ eq
  have f0 : f 0 = x' := by simp [f]
  simp only [eq, f0, sub_sub_sub_cancel_right]
  rfl

end Valid

omit [Device] [SpecTheory] in
lemma escalate (f : Hy (ℕ → Slots)) {n : Hy ℕ} (hn : Std YY n)
    (h : Ev (cpOrder ≤ 2*n+1))
    (hz : Size weak (f 0))
    (hs : ∀ i : Hy ℕ, Ev (i < n) → ∀ a : Hy ℝ, Std YY a → Ev (weak ≤ a) →
      Size a (f i) → Size (a + weak) (f (i+1))) :
    Size (100*(A:ℝ)) (f n) := by
  have p : Local YY (fun i : Hy ℕ => Ev (i ≤ n) → Size ((i+1:ℝ)*weak) (f i)) := by
    show_local
  have big : Ev (100*(A:ℝ) ≤ ((cpOrder:ℝ)/2)*weak) := by upar
  have w : Ev (0 ≤ weak) := by upar
  have fin : Ev (100*(A:ℝ) ≤ (n+1:ℝ)*weak) := by
    filter_upwards [big,w,h] with _ b w h
    have : (cpOrder:ℝ) ≤ 2*n+1 := by exact_mod_cast h
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith) w)
  intro s
  refine (p.induction ?_ ?_ n hn (.of_forall le_rfl) s).mono fin
  · simpa using fun _ => hz
  · intro i hi ih hin t
    have st := hi.map₂ (by upar : Std YY weak) (fun k w => (k+1:ℝ)*w)
    have pos : Ev (weak ≤ (i+1:ℝ)*weak) := by
      filter_upwards [w] with _ w
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    exact (hs i hin _ st pos (ih (hin.mono Nat.le_of_succ_le)) t).mono
      (.of_forall (by intro; push_cast; linarith))

open Leading

theorem Valid.stable [Shapes] [ShapesOK] [DeviceOK] [KernelsAPI]
    {g : Hy ℂ} (v : Valid d y g) (hx : Near d y bits 0 weak x)
    (hk : Near d y bits 0 weak x') :
    SignalOK (100*(A:ℝ)) (d.run y x - d.run y x') := by
  have w : Ev (weak ≤ strong) := by upar
  have tab := v.ok.table .out (.of_forall out_mem)
  refine ((frame_ok v.year .out).stable (by upar) (std_logicOrder _) (logicOrder_large _)
    tab tab (by simp only [sub_self]; exact TableOK.zero)
    (v.stage w hx (.of_forall le_rfl)).unit (v.stage w hk (.of_forall le_rfl)).unit ?_).signal
  suffices fin : Size (100*(A:ℝ))
      ((d.act y).stage x (cpOrder%2 + 2*(cpOrder/2)) -
       (d.act y).stage x' (cpOrder%2 + 2*(cpOrder/2))) by
    simp only [Nat.mod_add_div] at fin
    exact fin
  refine escalate (fun i =>
      (d.act y).stage x (cpOrder%2 + 2*i) - (d.act y).stage x' (cpOrder%2 + 2*i))
    (std_cp.map (·/2)) (.of_forall (by intro; omega)) ?_ ?_
  · have h : Ev (cpOrder%2 + 2*0 ≤ cpOrder) := .of_forall (by intro; omega)
    exact (v.stage w hx h).diff (v.stage w hk h)
  · intro i hi a ha wa e
    have h : Ev (cpOrder%2 + 2*i + 1 < cpOrder) := hi.mono (by intros; omega)
    have k := h.mono (fun t => (lt_trans (Nat.lt_succ_self _) t).le)
    exact v.gain h (v.stage w hx k) (v.stage w hk k) ha wa e

/-! ## Muted chain without calibration -/

namespace OK
variable (hy : AliveYear y) (hd : OK d)
include hy hd

lemma act {op : Hy Op} (ho : Ev (op ∈ ops)) (ha : Std YY a) (h : Ev (weak ≤ a))
    (hx : Size a x) :
    SignalOK (a + weak) (d.act y op x) := by
  refine ((frame_ok hy op).play ha (.const 0) (std_logicOrder _) (logicOrder_large _)
    (hd.table _ ho) hx).mono ?_
  have w : Ev (0 ≤ weak) := by upar
  filter_upwards [w,h] with _ w h
  linarith

lemma step (hj : Ev (j < cpOrder)) (ha : Std YY a) (h : Ev (weak ≤ a)) (hx : Size a x) :
    Size (a + weak) ((d.act y).reset j x) := by
  have half : Size a ((d.act y).halfway j x) := by
    have w : Ev (0 ≤ weak) := by upar
    exact fun s => (hd.act hy (hj.mono (rise_mem j s).mpr) ha h hx).mono
      (w.mono le_add_of_nonneg_right)
  exact fun s => (hd.act hy (hj.mono (fall_mem j s).mpr) ha h half).add
    (SignalOK.sum (Cost.std ((modes_std hj).map fun t => (t.card : ℝ))).real_one fun k hk =>
      hd.act hy ((hj.and hk).mono (direct_mem j s k).mpr) ha h hx)
lemma off (hx : Start y d (fun _ => false) x) :
    SignalOK (30*(A:ℝ)) (d.run y x) := by
  have hz : Size weak x := by
    refine size_mk hx.unit fun s c hc q => (Cost.of_bound (hx.near s c hc q)).congr ?_
    exact .of_forall (by simp [atD, embed, stamped, tileValue])
  have st := escalate ((d.act y).stage x) std_cp (.of_forall (by intro; omega)) hz
    (fun i hi _ => hd.step hy hi)
  exact (hd.act hy (.of_forall out_mem) (by upar) (by upar) st).mono (by upar)

end OK

/-! ## Correctness -/

lemma near_ideal (hy : AliveYear y) (hd : OK d) (hb : Ev (BitsFit y bits)) (a : Hy ℝ) :
    Near d y bits 0 a (d.atD 0 (stamped y stampOrder bits)) :=
  mkNear (fun s c hc => (stamped_band hy hb stampOrder).smul₀
    (hd.tag _ (.of_forall (by simp)) c hc)) (fun _ _ _ _ =>
      Cost.diff_of_eq (.of_forall (by intro; rw [stampedAt_zero]; rfl)))

variable [Shapes] [ShapesOK] [DeviceOK] [KernelsAPI] {c : Hy Chan}

namespace Valid

variable {g : Hy ℂ} (v : Valid d y g) (hb : Ev (BitsFit y bits))
include v hb

lemma actual (hx : Start y d bits x) (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    Cost (100*A) (d.run y x c q - ideal d y bits c q) :=
  (v.stable hx.near_zero (near_ideal v.year v.ok hb _) c hc).bound q

lemma exit (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    Cost strong (ideal d y bits c q - d.tag none c * exitTarget y (kernels y) g bits q) :=
  v.run (near_ideal v.year v.ok hb _) hc q

end Valid

lemma Valid.leading (v : Valid d y (printGain finalM))
    (hc : Ev (c ∈ channels)) (q : Hy ℝ) (hq : Cost β (q-1)) :
    Cost strong (0.04 * response y (packet d y c) (Stamps.fourth y) q - d.tag none c) := by
  have hb : Ev (BitsFit y (Stamps.fourth y)) := .of_forall (Stamps.fourth_fit _)
  have ht := ((response_diff v.year v.ok hb hc q).mono (by upar)).tri (v.exit hb hc q)
  have ho := Cost.of_bound (Stamps.print_one v.year (kernels_ok v.year) hq.real)
  have ht' := Cost.of_one (v.ok.tag none (.of_forall none_mem) c hc)
  exact ((Cost.const (0.04:ℂ)).mul_left (ht.add (ht'.mul_left (ho.mono (by upar))))).congr
    (.of_forall (by intro; ring))

attribute [local instance] makeData

theorem correct (hy : AliveYear y) (hd : OK d) : DecodeOK y d where
  bound _ hc _ _ hi hj :=
    ((packet_ok hy hd hc).coeff_bound hy (fun _ hb => response_cost hy hd hb hc)
      (hi.mono mem_nodes.mpr) (hj.mono mem_nodes.mpr)).bound_one
  leading h _ hc _ _ hi hj :=
    (packet_ok hy hd hc).coeff_leading hy (fun _ hb => response_cost hy hd hb hc)
      (Valid.leading ⟨hy,hd,h,Cost.of_one Stamps.print_gain⟩ hc)
      (hi.mono mem_nodes.mpr) (hj.mono mem_nodes.mpr)
  mark h _ hx _ hc q := by
    have v : Valid d y (grid.guardGain finalM) :=
      ⟨hy,hd,h,Cost.of_one (Stamps.guard_gain.mono Stamps.level1300)⟩
    have hb : Ev (BitsFit y (grid.guardBit y)) :=
      .of_forall (by
        intro _ i h
        rw [Grid.guardBit, decide_eq_true_eq] at h
        exact ⟨h.1,h.2.1⟩)
    exact ((v.actual hb hx hc q).mono (by upar)).tri (v.exit hb hc q)
  off hx _ hc q := (hd.off hy hx _ hc).bound q
  accurate h _ hg _ hb _ hw ho hd' _ hx _ hc q :=
    let v : Valid d y (printGain finalM) := ⟨hy,hd,h,Cost.of_one Stamps.print_gain⟩
    (((v.actual hb hx hc q).tri (response_diff hy hd hb hc q).symm).mono (by upar)).tri
      ((packet_ok hy hd hc).accurate hy q hw ho hd' hg)

end

section

open Ultra CPU CPU.Spec Param Cal

attribute [local instance] makeData

theorem decoderAPI [Device] [SpecTheory] [KernelsAPI] : DecoderAPI where
  decode_ok hy _ hd := by
    let : Fact Scale.Ok := ⟨hy.ok⟩
    exact correct hy hd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Decoder.decoderAPI

/-! ## Certification of the leading kernels

Modular input to decoder correctness (and to the reference
scalar circuit). The L¹ cost must be at the fixed level, not
just subpower; this follows by bounding by the uncut kernel.
-/

open MeasureTheory

lemma cut_l1 {f : Spec1} (hf : Integrable f) (R : ℝ) :
    ∫ x, ‖cut R f x‖ ≤ ∫ x, ‖f x‖ := by
  refine integral_mono_of_nonneg (.of_forall (fun _ => norm_nonneg _)) hf.norm
    (.of_forall (fun x => ?_))
  change ‖cut R f x‖ ≤ ‖f x‖
  rw [cut, norm_mul, win, Complex.norm_real,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

variable [Scale] [Fact Scale.Ok] {k : Hy ℕ}

lemma wash_lip {μ a : Hy ℝ} (hμ : ExactCost a μ) (ha : Std YY a)
    {f : Hy Spec1} (hf : Wash μ k 0 f) (hk : Ev (1 ≤ k)) :
    Ev (∀ x y, ‖f x - f y‖ ≤ hh ^ (-2*a-2*ι) * |x-y|) := by
  have hi : Std YY ι := by upar
  have b : Ev (∀ x, ‖deriv f x‖ ≤ hh ^ (-2*a-2*ι)) := by
    refine ev_forall.mpr fun x => ?_
    have c : Cost 0 (μ^2 * ‖deriv f x‖) := by
      simpa using Cost.of_real (hf.weight _ hk _ (.const 0) x)
    have e : Cost (-2*a) ‖deriv f x‖ := by
      refine ((c.div (hμ.pow (.const 2))).mono ?_).congr ?_
      · exact .of_forall (by intro; push_cast; linarith)
      · filter_upwards [hμ.pos] with _ p
        exact mul_div_cancel_left₀ _ (by positivity)
    refine (e.lt (.base _) ?_ (by ustd [ha,hi]) (by ustd [ha,hi])).mono le_of_lt
    upar
  filter_upwards [b,hf.diff,hk] with _ b h hk x y
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => h.differentiable (by exact_mod_cast Nat.ne_zero_of_lt hk) x)
    (fun x _ => b x) (Set.mem_univ _) (Set.mem_univ _)

variable [Device] [SpecTheory] {y : Hy ℕ}

/-- A standard mask equal to 1 at the origin gives a reference kernel. -/
lemma ref_compactK (hy : AliveYear y) {σ : Hy ℝ} (hσ : Std YY σ)
    {m : Hy Mask} (hm : Std 1300 m) (hs : Shell k 0 m)
    (h0 : Ev (m.1 0 = 1)) (hk : Std YY k) (hl : Ev (3 ≤ k)) :
    RefKernel σ (compactK y (cal.h y ^ σ) m.1) := by
  let H : Hy ℝ := cal.h y ^ σ
  let μ : Hy ℝ := cal.h y / H
  let R : Hy ℝ := cal.h y ^ (-ι)
  let f : Hy Spec1 := core m.1
  have e : ExactCost 1 (cal.h y) := by
    simpa only [Real.rpow_one] using exactH hy (.const 1)
  have s : Std YY (1-σ) := hσ.map (1-·)
  have hH := exactH hy hσ
  have hμ := e.div hH
  have hR : ExactCost (-ι) R := exactH hy (by upar)
  have hlo := hl.mono (le_trans (by decide : 2 ≤ 3))
  have sk := hk.map (·-2)
  have hw := hs.wash hk hlo
  have hc := hw.cut sk (cut_large hy)
  have hz := hc.widen hμ.pos
  have hint : Ev (Integrable f) := hw.rapid_self.mono Rapid.integrable
  refine ⟨hz.diff.mono ContDiff.continuous, hz.rapid_self.mono Rapid.integrable,
    ?_, ?_, ?_, wash_lip hμ s hz (hl.mono (by intros; omega))⟩
  · have hi : Std YY ι := by upar
    have b : Ev (2*R*μ < hh ^ (1-σ-2*ι)) :=
      (((Cost.const 2).mul_left hR.cost).mul hμ.cost).lt (.base _)
        (by upar) (by ustd [hσ,hi]) (by ustd [hσ,hi])
    filter_upwards [hH.pos,b] with _ p b x hx
    exact le_trans (compact_radius p hx) b.le
  · have hd := hw.cut_diff (.const 0) (.const 1) sk hR.pos (cut_strict hy)
    have ht := (Cost.of_real hd.l1).lt (.base (2*ι)) (by upar) (by upar) (by upar)
    have mass : Ev ((∫ x, f x) = 1) := by
      filter_upwards [hs.fit,hlo,h0] with _ fit lo h
      exact (fit.kernel_mass lo).trans h
    filter_upwards [ht,hμ.pos,hint,mass,hc.rapid_self] with _ ht p hi h hr
    change ‖(∫ x, widen μ (cut R f) x) - 1‖ ≤ _
    rw [integral_widen p, ← h, ← integral_sub hr.integrable hi]
    exact le_trans (norm_integral_le_integral_norm _) ht.le
  · have b : Std 1300 (∫ x, ‖f x‖) := hm.map (fun n => ∫ x, ‖core n.1 x‖)
    refine Budget.Bound.trans (.of_le
      (.of_forall (integral_nonneg (fun _ => norm_nonneg _))) ?_) b.level_bound
    filter_upwards [hμ.pos,hint] with _ p hi
    rw [compactK, integral_norm_widen p]
    exact cut_l1 hi _

end

open Ultra CPU CPU.Spec Param

theorem kernelsAPI [SpecTheory] : KernelsAPI where
  liftK_ok hy ap := by
    let : Fact Scale.Ok := ⟨hy.ok⟩
    refine ref_compactK hy (std_liftσ ap) (.const (momentMask 3 0))
      (Shell.momentMask (.const 3) (.const 0)) (.of_forall ?_)
      (.const 3) (.of_forall le_rfl)
    intro
    change moment 0 0 = 1
    rw [moment_base, win_one (by simp)]
  logicK_ok hy ap := by
    let : Fact Scale.Ok := ⟨hy.ok⟩
    refine ref_compactK hy (std_apσ ap) ?_ (Leading.logicMask_shell ap) ?_
      (Leading.std_logicOrder _) ?_
    · have h := ShapesOK.std_shape.app (std_ap ap)
      exact (h.mono (by decide)).map₂ (by upar : Std 1300 nLogic) (· ^ ·)
    · filter_upwards [ShapesOK.inside] with _ h
      simp [logicMask,h]
    · filter_upwards [apM_large ap, show Ev (1 ≤ nLogic) by upar] with _ h g
      exact (by decide : 3 ≤ 2*2*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) g)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Decoder.kernelsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder
