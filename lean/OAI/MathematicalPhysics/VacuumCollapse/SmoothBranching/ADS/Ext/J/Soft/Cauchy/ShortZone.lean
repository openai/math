module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy.ShortDriver

/-!
# Short Cauchy estimates

The acceleration estimate in the unit dial, then in arbitrary
short zones after boost. This yields an a priori estimate for
tangential solutions in such a zone (hence also uniqueness). The
contraction margin will be used as well for *building* tangential
solutions.

* `Dial`: parameters of the pitch interval and boost.
* `D.Bounds p h`: a bound at price `p`, on the zone only, with
  boosted matrix weights.
* `D.Init p h`: price of the Cauchy data at `D.r`, no weights.
* `D.Chamber G l`: background and label constraints.
* `D.Member l h`: field regularity, with crucial angular width
  on the zone.
* `Chamber.bound_accel`, `Chamber.estimate`.

Addresses both pitch-shaped bands and the straight case (pitch =
normal coordinate). We integrate on straight normal lines. The
boost also acts on the translation character; a pitch-sized
perturbation in the angular derivative is included below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Function (update)
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]
local notation "Mat" => Matrix (Fin 4) (Fin 4) KC

section
variable {k p : ℝ} {a : K} {M : Mat}

theorem price_dilWeight (hk : 0 ≤ k) (ha : Price (-k) a) (i) :
    Price (-2*k) (dilWeight a i) := by
  have r := ha.mono (show -2*k ≤ -k by linarith only [hk])
  fin_cases i
  · exact r
  · exact (ha.pow 2).mono (by rw [Nat.cast_ofNat]; linarith only)
  · exact r
  · exact Price.one.mono (by linarith only [hk])

theorem low_dilWeight (hk : 0 ≤ k) (ha : Low (-k) a) (i) :
    Low 0 (dilWeight a i) := by
  have r := ha.mono (neg_nonpos.mpr hk)
  fin_cases i
  · exact r
  · exact (r.pow 2).mono (mul_zero _).le
  · exact r
  · exact ExactPrice.one.low

theorem from_price_smul {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
    {v : A} (ha : Low k a) (hv : Price p (a • v)) : Price (-k+p) v := by
  have r := ha.inv.smul hv
  rwa [smul_smul, inv_mul_cancel₀ ha.ne_zero, one_smul] at r

theorem price_boost (hk : 0 ≤ k) (ha : ExactPrice (-k) a) (h : Price p M) :
    Price (p-2*k) (boost a M) := by
  intro i j
  exact ((((price_dilWeight hk ha.price i).mul (price_dilWeight hk ha.price j)).div
    (ha.low.pow 2)).smul (h.entry i j)).mono (by rw [Nat.cast_ofNat]; linarith only)

theorem price_unboost (hk : 0 ≤ k) (ha : ExactPrice (-k) a) (h : Price p (boost a M)) :
    Price (p-2*k) M := by
  intro i j
  exact (from_price_smul (((low_dilWeight hk ha.low i).mul (low_dilWeight hk ha.low j)).div
    (ha.price.pow 2) (pow_ne_zero _ ha.ne_zero)) (h.entry i j)).mono
      (by rw [Nat.cast_ofNat]; linarith only)

theorem price_den (hk : 0 ≤ k) (ha : ExactPrice (-k) a) (h : Price p M) :
    Price (p-4*k) (den a M) := by
  intro i j
  exact (((ha.price.pow 4).div
    ((low_dilWeight hk ha.low i).mul (low_dilWeight hk ha.low j))).smul (h.entry i j)).mono
      (by rw [Nat.cast_ofNat]; linarith only)

theorem flat_den (a M) : flat (den a M) = den a (flat M) := by
  refine Matrix.ext fun i j => ?_
  rw [flat_apply]
  change _ = (_ : K) • flat M i j
  rw [flat_apply]
  split
  · rw [smul_zero]
  · rfl

end

/-! ## Gain in a unit background -/

section
variable [ArcTheory]
variable {σ : K → K} {w z : ℝ} {t : K} {h : MF} {p g : ℝ}

/-- Each tangential derivative costs the angular rate plus a drift
payable in normal derivatives, with a factor small as pitch. -/
theorem price_tan
    (grid : Grid σ w) (tube : Tube σ w w t z h) (ht : Price g t)
    (hv : ∀ X, slope σ X = t → Price (p+w) (h X))
    {X} (hx : slope σ X = t) (hd : Price (p-g) (Dx h X)) (i) (hi : i ≠ 2) :
    Price p (Cal.D i h X) := by
  subst t
  have angle := tube.price_angle grid (X := X) mem_disc_self hv
  rw [add_sub_cancel_right] at angle
  have toric {i} (e : i = 0 ∨ i = 1) := tube.price_toric (X := X) mem_disc_self hv e
  simp only [add_sub_cancel_right] at toric
  fin_cases i
  · exact toric (.inl rfl)
  · exact toric (.inr rfl)
  · exact (hi rfl).elim
  · have b := (ht.mul (grid.deriv (X 3))).smul hd
    rw [add_zero, add_sub_cancel] at b
    change Price p (Cal.D 3 h X)
    simpa only [Dx, add_sub_cancel_right] using angle.sub b

variable [Surface] [ProfileTheory] [TransferTheory] [FilterTheory]

/-- On a pitch slice near zero in a unit background, acceleration
gains over the normal jet. -/
theorem Good.gain {G : Rest} (hg : Good G) {f : MF} {d : ℝ}
    (grid : Grid σ w) (tube : Tube σ w w t z h)
    (ht : Price g t) (g₀ : 0 ≤ g) (gd : w + g ≤ d)
    (hv : ∀ X, slope σ X = t → Price (p+2*d) (h X))
    (hd : ∀ X, slope σ X = t → Price (p+d) (Dx h X))
    {X} (hx : slope σ X = t) (hdd : Price p (Dx (Dx h) X))
    (hf : Price (p+g) (flat (f X))) (cost : G.CostAt w 0 X)
    (th : NormalF h) (rh : Reg h) :
    Price (p+g) (accelerate G f h X) := by
  have v X (hx : slope σ X = t) : Price (p+g+2*w) (h X) :=
    (hv X hx).mono (by linarith only [g₀,gd])
  have d X (hx : slope σ X = t) i : Price (p+g+w) (Cal.D i h X) := by
    by_cases hi : i = 2
    · subst i; exact (hd X hx).mono (by linarith only [gd])
    · exact price_tan grid tube ht (fun Y hy => (v Y hy).mono (by linarith only))
        hx ((hd X hx).mono (by linarith only [gd,g₀])) i hi
  apply hg.price_accel_unit grid.nonneg cost th rh hf (v X hx) (d X hx)
  have mix i (hi : i ≠ 2) : Price (p+g) (Cal.D i (Dx h) X) :=
    price_tan grid (tube.D grid 2) ht (fun Y hy => d Y hy 2) hx
      (hdd.mono (by linarith only)) i hi
  intro i j hij
  by_cases hj : j = 2
  · subst j
    exact mix i (fun hi => hij ⟨hi,rfl⟩)
  · have xj : Price (p+g) (Cal.D 2 (Cal.D j h) X) := by
      rw [D_comm rh]
      exact mix j hj
    by_cases hi : i = 2
    · subst i; exact xj
    · exact price_tan grid (tube.D grid j) ht (fun Y hy => d Y hy j) hx
        (xj.mono (by linarith only [g₀])) i hi

end

theorem exists_price_on_width [IntegrationTheory] [GenericTheory]
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] [SMul KC A] [PriceSMul KC A]
    {f : K4 → A} {l : Label} (r) (hl : Lifts f) (hf : Flo l f) :
    ∃ p, ∀ X, Price r (X 2) → Price p (f X) := by
  -- As for Flo.exists_price, use compact normal-coordinate bounds.
  obtain ⟨q,hq⟩ := exists_lt r
  have hc : CompactZ (Set.Icc (0:K) (2*K.pi)) := by
    rw [← Set.uIcc_of_le (mul_pos zero_lt_two K.pi_pos).le, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  obtain ⟨p,hp⟩ := ((boxZ (-mon q) (mon q)).compact_set.prod hc).exists_price_image
    ((liftsOn_section (.fst .id) (.snd .id)).post hl)
  refine ⟨p, fun X hx =>
    hf.price_of_section X fun s hs => hp (X 2,s) ⟨?_, hs⟩⟩
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos _).le)]
  exact abs_le.mp (price_mon_all_iff.mp hx q hq).le

/-! ## Dials -/

/-- A pitch zone and boost. `span` is an interval through the
base pitch `r`. Its length costs price `d-k`; the boost,
of price `-k`, then views this as a length of price `d`.
Angular width `w`, gain `g`. The radial width `z` need
not be related to the other parameters for the estimate. -/
structure Dial where
  σ : K → K
  r : K
  span : Set K
  w : ℝ
  z : ℝ
  d : ℝ
  k : ℝ
  g : ℝ

namespace Dial
variable (D : Dial)

abbrev len := D.d - D.k
abbrev pitch := slope D.σ
abbrev a := mon (-D.k)

theorem exact : ExactPrice (-D.k) D.a := .mon _
theorem ne : D.a ≠ 0 := D.exact.ne_zero

def zone : Set K4 := {X | D.pitch X ∈ D.span}

structure Valid : Prop where
  grid : Grid D.σ D.w
  k : 0 ≤ D.k
  g : 0 < D.g
  wd : D.w + D.g ≤ D.d
  mem : D.r ∈ D.span
  inter {t} : t ∈ D.span → Set.uIcc D.r t ⊆ D.span
  size {t} : t ∈ D.span → Price (D.g-D.k) t
  length {t} : t ∈ D.span → Price D.len (t - D.r)

def Bounds (p : ℝ) (h : MF) : Prop :=
  ∀ ⦃X⦄, X ∈ D.zone → Price p (boost D.a (h X))

def Init (p : ℝ) (h : MF) : Prop :=
  ∀ X, D.pitch X = D.r → Price p (h X) ∧ Price p (Dx h X)

structure Jet (p : ℝ) (h : MF) : Prop where
  val : D.Bounds (p + 2*D.len) h
  dx : D.Bounds (p + D.len) (Dx h)
  dd : D.Bounds p (Dx (Dx h))

structure Chamber (G : Rest) (l : Label) : Prop where
  valid : D.Valid
  good : Good G
  cost (X) : dil D.a X ∈ D.zone → (G.pen D.a).CostAt D.w 0 X
  b : Price (D.k-D.w) l.b
  q : Price (2*D.k-D.w) l.q

abbrev Wide (t : K) (h : MF) := Tube D.σ D.w D.w t D.z h

structure Member (l : Label) (h : MF) : Prop where
  reg : Reg h
  flo : Flo l h
  normal : NormalF h
  wide {t} : t ∈ D.span → D.Wide t h

abbrev weave := stitch D.σ D.r (A := Mat)

variable {D}
variable {p q : ℝ} {f h : MF} {G : Rest} {l : Label}

namespace Valid
variable (v : D.Valid)
include v

theorem w : 0 ≤ D.w := v.grid.nonneg

theorem gd : D.g ≤ D.d :=
  (le_add_of_nonneg_left v.w).trans v.wd

theorem d : 0 < D.d := v.g.trans_le v.gd

theorem size_x {X} (hx : X ∈ D.zone) : Price (D.g-D.k) (X 2) :=
  v.grid.price_slope_iff.mp (v.size hx)

theorem length_x {X} (hx : X ∈ D.zone) : Price D.len (X 2 - D.r * D.σ (X 3)) := by
  have s := (v.length hx).mul (v.grid.price (X 3))
  rwa [add_zero, sub_mul, v.grid.slope_mul] at s

theorem update_pitch (X : K4) (t) : D.pitch (update X 2 (t * D.σ (X 3))) = t :=
  mul_div_cancel_right₀ _ (v.grid.ne _)

theorem update_zone {X} (hx : X ∈ D.zone)
    {x} (hx' : x ∈ Set.uIcc (D.r * D.σ (X 3)) (X 2)) :
    update X 2 x ∈ D.zone := by
  refine v.inter hx ?_
  have e : Monotone (fun x => x / D.σ (X 3)) :=
    fun _ _ h => div_le_div_of_nonneg_right h (v.grid.pos _).le
  have y := e.mapsTo_uIcc hx'
  rw [mul_div_cancel_right₀ _ (v.grid.ne _)] at y
  exact y

end Valid

theorem Member.sub (hf : D.Member l f) (hh : D.Member l h) : D.Member l (f-h) :=
  ⟨hf.reg.sub hh.reg, hf.flo.sub hh.flo, hf.normal.sub hh.normal,
    fun ht => (hf.wide ht).sub (hh.wide ht)⟩

namespace Bounds

theorem mono (hf : D.Bounds p f) (h : q ≤ p) : D.Bounds q f :=
  fun _ hx => (hf hx).mono h

theorem zero : D.Bounds p 0 := by
  intro X _
  rw [Pi.zero_apply,map_zero]
  exact .zero

theorem add (hf : D.Bounds p f) (hh : D.Bounds p h) : D.Bounds p (f+h) := by
  intro X hx
  rw [Pi.add_apply,map_add]
  exact (hf hx).add (hh hx)

theorem sub_trans {g} (hf : D.Bounds p (f-g)) (hh : D.Bounds p (g-h)) : D.Bounds p (f-h) :=
  sub_add_sub_cancel f g h ▸ hf.add hh

theorem smul {a : K4 → K} (hf : D.Bounds p f) (ha : Price q a) :
    D.Bounds (q+p) (fun X => a X • f X) := by
  intro X hx
  rw [map_smul]
  exact (ha.apply X).smul (hf hx)

theorem of_price (v : D.Valid) (hf : ∀ X ∈ D.zone, Price p (f X)) : D.Bounds (p-2*D.k) f :=
  fun X hx => price_boost v.k D.exact (hf X hx)

theorem price (hf : D.Bounds p f) (v : D.Valid) {X} (hx : X ∈ D.zone) :
    Price (p-2*D.k) (f X) :=
  price_unboost v.k D.exact (hf hx)

variable [IntegrationTheory] [GenericTheory]

theorem some (v : D.Valid) (hl : Lifts f) (hf : Flo l f) : ∃ p, D.Bounds p f := by
  obtain ⟨p,hp⟩ := exists_price_on_width (D.g-D.k) hl hf
  exact ⟨_, of_price v fun X hx => hp X (v.size_x hx)⟩

theorem weave (hf : D.Bounds p f) (v : D.Valid) (hl : Lifts f) :
    D.Bounds (p+D.len) (D.weave f) := by
  intro X hx
  rw [Dial.weave, ← stitch_linear, add_comm p]
  exact price_stitch (hl.linear _) (v.length_x hx)
    fun _ hx' => hf (v.update_zone hx hx')

end Bounds

namespace Chamber
variable (c : D.Chamber G l)
include c

theorem b' : Price (-D.w) l.b :=
  c.b.mono (by linarith only [c.valid.k])

theorem q' : Price (-D.w) l.q :=
  c.q.mono (by linarith only [c.valid.k])

variable [ArcTheory] [ElemTheory]

theorem wide {t} (hf : Flo l h) (hw : Cone D.σ D.w t D.z h) : D.Wide t h :=
  hw.tube c.valid.grid hf c.b' c.q'

theorem wide_pen (m : D.Member l h) {t} (ht : D.a*t ∈ D.span) :
    Tube D.σ D.w D.w t (D.z + D.k) (penF D.a h) :=
  (((m.wide ht).cone c.valid.grid).penF D.exact.price (by linarith only)).tube
    c.valid.grid (m.flo.penF _)
    ((D.exact.price.mul c.b).mono (by linarith only))
    (((D.exact.price.pow 2).mul c.q).mono (by rw [Nat.cast_ofNat]; linarith only))

variable [Surface] [ProfileTheory] [TransferTheory] [FilterTheory]

/-- Gain in the acceleration estimate. -/
theorem bound_accel (m : D.Member l h) (sf : SymF f)
    (hf : ∀ X ∈ D.zone, Price (p+D.g+2*D.k) (flat (f X))) (j : D.Jet p h) :
    D.Bounds (p+D.g) (accelerate G f h) := by
  intro Y
  obtain ⟨X,rfl⟩ : ∃ X, Y = dil D.a X :=
    ⟨dil D.a⁻¹ Y, by rw [← dil_mul, mul_inv_cancel₀ D.ne, dil_one]⟩
  intro hx
  have ht : D.a*slope D.σ X ∈ D.span := (slope_dil D.a X) ▸ hx
  have z Z (hz : slope D.σ Z = slope D.σ X) : dil D.a Z ∈ D.zone := by
    change slope D.σ (dil _ _) ∈ D.span
    rwa [slope_dil,hz]
  have a : Price ((p-2*D.k)+D.g)
      (accelerate (G.pen D.a) (penDen D.a f) (penF D.a h) X) := by
    refine (c.good.pen D.ne).gain c.valid.grid (c.wide_pen m ht) ?_
      c.valid.g.le c.valid.wd ?_ ?_ rfl ?_ ?_ (c.cost X hx)
      (m.normal.penF _) (m.reg.penF _)
    · exact (from_price_smul (A := K) (v := slope D.σ X) D.exact.low (c.valid.size ht)).mono
        (by linarith only)
    · intro Z hz
      exact (j.val (z Z hz)).mono (by unfold len; linarith only)
    · intro Z hz
      rw [dx_pen m.reg]
      exact (D.exact.price.smul (j.dx (z Z hz))).mono (by unfold len; linarith only)
    · rw [dxx_pen m.reg]
      exact ((D.exact.price.pow 2).smul (j.dd hx)).mono (by rw [Nat.cast_ofNat]; linarith only)
    · rw [penDen_eq, flat_den]
      exact (price_den c.valid.k D.exact (hf _ hx)).mono (by linarith only)
  rw [c.good.accel_pen sf m.normal.sym m.reg D.ne, Pi.smul_apply] at a
  exact (from_price_smul (D.exact.low.pow 2) a).mono (by rw [Nat.cast_ofNat]; linarith only)

end Chamber

/-! ## Bootstrapping -/

abbrev level (D : Dial) (p : ℝ) := p - 2*D.k - 2*D.d

theorem Bounds.bootstrap (start : ∃ p, D.Bounds p h) {g : ℝ} (hg : 0 < g)
    (step : ∀ p, p+g ≤ q → D.Bounds p h → D.Bounds (p+g) h) :
    D.Bounds q h := by
  have go (n : ℕ) (hn : D.Bounds (q - n*g) h) : D.Bounds q h := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero] using hn
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub] at hn
      have le : q - n*g - g + g ≤ q := by
        rw [sub_add_cancel]
        exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hg.le)
      exact ih (by simpa only [sub_add_cancel] using step _ le hn)
  obtain ⟨p,hp⟩ := start
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-p)/g)
  exact go n (hp.mono (sub_le_comm.mpr ((div_lt_iff₀ hg).mp hn).le))

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Bounds.propagate (bf : D.Bounds p (Dx f)) (v : D.Valid) (rf : Reg f)
    (base : ∀ X, D.pitch X = D.r → Price (p+D.len) (boost D.a (f X))) :
    D.Bounds (p+D.len) f := by
  intro X hx
  have e := (bf.weave v (rf.D 2).lifts) hx
  rw [Dial.weave, Dx, stitch_D _ _ rf, map_sub] at e
  simpa only [sub_add_cancel] using e.add (base _ (v.update_pitch X _))

theorem Init.jet (hi : D.Init q h) (v : D.Valid) (rh : Reg h)
    (le : p ≤ D.level q) (bh : D.Bounds p (Dx (Dx h))) :
    D.Jet p h := by
  unfold level at le
  have d := bh.propagate v (rh.D 2) fun X hx =>
    (price_boost v.k D.exact (hi X hx).2).mono (by unfold len; linarith only [le,v.k,v.d])
  refine ⟨?_, d, bh⟩
  rw [two_mul, ← add_assoc]
  exact d.propagate v rh fun X hx =>
    (price_boost v.k D.exact (hi X hx).1).mono (by unfold len; linarith only [le,v.k])

variable [Surface] [ProfileTheory] [ElemTheory]

namespace Chamber
variable (c : D.Chamber G l)
include c

theorem estimate_jet (m : D.Member l h) (hi : D.Init p h)
    (hf : ∀ X ∈ D.zone, Price p (keepOff 2 (G.L h) X)) :
    D.Jet (D.level p) h := by
  apply hi.jet c.valid m.reg le_rfl
  have e : accelerate G (G.L h) h = Dx (Dx h) := by
    rw [accelerate, c.good.relax_sub, sub_self, add_zero]
  have rd := m.reg.D 2
  refine Bounds.bootstrap (Bounds.some c.valid (rd.D 2).lifts
    ((m.flo.D m.reg.holAt 2).D rd.holAt 2)) c.valid.g (fun q le bh => ?_)
  have j := hi.jet c.valid m.reg ((le_add_of_nonneg_right c.valid.g.le).trans le) bh
  rw [← e]
  exact c.bound_accel m (c.good.valid.field.sym_L m.reg m.normal.sym)
    (fun X hx => (hf X hx).mono (by unfold level at le; linarith only [le,c.valid.d])) j

/-- Cauchy estimate from initial data and tangential equation
defect. -/
theorem estimate (m : D.Member l h) (hi : D.Init p h)
    (hf : ∀ X ∈ D.zone, Price p (keepOff 2 (G.L h) X)) :
    ∀ X ∈ D.zone, Price (p-6*D.k) (h X) :=
  fun _ hx => ((c.estimate_jet m hi hf).val.price c.valid hx).mono
    (by unfold len level; linarith only)

theorem uniqueness (mf : D.Member l f) (mh : D.Member l h)
    (hi : ∀ X, D.pitch X = D.r → f X = h X ∧ Dx f X = Dx h X)
    (hf : ∀ X ∈ D.zone, keepOff 2 (G.L f) X = keepOff 2 (G.L h) X) :
    Set.EqOn f h D.zone := by
  intro X hx
  refine eq_of_price fun p => ?_
  rw [← add_sub_cancel_right p (6*D.k)]
  refine c.estimate (mf.sub mh) ?_ ?_ X hx
  · intro Y hy
    rw [Pi.sub_apply, (hi Y hy).1, sub_self]
    refine ⟨.zero, ?_⟩
    rw [Dx,D_sub mf.reg mh.reg,Pi.sub_apply]
    change Price _ (Dx f _ - _)
    rw [(hi Y hy).2, Dx, sub_self]
    exact .zero
  · intro Y hy
    rw [c.good.valid.field.L_sub mf.reg mh.reg, keepOff_sub, Pi.sub_apply, hf Y hy, sub_self]
    exact .zero

end Chamber
end Dial

/-! ## Twice integrating an acceleration -/

section
variable {σ : K → K} {w : ℝ} {f : MF}

theorem stitch_entry (σ : K → K) (r : K) (f : MF) (X : K4) (i j : Fin 4) :
    stitch σ r f X i j = stitch σ r (fun X => f X i j) X := by
  let L : Mat →ₗ[K] KC := {
    toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (stitch_linear _ _ f L X).symm

theorem normal_stitch (t : NormalF f) (σ : K → K) (r : K) :
    NormalF (stitch σ r f) where
  sym := SymF.iff.mpr fun X i j => by
    simp_rw [stitch_entry, t.sym.apply _ i j]
  row X i := by
    simp_rw [stitch_entry, t.row, stitch, integralZ_zero]

theorem stitch_bar (σ : K → K) (r : K) (f : MF) :
    stitch σ r (bar f) = bar (stitch σ r f) :=
  funext fun _ => stitch_linear _ _ _ barMat _

theorem stitch_rev (grid : Grid σ w) (r : K) (f : MF) :
    stitch σ r (revF f) = revF (stitch σ r f) := by
  funext X
  rw [revF_eq, ← stitch_linear]
  unfold stitch
  rw [show σ (rev X 3) = σ (X 3) from grid.even _, show rev X 2 = X 2 from rfl]
  refine integralZ_congr fun x _ => ?_
  have e : rev (update X 2 x) = update (rev X) 2 x := by
    ext i
    fin_cases i <;> rfl
  rw [revF_eq,e]

end

namespace Dial

/-- Double primitive. -/
def double (D : Dial) : MF →ₗ[KC] MF where
  toFun := fun f => D.weave (D.weave f)
  map_add' f g := by simp only [weave,stitch_add]
  map_smul' c f := by simp only [weave,stitch_smul,RingHom.id_apply]

theorem double_eq (D : Dial) (f) :
    D.double f = stitch D.σ D.r (stitch D.σ D.r f) := rfl

theorem double_bar (D : Dial) (f) : D.double (bar f) = bar (D.double f) := by
  rw [double_eq,double_eq,stitch_bar,stitch_bar]

theorem normal_double (D : Dial) {f} (t : NormalF f) : NormalF (D.double f) :=
  normal_stitch (normal_stitch t ..) ..

variable {D : Dial} {f : MF} {l : Label}

namespace Valid
variable (v : D.Valid)
include v

theorem double_rev (f) : D.double (revF f) = revF (D.double f) := by
  rw [double_eq,double_eq,stitch_rev v.grid,stitch_rev v.grid]

theorem flo_double (hf : Flo l f) : Flo l (D.double f) :=
  stitch_flo v.grid _ (stitch_flo v.grid _ hf)

variable [IntegrationTheory]

theorem lifts_weave (hl : Lifts f) : Lifts (D.weave f) :=
  lifts_stitch v.grid.uniform.lifts _ hl

theorem reg_double (hf : Reg f) : Reg (D.double f) :=
  reg_stitch (reg_stitch hf v.grid _) v.grid _

theorem dx_double (hl : Lifts f) : Dx (D.double f) = D.weave f :=
  D_stitch _ _ (v.lifts_weave hl)

theorem dd_double (hl : Lifts f) : Dx (Dx (D.double f)) = f :=
  (congrArg Dx (v.dx_double hl)).trans (D_stitch _ _ hl)

theorem base_double (hl : Lifts f) {X} (hx : D.pitch X = D.r) :
    D.double f X = 0 ∧ Dx (D.double f) X = 0 := by
  have e : X 2 = D.r * D.σ (X 3) := by rw [← hx]; exact (v.grid.slope_mul X).symm
  rw [v.dx_double hl]
  exact ⟨stitch_eq_zero e, stitch_eq_zero e⟩

theorem jet_double [GenericTheory] {p : ℝ} (hl : Lifts f) (b : D.Bounds p f) :
    D.Jet p (D.double f) where
  val := by rw [two_mul, ← add_assoc]; exact (b.weave v hl).weave v (v.lifts_weave hl)
  dx := by rw [v.dx_double hl]; exact b.weave v hl
  dd := by rw [v.dd_double hl]; exact b

theorem rows_double {A R : Type} [Reps A R] {U : Set A}
    {f : A → MF} (hf : Rows f U) : Rows (fun x => D.double (f x)) U :=
  rows_stitch v.grid.uniform.lifts (.const _) (rows_stitch v.grid.uniform.lifts (.const _) hf)

theorem tube_double_here {z} (hl : Lifts f) (hf : Tube D.σ D.w D.w D.r z f) :
    Tube D.σ D.w D.w D.r z (D.double f) :=
  (hf.stitch_here v.grid hl).stitch_here v.grid (v.lifts_weave hl)

end Valid

theorem tube_double [IntegrationTheory] {m w z z' t} (grid : Grid D.σ w) (hl : Lifts f)
    (hf : ∀ t, Tube D.σ m w t z f) (ht : Tube D.σ m w t z' f) :
    Tube D.σ m w t z' (D.double f) :=
  (ht.stitch_any grid hl hf _).stitch_any grid (lifts_stitch grid.uniform.lifts _ hl)
    (fun _ => (hf _).stitch_any grid hl hf _) _

theorem Valid.wide_double [IntegrationTheory] (v : D.Valid) (hl : Lifts f)
    (hf : ∀ t, D.Wide t f) (t) : D.Wide t (D.double f) :=
  tube_double v.grid hl hf (hf _)

/-! ## Recovering a wider radial width -/

private def start (D : Dial) (f : MF) : MF :=
  fun X => f (update X 2 (D.r * D.σ (X 3)))

private theorem lifts_start (v : D.Valid) (hl : Lifts f) : Lifts (D.start f) :=
  (liftsOn_update .id 2 ((LiftsOn.const _).mul
    ((LiftsOn.id.apply 3).post v.grid.uniform.lifts))).post hl

private theorem tube_start (v : D.Valid) (hf : D.Wide D.r f) (z) :
    Tube D.σ D.w D.w D.r z (D.start f) := by
  intro X Y hY dY
  exact hf X
    (arc_update hY 2 ((Arc.const D.r).mul (v.grid.uniform.hol (X 3) (hY.apply 3)
      (fun _ hu => (dY hu).2.2.2))))
    fun u hu => ⟨(dY hu).1, (dY hu).2.1, by
      rw [slope_update, mul_div_cancel_right₀ _ (v.grid.ne _)]
      exact mem_disc_self, (dY hu).2.2.2⟩

variable [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory]

private theorem stitch_diff (D : Dial) (rf : Reg f) :
    stitch D.σ D.r (Dx f) = f - D.start f :=
  funext fun X => stitch_D _ _ rf X

theorem tube_affine (v : D.Valid) (rf : Reg f) (hf : D.Wide D.r f) (z) :
    Tube D.σ D.w D.w D.r z (f - D.double (Dx (Dx f))) := by
  have rd : Reg (Dx f) := rf.D 2
  rw [double_eq, stitch_diff D rd, stitch_sub, stitch_diff D rf,
    sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel]
  exact (tube_start v hf z).add
    ((tube_start v (hf.D v.grid 2) z).stitch_here v.grid (lifts_start v rd.lifts))

variable [Surface] [ProfileTheory] [ElemTheory] [GenericTheory]

/-- Suppose `span` is a radial pitch disc, and `h` solves with
force `f` there. If `f` has the associated radial width (joint
with the given angular width), then `h` also has it. -/
theorem Chamber.upgrade {G : Rest} {z : ℝ} {h : MF}
    (c : D.Chamber G l)
    (span : D.span = disc z D.r)
    (run : RunsTube G D.σ D.w D.w D.r z)
    (m : D.Member l h)
    (rf : Reg f) (fl : Flo l f) (sf : SymF f)
    (hf : Tube D.σ D.w D.w D.r z f)
    (eqn : ∀ X ∈ D.zone, keepOff 2 (G.L h) X = keepOff 2 f X) :
    Tube D.σ D.w D.w D.r z h := by
  rcases le_total D.z z with hz|hz
  · exact (m.wide c.valid.mem).mono le_rfl le_rfl hz
  have v := c.valid
  have r := m.reg.D 2
  let d := Dx (Dx h)
  have rd : Reg d := r.D 2
  have fd : Flo l d := (m.flo.D m.reg.holAt 2).D r.holAt 2
  have td : NormalF d := normal_dx (normal_dx m.normal m.reg) r
  let T := Tube D.σ D.w D.w D.r z (A := Mat)
  -- Build broad approximants from the guessed acceleration q;
  -- improve the error jet at each step.
  have build {p} {q} (rq : Reg q) (fq : Flo l q) (tq : NormalF q) (t : T q)
      (b : D.Bounds p (d-q)) :
      ∃ k, D.Member l k ∧ T k ∧ D.Jet p (h-k) := by
    have re := rd.sub rq
    have t' : Tube D.σ D.w D.w D.r z (h - D.double (d-q)) := by
      rw [map_sub, ← sub_add]
      exact (tube_affine v m.reg (m.wide v.mem) z).add (v.tube_double_here rq.lifts t)
    refine ⟨_, ⟨m.reg.sub (v.reg_double re), m.flo.sub (v.flo_double (fd.sub fq)),
      m.normal.sub (D.normal_double (td.sub tq)), ?_⟩, t', ?_⟩
    · intro s hs
      exact (t'.center (span ▸ hs)).mono le_rfl le_rfl hz
    · rw [sub_sub_cancel]
      exact v.jet_double re.lifts b
  obtain ⟨p,b⟩ := Bounds.some v rd.lifts fd
  have steps (n : ℕ) : ∃ k, D.Member l k ∧ T k ∧ D.Jet (p+n*D.g) (h-k) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact build Reg.zero Flo.zero Pinned.zero Tube.zero (by rwa [sub_zero])
    | succ n ih =>
      obtain ⟨k,mk,tk,j⟩ := ih
      rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc]
      refine build (reg_accelerate c.good.valid rf mk.reg)
        (flo_accelerate c.good.valid fl mk.flo mk.reg)
        (c.good.normal_accel sf mk.normal mk.reg)
        (tube_accelerate run c.good.valid hf tk mk.reg) ?_
      have b' : D.Bounds (p+n*D.g+D.g) (accelerate G f h - accelerate G f k) := by
        rw [← c.good.accel_sub _ _ m.reg mk.reg, sub_self]
        exact c.bound_accel (m.sub mk) SymF.zero (fun _ _ => price_flat Price.zero) j
      intro X hx
      have e : accelerate G f h X = d X :=
        (c.good.accel_eq_iff sf m.normal.sym m.reg _).mpr (eqn X hx)
      rw [Pi.sub_apply, ← e]
      exact b' hx
  choose k _ tk j using steps
  refine Tube.limit tk fun X hx q => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-p-2*D.len+2*D.k) / D.g)
  refine (Filter.eventually_ge_atTop n).mono fun i hi =>
    ((j i).val.price v (X := X) (show D.pitch X ∈ D.span from span.symm ▸ hx)).sub_symm.mono ?_
  have e := (div_lt_iff₀ v.g).mp (hn.trans_le (Nat.cast_le.mpr hi))
  linarith only [e]

end Dial

/-! ## Exhaustion of a radial width

Used with the upgrade when `d` reaches the angular endpoint. -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

open Polynomial in
theorem arc_exhaust {f : K → A} (hf : ∀ r, 0 < r → Arc (fun t => f (mon r * t))) :
    Arc f := by
  refine Cart.arc_iff.mpr fun i => (arc_k_iff _).mpr fun r hr p => ?_
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  obtain ⟨P,h⟩ := (arc_k_iff _).mp (Cart.arc_iff.mp (hf s hs) i) (r-s) (sub_pos.mpr hsr) p
  refine ⟨P.comp (X * C (mon s)⁻¹), fun t ht => ?_⟩
  rw [eval_comp, eval_mul, eval_C, eval_X, ← div_eq_mul_inv]
  have y := h (t / mon s) (ht.div (ExactPrice.mon s).low)
  rwa [mul_div_cancel₀ _ (ExactPrice.mon s).ne_zero] at y

theorem cone_exhaust [ArcTheory] {σ : K → K} {w z : ℝ} {t : K} {f : K4 → A}
    (hf : ∀ z', z < z' → Cone σ w t z' f) : Cone σ w t z f := by
  intro u
  have seek {x} (hx : x ∈ disc z t) : ∃ z', z < z' ∧ x ∈ disc z' t :=
    let ⟨_,g,h⟩ := mem_disc.mp hx
    let ⟨_,a,b⟩ := exists_between g
    ⟨_,a,h.high b⟩
  apply hol_prod
  · intro x hx
    obtain ⟨z',gt,mem⟩ := seek hx
    exact (hf z' gt u).comp ((Hol.const _).pair Hol.id) (fun _ hy => ⟨mem,hy⟩)
  · intro y hy
    refine hol_of_line fun x hx v hv => arc_exhaust fun r hr => ?_
    obtain ⟨z',gt,mem⟩ := seek hx
    refine hf (min z' (r+z)) (lt_min gt (lt_add_of_pos_left _ hr)) u
      ((Arc.add (.const x) (((Arc.const _).mul Arc.id).smul (.const v))).pair (.const _))
      fun _ ht => ⟨?_, hy⟩
    exact disc_subset (disc_anti (min_le_left ..) mem) (add_mem_disc
      ((((Price.mon r).mul_high (mem_delta.mp ht)).mul_price hv).mono
        (by rw [add_zero]; exact min_le_right ..)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy
