module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.Case
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet.Cabinet

/-!
# Fitting out the capsule

Reflecting proof (ADS G end). Before inserting waves we already have
a family of vacuum solutions as we dial. Through the common wall
yard we set them up in the regular gauge for Yang-Mills
calculations, keeping track of what is slow. We do this separately
in space (angular widths) and on the dial; this enables us to apply
the same wave machinery to Yang-Mills variables even though these
are derived from metric solutions given in different coordinates.
See `canvas`, `calm`, `solid`. Also identifies the capsule with
the booth coordinates where they overlap near the rim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Fitting to the booth

The wall capsule and the permanent coordinate system share
their gauge markers and coordinate change on their common rim.
-/

section

variable [Loom] [Dress] [Capsule]

section
variable [Aria] [Aurora] [Aria.Sound]

omit [Loom] [Dress] [Capsule] in
theorem hundred {a} (h : |a| ≤ Aria.booth.slack ^ 10) : Price 100 a := by
  rw [Aria.Sound.slack_eq] at h
  have g := (Price.mon 10).pow 10
  norm_num at g
  exact g.of_abs_le (h.trans (le_abs_self _))

theorem spins [Fitted] : Spins where
  lam := Fitted.lam ▸ hundred Aria.Sound.tiny.lam
  yaw := Fitted.yaw ▸ hundred Aria.Sound.tiny.yaw

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.spins
end

variable [Beacon] [Lens]

theorem framed [Shade] [Spoke] [Spins] : drum.Framed := by
  have e := Speed.price_iff.mp Spoke.speed
  have r : ExactPrice 0 drum.rate := by
    unfold drum
    dsimp only
    zprice [lu, e.1]
  exact ⟨r.ne_zero, r.price, by zprice [r], by unfold drum; dsimp only; zprice [lu, e.2.1, cheap]⟩

variable [Aria] [Aurora] [Aria.OK] [Fitted]

theorem lam_eq : lam = Aria.chart.lam := Fitted.lam.trans Aria.OK.lam
theorem yaw_eq : yaw = Aria.chart.yaw := Fitted.yaw.trans Aria.OK.yaw

theorem display : drum = Aria.booth.drum := by
  change drum = ⟨_, _⟩
  rw [drum, lam_eq, yaw_eq, Aria.OK.rate, Aria.OK.spin]; rfl

theorem wall (x) : Aria.chart.wall x = enter true x := by
  rw [Weave.wall, enter, lam_eq, yaw_eq, show branch true = 0 by rfl, add_zero,
    chi_eq, Weave.coreChi]

theorem pull [Spins] [AxK.Theory] (x) (hx : x ∈ rim) (h : x ∈ Aria.realm) :
    Aria.chart.pull x = disk true x := by
  have hot := rim_iff.mp hx
  have e := Aria.OK.wall x h ((show (0.4 : K) ≤ 1 by norm_num).trans hot.big.le)
  rw [wall] at e
  have b : Hot (chi (Aria.chart.pull x)) := by
    rw [← enter_rad true, e]
    exact hot
  simpa only [e] using (b.enter true).symm

end

/-!
## Slow calculus in the yard

Variation on the satin package, with a general price parameter.
-/

section

open Cal Filter

variable [Loom] [Dress] [Capsule]

/-- Variable price version of `Satin`. -/
structure Linen {A R : Type} [Prices A] [Arcs A] [Reps A R]
    (p : ℝ) (f : Dial → KV 4 → A) : Prop where
  lifts {ξ} (hξ : Vol ξ) : LiftsOn (f ξ) yard
  hol {ξ} (hξ : Vol ξ) {p} (hp : DialTier p ξ) {x} (hx : x ∈ yard) :
    Hol (f ξ) (cells p x)
  price {ξ} (hξ : Vol ξ) {x} (hx : x ∈ yard) : Price p (f ξ x)
  twist {ξ ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ') (hφ : Twist φ ξ ξ') :
    yard.EqOn (f ξ') (f ξ)
  arc {ξ} (hξ : FullLine ξ) {x} (hx : x ∈ yard) : Arc (fun t => f (ξ t) x)

/-- Width to use for derivative losses here -/
abbrev cutWidth : ℝ := c 174

omit [Capsule] in
theorem tier_upper {ξ p} (h : DialTier p ξ) : p ≤ cutWidth := by price [h.hi]

variable {p q r : ℝ} {x : KV 4} {ξ : Dial}

omit [Dress] in
theorem stable [AxK.Theory] (hr : r ≤ cutWidth) {y} (hy : y ∈ cells r x) :
    disc cutWidth y ⊆ cells r x :=
  fun _ hz => ⟨wide hy.1 hz, disc_subset hy.2 (disc_anti hr hz)⟩

theorem small [AxK.Theory] (hx : x ∈ yard) (hr : DialTier r ξ) :
    disc cutWidth x ⊆ cells r x :=
  stable (tier_upper hr) ⟨hx, mem_disc_self⟩

namespace Linen

variable {A B C R S T : Type}
  [Prices A] [Arcs A] [Reps A R]
  [Prices B] [Arcs B] [Reps B S]
  [Prices C] [Arcs C] [Reps C T]
  {f : Dial → KV 4 → A}

theorem satin (h : Linen 0 f) : Satin f :=
  ⟨h.lifts, h.hol, h.price, h.twist, h.arc⟩

theorem of_satin (h : Satin f) : Linen 0 f :=
  ⟨h.lifts, h.hol, h.price, h.twist, h.arc⟩

theorem mono (h : Linen p f) (e : q ≤ p) : Linen q f :=
  {h with price := fun hξ _ hx => (h.price hξ hx).mono e}

theorem const {a : A} (h : Price p a) : Linen p (fun _ _ => a) where
  lifts _ := .const a
  hol _ _ _ _ _ := .const a
  price _ _ _ := h
  twist _ _ _ _ _ := rfl
  arc _ _ _ := .const a

theorem congr (h : Linen p f) {g} (e : ∀ ξ, Vol ξ → yard.EqOn (f ξ) (g ξ)) :
    Linen p g where
  lifts hξ := (h.lifts hξ).congr (fun _ hx => e _ hξ hx)
  hol hξ _ hr _ hx := (h.hol hξ hr hx).congr fun _ hy => e _ hξ hy.1
  price hξ _ hx := e _ hξ hx ▸ h.price hξ hx
  twist hξ hξ' hφ _ hx := by rw [← e _ hξ hx, ← e _ hξ' hx, h.twist hξ hξ' hφ hx]
  arc hξ _ hx := (h.arc hξ hx).congr fun _ ht => e _ (hξ.vol _ ht) hx

theorem map₂ {g : Dial → KV 4 → B} (h : Linen p f) (k : Linen q g) (m : A → B → C)
    (hl : ∀ {a b}, LiftsOn a yard → LiftsOn b yard → LiftsOn (fun x => m (a x) (b x)) yard)
    (ha : ∀ {a b}, Arc a → Arc b → Arc (fun t => m (a t) (b t)))
    (hp : ∀ {a b}, Price p a → Price q b → Price r (m a b)) :
    Linen r (fun ξ x => m (f ξ x) (g ξ x)) where
  lifts hξ := hl (h.lifts hξ) (k.lifts hξ)
  hol hξ _ ht _ hx _ a d := ha (h.hol hξ ht hx a d) (k.hol hξ ht hx a d)
  price hξ _ hx := hp (h.price hξ hx) (k.price hξ hx)
  twist hξ hξ' hφ _ hx := congrArg₂ m (h.twist hξ hξ' hφ hx) (k.twist hξ hξ' hφ hx)
  arc hξ _ hx := ha (h.arc hξ hx) (k.arc hξ hx)

theorem map (h : Linen p f) (m : A → B)
    (hl : ∀ {a}, LiftsOn a yard → LiftsOn (fun x => m (a x)) yard)
    (ha : ∀ {a}, Arc a → Arc (fun t => m (a t)))
    (hp : ∀ {a}, Price p a → Price q (m a)) :
    Linen q (fun ξ x => m (f ξ x)) :=
  h.map₂ h (fun a _ => m a) (fun u _ => hl u) (fun u _ => ha u) (fun u _ => hp u)

theorem add {f g : Dial → KV 4 → K} (h : Linen p f) (k : Linen p g) :
    Linen p (fun ξ x => f ξ x + g ξ x) :=
  h.map₂ k (· + ·) LiftsOn.add Arc.add Price.add

theorem mul {f g : Dial → KV 4 → K} (h : Linen p f) (k : Linen q g) :
    Linen (p+q) (fun ξ x => f ξ x * g ξ x) :=
  h.map₂ k (· * ·) LiftsOn.mul Arc.mul Price.mul

theorem apply {n} {g : Dial → KV 4 → Fin n → A} (h : Linen p g) (i) :
    Linen p (fun ξ x => g ξ x i) :=
  h.map (· i) (·.apply i) (·.apply i) (· i)

section
variable {n} {f g : Dial → KV 4 → Sq n K}

theorem entry (h : Linen p f) (i j) : Linen p (fun ξ x => f ξ x i j) :=
  h.map (· i j) (·.entry i j) (· i j) (· i j)

theorem transpose (h : Linen p f) : Linen p (fun ξ x => (f ξ x)ᵀ) :=
  h.map _ (fun h => .matrix fun i j => h.entry j i) Arc.transposeZ Price.transposeZ

theorem mat (h : Linen p f) (k : Linen q g) :
    Linen (p+q) (fun ξ x => f ξ x * g ξ x) :=
  h.map₂ k (· * ·) LiftsOn.matMul Arc.matMulZ Price.matMul

theorem smul {a : Dial → KV 4 → K} (h : Linen p a) (k : Linen q g) :
    Linen (p+q) (fun ξ x => a ξ x • g ξ x) :=
  h.map₂ k (· • ·) LiftsOn.smul Arc.smul Price.smul

theorem sub (h : Linen p f) (k : Linen p g) :
    Linen p (fun ξ x => f ξ x - g ξ x) :=
  h.map₂ k (· - ·) LiftsOn.sub Arc.sub Price.sub

end

variable [DressBasic] [AxK.Theory]

theorem disc_hol (h : Linen p f) (hξ : Vol ξ) (hx : x ∈ yard) :
    Hol (f ξ) (disc cutWidth x) :=
  (h.hol hξ (.top _) hx).mono (small hx (.top ξ))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem direction {f : Dial → KV 4 → K} (h : Linen p f) {v : KV 4} (a : Price 0 v) :
    Linen (p-cutWidth) (fun ξ x => difZ (f ξ) x v) where
  lifts hξ :=
    ((h.lifts hξ).difZ_local (fun _ hx => ⟨wide hx, h.disc_hol hξ hx⟩)).comp
      (f := fun x => (x, v)) (LiftsOn.id.pair (.const v)) (fun _ hx => ⟨hx, trivial⟩)
  hol hξ _ ht _ hx :=
    (h.hol hξ ht hx).hol_difZ_const
      ⟨_, fun _ => stable (tier_upper ht)⟩ _
  price hξ _ hx := by
    simpa only [add_zero] using (h.disc_hol hξ hx).price_difZ_disc
      (fun _ hy => h.price hξ (wide hx hy)) mem_disc_self a
  twist hξ hξ' hφ _ hx :=
    difZ_congr
      ((eventually_high_nhdsZ _).mono fun _ hy => h.twist hξ hξ' hφ (wide hx hy)) _
  arc {ξ} hξ x hx :=
    arc_of_hasDifZ (x := fun _ => x) (v := fun _ => v) (f := fun t => f (ξ t))
      (fun t ht => ((h.disc_hol (hξ.vol t ht) hx).at_disc mem_disc_self).hasDifZ _)
      (((limZ_line x v).tendsto.eventually (eventually_high_nhdsZ _)).mono
        fun _ hy => h.arc hξ (wide hx hy))

theorem deriv {f : Dial → KV 4 → K} (h : Linen p f) (i : Fin 4) :
    Linen (p-cutWidth) (fun ξ => D i (f ξ)) :=
  h.direction (v := Pi.single i 1) (fun j => by rw [Pi.single_apply]; split; exact .one; exact .zero)

end Linen

theorem Linen.inv [ArcTheory] {n} {g : Dial → KV 4 → Sq n K} (h : Linen 0 g)
    (d : ∀ ξ, Vol ξ → ∀ x ∈ yard, ExactPrice 0 (g ξ x).det) :
    Linen 0 (fun ξ x => (g ξ x)⁻¹) where
  lifts hξ :=
    let l := h.lifts hξ
    ⟨fun x => (l.model x)⁻¹,
      fun _ hx _ hy => (l.models hx hy).inv_mat (d _ hξ _ hx).ne_zero⟩
  hol hξ _ ht _ hx := (h.hol hξ ht hx).matrix_invZ (fun _ hy => d _ hξ _ hy.1)
  price hξ _ hx := by simpa using (h.price hξ hx).matrix_invZ (d _ hξ _ hx).low
  twist hξ hξ' hφ _ hx := congrArg _ (h.twist hξ hξ' hφ hx)
  arc hξ _ hx :=
    (h.arc hξ hx).matrix_invZ (fun t ht => (d _ (hξ.vol t ht) _ hx).price)
      (d _ (hξ.vol _ zero_mem_delta) _ hx).low

end

/-!
## Slow geometry in the yard

The two disks see the same metric here, with the angular widths.
-/

section

open Cal

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Spoke]
variable [Capsule] [Spins]
variable {ξ : Dial} {x y : KV 4} {p : ℝ}

def cursor (x : KV 4) := (t x - branch true, srad x, aim x)

def panel (ξ : Dial) (x : KV 4) : Sq 4 K := stone ξ 0 (disk true x)

theorem box (hξ : Vol ξ) (hp : DialTier p ξ) (hx : x ∈ yard) {n}
    (hn : aim x ∈ kBall p n) :
    cursor x ∈ (stage p ξ).wallBox .plus n := by
  refine ⟨?_, (flip hx.2).mono (by price []), ?_⟩
  · change High (c 170) (t x - 0 - (1 : K)*(K.pi/2))
    rw [sub_zero, one_mul]
    exact (yard_iff.mp hx).1.mono (by price [])
  · have e : (stage p ξ).P.p = p := (Spoke.tablet hξ).tier hp
    rw [e]
    exact hn

omit [Dress] [Lens] [Shade] [Spoke] in
theorem moat_disk (hx : x ∈ yard) (σ) : disk σ x ∈ moat :=
  patio_moat σ (in_patio hx σ)

variable [DressBasic]

theorem neutral_panel (hξ : Vol ξ) (hx : x ∈ yard) (θ) :
    stone ξ θ (disk true x) = panel ξ x := by
  obtain ⟨_, h⟩ := (Spoke.tablet hξ).payload (.top ξ)
  exact h.neutral .plus (aim x) θ 0 _ _ (box hξ (.top ξ) hx mem_kBall)

theorem close_bg (hξ : Vol ξ) (hx : x ∈ yard) :
    Price (s 570) (panel ξ x - kBg (disk true x)) := by
  obtain ⟨_, h⟩ := (Spoke.tablet hξ).payload (.top ξ)
  exact h.wall_close .plus (aim x) 0 _ _ (box hξ (.top ξ) hx mem_kBall)

theorem dress_panel (hξ : Vol ξ) (hx : x ∈ yard) (θ) :
    Dress.g ξ θ (disk true x) = panel ξ x := by
  simpa only [stone, Lab.stamp_apply, sub_add_cancel] using
    neutral_panel hξ hx (θ - (disk true x) 0 • Dress.speed.ν)

theorem disk_panel (hξ : Vol ξ) (hx : x ∈ yard) (σ θ) :
    stone ξ θ (disk σ x) = panel ξ x := by
  cases σ with
  | true => exact neutral_panel hξ hx θ
  | false =>
    let a := θ + (disk false x) 0 • Dress.speed.ν
    refine ((Spoke.tablet hξ).deck a _ _ (moat_disk hx false)).symm.trans ?_
    simpa [disk, branch] using dress_panel hξ hx (a + Phase.deck)

variable [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory]

theorem same_wrap (hξ : Vol ξ) (hx : x ∈ yard) (σ θ) :
    wrap σ (stone ξ θ) x = cloth ξ x := by
  have e : Jac (disk σ) x = Jac (disk true) x := by
    ext i j
    simpa using congrFun (((yard_heat hx).jump σ (Pi.single j 1)).trans
      ((yard_heat hx).jump true (Pi.single j 1)).symm) i
  rw [cloth, wrap, wrap, e, disk_panel hξ hx, panel]

theorem linen_panel : Linen 0 panel where
  lifts {ξ} hξ :=
    (((Spoke.tablet hξ).regular.lifts.mono subset_kThick).comp (f := fun x => (0, disk true x))
      ((LiftsOn.const 0).pair ((satin_disk true).lifts hξ))
      (fun _ hx => ⟨trivial, moat_disk hx true⟩)).congr (fun _ hx => dress_panel hξ hx 0)
  hol {ξ} hξ p hp x hx := by
    have hot := yard_heat hx
    have h : Hol cursor (disc 0 x) :=
      (hol_t.sub (.const _)).pair
        ((AxK.Theory.hol_srad hot.unit.low).pair (aim_reg.hol _ hot))
    obtain ⟨_, w⟩ := (Spoke.tablet hξ).payload hp
    have hn := tier_nonneg hp
    exact (w.wall .plus (aim x) 0).comp (f := cursor) (h.mono (fun _ hy => disc_anti hn hy.2))
      (fun _ hy => box hξ hp hy.1 (aim_maps hot hn hy.2))
  price hξ _ hx := (Spoke.tablet hξ).price 0 (moat_disk hx true)
  twist hξ hξ' hφ _ hx :=
    (Spoke.twist hξ hξ' hφ 0 (moat_disk hx true)).trans (neutral_panel hξ hx _)
  arc hξ _ hx := Spoke.arc hξ 0 (moat_disk hx true)

theorem plaid [TransferTheory] [FilterTheory] : Linen 0 cloth :=
  let j := Linen.of_satin (satin_jac true)
  ((j.transpose.mat linen_panel).mat j).mono (by simp)

end

/-!
## Matching to the blank metric

The wrap is close to the blank metric and matches
its radial slot exactly.
-/

section

open Cal

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Spoke]
variable {ξ : Dial} {x : KV 4}

theorem tilt_small {y} (h : Price 0 (ksp y)) : Price (s 550) (tiltMat y - 1) := by
  have e := Speed.price_iff.mp Spoke.speed
  have m i j : Price (s 550) (Dress.speed.Ω i * ksp y j) := by
    simpa using (e.2.1 i).mul (h j)
  have hs i : Price (s 550) (Collar.spin Dress.speed.Ω (ksp y) i) := by
    rw [Collar.spin]
    split_ifs <;> exact (m _ _).sub (m _ _)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [tiltMat, Collar.tilt, Collar.block_succ, Matrix.one_apply, Collar.put_succ]
  · exact e.1
  · exact .zero
  · exact hs _

theorem shift_small {y} (h : Price 0 (ksp y)) (hp : Price 0 (kBg y)) :
    Price (s 550) (backdrop y - kBg y) := by
  change Price _ ((tiltMat y)ᵀ * kBg y * tiltMat y - _)
  have e : Price 0 (tiltMat y) := by zprice [tilt_small h]
  simpa only [add_zero, zero_add, Matrix.transpose_sub, Matrix.transpose_one,
    sub_mul, mul_sub, one_mul, mul_one, sub_add_sub_cancel] using
    (((tilt_small h).transposeZ.matMul hp).matMul e).add
      ((hp.matMul (tilt_small h)).mono (by simp))

variable [DressBasic] [Capsule] [Spins] [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory]

section
omit [Beacon] [Lens] [Shade] [Spoke]

theorem shape_yard (hx : x ∈ yard) : Shape true x :=
  shape _ _ (rim_iff.mpr (yard_heat hx))

theorem cloth_gap (ξ : Dial) (hx : x ∈ yard) :
    cloth ξ x - drum.blank x =
      (Jac (disk true) x)ᵀ * (panel ξ x - backdrop (disk true x)) * Jac (disk true) x := by
  rw [← (shape_yard hx).backdrop, mul_sub, sub_mul]
  rfl

end

theorem cloth_close (hξ : Vol ξ) (hx : x ∈ yard) :
    Price (s 550) (cloth ξ x - drum.blank x) := by
  have a := close_bg hξ hx
  have b := linen_panel.price hξ hx
  have c : Price 0 (kBg (disk true x)) := by zprice [a, b]
  have d := shape_yard hx
  have h : Price (s 550) (panel ξ x - backdrop (disk true x)) := by
    simpa only [sub_sub_sub_cancel_right] using
      (a.mono (show (s 550 : ℝ) ≤ s 570 by price [])).sub (shift_small d.spatial c)
  rw [cloth_gap ξ hx]
  simpa using (d.price.transposeZ.matMul h).matMul d.price

theorem cloth_radial (hξ : Vol ξ) (hx : x ∈ yard) :
    (cloth ξ x - drum.blank x) *ᵥ dr x = 0 := by
  have s := shape_yard hx
  have h : High (c 174) (kZ (disk true x)) := by
    rw [s.scale, omega]
    simpa using (flip hx.2).of_abs_le (K.abs_cos_sub_cos_le _ _)
  obtain ⟨a, ha⟩ := s.radial
  rw [cloth_gap ξ hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha,
    Matrix.mulVec_smul, panel, (Spoke.tablet hξ).radial _ (h.mono (by price [])),
    smul_zero, Matrix.mulVec_zero]

theorem cloth_wall (hξ : Vol ξ) (hx : x ∈ yard) (hz : z x = 0) :
    cloth ξ x = drum.blank x := by
  have he : kZ (disk true x) = 0 := by
    rw [(shape_yard hx).scale, omega, ← sub_eq_zero.mp hz, K.cos_pi_div_two]
  have ht : High (c 170) (disk true x 0 - K.pi/2) := by
    simpa [branch] using
      (in_patio hx true).1.mono (show (c 170 : ℝ) ≤ c 174 by price [])
  rw [← sub_eq_zero, cloth_gap ξ hx, panel, (Spoke.tablet hξ).wall _ he ht,
    sub_self, mul_zero, zero_mul]

end

/-!
## Vacuum about the capsule

The slow cloth satisfies the exact vacuum equation here.
-/

section

open Cal Filter Metro

/-! First some general scale-factor properties, for setting up
the compact transport used here and in launch. -/

theorem hol_kZ [ArcTheory] (x) : HolAt kZ x := by
  have h : HolAt ksp x := ⟨0, fun _ c _ i => c i.succ⟩
  exact ((HolAt.const 2).div ((HolAt.const 1).add (h.dotZ h))
    (KSph.one_add_dot_pos (ksp x)).ne').sub (.const 1)

theorem omega_freq [ElemTheory] [AxK.Theory] [ArcTheory] {x : KV 4} {p}
    (a : Low p (srad x)) :
    ∃ᶠ y in nhdsZ x, omega y ≠ 0 := by
  intro e
  have b : (fun y => K.cos (srad y)) =ᶠ[nhdsZ x] (fun _ => 0) :=
    e.mono fun _ h => not_not.mp h
  have h : HolAt srad x := ⟨_, hol_srad a⟩
  have g := difZ_congr b (dr x)
  have xp := lt_of_le_of_ne (srad_nonneg x) a.ne_zero.symm
  rw [(h.hasDifZ _).cos.difZ, difZ_const, difZ_srad xp, dr_dot_self xp, mul_one, neg_eq_zero] at g
  have c := K.sin_sq_add_cos_sq (srad x)
  rw [show K.cos (srad x) = 0 by obtain ⟨_, e⟩ := mem_nhdsZ.mp b; exact e mem_disc_self, g] at c
  norm_num at c

theorem low_unit {a b : K} (h : a * b = 1) (p : Price 0 a) : Low 0 b := by
  intro e
  have d := e.mul_price p
  rw [mul_comm, h, add_zero] at d
  simpa only [mon_zero, abs_one, lt_self_iff_false] using d.abs_lt_mon

theorem low_det {a b : Sq 4 K} (h : a * b = 1) (p : Price 0 a) : Low 0 b.det :=
  low_unit (a := a.det) (by rw [← Matrix.det_mul, h, Matrix.det_one])
    (by simpa only [mul_zero] using p.detZ)

/-! Transport to the capsule -/

variable [Loom] [Dress] [DressBasic] [Capsule] [Spins]
variable [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory]
variable {ξ : Dial} {x : KV 4}

omit [Dress] [DressBasic] in
theorem lowDisk (hx : x ∈ yard) : Low 0 (Jac (disk true) x).det :=
  let a := yard_heat hx
  low_det (a.jac true) ((enter_palm true).jac (a.hot true))

theorem tram (hx : x ∈ yard) : Tram (disk true) (fun _ => 1) kZ omega x :=
  ⟨niceV_zoom.mpr ⟨0, (shape_yard hx).hol⟩, (lowDisk hx).ne_zero,
    nice_zoom.mpr (.const _), one_ne_zero, nice_zoom.mpr (hol_kZ _),
    (eventually_high_nhdsZ _).mono fun _ hy => by rw [one_mul, (shape_yard (wide hx hy)).scale],
    omega_freq (yard_heat hx).unit.low⟩

variable [Beacon] [Lens] [Shade] [Spoke]

theorem slate_hol (hξ : Vol ξ) (hx : x ∈ patio true) : HolAt (stone ξ 0) x := by
  have a := (linen_panel.disc_hol hξ (in_yard hx).1).at_disc mem_disc_self
  refine (a.comp ⟨_, (enter_palm true).hol (patio_heat hx)⟩).congr ?_
  filter_upwards [eventually_high_nhdsZ cutWidth] with y hy
  rw [panel, (in_yard (patio_wide hx hy)).2]

theorem slate (hξ : Vol ξ) (hx : x ∈ yard) :
    EE.Spot.IsMetricAt (stone ξ 0) (disk true x) :=
  let a := Spoke.tablet hξ
  have p := in_patio hx true
  ⟨niceM_zoom.mpr (slate_hol hξ p),
    (eventually_high_nhdsZ _).mono fun _ hy => a.symm 0 (patio_moat true (patio_wide p hy)),
    (a.det 0 (moat_disk hx true)).ne⟩

variable [Cal.ZoomTheory]

theorem linen_symm (hξ : Vol ξ) (hx : x ∈ yard) : (cloth ξ x).IsSymm := by
  have e := ((tram hx).metric (slate hξ hx)).isSymm
  rw [pull_eq, one_pow, one_smul] at e
  exact e

variable [WAction.Theory]

theorem linen_ein (hξ : Vol ξ) (hx : x ∈ yard) : WAction.B omega (cloth ξ) x = 0 := by
  have e := (tram hx).B_pull (slate hξ hx)
  rw [pull_eq, (Spoke.tablet hξ).ein 0 (moat_disk hx true), mul_zero, zero_mul, smul_zero] at e
  convert e using 3
  funext y
  rw [pull_eq, one_pow, one_smul]
  rfl

variable [TransferTheory] [FilterTheory]

omit [Cal.ZoomTheory] [WAction.Theory] in
theorem exact_det (hξ : Vol ξ) (hx : x ∈ yard) : ExactPrice 0 (cloth ξ x).det := by
  refine ⟨by simpa using (plaid.price hξ hx).detZ, ?_⟩
  rw [cloth, wrap, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have j := lowDisk hx
  have s := low_det
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (slate hξ hx).det_ne))
    ((Spoke.tablet hξ).inverse 0 (moat_disk hx true))
  simpa only [add_zero] using (j.mul s).mul j

variable [Cabinet.Theory]

theorem canvas (hξ : Vol ξ) (hx : x ∈ yard) :
    Drums.Canvas drum (cloth ξ) cutWidth x ∧ Drums.FG5 drum (cloth ξ) cutWidth x := by
  have g := wide hx
  have p : 0 ≤ cutWidth := by price []
  refine Cabinet.Theory.vacuum
    ⟨framed, p, hx.2, plaid.disc_hol hξ hx, fun hy => linen_symm hξ (g hy),
      fun hy => plaid.price hξ (g hy), ?_⟩
    (fun _ hy => cloth_wall hξ (g hy))
    (fun _ hy => linen_ein hξ (g hy))
  exact fun hy _ n _ =>
    Cabinet.Theory.radial framed p (g hy).2 (plaid.disc_hol hξ (g hy))
      (fun _ hz => cloth_radial hξ (wide (g hy) hz)) n

theorem chart [Aria] [Aurora] [Aria.OK] [Fitted] : Chart :=
  ⟨shape, display, pull, fun hξ _ hx => (canvas hξ hx).1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.chart

end

/-!
## Rotor on the yard

Fitting data in the regular gauge with varying dials.
-/

section

open Drums

variable [Loom] [Dress] [Capsule]

def both (ξ : Dial) (x : KV 4) :=
  ((rotor drum (cloth ξ)).A x, (rotor drum (cloth ξ)).ink x)

section
variable [Aria] [Fitted]

theorem as_kit (ξ : Dial) : kit ξ = (rotor drum (cloth ξ)).kit drum := by
  rw [kit, Fitted.conn, Fitted.ink]
  rfl

end

variable [Beacon] [Lens] [Shade] [Spoke] [DressBasic]
variable [Spins] [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory]
variable [Cal.ZoomTheory] [WAction.Theory] [TransferTheory] [FilterTheory]
variable [Cabinet.Theory] [RotorTheory]
variable {ξ : Dial} {x : KV 4}

theorem tune (hξ : Vol ξ) (hx : x ∈ yard) : Tune drum (cloth ξ) cutWidth x :=
  (canvas hξ hx).1.tune (fun _ hy => linen_ein hξ (wide hx hy))

theorem wallAt (hξ : Vol ξ) (hx : x ∈ yard) (hz : z x = 0) :
    ((rotor drum (cloth ξ)).kit drum).WallAt (cubic drum (cloth ξ)) x :=
  let h := tune hξ hx
  ⟨h.sound, hz, ⟨_, h.cubic_hol⟩, (eventually_high_nhdsZ _).mono fun _ hy e =>
    let a := tune hξ (wide hx hy)
    ⟨a.stress e, a.zero e, a.slope e⟩⟩

theorem arc_both {ξ : K → Dial} (hξ : ∀ t ∈ delta, Vol (ξ t))
    {u} (a : Arc u) (m : Set.MapsTo u delta yard)
    (g : ∀ v, High cutWidth v → Arc (fun t => cloth (ξ t) (u t + v))) :
    Arc (fun t => both (ξ t) (u t)) :=
  rotor_spec.arc (fun t ht => (canvas (hξ t ht) (m ht)).1) a g

variable [FrameTheory]

theorem slow_both : Linen (s 549) both where
  lifts hξ :=
    let a := liftsOn_rotor (fun _ hx => (canvas hξ hx).1)
      (fun _ => wide) (plaid.lifts hξ)
    a.1.pair a.2
  hol hξ _ ht _ hx _ a m :=
    arc_both (fun _ _ => hξ) a (fun _ ht => (m ht).1) fun v hv =>
      plaid.hol hξ ht hx (a.add (.const v)) (fun _ hw =>
        stable (tier_upper ht) (m hw) (add_mem_disc hv))
  price hξ _ hx :=
    let b := (canvas hξ hx).1.price_of_blank (fun _ hy => cloth_close hξ (wide hx hy))
    ⟨b.1.mono (by price []), b.2.mono (by price [])⟩
  twist hξ hξ' hφ _ hx :=
    let b := (canvas hξ' hx).1.congr (canvas hξ hx).1
      (fun _ hy => plaid.twist hξ hξ' hφ (wide hx hy))
    Prod.ext b.1 b.2
  arc hξ x hx :=
    arc_both hξ.vol (.const x) (fun _ _ => hx)
      (fun _ hv => plaid.arc hξ (wide hx (add_mem_disc hv)))

variable [Aria] [Fitted]

theorem slowA : Linen (s 549) conn :=
  (slow_both.map Prod.fst LiftsOn.fst Arc.fst (·.1)).congr
    (fun _ _ _ _ => by rw [Fitted.conn]; rfl)

theorem slowInk : Linen (s 549) ink :=
  (slow_both.map Prod.snd LiftsOn.snd Arc.snd (·.2)).congr
    (fun _ _ _ _ => by rw [Fitted.ink]; rfl)

omit [FrameTheory]

theorem fabric (hξ : Vol ξ) (hx : x ∈ yard) : (kit ξ).g x = cloth ξ x := by
  rw [as_kit]
  exact (tune hξ hx).g_eq

theorem slowU : Linen 0 (fun ξ => (kit ξ).u) :=
  (plaid.inv (fun _ hξ _ => exact_det hξ)).congr
    (fun _ hξ _ hx => congrArg (·⁻¹) (fabric hξ hx).symm)

theorem calm (hξ : Vol ξ) : Calm ξ where
  sound hx := by rw [as_kit]; exact (tune hξ hx).sound
  wall hx he := by rw [as_kit, Fitted.stress]; exact wallAt hξ hx he
  gauge hx := by rw [as_kit]; exact (tune hξ hx).gauge (canvas hξ hx).2
  wave hx := by rw [as_kit]; exact (tune hξ hx).wave (canvas hξ hx).2
  tone hx := by rw [as_kit]; exact (tune hξ hx).tone
  inverse := slowU.price hξ
  fabric σ θ _ hx := (fabric hξ hx).trans (same_wrap hξ hx σ θ).symm

end

/-!
## Linen weights

The polynomial coefficients through the capsule are slow.
-/

section

open Drums

theorem cheap_form : Price 0 (Drum.form : Sq 5 K) := by
  intro i j
  rw [Drum.form, Matrix.diagonal_apply]
  split_ifs
  · exact Price.one.neg
  · exact .one
  · exact .zero

variable [Loom] [Dress] [Capsule]

theorem Linen.sk {p : ℝ} {g : Dial → KV 4 → Sq 5 K} (h : Linen p g) :
    Linen p (fun ξ x => Drum.sk (g ξ x)) :=
  let b := Linen.const cheap_form
  ((Linen.const (show Price 0 (2:K)⁻¹ from by zprice [])).smul
    (h.sub (((b.mat h.transpose).mat b).mono (by simp)))).mono (by simp)

omit [Dress] in
theorem outer : yard ⊆ Around :=
  fun _ hx => rim_iff.mpr (yard_heat hx)

theorem of_velvet {A R : Type} [Prices A] [Arcs A] [Reps A R]
    {f : KV 4 → A} (h : Velvet f) : Linen 0 (fun _ => f) :=
  Linen.of_satin (plain (h.lift.mono outer) (fun g => h.hol (rim_iff.mpr g))
    (fun hx => h.price (outer hx)))

variable [Beacon] [Lens] [Shade] [Spoke] [Spins] [FrameTheory]

theorem basic {f} (h : Basic f) : Linen 0 (fun ξ => f (kit ξ)) := by
  let a := FrameTheory.velvet
  cases h with
  | rate => exact .const framed.rate
  | rate_inv => exact .const framed.rate_inv
  | spin => exact .const framed.spin
  | sdir i => exact (of_velvet a.direction).apply i
  | srad => exact of_velvet a.radius
  | srad_inv => exact of_velvet a.radius_inv
  | omega => exact of_velvet a.scale
  | sin => exact of_velvet a.sin
  | sin_inv => exact of_velvet a.sin_inv

variable [Aria] [Fitted] [DressBasic]
variable [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory]
variable [Cal.ZoomTheory] [WAction.Theory] [TransferTheory] [FilterTheory]
variable [Cabinet.Theory] [RotorTheory]

theorem target : Linen (s 549) (fun ξ => (kit ξ).target) := by
  have a : Linen 0 (fun _ x => z x ^ 3) := by
    let b := of_velvet FrameTheory.velvet.depth
    simp only [pow_succ, pow_zero, one_mul]
    exact ((b.mul b).mul b).mono (by simp)
  exact (a.smul slowInk.sk).mono (by simp)

theorem Arow (i : PaintIx) : Linen (s 549) (fun ξ x => paintRow i ((kit ξ).A x)) :=
  (slowA.apply i.1).entry _ _

theorem solid {n : ℕ} {f} (h : Poly n f) : Linen 0 (fun ξ => f (kit ξ)) := by
  induction h with
  | rat q => exact .const (by simpa using Price.real (q:ℝ))
  | basic h => exact basic h
  | A i => exact (Arow i).mono (by price [])
  | u a b => exact slowU.entry a b
  | dA a i => exact ((Arow i).deriv a).mono (by price [])
  | ddA a b i => exact (((Arow i).deriv b).deriv a).mono (by price [])
  | target i => exact (target.entry i.1 i.2.1).mono (by price [])
  | dtarget a i => exact ((target.entry i.1 i.2.1).deriv a).mono (by price [])
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.mul b).mono (by simp)
  | mono _ _ a => exact a
  | congr _ e a => exact a.congr (fun _ hξ _ hx => e _ _ ((calm hξ).sound hx).toFitAt)

theorem ok : OK where
  lam_price := Spins.lam
  yaw_price := Spins.yaw
  calm := calm
  conn_slow := (slowA.mono (by price [])).satin
  ink_slow := (slowInk.mono (by price [])).satin
  u_slow := slowU.satin
  poly_slow h := (solid h).satin

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.ok

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case
