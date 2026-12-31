module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Release

/-!
# Release of the packet rows

Reflecting proof. (ADS hcell.) A phase-compatible pure packet is detected by its row tests.
Thus a zero of the profile equations (`Seat.Hot`) gives a full packet zero up
to pin columns (`Seat.Ember`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Algebra of the profile tests

Across projections, horizontal frequency test and row linearity.
-/

section
open ZoomCalc

open Pack

open scoped ComplexConjugate
section
variable [Zoom]

def portLin {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (f : E → F) (h : ∀ (t : K) x y, f (t • x + y) = t • f x + f y) : E →ₗ[K] F where
  toFun := f
  map_add' x y := by simpa using h 1 x y
  map_smul' t x := by
    have e : f 0 = 0 := by simpa using (h 1 x 0).symm
    simpa [e] using h t x 0

def portStd (β f : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := qStd β f
  map_add' := by intros; funext y; simp [qStd, qDil, smul_add]
  map_smul' t _ := by
    funext y
    simp only [qStd, qDil, Pi.smul_apply, RingHom.id_apply, SMulCommClass.smul_comm _ t]

def portPhys (β f : K) : (Y → KC) →ₗ[KC] (Y → KC) where
  toFun := qPhys β f
  map_add' := by intros; funext y; simp [qPhys, qDil, smul_add]
  map_smul' t _ := by
    funext y
    simp only [qPhys, qDil, Pi.smul_apply, RingHom.id_apply, SMulCommClass.smul_comm _ t]

theorem crest.axpy (b k t : K) (d e p q) :
    crest b k (t • d + e) (t • p + q) = t • crest b k d p + crest b k e q := by
  have m : integralZ circleZ (t • p + q) = _ :=
    (integralZ_add circleZ (t • p) q).trans (congrArg₂ _ (integralZ_smul _ _ _) rfl)
  funext ψ
  simp [crest, saw_add, saw_smul, m]
  ring

end

variable [Request] [Design] [Block]
theorem alongside.axpy (t : K) (u a b) :
    alongside u (t • a + b) = t • alongside u a + alongside u b := by
  rw [alongside, kip2_add_right, kip2_real_right, add_smul, smul_assoc]
  rfl

theorem across.axpy (t : K) (u a b) :
    across u (t • a + b) = t • across u a + across u b := by
  rw [across, alongside.axpy, across, across, smul_sub]
  abel

variable [Loom]

namespace Seat

variable (s : Seat)

def spill : Vars →ₗ[K] Vars :=
  portLin s.excess (by
    intro t a b
    apply Vars.ext <;> simp [excess, alongside.axpy]
    rfl)

theorem freq_axpy (β f A u v) (t : K) :
    s.freqRow β f A (t • u + v) = t • s.freqRow β f A u + s.freqRow β f A v := by
  have a : glint A (t • u + v) = t • glint A u + glint A v := by
    funext ψ
    simp [glint, kip2_add_right, kip2_real_right]
  have b : gust f A (t • u + v) = t • gust f A u + gust f A v := by
    funext ψ
    simp [gust, kip2_add_right, kip2_real_right]
    ring
  change crest β (-2/s.ell^2) (glint _ _) (gust _ _ _) = _
  rw [a, b, crest.axpy]
  rfl

omit [Loom] in
private theorem port_disp (L : Line) (g) (a b : Rad) (t ℓ : K) :
    ℓ^2 • L.recover ℓ g (t • a + b) =
    t • (ℓ^2 • L.recover ℓ g a) + ℓ^2 • L.recover ℓ g b := by
  change ℓ^2 • (L.recoverLinear ℓ g).restrictScalars K (t • a + b) = _
  rw [map_add, map_smul, smul_add, smul_comm _ t]
  rfl

omit [Loom] in
private theorem state_disp (β f x : K) (z : KC) (t : K) (a b) :
    x • z • qStd β f (t • a + b) = t • x • z • qStd β f a + x • z • qStd β f b := by
  change x • z • (portStd β f).restrictScalars K (t • a + b) = _
  rw [map_add, map_smul, smul_add, smul_add, smul_comm z t, smul_comm x t]
  rfl

theorem port_rows_axpy (x : Vars) (t : K) (a b) :
    s.rows x (t • a + b) = t • s.rows x a + s.rows x b := by
  have m i : s.rawAmp x (t • a+b) i = t • s.rawAmp x a i + s.rawAmp x b i := port_disp ..
  have d i : s.rawState x (t • a+b) i = t • s.rawState x a i + s.rawState x b i := by
    funext j ψ
    rw [rawState, m]
    exact state_disp ..
  apply Vars.ext
  · funext i j ψ
    simp [rows, d, kip2_add_right, kip2_real_right]
  · funext i j
    simp [rows, m, s.freq_axpy]
  · funext i j ψ
    simp [rows, d, across.axpy]
  · simp [rows]
  · simp [rows]
  · simp [rows]
  · funext w
    simp only [Vars.add_harm, Vars.smul_harm, Pi.add_apply, Pi.smul_apply, rows]
    split_ifs
    · funext j ψ
      have h : s.rawAmpH x (t • a+b) w = t • s.rawAmpH x a w + s.rawAmpH x b w := port_disp ..
      simp only [rawStateH, h]
      exact state_disp ..
    · simp

def channel (x : Vars) : Sheaf →ₗ[K] Vars :=
  portLin (s.rows x) (s.port_rows_axpy x)

end Seat

section
omit [Loom]

theorem across.kip {u} (h : kip2 u u = 1) (v) :
    kip2 u (across u v) = 0 := by
  rw [across, kip2_sub_right, alongside, kip2_smul_right, h, mul_one, sub_self]

theorem across.direct {u v w} (h : kip2 u u = 1)
    (e : across u v + alongside u w = 0) :
    alongside u w = 0 := by
  have a := congrArg (kip2 u) e
  rw [kip2_add_right, kip2_zero_right, across.kip h, zero_add, alongside, kip2_smul_right, h, mul_one] at a
  rw [alongside, a, zero_smul]

theorem across.parallel {u b v} (h : kip2 u u = 1) (d : kip2 u b ≠ 0)
    (e : across b (across u v) = 0) :
    v = kip2 u v • u := by
  have p := congrArg (kip2 u) e
  rw [across, kip2_sub_right, across.kip h, alongside, kip2_smul_right, kip2_zero_right,
    zero_sub, neg_eq_zero] at p
  rw [across, alongside, (mul_eq_zero.mp p).resolve_right d, zero_smul, sub_zero] at e
  exact sub_eq_zero.mp e

theorem port_freq_horiz {a} (h : (kip2 a a).re ≠ 0) (f) :
    (kip2 (freqTest f a) a).im = 0 := by
  rw [← kip2_conj_symm, KC.conj_im, neg_eq_zero, freqTest]
  simp [kip2_sub_right, kip2_smul_right, -KC.ofK_div, h]

/-- Purely imaginary multiple. -/
def impale (x y : Y → KC) : Prop :=
  ∃ d : KC, d.re = 0 ∧ y = d • x

theorem impale.zero {x y} (g : impale x y)
    (h : (kip2 x x).re ≠ 0) (e : (kip2 x y).im = 0) : y = 0 := by
  obtain ⟨d, j, rfl⟩ := g
  simp [kip2_smul_right, j, h] at e
  have r : d = 0 := by ext <;> simp [j, e]
  rw [r, zero_smul]

theorem impale.gust {x y} (g : impale x y) (h : (kip2 x x).re ≠ 0) (f) :
    (kip2 (freqTest f x) y).re = 0 := by
  obtain ⟨d, j, rfl⟩ := g
  simp [kip2_smul_right, j, port_freq_horiz h]

/-- Carry a pure imaginary multiple in normalized variables to the physical amplitude. -/
theorem impale.move [BowlTheory] {u Z} {β f : K} {t : K} {P : KC}
    (hb : β ≠ 0) (hf : 0 < f) (ht : t ≠ 0) (hP : P.abs = 1)
    (g : impale u ((t*f)⁻¹ • conj P • qStd β f Z)) :
    impale (t • P • qPhys β f u) Z := by
  obtain ⟨d, j, e⟩ := g
  let L := portPhys β f
  have r : (P * conj P) = 1 := by rw [KC.mul_conj, ← KC.sq_abs, hP]; simp
  have v : L (qStd β f Z) = Z := qPhys_qStd hb hf _
  refine ⟨f • d, by simp [j], ?_⟩
  change Z = (f • d) • t • P • L u
  rw [smul_assoc, smul_comm _ t, smul_comm d P, ← map_smul, ← e,
    L.map_smul_of_tower, map_smul, v, smul_comm P, smul_smul P, r, one_smul,
    smul_smul, smul_smul, mul_comm f, mul_inv_cancel₀ (mul_ne_zero ht hf.ne'), one_smul]

end

end

/-!
## Sounding all profile rows

The packet rows detect a phase-compatible pure packet.
-/

section
open ZoomCalc

open Pack

open scoped ComplexConjugate

section
variable [Zoom] [Kinematics] {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : Chirps}
    {b : Rad}
    (h : TunedPair s p r e ℓ L g) (k : Tube p s b)
include h k

theorem TunedPair.return_sq :
    L.render ℓ g (ℓ^2 • L.recover ℓ g b) = ℓ^2 • b :=
  ((L.renderLinear ℓ g).map_smul_of_tower ..).trans
    (congrArg _ (h.render_recover k))

theorem TunedPair.hush (z : ℓ^2 • L.recover ℓ g b = 0) : b = 0 := by
  have a := (h.return_sq k).symm
  rw [z, Line.render_nil] at a
  exact (smul_eq_zero.mp a).resolve_left (pow_ne_zero _ (h 0).scale.ne_zero)

theorem TunedPair.kip_sq {a c : Sheets}
    (j : PairCut p r e a) (d : PairCut p r e c) (z : c = ℓ^2 • L.recover ℓ g b) :
    kip2 (L.render ℓ g a) b = ∑ i, ∫ᶻ ψ, kip2 (a i ψ) (c i ψ) ∂circleZ := by
  subst c
  apply smul_right_injective KC (pow_ne_zero 2 (h 0).scale.ne_zero)
  dsimp only
  rw [← kip2_real_right, ← h.render_kip2 j.web d.web, h.return_sq k]

end

variable [Request] [Design] [Block] [Loom]

theorem car_satDeg (i) : satDeg (Stem.car i) = if i = 0 then 1 else 0 := by
  split
  · subst i
    rw [satDeg_eq_one, car_here]
    exact fun h => (IntK.zero.add_one_le h (by norm_num)).not_gt (by norm_num)
  · exact satDeg_eq_zero.mpr (not_not.mp fun nz => (by assumption : i ≠ 0) (car_hit nz).symm)

theorem tap_on_car [IntegrationTheory] {x y : Sheaf} (t : K) (i)
    (h : ∀ w, Harm w → y w = 0) :
    phaseTap t x y i = 2 * -(kip2 (x (Stem.car i)) (y (Stem.car i))).im := by
  rw [phaseTap_eq, gridZ_eq_single (gridZ_word.mpr (port_car_short i).int)]
  · rw [car_satDeg, car_here]
    simp
  intro w _ ne
  rcases port_words w with a|⟨j, rfl⟩
  · simp [h w a]
  have b : Stem.car j i = 0 := not_not.mp fun nz => ne (congrArg _ (car_hit nz).symm)
  simp [b]

omit [Loom] in
theorem crest.flood [RibbonTheory] {β k : K} (hb : β ≠ 0) (hk : k ≠ 0)
    {p} {d : Chirps} (h : Chirps.Reg p d)
    (e : ∀ j, crest β k (d j) 0 = 0)
    (z : integralZ circleZ (d 0) + integralZ circleZ (d 1) = 0) (j ψ) :
    d j ψ = 0 := by
  have a i t : d i t = integralZ circleZ (d i) := by
    have b : saw (d i) = fun _ => 0 := by
      funext r
      have m : integralZ circleZ (0 : K → K) = 0 := circleZ_const _
      simpa [crest, m, hb, hk] using congrFun (e i) r
    have p := ((h.ribbon i).hasDifZ_saw t).difZ
    rw [b, difZ_const] at p
    exact sub_eq_zero.mp p.symm
  have n := h.flip 0 ψ
  rw [a, a] at n
  change integralZ _ (d 1) = _ at n
  rw [a]
  fin_cases j
  · change integralZ _ (d 0) = 0; linarith
  · change integralZ _ (d 1) = 0; linarith

namespace Seat

/-- Code plus unused directions splits directly. -/
theorem Sound.no_spill {s : Seat} {primary r sat} (h : s.Sound primary r sat)
    {x P a} (e : (s.rows x P).u + (s.excess a).u = 0) : s.excess a = 0 := by
  refine Vars.ext rfl rfl ?_ rfl rfl rfl rfl
  funext i j ψ
  by_cases hi : s.Active i
  · exact across.direct (h.unit hi j ψ) (congrArg (· i j ψ) e)
  · simp [excess, (h.shape.off hi).2.2.1, alongside]

namespace Strand

variable {s : Seat} {primary : Bool} {r sat p} {z} {q} {P}
    (h : s.Strand primary r sat p z q P) (e : s.rows (s.atZ z) P = 0)
    {i : Clr}
include h e

local notation "x" => s.atZ z

variable [PayloadTheory] [WallTheory] [Kinematics] [BowlTheory]

omit [PayloadTheory] in
theorem hush_harm {w} (hw : Harm w) (u : s.board.Pure w) : P w = 0 := by
  by_contra nz
  have ok := h.shot nz
  refine nz ((h.stop.walls.tunedH h.hole ok u).hush (h.tube u) ?_)
  change s.rawAmpH x P w = 0
  funext j ψ
  have z := congrArg (fun a => a.harm w j ψ) e
  simp only [rows, ite_eq_left (And.intro hw u), rawStateH, Bowl.as_std, Vars.zero_harm,
    Pi.zero_apply] at z
  have b := h.staves.harmonics ok u
  have p := (b.freq ψ).1
  have n : s.phase w ≠ 0 := KC.phase_ne_zero _
  simp [p.ne', n] at z
  change s.rawAmpH x P w j ψ = 0
  rw [← qPhys_qStd b.beta.ne_zero p (s.rawAmpH x P w j ψ), z, qPhys_zero]

variable [MoldTheory]

omit [Kinematics] in
theorem pattern (hi : s.Active i) (j ψ) :
    impale (s.amp x i j ψ) (s.rawAmp x P i j ψ) := by
  have a := h.stop.aligned hi j ψ
  have b := h.staves.carriers hi j
  have m := congrArg (fun t => t.m i j ψ) e
  have z := congrArg (fun t => t.u i j ψ) e
  have d : kip2 ((x).u i j ψ) (s.base.u i j ψ) ≠ 0 := by
    rw [← kip2_conj_symm]
    simpa using a.2
  have g : impale ((x).u i j ψ) (s.rawState x P i j ψ) :=
    ⟨_, m, across.parallel a.1 d z⟩
  exact impale.move b.beta.ne_zero (b.freq ψ).1
    (K.sqrt_pos.mpr (h.stop.slice_mass hi j ψ).1).ne' (h.stop.hue hi j ψ) g

variable [IntegrationTheory] [RibbonTheory] [LinChangeTheory]

/-- A pure packet with zero row tests and zero phase taps vanishes. -/
theorem hush
    (u : ∀ w, P w ≠ 0 → s.board.Pure w)
    (t : ∀ i, phaseTap 0 P (s.waves x) i = 0) : P = 0 := by
  have r w (a : Harm w) : P w = 0 :=
    not_not.mp fun nz => nz (h.hush_harm e a (u _ nz))
  funext w
  rcases port_words w with a|⟨i, rfl⟩
  · exact r w a
  by_cases hi : s.Active i
  swap
  · exact h.off hi
  have a := (h.stop.pair_amp hi).cut_mono (h.widen i)
  have c := h.amp hi
  have d := h.stop.walls.tuned h.hole hi
  have k := h.tube (port_car_pure _ i)
  have b : s.β i ≠ 0 := (h.staves.carriers hi 0).beta.ne_zero
  have f : -2 / s.ell^2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ h.stop.ell.ne_zero)
  refine d.hush k ?_
  change s.rawAmp x P i = 0
  funext j ψ
  have n j ψ := ((h.stop.gauge hi j).norm ψ).ne_zero
  refine (h.pattern e hi j ψ).zero (n j ψ) (crest.flood b f (a.glint_reg c) ?_ ?_ j ψ)
  · intro l
    have g : gust ((x).f i l) (s.amp x i l) (s.rawAmp x P i l) = 0 := by
      funext t
      rw [gust, (h.pattern e hi l t).gust (n _ _), mul_zero]
      rfl
    nth_rw 1 [← g]
    exact congrArg (fun v => v.f i l) e
  · have m (u : K → KC) : (integralZ circleZ u).im = _ := map_integralZ circleZ u KC.imₗ
    specialize t i
    rw [phaseTap_skew, tap_on_car _ _ r, h.stop.waves_car, pack, d.kip_sq k a c rfl,
      neg_eq_zero, mul_eq_zero, neg_eq_zero, Fin.sum_univ_two, KC.add_im, m, m] at t
    exact t.resolve_left (by norm_num)

end Strand
end Seat

end

/-!
## Kindling

From the cell equation to a full KT zero up to pin columns.
-/

open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

/-- Pure packet sector. -/
def Carried (C : Canopy) (P : Sheaf) : Prop :=
  ∀ w, ¬C.Pure w → P w = 0

namespace Carried

variable {C : Canopy} {X Y : Sheaf}

theorem pure (h : Carried C X) (w) (nz : X w ≠ 0) : C.Pure w :=
  not_not.mp fun e => nz (h w e)

theorem zero : Carried C 0 := fun _ _ => rfl

theorem add (h : Carried C X) (g : Carried C Y) : Carried C (X + Y) :=
  fun w e => by rw [Pi.add_apply, h w e, g w e, zero_add]

theorem sub (h : Carried C X) (g : Carried C Y) : Carried C (X - Y) :=
  fun w e => by rw [Pi.sub_apply, h w e, g w e, sub_self]

theorem smul (h : Carried C X) (t : K) : Carried C (t • X) :=
  fun w e => by rw [Pi.smul_apply, h w e, smul_zero]

theorem harm (h : ∀ w, Harm w → X w = 0) : Carried C X :=
  fun w u => h w fun i e => u (e ▸ port_car_pure C i)

theorem G [Through] [CellarTheory] [AFTheory] [ChaseTheory]
    {primary ext p} (d : DeckOK C primary p) (r : ext ≤ primary)
    {x : Bud} (h : x.Fits C ext p) (g : Carried C x.X) : Carried C x.G :=
  fun _ u => not_not.mp fun nz => u (Bud.G_pure d.valid r d.tier.2 h.X g.pure
    (((CellarTheory.sky d r).G h).shot nz) nz)

end Carried

namespace Stem
variable {x : Stem} {primary : Bool} {p} (h : x.Ready primary p)

theorem sum_open (e : x.lam = 0) :
    x.σ = ∑ i ∈ Finset.univ.erase (0 : Clr), x.ears i := by
  let a : Clr → K := fun i => if i = 0 then x.lam else 1
  have m : ∑ i, a i * x.ears i = x.σ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1:Clr)),
      Finset.sum_congr rfl (g := fun i => a i * waveMass (x.wave i))
        (fun _ hi => by rw [ears, ite_eq_right (Finset.mem_erase.mp hi).1]),
      ears, ite_eq_left rfl, show a 1 = 1 from ite_eq_right clr_one_ne_zero, one_mul, add_sub_cancel]
  rw [← m, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Clr)),
    show a 0 = _ from (ite_eq_left rfl).trans e, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    rw [show a i = 1 from ite_eq_right (Finset.mem_erase.mp hi).1, one_mul]

theorem rod_clear (g) : Carried x.can (x.rod g) :=
  .harm fun _ hw => x.rod_harm g hw

include h

theorem Ready.normal_pin (e : primary = false) {i} (hi : x.Pin i) : i = 1 := by
  have z := h.deck.valid.basic.one_chamber e _ _ hi.1 h.pin_one.1
  rw [hi.2, h.pin_one.2] at z
  exact Fin.ext (Nat.cast_injective z)

theorem Ready.normal_rod (e : primary = false) (g) :
    x.rod g = ∑ k, g 1 k • x.geoCol 1 k := by
  rw [rod_eq]
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi => ?_
  have z : ¬ x.Pin i := fun a => hi (h.normal_pin e a)
  simp [geoCol, z]

variable [Through] [WardLaw]

theorem Ready.tap_rod (g i) : phaseTap x.lam (x.rod g) x.X i = 0 := by
  have k := WardLaw.tests h (Bool.false_le _)
  rw [rod_eq, phaseTap_bilinear.sum_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [phaseTap_bilinear.sum_left]
  exact Finset.sum_eq_zero fun u _ => by
    rw [phaseTap_bilinear.smul_left, k.geoCol_phase, mul_zero]

theorem Ready.time_rod (e : primary = false) (g) :
    budPair x.lam (x.rod g) (x.X.rTime 0) = g 1 0 := by
  have k := WardLaw.tests h (Bool.false_le _)
  rw [h.normal_rod e, budPair_bilinear.sum_left]
  simp [budPair_bilinear.smul_left,
    k.time h.pin_one, Fin.sum_univ_four]

theorem Ready.dil_rod (e : primary = false) (z : x.can.τ = 0) (g) :
    budPair x.lam (x.rod g) x.X.rDil = g 1 1 := by
  have k := WardLaw.tests h (Bool.false_le _)
  rw [h.normal_rod e, budPair_bilinear.sum_left]
  simp [budPair_bilinear.smul_left,
    k.dil h.pin_one, Fin.sum_univ_four, z]

end Stem

namespace Seat

variable {s : Seat} {primary : Bool} {r sat : ℝ} {z : Vars}
local notation "x" => s.atZ z
local notation "E" => s.ember primary z

theorem ember_active : (E).Active = s.Active := form_active ..
theorem ember_pin : (E).Pin = s.Pin := form_pin ..
theorem ember_pure : (E).can.Pure = s.board.Pure := by cases primary <;> rfl

section

variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable {i : Clr} (h : s.Stop primary r sat r z)
include h

/-- Exact scale of the carrier particle number by the ray formula. -/
theorem Stop.number (hi : s.Active i) :
    0 < (E).number i ∧ ExactPrice (2*(s.venue r sat r).ec i) ((E).number i) := by
  let q := 2*r - 2*(s.venue r sat r).ec i
  let a := s.amp x i
  let P j ψ := (kip2 (a j ψ) (a j ψ)).re
  have n j : 0 < integralZ circleZ (P j) ∧ ExactPrice (-q) (integralZ circleZ (P j)) := by
    have w := (h.gauge hi j).coarse
    refine pos_exact_circle (w.kip2 w).re.lifts ?_
    intro ψ
    have b := congrArg KC.re (h.amplitude_mass hi j ψ)
    rw [KC.smul_re, KC.smul_re, KC.one_re, mul_one] at b
    exact ⟨pos_of_mul_pos_right (by rw [b]; exact (h.slice_mass hi j ψ).1) (h.freq hi j ψ).1.le,
      (h.gauge hi j).norm ψ⟩
  let m := integralZ circleZ (P 0) + integralZ circleZ (P 1)
  have g : 0 < m ∧ ExactPrice (-q) m :=
    pos_exact_of_le (n 0) (le_add_of_nonneg_right (n 1).1.le) ((n 0).2.price.add (n 1).2.price)
  have u : (E).wave i = s.pack x i := h.waves_car i
  have w := h.panorama
  have e := h.walls.tuned w hi
  have l j := cut_widen (h.skin.amp i j) (Venue.pc_mono w.ge i)
  have b (u : K → KC) : (integralZ circleZ u).re = _ := map_integralZ _ _ KC.reₗ
  rw [Stem.number, u, Seat.pack, e.render_kip2 l l, KC.smul_re, Fin.sum_univ_two,
    KC.add_re, b, b]
  refine ⟨mul_pos (by norm_num) (mul_pos (pow_pos h.ell_pos _) g.1), ?_⟩
  change ExactPrice _ (2 * (s.ell^2 * m))
  convert two_exact.mul ((h.ell.pow 2).mul g.2) using 1
  unfold q; push_cast; ring

end

variable [Through]

namespace Hot
variable (h : s.Hot primary r sat z) {i : Clr} {p : ℝ}
include h

theorem top_r : r ≤ auxTop := h.sat_ge.trans h.sat_le

theorem spot : s.Stop primary r sat r z :=
  ⟨h.toSound, le_rfl, h.top_r, h.normal.toVisit⟩

theorem hole (l : r ≤ p) (b : p ≤ auxTop) : s.Opening primary r sat r z p :=
  ⟨l, by linarith [port_top], .inr h.normal⟩

theorem normal_up (l : r ≤ p) : (s.venue r sat p).Normal primary z :=
  { h.normal with toFit := h.normal.toFit.mono l }

theorem spot_up (l : r ≤ p) (b : p ≤ auxTop) : s.Stop primary r sat p z :=
  ⟨h.toSound, l, b, (h.normal_up l).toVisit⟩

theorem excess : s.excess z = 0 := by
  have e := congrArg Vars.u h.eqn
  unfold Seat.eqn at e
  rw [Vars.add_u, Vars.add_u, control] at e
  rw [show (0:Vars).u = 0 from rfl] at e
  exact h.toSound.no_spill (P := s.raw 0 x) («x» := x)
    (by simpa using e)

theorem split :
    s.control (!primary) 0 x = 0 ∧ s.rows x (s.raw 0 x) = 0 := by
  let a := s.control (!primary) 0 x
  have e := h.eqn
  rw [Seat.eqn, h.excess, add_zero] at e
  have b : a = 0 := by
    refine Vars.ext rfl rfl rfl ?_ ?_ ?_ rfl
    · simpa [rows] using congrArg Vars.nu e
    · simpa [rows] using congrArg Vars.b e
    · simpa [rows] using congrArg Vars.geo e
  unfold a at b
  rw [b, add_zero] at e
  exact ⟨b, e⟩

theorem ears : (E).ears = s.base.energy := by
  have e := h.split.1
  rw [control₀ s primary] at e
  exact sub_eq_zero.mp (congrArg Vars.nu e)

theorem b : (E).b = if primary then s.base.b else (E).readB := by
  have e := h.split.1
  rw [control₀ s primary] at e
  cases primary <;> exact sub_eq_zero.mp (congrArg Vars.b e)

theorem knobs (i) : s.heat z i = (s.gain z i / s.ell) • z.geo i := by
  have m : (x).geo = z.geo := by
    change s.base.geo + _ = _
    rw [h.geo, zero_add]
  rw [heat, Seat.knobs, m]
  rfl

theorem idle (hi : ¬s.Pin i) : s.heat z i = 0 := by
  rw [h.knobs, h.normal.geo hi, smul_zero]

end Hot

/-- Record of static geometry at a hot spot. -/
structure Kindling (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) : Prop
    extends s.Hot primary r sat z where
  ledger : s.Ledger primary r sat r z 0
  number {i} : s.Active i → 0 < (s.ember primary z).number i ∧
    ExactPrice (2*(s.venue r sat r).ec i) ((s.ember primary z).number i)

namespace Kindling
variable (h : s.Kindling primary r sat z) {i : Clr}
include h

theorem view : s.View primary r sat r x := h.ledger.view

theorem clear : Carried (E).can (E).X :=
  fun _ u => not_not.mp fun nz => u (ember_pure.symm ▸ h.view.pure nz)

theorem gain_eq (i) : s.gain z i = waveMass ((E).wave i) :=
  congrArg waveMass (h.ledger.wave i).symm

theorem gain_ne (hi : s.Active i) : s.gain z i / s.ell ≠ 0 :=
  div_ne_zero (h.view.mass_pack hi).2.ne_zero h.ell_pos.ne'

theorem silent : s.heat z = 0 ↔ z.geo = 0 := by
  constructor
  · intro e
    funext i
    by_cases hi : s.Pin i
    · have a := congrFun e i
      rw [h.knobs] at a
      exact (smul_eq_zero.mp a).resolve_left (h.gain_ne hi.1)
    · exact h.normal.geo hi
  · intro e
    funext i
    rw [h.knobs, e, Pi.zero_apply, smul_zero]

theorem pins : (E).pins = 0 := by
  funext i
  by_cases hi : (E).Pin i
  swap
  · funext k
    rw [Stem.pins, ite_eq_right hi]
    rfl
  rw [ember_pin] at hi
  have e := h.split.1
  rw [control₀ s primary] at e
  have b : (s.gain z i / s.ell) • (E).pins i = 0 := congrFun (congrArg Vars.geo e) i
  exact (smul_eq_zero.mp b).resolve_left (h.gain_ne hi.1)

theorem buffer : (E).Buffer primary r := h.ledger.buffer (h.hole le_rfl h.top_r)

theorem ready : (E).Ready primary r where
  deck := h.buffer.deck
  fits := h.buffer.fits
  top := h.top_r
  full := (h.view.fits _).mpr ⟨h.top_r, fun _ => h.sat_le⟩
  lam := rfl
  price := h.buffer.price
  mass_pos hi := by rw [ember_active] at hi; rw [← h.gain_eq]; exact (h.view.mass_pack hi).1
  mass := h.buffer.mass
  number_pos hi := (h.number (ember_active ▸ hi)).1
  number_inv {i} hi := ((h.number (ember_active ▸ hi)).2.inv.price).mono (by
    obtain ⟨_, _, g⟩ := h.spot.payload.cwidths i
    linarith [port_top])
  pins := h.pins
  pin_one := h.buffer.pin
  nu hi := by
    rw [ember_active] at hi
    change (s.ell^2)⁻¹ • ((x).nu _) = _
    rw [(h.view.shape.off hi).2.2.2, smul_zero]

theorem gain_approx [GenericTheory] [IntegrationTheory] (i) :
    High 0 (s.gain z i - s.base.energy i) := by
  have d : High 0 z := h.normal.small.mono
    (by change 0 ≤ 10^8 * (auxTop-r); linarith [h.top_r])
  rw [← sub_add_sub_cancel _ ((x).energy i)]
  refine ((h.view.mass_approx i).high (by norm_num)).add ?_
  rw [Vars.energy, Vars.energy, ← Finset.sum_sub_distrib]
  obtain ⟨w, p, d⟩ := d
  refine ⟨w, p, Price.sum ?_⟩
  intro j _
  have l ψ : (x).m i j ψ = s.base.m i j ψ + z.m i j ψ := rfl
  rw [funext l, integralZ_add, add_sub_cancel_left]
  exact price_circleZ (((h.normal.m i).ribbon j).lifts.restrict _) (fun _ _ => d.1 i j _)

variable [BarTheory] [WardLaw]

omit [WardLaw] in
theorem sigma : 0 < (E).σ ∧ ExactPrice 0 (E).σ := h.ledger.sigma

omit [BarTheory] in
theorem ward : (E).Ward := WardLaw.ward h.ledger.air

omit [WardLaw] in
theorem virial (e : primary = false) : (E).virial = 0 := by
  have y := h.split.1
  rw [h.ledger.control] at y
  subst primary
  exact (div_eq_zero_iff.mp (congrArg Vars.b y)).resolve_right h.sigma.2.ne_zero

theorem ordinary (g : (E).G + (E).rod (s.heat z) = 0)
    (e : primary = false) (i) : s.heat z i 0 = 0 ∧ s.heat z i 1 = 0 := by
  by_cases hi : s.Pin i
  swap
  · rw [h.idle hi]
    exact ⟨rfl, rfl⟩
  have ein : (E).Pin i := ember_pin.symm ▸ hi
  rw [h.ready.normal_pin e ein]
  have τ : (E).can.τ = 0 := by cases primary <;> exact h.central e
  have close (X) (k : budPair (E).lam (E).G X = 0) :
      budPair (E).lam ((E).rod (s.heat z)) X = 0 := by
    have a := budPair_bilinear (lam := (E).lam)
    have u := a.add_left (E).G ((E).rod (s.heat z)) X
    rw [g, a.zero_left, k, zero_add] at u
    exact u.symm
  rw [← h.ready.time_rod e (s.heat z), ← h.ready.dil_rod e τ (s.heat z)]
  exact ⟨close _ h.ward.time, close _ (h.ward.dil.trans (h.virial e))⟩

variable [CellarTheory] [FitKit.Core] [AFTheory] [ChaseTheory]
variable [WallTheory] [PayloadTheory] [Kinematics] [BowlTheory] [MoldTheory]
variable [IntegrationTheory] [RibbonTheory] [LinChangeTheory]

theorem raw : s.raw 0 x = 0 := by
  have k := h.ready
  have f := h.hole le_rfl h.top_r
  have d : s.Strand primary r sat r z r (s.raw 0 x) :=
    ⟨h.spot, f, false, Bool.false_le _, h.ledger.raw_fit f⟩
  apply d.hush h.split.2
  · rw [s.form_raw primary, ← ember_pure (primary := primary) (z := z)]
    exact ((Carried.G k.deck (Bool.false_le _) k.fits h.clear).add (Stem.rod_clear _)).pure
  · rw [s.form_raw primary]
    intro i
    change phaseTap (E).lam ((E).G + (E).rod _) (E).X i = 0
    rw [phaseTap_bilinear.add_left, h.ward.phase, k.tap_rod, zero_add]

theorem G : (E).G + (E).rod (s.heat z) = 0 :=
  (s.form_raw primary 0 x).symm.trans h.raw

theorem emberFacts [GenericTheory] : s.Ember primary r z where
  ready := h.ready
  ears := h.ears
  mass := by rw [← h.ears]; exact Stem.sum_open rfl
  G := h.G
  b := h.b
  heat := h.knobs
  gain := h.gain_eq
  gain_approx := h.gain_approx
  idle := h.idle
  ordinary := h.ordinary h.G
  silent := h.silent

end Kindling

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [RibbonTheory] [LinChangeTheory] [IntegrationTheory]
variable [GenericTheory] [KIPTheory] [MomentTheory]

theorem Hot.kindle (h : s.Hot primary r sat z) : s.Kindling primary r sat z :=
  ⟨h, h.spot.ledger (Permit.port_zero ..), h.spot.number⟩

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
