module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Fjord.PortFjord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Speed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixer

/-!
# The unrestricted primary chamber

Reflecting proof. (ADS hcell.) Primary speed gap,
static modes, probe chart and full principal solution theory at
the tuned primary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Fjord

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Primary speed gap

Static chamber speed compared with
its ray limit.
-/

section
open ZoomCalc

open Pack

open scoped ZoomCalc.KGrow

open WGeo Hart Principal
open WGeo.Pose hiding haze

-- Keep helper lemmas in common standing contexts within this construction.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [PoseTheory]

variable [Selection] [Limit] [Theory]

open WStable
open WGeo.Prime (pose stem)
variable [Prime] [Through] [PrimeLaws] [Preset] [PrimeOK]

def level := stem.W pole - stem.b

abbrev windage := speed pose level

def ballast := K.real (book.factor * book.total)

theorem ballast_eq : ∑ i, pose.energy i = ballast := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [ballast, Pattern.total, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [add_comm]
  exact PoseTheory.energy_total pose i

def driftOffset := level - stem.pot pole - ballast / 2

theorem offset : driftOffset ≺ₖ 1 := by
  rw [kstrict_one_iff, ← shadows_zero_iff]
  convert! (PrimeOK.ext.sub PrimeOK.pot).sub
    ((Shadows.real (book.factor * book.total)).div (.ofNat 2) (by norm_num)) using 1
  ring

theorem lead [CLogTheory] (i) :
    windage i = Pale.drift i + (driftOffset -
      pose.energy (flip i)*ticket i - primaryβ * Pose.beta i) := by
  have g (j) : key pose i j = Pale.delay i j - 1/2 := by
    rw [Pale.delay, flatDelay_const, smul_eq_mul, mul_one]
    rfl
  rw [windage, speed, shift, Pale.drift, driftOffset]
  simp_rw [g, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ballast_eq]
  unfold pole
  ring
variable [UniformPair] [CLogTheory] [Pale.Speed]
variable [IntegrationTheory] [GenericTheory] [Glue] [SpineTheory] [SealTheory]

theorem speed_major (i) :
    Shadows (windage (major i)) (book.factor * book.R i * book.wind i) := by
  rw [lead]
  apply trim (Pale.Speed.major i)
  have e : pose.energy (flip (major i)) ≐ₖ K.logSize⁻¹ := energy_minor PrimeLaws.valid i
  kgrow [e, ticket_bound PrimeLaws.valid (major i), spin (major i), offset]

theorem speed_minor (i) :
    Shadows (windage (minor i) / logPlume) (book.factor * book.m i) := by
  rw [lead, add_div]
  apply trim (Pale.Speed.minor i)
  kgrow [energy_bound PrimeLaws.valid (flip (minor i)), ticket_bound PrimeLaws.valid (minor i),
    spin (minor i), large, offset]

theorem clear : ClearBeat windage := by
  rintro ⟨i, _|_⟩
  · exact firm (speed_major i) (Pale.Speed.major_ne _)
  · change windage (minor i) ≐ₖ K.logSize
    kgrow [firm (speed_minor i) (Pale.Speed.minor_pos _).ne', large]

/-! ## Skew estimates -/

theorem short : Loom.L ≲ₖ slip⁻¹ := by
  have g := PoseTheory.loom_short 1
  rw [pow_one] at g
  kgrow [g, Loom.L_pos]

theorem tiny : slip ≺ₖ 1 := by
  kgrow [show KHuge slip⁻¹ from slip_large]

theorem width_major (i) : Pose.f (major i) ≐ₖ 1 := by
  have e : Price (2*(1-a₀)) (Pose.f (major i) - K.real (book.fp i)) := PoseTheory.f_err _
  have g : 0 < book.fp i :=
    div_pos (pow_pos (book_good.ip_pos i) _) (book_good.R_pos i)
  kgrow [g, e]

theorem width_minor (i) : Pose.f (minor i) ≐ₖ slip^2 := by
  have e : Price (2*(1-a₀)) (Pose.f (minor i) - slip^2 * K.real (book.fm i)) := PoseTheory.f_err _
  kgrow [e, slip_price, book_good.fm_pos i]

theorem flag_plus {k} (h : 0 < pose.can.flag k) : ∃ i, clr (major i) = k := by
  obtain ⟨⟨i, _|_⟩, rfl⟩ := (PoseTheory.active pose _).mp h.ne'
  · exact ⟨_, rfl⟩
  · simp [Pose.can, PoseTheory.color_clr] at h
    exact (not_lt_of_ge (Nat.cast_nonneg _) h).elim

theorem flag_minus {k} (h : pose.can.flag k < 0) : ∃ i, clr (minor i) = k := by
  obtain ⟨⟨i, _|_⟩, rfl⟩ := (PoseTheory.active pose _).mp h.ne
  · simp [Pose.can, PoseTheory.color_clr] at h
    exact (not_lt_of_ge (Nat.cast_nonneg _) h).elim
  · exact ⟨_, rfl⟩

theorem radius_firm (i) : beta i ≐ₖ 1 :=
  firm (radius_shadow i) (by
    unfold radius
    split <;> simp [(book_good.R_pos i.1).ne'])

theorem level_bound : level ≲ₖ 1 := tame PrimeOK.ext

section
variable {V : KS2 → K}
local notation "s" => primarySeat pose V

theorem aligned : Aligned s pose := SpineTheory.aligned PrimeLaws.valid V _

theorem light (hv : RawSky V) (e : V pole = level) (ψ) :
    (s).W (KS2.longitude ψ 0) - (s).base.b = level := by
  simpa [primarySeat, spine] using (meridian hv.axial ψ 0).trans e

theorem miss (hv : RawSky V) (e : V pole = level) (i ψ) :
    (s).miss (clr i) ψ =
      (windage i + primaryβ * beta i - level) / logPlume := by
  rw [Seat.miss, aligned.f, sub_add, light hv e]
  change (primaryNu pose V (clr i) / _ + color Pose.beta (clr i) * (primaryβ * 1) - _) / _ = _
  rw [nu_clr PrimeLaws.valid, e, mul_div_cancel_left₀ _ (PoseTheory.f_pos _).ne',
    PoseTheory.color_clr, mul_one, mul_comm]
  rfl

theorem skew_prim (hv : RawSky V) (e : V pole = level) : (s).SkewPrim where
  major h ψ := by
    obtain ⟨i, rfl⟩ := flag_plus h
    rw [miss hv e]
    kgrow [level_bound, spin (major i), large, tame (speed_major i)]
  minor h ψ := by
    obtain ⟨i, rfl⟩ := flag_minus h
    rw [miss hv e]
    have f : windage (minor i) ≐ₖ K.logSize := clear _
    kgrow [level_bound, spin (minor i), large, f]
  length := by kgrow [short, haze_slip_inv]
  ratio h e := by
    obtain ⟨i, rfl⟩ := flag_plus h
    obtain ⟨j, rfl⟩ := flag_minus (e.trans_lt (neg_neg_of_pos h))
    rw [aligned.board]
    simp only [Pose.can, PoseTheory.color_clr]
    kgrow [width_major i, width_minor j, short, tiny, haze_slip_inv, slip_pos]
  radius h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    simpa [primarySeat, spine, PoseTheory.color_clr] using radius_firm i
  time h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    simp only [primarySeat, spine, Pose.can, PoseTheory.color_clr]
    exact firm (time PrimeLaws.valid _) (book_good.T_ne _)
  times h k diff := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    obtain ⟨j, rfl⟩ := (PoseTheory.active pose _).mp k
    simp only [primarySeat, spine, Pose.can, PoseTheory.color_clr]
    exact firm ((time PrimeLaws.valid _).sub (time PrimeLaws.valid _))
      (sub_ne_zero.mpr (book_good.T_inj.ne (mt (flag_room pose ..).mpr diff)))
  field ψ := by rw [light hv e]; kgrow [level_bound, large, (show logPlume = -(s).ell.log from rfl)]

variable [ArcTheory] [ElemTheory] [KGeom] [KSphCalc]

theorem skew (hv : RawSky V) (e : V pole = level) : (s).Skew true (1-a₀) := by
  have g := sturdy_primary PrimeLaws.valid hv
  refine ⟨by simp, fun _ => skew_prim hv e, ?_, ?_, g.b, g.edge.price, ?_⟩
  · intro k _ ψ
    by_cases h : k ∈ Set.range clr
    · obtain ⟨i, rfl⟩ := h
      rw [aligned.m]
      kgrow [energy_bound PrimeLaws.valid i]
    · simp [primarySeat, spine, ears, PoseTheory.color_off _ _ h]
      exact .zero
  · intro k
    simp [primarySeat, spine, axisZ, Pi.single_apply, weaveScale, primaryβ]
    split <;> kgrow []
  · intro ψ δ z _ hz
    simp only [primarySeat, spine, sub_sub_sub_cancel_right]
    rw [meridian hv.axial (ψ+δ), meridian hv.axial ψ]
    exact (edge_price hv.even.reg hv.grad hz (by norm_num)).mono (by norm_num)

end

/-- Primary pilot chamber. -/
abbrev company := troupe (some pose)
abbrev berth := camp (some pose) pose windage

theorem berth_standard : berth.Standard := standard _ PrimeLaws.valid clear

/-!
## The primary probe chart

Separation of the
primary frequency-width table.
-/

set_option backward.isDefEq.respectTransparency.types false in
theorem chamber_energy (c : Chamber) : berth.chamberEnergy c = Pose.mass c := by
  classical
  rw [Camp.chamberEnergy, Finset.sum_filter, sum_live]
  simp only [room, M, line]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp only [↓reduceIte, Fintype.sum_bool]
    rw [← PoseTheory.energy_total pose]
    ring!
  · intro i _ hi
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right hi
  · simp

abbrev pipe := berth.reed

theorem scale_large : 10^50 ≤ pipe.M :=
  (pow_le_pow_right₀ (by norm_num) (by decide : 50 ≤ 1000)).trans Theory.laws.size

theorem scale_M : 0 < pipe.M ∧ pipe.M ≐ₖ 1 := by
  obtain ⟨m, h⟩ : ∃ m : ℝ, pipe.M = K.real m := Theory.laws.size_std
  kgrow [h, scale_large]

theorem state_pipe (i) : pipe.u (clr i) = UniformPair.u i :=
  state berth_standard i 0

private theorem real_bound {x : KC} (h : x.im = 0) : x.abs ≤ Cart.size x := by
  have e : x = KC.ofK x.re := by ext <;> simp [h]
  have g : x.abs = |x.re| := by nth_rw 1 [e]; exact KC.abs_ofK _
  rw [g]
  exact (Cart.size_le_iff.mp (le_refl (Cart.size x))).2 false

theorem size_bound (i y) :
    (1 + Cart.size y)^10 * (pipe.u (clr i) y).abs ≤ pipe.M := by
  have s := berth_standard
  have h : (pipe.u (clr i) y).im = 0 := by rw [state_pipe]; exact UniformPair.real ..
  apply (mul_le_mul_of_nonneg_left (real_bound h) (by positivity)).trans
  exact Theory.laws.size_branch (s.allowed (company.room (clr i))) (plays (some pose) i).pres 0 y

theorem factor (i k) : pipe.factor (clr i) k ≐ₖ 1 := by
  change berth.reed.factor _ _ ≐ₖ _
  simp only [Camp.reed, room, chamber_energy]
  have r : (troupe (some pose)).R i.1 ≐ₖ 1 := radius_firm (major i.1)
  fin_cases k <;> simp <;> kgrow [weight i.1, r]

theorem width (i) :
    pipe.D (clr i) = K.sqrt (Pose.R i.1 * Pose.f i) := by
  change berth.D (clr i) 0 = _
  rw [Camp.D, line, freq]; rfl

theorem sizes (i) :
    pipe.D (clr (major i)) ≐ₖ 1 ∧ pipe.D (clr (minor i)) ≐ₖ slip := by
  rw [width, width]
  have g : Pose.R i ≐ₖ 1 := radius_firm (major i)
  have h : 0 < Pose.R i := (Shadows.real _).pos (book_good.R_pos i)
  change K.sqrt (Pose.R i * _) ≐ₖ _ ∧ K.sqrt (Pose.R i * _) ≐ₖ _
  kgrow [g, h, width_major i, width_minor i, PoseTheory.f_pos (major i),
    PoseTheory.f_pos (minor i), slip_pos]

def table := color (fun i => if i.2 then 0 else K.sqrt slip)

theorem table_soft (i) : table (clr i) ≲ₖ[haze] 1 := by
  rw [table, PoseTheory.color_clr]
  split
  · exact .zero
  · kgrow [tiny]

theorem same (i) : |table (clr i) / pipe.D (clr i)| ≤ (pipe.M^20)⁻¹ := by
  rw [table, PoseTheory.color_clr]
  rcases i with ⟨i, _|_⟩
  · change |K.sqrt slip / pipe.D (clr (major i))| ≤ _
    kgrow [(sizes i).1, tiny, scale_M]
  · change |0 / _| ≤ _
    kgrow [scale_M]

theorem order (i) : clr (major i) < clr (minor i) := by
  apply Fin.lt_def.mpr
  rw [PoseTheory.clr_val, PoseTheory.clr_val]
  simp [major, minor]

theorem pair {i j} (hi : pose.can.Active i) (hj : pose.can.Active j)
    (e : |pose.can.flag i| = |pose.can.flag j|) (h : i < j) :
    ∃ c, i = clr (major c) ∧ j = clr (minor c) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (PoseTheory.active pose _).mp hi
  obtain ⟨⟨j, b⟩, rfl⟩ := (PoseTheory.active pose _).mp hj
  obtain rfl : i = j := (flag_room ..).mp e
  cases a <;> cases b
  · exact (lt_irrefl _ h).elim
  · exact ⟨_, rfl, rfl⟩
  · exact (not_lt_of_ge (order i).le h).elim
  · exact (lt_irrefl _ h).elim

theorem spaced_pose : pipe.Spaced pose.can table where
  large := scale_large
  limited := scale_M.2.1
  freq h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    have e : pipe.freq (clr i) = Pose.f i := freq _ pose windage _ 0
    rw [e]; kgrow [PoseTheory.f_price i]
  factor h k := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h.1
    exact factor _ _
  band h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    rw [state_pipe]
    exact (UniformPair.tame i).band
  unit h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    rw [state_pipe]
    exact UniformPair.unit i
  bound h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    exact size_bound _
  soft h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    exact table_soft i
  slow hi hj e h := by
    rcases h.eq_or_lt with rfl | g
    · obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp hi
      exact same i
    obtain ⟨i, rfl, rfl⟩ := pair hi hj e g
    rw [table, PoseTheory.color_clr]
    change |0 / _| ≤ _
    kgrow [scale_M]
  fast hi hj e g := by
    obtain ⟨i, rfl, rfl⟩ := pair hj hi e.symm g
    rw [table, PoseTheory.color_clr]
    change _ ≤ |K.sqrt slip / _|
    kgrow [(sizes i).2, scale_M, tiny, slip_pos]
  few h := by
    obtain ⟨i, rfl⟩ := (PoseTheory.active pose _).mp h
    refine le_trans (Set.ncard_le_ncard (t := {clr (major i.1), clr (minor i.1)}) ?_) ?_
    · intro j e
      change |pose.can.flag (clr i)| = |pose.can.flag j| at e
      have g : pose.can.flag j ≠ 0 := abs_ne_zero.mp (e ▸ abs_ne_zero.mpr h)
      obtain ⟨⟨c, b⟩, rfl⟩ := (PoseTheory.active pose _).mp g
      obtain rfl : c = i.1 := (flag_room ..).mp e.symm
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp [Set.ncard_pair (order i.1).ne]

/-!
## The primary static test and chamber certificate

Barrage of centered modes
on majority lines.
-/

open Mixer WStable.HorizontalTest

def board : Faders book.n where
  coeff i j := (2 / windage (major i)) * pose.energy (major j)
  angle i j := company.angle (major i) (major j)

-- Root phase without choosing lifts of angles.

private theorem receive {a r t s : K} {R T : ℝ} (r' : Shadows r R) (t' : Shadows t T)
    (nz : R^2 + T^2 ≠ 0) (hs : s^2 = r^2+t^2)
    (c : K.cos (a/2) * s = r) (d : K.sin (a/2) * s = t) :
    Shadows (KC.phase (-a)) (center T R) := by
  have h := ((r'.pow 2).add (t'.pow 2)).ofK
  have p :
      KC.phase (-(a/2)) * KC.ofK s = KC.ofK r - KC.I * KC.ofK t := by
    ext <;> simp [c, d]
  have e : KC.phase (-a) * KC.ofK (r^2+t^2) = (KC.ofK r - KC.I * KC.ofK t)^2 := by
    rw [← hs, ← p, mul_pow, KC.ofK_pow, sq (KC.phase _), ← KC.phase_add]
    ring_nf
  have hn := Complex.ofReal_ne_zero.mpr nz
  rw [(eq_div_iff (h.ne_zero hn)).mpr e]
  exact ((r'.ofK.sub (Shadows.I.mul t'.ofK)).pow 2).div h hn

variable [Horizontal] [BookHorizontal] [HorizontalTheory]

theorem wind_ok (i) : book.R i * book.wind i ≠ 0 := by
  have g := Pale.Speed.major_ne i
  rw [mul_assoc] at g
  exact right_ne_zero_of_mul g

theorem calibrated : board.Calibrated book.toPattern where
  wind := wind_ok
  clear := HorizontalTheory.static _ (BookHorizontal.ok _)
  coeff i j := by
    have n : book.factor ≠ 0 := left_ne_zero_of_mul (mass_ne i)
    have e : 2 / (book.factor * book.R i * book.wind i) * (book.factor * book.m j)
        = 2 * book.m j / (book.R i * book.wind i) := by
      rw [mul_assoc]
      field_simp [wind_ok]
    rw [← e]
    exact ((Shadows.ofNat _).div (speed_major i) (Pale.Speed.major_ne i)).mul
      (energy_major PrimeLaws.valid j)
  angle i j := by
    obtain ⟨_, c, d⟩ := CLogTheory.root_spec (poseBowl pose (major i)) (poseBowl pose (major j))
    refine receive ((radius_shadow (major i)).add (radius_shadow (major j)))
      ((time PrimeLaws.valid i).sub (time PrimeLaws.valid j)) ?_ (span_sq ..) c d
    have h : 0 < radius (major i) + radius (major j) :=
      add_pos (book_good.R_pos _) (book_good.R_pos _)
    positivity

/-! ## Reindexing the mode construction -/

abbrev solo (i : Chamber) := clr (major i)

open Classical

theorem solo_major (i) : solo i ∈ company.major := by
  refine Finset.mem_filter.mpr ⟨(company.mem_live _).mpr
    ⟨plays _ _, PoseTheory.clr_ne_zero _⟩, rfl, ?_⟩
  rw [line]; rfl

theorem major_solo {k} (hk : k ∈ company.major) : ∃ i, solo i = k := by
  obtain ⟨l, _, b⟩ := Finset.mem_filter.mp hk
  obtain ⟨⟨i, c⟩, rfl⟩ := (play ..).mp ((company.mem_live _).mp l).play
  rw [line] at b
  change c = false at b
  exact ⟨i, by rw [b]; rfl⟩

theorem sum_major (f : Clr → K) : ∑ k ∈ company.major, f k = ∑ i, f (solo i) := by
  symm
  refine Finset.sum_bij (fun i _ => solo i) (fun i _ => solo_major i)
    (fun _ _ _ _ e => congrArg Prod.fst (PoseTheory.clr_injective e)) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨i, rfl⟩ := major_solo hk
  exact ⟨_, Finset.mem_univ _, rfl⟩

def mixdown (x : Soloist) : Faders.Track book.n :=
  fun i => x (solo i)

def tape (g : Faders.Patch book.n) : Record :=
  fun k l => g (company.room k) (company.room l)

set_option backward.isDefEq.respectTransparency.types false in
theorem mix_bass (x : Soloist) : mixdown (berth.bass x) = board.drive (mixdown x) := by
  funext i ψ
  rw [mixdown, Camp.bass, ite_eq_left (solo_major i), sum_major, Faders.drive,
    Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M, line, line, Pi.smul_apply, smul_eq_mul, Troupe.buzz,
    ite_eq_left (show company.noise = true from rfl), ite_eq_right ?_]
  · have h : berth.star (solo i) = windage (major i) := by
      change windage (company.line _) = _
      rw [line]
    rw [h, show ∀ a : K, 2 * (a/2) = a from fun _ => by ring, ← mul_assoc]
    rfl
  · intro e
    exact Bool.false_ne_true (congrArg Prod.snd e)

theorem mix_play (g : Faders.Patch book.n) (x : Soloist) :
    mixdown (berth.playBack (tape g) x) = board.reverse g (mixdown x) := by
  rw [Faders.reverse, ← mix_bass]
  suffices h : mixdown (company.reprise (tape g) x) = Faders.foldback g (mixdown x) by
    rw [← h]; rfl
  funext i ψ
  rw [mixdown, Troupe.reprise, ite_eq_left (solo_major i), sum_major, Faders.foldback,
    Finset.sum_apply]
  simp only [tape, solo, room]
  rfl

private theorem mix_add (x y) : mixdown (x+y) = mixdown x + mixdown y := rfl

private theorem mix_eq {x y : Soloist} (e : mixdown x = mixdown y)
    (h : ∀ k, k ∉ company.major → x k = y k) : x = y := by
  funext k
  by_cases a : k ∈ company.major
  · obtain ⟨i, rfl⟩ := major_solo a
    exact congrFun e i
  · exact h k a

variable [FourierTheory]

theorem static : ∃ r, berth.RegularStatic r := by
  obtain ⟨g, k, h⟩ := board.patch calibrated.standard
  refine ⟨tape g, fun _ _ => ⟨(k ..).1, fun _ => ((k ..).2 _).up⟩,
    fun hx => mix_eq ?_ ?_, fun hx => mix_eq ?_ ?_⟩
  · rw [mix_play, mix_add, mix_bass]
    exact (h _ (fun i => hx _ (solo_major i))).1
  · intro k hk
    simp [Camp.playBack, Camp.bass, Troupe.reprise, hk]
  · rw [mix_add, mix_bass, mix_play]
    exact (h _ (fun i => hx _ (solo_major i))).2
  · intro k hk
    simp [Camp.playBack, Camp.bass, Troupe.reprise, hk]

variable [ArcTheory] [ElemTheory] [KGeom] [KSphCalc]

/-- Leading solution theory with full station inverse at the actual primary. -/
theorem majorProvider : MajorClear where
  major := by
    intro V v e
    have h : berth.Seal (primarySeat pose V) :=
      certify PrimeLaws.valid v clear (fun _ => rfl)
        (fun _ => (congrArg (speed pose) e).symm) (fun _ => static)
    refine ⟨SealTheory.head h, ?_, skew v e, pipe, table, ?_, SealTheory.notes h rfl⟩
    · intro P R _ U
      refine SealTheory.joint (fun _ _ => h)
        (seat_joint (fun _ _ => ⟨PrimeLaws.valid, v⟩) (.const _) ?_)
        (fun _ => camp_joint _ clear (fun _ => PrimeLaws.valid) (.const _)) (fun _ _ _ _ _ => rfl)
      exact LiftsOn.id.snd.post (by simpa using v.even.reg.lifts)
    · rw [aligned.board]; exact spaced_pose

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Fjord.majorProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Fjord
