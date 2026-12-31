module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Receipt

/-!
# Agreement between chamber and principal equations

Here we show exact equality, not just asymptotic equivalence. Key points:
the oscillator interaction is the charge involving `send`; helicity
returns allow the zero-mean splitting of the classical delay after
summing both helicities of each source. Detuning cancels the common
speed of each ruling also in the harmonic block (via frequency blend).
Finally one has to reconcile the pulse convention with the cadence
modulo constants, allowing for primary static data.

Then linearize by probing with test arcs. See `Entry.bridge`,
`Probe.jac`, `makesOpera`.

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common theory context throughout the implementation.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
namespace Stagecraft
open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
variable {T : Troupe}

variable {p : Camp T} {s : Seat} {z : Vars} {l : K} {i : Clr}
variable {d : Run T}

/-! ## Vanishing at the camp center -/

theorem across_zero (u : Orbital) : across u 0 = 0 := by
  simp [across, alongside]

theorem across_with (u v : Orbital) (h : kip2 u u = 1) (c : K) :
    across u (c • u + v) = across u v := by
  rw [across, alongside, kip2_add_right, kip2_real_right, h, add_smul,
    smul_assoc, one_smul, add_sub_add_left_eq_sub]
  rfl

theorem cap_zero (u : Orbital) :
    let v := across u 0; v + K.sqrt (1 - (kip2 v v).re) • u = u := by
  simp [across_zero]

theorem atZ_zero (s : Seat) : s.atZ 0 = s.base := by
  unfold Seat.atZ
  rw [add_zero]
  apply Vars.ext
  all_goals try rfl
  exact funext fun i => funext fun j => funext fun ψ => cap_zero _

namespace Center
variable (p)

theorem load : p.load 0 = p.mm := add_zero _
theorem note : p.note 0 = p.ff := add_zero _
theorem wave : p.wave 0 = p.uu :=
  funext fun _ => funext fun _ => funext fun _ => cap_zero _

theorem spanD (i j) : p.spanD 0 i j = p.D i := by unfold Camp.spanD; rw [note]; rfl
theorem spanW : p.spanW 0 = p.ww := by unfold Camp.spanW; rw [note]; rfl
theorem sky (d) : p.sky 0 0 d = p.field d := by
  funext r a ψ v
  rw [Camp.sky, zero_smul, add_zero, Camp.cloud, spanW, load, wave]
  rfl

theorem call (d i j ψ) : p.call 0 0 d i j ψ = p.wall d i ψ (p.u i ψ) := by
  rw [Camp.call, sky, spanW, wave]; rfl

theorem invoice (d i j ψ) : p.invoice 0 0 d i j ψ = p.expect d i ψ := by
  rw [Camp.invoice, call, wave]; rfl

theorem poke (i j ψ) : p.poke 0 i j ψ = 0 := T.press_zero ..
theorem poise (i j ψ) : p.poise 0 i j ψ = 0 := by simp [Camp.poise, poke]
theorem bump (i j ψ) : p.bumpAt 0 0 i j ψ = p.bump i ψ := by
  rw [Camp.bumpAt, invoice, poise, sub_zero]; rfl

theorem noise (r ψ) : p.noiseDelta 0 0 r ψ = 0 := by
  simp [Camp.noiseDelta, Camp.chorus, p.classic_zero]

theorem raise (i j ψ) : p.raise 0 0 i j ψ = 0 := by
  rw [Camp.raise, noise, invoice, zero_add, Camp.cost, sub_self]

theorem discord (i j ψ) : p.discord 0 i j ψ = 0 := by simp [Camp.discord]
theorem error (i j ψ) : p.errorNu 0 i j ψ = 0 := by rw [Camp.errorNu, discord, zero_div]
theorem fee (i j ψ) : p.fee 0 0 i j ψ = 0 := by simp [Camp.fee, raise, poise, error]

theorem pulse (i j) : p.pulse 0 0 i j = 0 := by
  funext ψ; simp [Camp.pulse, bump, error]

theorem elevation : p.elevation 0 = 0 := by
  simp [Camp.elevation, audience, crowd, raise]
  exact .inr (integralZ_zero _)

variable {p} (a : p.Standard)
include a

theorem transverse (hi : T.Play i) (j ψ) :
    p.call 0 0 [] i j ψ = p.cost i ψ • p.wave 0 i j ψ := by
  rw [call, wave]; exact a.eigen hi ψ

theorem station (hi : T.Play i) (j ψ) : p.station 0 0 i j ψ = 0 := by
  simp [Camp.station, transverse a hi, poke, across_zero, Camp.parallel, alongside]

theorem moment (hi : T.Play i) (k) : p.moment 0 i k = 0 := by
  simp [Camp.moment, wave, Camp.uu, a.dial_ground hi]

theorem zero : d.reply p 0 0 = 0 := by
  apply Vars.ext
  · funext i j ψ
    rw [Run.m_reply, Troupe.mask]
    split; exact fee ..; rfl
  · funext i j
    rw [Run.f_reply, Troupe.mask]
    split
    · beta_reduce; rw [pulse, nc_zero]; rfl
    · rfl
  · funext i j ψ
    rw [Run.u_reply, Troupe.mask]
    split
    · next hi => exact station a hi j ψ
    · rfl
  · funext i
    simp [Run.nu_reply, Troupe.mask, Vars.energy]
    exact fun _ => integralZ_zero _
  · simp [Run.reply, Camp.opera, Troupe.script, elevation]
  · funext i k
    rw [Run.geo_reply]; split
    · next hi => exact moment a hi.live.play k
    · rfl
  · exact funext fun _ => harm_off rfl
end Center

/-! ## Set pieces -/

/-- What is needed of the current fields for the net-rate calculation. -/
structure SetPiece (p : Camp T) (s : Seat) (z : Vars) : Prop extends p.Layout s where
  geo : s.base.geo = 0
  unit {i : Clr} : T.Play i → ∀ j ψ, kip2 (p.wave z i j ψ) (p.wave z i j ψ) = 1
  pos {i : Clr} : T.Play i → ∀ j ψ, 0 < p.load z i j ψ
  ret {i : Clr} : T.Play i → Returns (p.load z i)
  lace {i : Clr} : T.Play i → ∀ j, PeriodicAngle (p.load z i j) ∧ Lifts (p.load z i j)
  off {i : Clr} : T.Play i → T.noise = false → ∀ j ψ, p.load z i j ψ = p.load z i j 0

theorem Entry.piece (e : Entry d p s l z) : SetPiece p s z where
  toLayout := e.accord.toLayout
  geo := e.accord.sturdy.geo
  unit := e.unit
  pos := e.load_pos
  ret := e.load d.pi
  lace := e.load_reg
  off hi n j ψ := by
    have g x := e.load (.inr (d.mode.quiet n)) (x := x) hi j.rev 0
    simp only [Fin.rev_rev, zero_add] at g
    rw [g ψ, g 0]

namespace SetPiece

theorem center (a : p.Layout s) (b : T.noise = false → T.primary = true)
    (g : s.base.geo = 0) : SetPiece p s 0 where
  toLayout := a
  geo := g
  unit hi _ ψ := by rw [Center.wave]; exact a.std.unit hi ψ
  pos hi _ ψ := by rw [Center.load]; exact a.std.m_pos hi ψ
  ret hi := by rw [Center.load]; exact a.std.mm_ret hi
  lace hi _ := by
    rw [Center.load]
    have h := a.std.shade.m_gem hi
    exact ⟨h.per 0, h.left 0⟩
  off hi n _ ψ := by
    have h := a.std.m_free (x := ψ) (.inr (b n)) hi 0
    rw [zero_add] at h
    rw [Center.load]; exact h

variable (a : SetPiece p s z)
include a

theorem geo_at : (s.atZ z).geo = z.geo := by
  change s.base.geo + z.geo = _; rw [a.geo, zero_add]

/-- Bowl on a given carrier line (also used as a harmonic target). -/
abbrev bowl (s : Seat) (i : Clr) (f : K → K) : Bowl := ⟨s.τ i, s.β i, f⟩

section Slot
variable (hi : T.Play i)
include hi

theorem load (j) : (s.atZ z).m i j = p.load z i j :=
  congrArg (· + z.m i j) (a.m hi j)

theorem note (j) : (s.atZ z).f i j = p.note z i j :=
  congrArg (· + z.f i j) (a.f hi j)

theorem wave (j) : (s.atZ z).u i j = p.wave z i j := by
  unfold Seat.atZ; dsimp only
  rw [a.u hi j]
  rfl

theorem table (j) : s.bowl (s.atZ z) i j = bowl s i (p.note z i j) :=
  congrArg _ (a.note hi j)

theorem radius : |s.β i| = T.R (T.room i) := by
  rw [a.beta hi, abs_mul, abs_of_pos (a.std.Rpos _),
    show |T.σ i| = 1 by rw [T.σ_role, Species.σ]; split <;> simp, one_mul]

theorem bowl_sign (f) : (bowl s i f).sign = T.sign (T.line i) := by
  change s.β i / |s.β i| = T.σ i
  rw [a.radius hi, a.beta hi, mul_div_cancel_right₀ _ (a.std.Rpos _).ne']

theorem width (f ψ) : (bowl s i f).width ψ = T.width (T.line i) (f ψ) := by
  change |s.β i| / K.sqrt (|s.β i| * f ψ) = _
  rw [a.radius hi]; rfl

theorem span (j) : (s.bowl (s.atZ z) i j).width = p.spanW z i j := by
  rw [a.table hi]; exact funext fun ψ => a.width hi _ ψ

theorem mark (j ψ) :
    s.pinMark (s.atZ z) i j ψ = T.dial i (p.spanD z i j ψ) ψ := by
  unfold Menu.pinMark
  rw [a.table hi]
  dsimp only
  rw [a.bowl_sign hi, Bowl.D]
  dsimp only [bowl]
  rw [a.radius hi]; rfl

theorem force (j ψ) :
    s.pinForce (s.atZ z) i j ψ (p.wave z i j ψ) = p.poke z i j ψ := by
  rw [Menu.pinForce, a.mark hi, a.geo_at]; rfl

theorem moment (k) :
    s.pinnedMoment (s.atZ z) i k = p.moment z i k := by
  simp only [Menu.pinnedMoment, Camp.moment, a.load hi, a.wave hi, a.mark hi]

theorem bright (j) :
    (s.atZ z).bright i j =
      fun ψ => K.sqrt (p.load z i j ψ) • p.wave z i j ψ := by
  unfold Vars.bright
  rw [a.load hi, a.wave hi]

theorem stdM (j) :
    Mem.stdM ((s.atZ z).bright i j) ((s.atZ z).bright i j) =
      fun ψ => KC.ofK (p.load z i j ψ) := by
  funext ψ
  rw [Mem.stdM, a.bright hi]
  rw [kip2_real_left, kip2_real_right, a.unit hi, smul_smul, ← sq,
    K.sq_sqrt (a.pos hi j ψ).le, KC.smul_def, mul_one]
end Slot
end SetPiece

/-! ## Aggregation -/

section
variable {A : Type} [AddCommGroup A] [Module K A]

theorem weighted (a : p.Layout s) (l : K) (F : Clr → A) :
    (∑ i ∈ Finset.univ.filter s.Active, carWeight l i • F i) =
      ∑ i ∈ T.live, F i + l • ∑ i ∈ T.added, F i := by
  have sub : T.live ⊆ T.plays := fun i h => (T.mem_plays i).mpr (play_live h)
  rw [show Finset.univ.filter s.Active = T.plays by ext; simp [a.play],
    ← Finset.sum_sdiff sub, add_comm, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [carWeight, ite_eq_right ((T.mem_live i).mp hi).ne, one_smul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨g, h⟩ := Finset.mem_sdiff.mp hi
    rw [carWeight, ite_eq_left (show i = 0 from not_not.mp
      fun n => h ((T.mem_live i).mpr ⟨(T.mem_plays i).mp g, n⟩))]
end

theorem chorus_add (p : Camp T) (S) (m n : Chorus) (r ψ) :
    p.chorus S (m + n) r ψ = p.chorus S m r ψ + p.chorus S n r ψ := by
  simp only [Camp.chorus, Pi.add_apply, p.classic_add, Finset.sum_add_distrib]

namespace SetPiece

variable (a : SetPiece p s z) (hi : T.Play i)
variable (f : K → K) (ψ : K) (u : Orbital)

private def hit (s : Seat) (z : Vars) (D : List TrapD) (b : Bowl) (ψ : K) (u : Orbital)
    (k : Clr) (j : Fin 2) : Orbital :=
  let c := s.bowl (s.atZ z) k j
  let v := (s.atZ z).bright k j
  if b.Opp c then bowlTrap D b c v v ψ u else 0

include a hi

private theorem cloud (S) (src : ∀ k ∈ S, T.Play k) (D) :
    (∑ k ∈ S, ∑ j, hit s z D (bowl s i f) ψ u k j) =
      p.cloud z S D (T.line i) (T.width (T.line i) (f ψ)) ψ u := by
  rw [Camp.cloud, Troupe.massOp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold hit; dsimp only
  have g := src k hk
  simp only [show ((bowl s i f).Opp (s.bowl (s.atZ z) k j)) = _ from propext (a.opp hi g)]
  split
  · rw [a.bright g, sqrt_send, a.bowl_sign hi, a.width hi, a.span g]
    exact fun φ => (a.pos g j φ).le
  · rfl

private theorem sky (l D) :
    (∑ k ∈ Finset.univ.filter s.Active, carWeight l k • ∑ j, hit s z D (bowl s i f) ψ u k j)
      = p.sky l z D (T.line i) (T.width (T.line i) (f ψ)) ψ u := by
  rw [weighted a.toLayout,
    a.cloud hi _ _ _ _ (fun _ => play_live), a.cloud hi _ _ _ _ (fun _ => play_added)]
  rfl

theorem giftD (l) :
    s.giftD l (s.atZ z) (bowl s i f) ψ u =
      (2 : K)⁻¹ • p.sky l z [.s] (T.line i) (T.width (T.line i) (f ψ)) ψ u := by
  rw [← a.sky hi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum, smul_comm _ (carWeight l k), Finset.smul_sum (r := (2 : K)⁻¹)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  unfold dNetRate hit; dsimp only
  split; rfl; rw [smul_zero]

variable {k : Clr}

omit a hi in
private theorem part (j v) :
    classicalPart s.ell (bowl s i f) (s.bowl (s.atZ z) k j) v =
      classicalPart s.ell (Camp.front s i) (Camp.front s k) v :=
  rfl

omit hi in
private theorem source (hk : T.Play k) (j) :
    netRate s.ell (bowl s i f) (s.bowl (s.atZ z) k j)
      ((s.atZ z).bright k j) ((s.atZ z).bright k j) ψ u =
      classicalPart s.ell (Camp.front s i) (Camp.front s k) (p.load z k j) ψ • u -
        hit s z [] (bowl s i f) ψ u k j := by
  rw [net_formula, a.stdM hk, ← classical_net, part]
  rw [show ∀ x, KC.ofK x • u = x • u from fun x => funext fun y => (KC.smul_def ..).symm]
  unfold onOpp hit
  dsimp only
  split
  · rw [neg_one_smul, sub_eq_add_neg]
  · rw [zero_smul, add_zero, sub_zero]

private theorem source_sum (hk : T.Play k) :
    (∑ j, netRate s.ell (bowl s i f) (s.bowl (s.atZ z) k j)
      ((s.atZ z).bright k j) ((s.atZ z).bright k j) ψ u) =
      (∑ j, p.classic (T.line i) (T.line k) (p.load z k j) ψ) • u -
        ∑ j, hit s z [] (bowl s i f) ψ u k j := by
  simp only [a.source (i := i) f ψ u hk, Finset.sum_sub_distrib, ← Finset.sum_smul]
  congr 1
  have L := a.lace hk
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← classical_add, ← Pi.add_apply, ← p.classic_add]
  rw [p.classic_eq _ _ (f := p.load z k 0 + p.load z k 1) (a.opp hi hk)
    (a.key hi hk) (a.phase hi hk)
    ((L 0).1.add (L 1).1) ((L 0).2.add (L 1).2)]
  · intro φ; simpa only [Fin.sum_univ_two, Pi.add_apply] using (a.ret hk).total φ
  · intro n φ; exact congrArg₂ (· + ·) (a.off hk n 0 φ) (a.off hk n 1 φ)

theorem gift (l) :
    s.gift l (s.atZ z) (bowl s i f) ψ u =
      (p.chorus T.live p.mm (T.line i) ψ + p.noiseDelta l z (T.line i) ψ) • u -
        p.sky l z [] (T.line i) (T.width (T.line i) (f ψ)) ψ u := by
  have b := weighted a.toLayout l
    (fun k => ∑ j, p.classic (T.line i) (T.line k) (p.load z k j) ψ)
  rw [smul_eq_mul l] at b
  rw [← a.sky hi, Camp.noiseDelta, ← add_assoc, ← chorus_add, ← Camp.load]
  unfold Camp.chorus
  rw [← b, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k g => ?_
  rw [← Finset.smul_sum, a.source_sum hi _ _ _ ((a.play k).mp (Finset.mem_filter.mp g).2),
    smul_sub, smul_assoc]

theorem carrier (j l) :
    s.gift l (s.atZ z) (s.bowl (s.atZ z) i j) ψ (p.wave z i j ψ) =
      (p.chorus T.live p.mm (T.line i) ψ + p.noiseDelta l z (T.line i) ψ) • p.wave z i j ψ -
        p.call l z [] i j ψ := by
  rw [a.table hi, a.gift hi]; rfl

theorem offer (j l) :
    s.offer l (s.atZ z) i j ψ = p.income s i j ψ + p.raise l z i j ψ := by
  simp only [Menu.offer, a.wave hi, a.carrier hi, kip2_sub_right, kip2_real_right, a.unit hi,
    KC.sub_re, KC.smul_re, KC.one_re, mul_one, Camp.income, Camp.raise, Camp.invoice]
  abel

theorem toll (j l) :
    s.toll l (s.atZ z) i j ψ =
      p.gain s i ψ + (p.raise l z i j ψ + p.poise z i j ψ - z.b) := by
  simp only [Menu.toll, a.offer hi, a.wave hi, a.force hi, Camp.gain, Camp.poise,
    Camp.income, show (s.atZ z).b = s.base.b + z.b from rfl]
  abel

theorem tollD (j l) :
    s.tollD l (s.atZ z) i j ψ = p.bumpAt l z i j ψ := by
  simp only [Menu.tollD, a.wave hi, a.force hi, a.table hi, a.giftD hi, kip2_real_right, KC.smul_re]
  rw [Camp.bumpAt, sub_div, ← div_eq_inv_mul]; rfl

theorem transverse (j l) :
    s.transverseForce l (s.atZ z) i j ψ =
      across (p.wave z i j ψ)
        (p.poke z i j ψ - (p.call l z [] i j ψ - p.cost i ψ • p.wave z i j ψ)) := by
  simp only [Menu.transverseForce, a.wave hi, a.force hi, a.carrier hi]
  rw [sub_add_eq_add_sub, add_sub_assoc, across_with _ _ (a.unit hi j ψ),
    sub_sub_eq_add_sub, add_comm _ (_ • _), add_sub_assoc,
    across_with _ _ (a.unit hi j ψ)]

end SetPiece

/-! ## Stationarity (only the layout and speed identities needed) -/

theorem toll_center (a : p.Layout s) (n : T.noise = false → T.primary = true)
    (g : s.base.geo = 0) (hi : T.Play i) (j ψ) :
    s.toll 0 s.base i j ψ = p.gain s i ψ := by
  simpa [atZ_zero, Center.raise, Center.poise] using (SetPiece.center a n g).toll hi ψ j 0

theorem gift_zero (s : Seat) (l x b ψ) : s.gift l x b ψ 0 = 0 := by
  have zero a w : netRate s.ell b a w w ψ 0 = 0 := by
    simpa only [zero_smul] using (net_law s.ell).smul_u b a (0 : KC) w w ψ 0
  simp [Menu.gift, zero]

theorem force_off {x : Vars} {w} (h : x.harm w = 0) (j ψ) :
    s.harmonicForce l x w j ψ = 0 := by
  simp [Menu.harmonicForce, h, gift_zero]

theorem stationary (a : p.Layout s) (n : T.noise = false → T.primary = true)
    (g : s.base.geo = 0)
    (harm : s.base.harm = 0)
    (nu : ∀ {i}, T.Play i → ∀ ψ, s.base.nu i = p.f i ψ * p.gain s i ψ)
    (beat : ∀ {i}, T.Play i → ∀ ψ, p.beat s i ψ = p.beat s i 0) :
    s.jCore false 0 s.base = 0 ∧
      ∀ {i}, s.Active i → ∀ j ψ, s.transverseForce 0 s.base i j ψ = 0 := by
  have k := SetPiece.center a n g
  have u {i} (h : s.Active i) (j ψ) : s.transverseForce 0 s.base i j ψ = 0 := by
    have b := (a.play i).mp h
    rw [← atZ_zero, k.transverse b, Center.poke, Center.transverse a.std b]
    rw [sub_self, sub_zero, across_zero]
  have r {i} (h : T.Play i) (j ψ) : s.base.nu i / s.base.f i j ψ = p.gain s i ψ := by
    rw [a.f h, nu h ψ, mul_div_cancel_left₀ _ (a.std.f_pos h ψ).ne']
  have c {i} (h : T.Play i) (j ψ) : s.cadence 0 s.base i j ψ = p.beat s i 0 := by
    have e := k.tollD h ψ j 0
    rw [atZ_zero, Center.bump] at e
    rw [Menu.cadence, e, r h, a.m h, a.f h, ← beat h ψ]
    rfl
  refine ⟨?_, u⟩
  simp only [Seat.jCore, Bool.false_eq_true, ↓reduceIte, sub_self]
  apply Vars.ext
  · funext i j ψ; dsimp only
    rw [a.play]; split
    · next h => rw [toll_center a n g h, r h, sub_self]; rfl
    · rfl
  · funext i j ψ; dsimp only
    rw [a.play]; split
    · next h => rw [funext (c h j), circleZ_const, sub_self]; rfl
    · rfl
  · funext i j ψ; dsimp only; split
    · next h => rw [u h, across_zero]; rfl
    · rfl
  · rfl
  · rfl
  · funext i j; dsimp only; split
    · next h =>
        have b := ((a.pin i).mp h).live.play
        rw [← atZ_zero, k.moment b, Center.moment a.std b]; rfl
    · rfl
  · funext w j ψ; exact force_off (congrFun harm w) ..

/-! ## Cadence and detuning -/

/-- The ratio change, without its final denominator. -/
private def jump (p : Camp T) (z : Vars) : Chorus :=
  fun i j ψ => z.m i j ψ - p.m i ψ / p.f i ψ * z.f i j ψ

namespace Entry
variable (e : Entry d p s l z) (hi : T.Play i)
include e hi

/-- Mismatch numerator also in the quiet primary problem,
since there the frequency increment is zero. -/
theorem tune (j ψ) :
    p.discord z i j ψ = p.note z i j ψ * p.gain s i ψ - (s.atZ z).nu i := by
  change _ = (p.f i ψ + _) * _ - (s.base.nu i + _)
  rw [Camp.discord, e.accord.nu hi ψ, add_mul, add_sub_add_left_eq_sub]
  cases n : T.noise
  · rw [e.fit.f_rest (e.rest (d.mode.quiet n))]
    simp
  · rw [e.accord.speed n hi]

theorem detune (j ψ) :
    (s.atZ z).nu i / (s.atZ z).f i j ψ =
      p.gain s i ψ - p.errorNu z i j ψ := by
  rw [Camp.errorNu, e.tune hi, sub_div, mul_div_cancel_left₀ _ (e.note_pos hi j ψ).ne',
    sub_sub_cancel, e.piece.note hi]

theorem massRow (j ψ) :
    s.toll l (s.atZ z) i j ψ - (s.atZ z).nu i / (s.atZ z).f i j ψ = p.fee l z i j ψ := by
  rw [e.detune hi, e.piece.toll hi, Camp.fee]
  abel

private theorem correction (j ψ) :
    jump p z i j ψ / p.note z i j ψ * (p.gain s i ψ - p.h i ψ) =
      jump p z i j 0 / p.note z i j 0 * (p.gain s i 0 - p.h i 0) := by
  cases n : T.noise
  · have h := e.rest (d.mode.quiet n)
    have f : T.Free ψ := .inr (e.accord.noise n)
    have m := e.std.m_free f hi 0
    have g := e.std.f_free f hi 0
    have u := e.std.h_free f hi 0
    rw [zero_add] at m g u
    have v : p.gain s i ψ = p.gain s i 0 :=
      mul_left_cancel₀ (e.std.f_pos hi ψ).ne' (by rw [← e.accord.nu hi, g, ← e.accord.nu hi])
    simp only [jump, Camp.note, Camp.ff, Pi.add_apply, v, m, g, u, h.m i j ψ, h.f i j ψ]
  · rw [e.accord.speed n hi ψ, e.accord.speed n hi 0]; simp

private theorem ratio (j ψ) :
    p.load z i j ψ / p.note z i j ψ =
      p.m i ψ / p.f i ψ + jump p z i j ψ / p.note z i j ψ := by
  rw [div_eq_iff (e.note_pos hi j ψ).ne', add_mul, div_mul_cancel₀ _ (e.note_pos hi j ψ).ne']
  change p.m i ψ + _ = _ * (p.f i ψ + _) + _
  rw [jump, mul_add, div_mul_cancel₀ _ (e.std.f_pos hi ψ).ne', add_assoc, add_sub_cancel]

theorem cadence (j) :
    nc (s.cadence l (s.atZ z) i j) = nc (p.pulse l z i j) := by
  have c (m q g h b b' E : K) :
      (m + q) * (g - E + b') =
        ((m + q) * (b' - b - E) + q * (h + b)) + (m * (g + b) + q * (g - h)) := by ring
  have f : s.cadence l (s.atZ z) i j = p.pulse l z i j +
      (fun _ => p.beat s i 0 +
        jump p z i j 0 / p.note z i j 0 * (p.gain s i 0 - p.h i 0)) := by
    funext ψ
    rw [Pi.add_apply, ← e.accord.beat hi ψ, ← e.correction hi j ψ, Menu.cadence,
      e.detune hi, e.piece.tollD hi, e.piece.load hi, e.piece.note hi, Camp.pulse, e.ratio hi]
    exact c _ _ _ (p.h i ψ) (p.bump i ψ) _ _
  rw [f, nc_add, nc_const, add_zero]
end Entry

/-! ## Harmonics -/

variable {w : Word}

/-- Common credit on a ruling. -/
private def gross (p : Camp T) (s : Seat) (r : T.Line) (ψ : K) :=
  s.rimLight ψ + p.chorus T.live p.mm r ψ - s.base.b - s.w 2 * (T.sign r * T.R r.1)

namespace Entry
variable (e : Entry d p s l z)
include e

private theorem gross_line (hi : T.Play i) (ψ) :
    p.cost i ψ + p.gain s i ψ = gross p s (T.line i) ψ := by
  rw [Camp.gain, Camp.income, gross, e.accord.beta hi]
  rw [← add_sub_assoc, ← add_sub_assoc, add_sub_cancel]
  rfl

private theorem weight (hw : T.String w) (ψ) :
    T.blend w (fun i j x => p.note z i j x * p.cost i x + p.discord z i j x) ψ =
      p.fan z w ψ * gross p s (T.vox w) ψ - w ⬝ᵥ (s.atZ z).nu := by
  rw [Camp.fan, hw.blend, hw.blend, Finset.sum_mul, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = 0
  · simp [h]
  have hi := hw.play h
  rw [hw.vox h, ← e.gross_line hi, mul_assoc, ← mul_sub]
  congr 1
  simp only [halfPair_k, e.tune hi]
  ring

private theorem pitch_eq (h : p.Cue w) (hi : w i ≠ 0) (ψ) :
    p.pitch l z w ψ =
      (s.rimLight ψ - (s.atZ z).b - s.w 2 * s.β i - (w ⬝ᵥ (s.atZ z).nu) / p.fan z w ψ)
        + (p.chorus T.live p.mm (T.line i) ψ + p.noiseDelta l z (T.line i) ψ) := by
  rw [Camp.pitch, e.weight h.toString, h.vox hi, gross, sub_div,
    mul_div_cancel_left₀ _ (e.fan_pos h ψ).ne', show (s.atZ z).b = s.base.b + z.b from rfl]
  have β : s.β i = T.sign (T.line i) * T.R (T.line i).1 := e.accord.beta (h.play hi)
  rw [β]
  abel

theorem atZ_harm : (s.atZ z).harm = z.harm := by
  change s.base.harm + _ = _
  rw [e.accord.sturdy.harm, zero_add]

theorem harmonicForce (w j ψ) :
    s.harmonicForce l (s.atZ z) w j ψ = (d.reply p l z).harm w j ψ := by
  by_cases n : z.harm w = 0
  · rw [harm_off n]
    exact force_off (by rw [e.atZ_harm, n]) ..
  have h := e.cue n
  obtain ⟨i, hi⟩ := h.some
  have b : s.bowlH (s.atZ z) w = SetPiece.bowl s i (p.fan z w) :=
    e.accord.bowlH h.toString e.accord.sturdy.ell.ne_zero hi z
  simp only [Menu.harmonicForce, b, e.atZ_harm, Run.harm_reply, Camp.tremble]
  rw [e.piece.gift (h.play hi), e.pitch_eq h hi, h.vox hi, ← add_sub_assoc, ← add_smul]

end Entry

/-! ## The level -/

variable {S : Finset Clr} {m f m' f' : Chorus}

theorem crowd_add : crowd S (m + m') = crowd S m + crowd S m' := by
  simp only [crowd, Pi.add_apply, show ∀ g h : K → K, integralZ circleZ (g + h) = _ from
    fun g h => integralZ_add _ g h, Finset.sum_add_distrib]

theorem crowd_base : crowd T.live p.mm = p.total := by
  simp [crowd, Camp.total, Camp.mm, Camp.M, two_mul]

theorem audience_add :
    audience S m (f + f') = audience S m f + audience S m f' := by
  unfold audience; simp only [Pi.add_apply, mul_add]
  exact crowd_add

theorem audience_add_left :
    audience S (m + m') f = audience S m f + audience S m' f := by
  unfold audience; simp only [Pi.add_apply, add_mul]
  exact crowd_add

theorem audience_shift {c : K} (h : ∀ i ∈ S, ∀ j ψ, f i j ψ = f' i j ψ + c) :
    audience S m f = audience S m f' + c * crowd S m := by
  unfold audience crowd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i g => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← integralZ_smul, ← integralZ_add]
  exact integralZ_congr fun ψ _ => by beta_reduce; rw [h i g, mul_add, smul_eq_mul, mul_comm _ c]

namespace Entry
variable (e : Entry d p s l z)
include e

theorem off (n : ¬T.Play i) : (s.atZ z).energy i = 0 := by
  have h : ¬s.Active i := mt (e.accord.play i).mp n
  simp [Vars.energy, Seat.atZ, (e.accord.sturdy.shape.off h).1, (e.fit.off h).1]
  exact integralZ_zero _

theorem brightMass : (s.atZ z).brightMass 0 = p.total + crowd T.live z.m := by
  have x : (s.atZ z).brightMass 0 =
      ∑ i ∈ Finset.univ.filter s.Active, carWeight 0 i • (s.atZ z).energy i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ h => by
      rw [e.off (fun g => h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (e.accord.play i).mpr g⟩)), mul_zero]).symm
  rw [x, weighted e.piece.toLayout, zero_smul, add_zero, ← crowd_base, ← crowd_add]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  rw [e.piece.load (play_live hi)]; rfl

theorem prime (h : d.lock = true) : T.primary = false := by
  rw [e.accord.primary]
  have g := d.mode.lock_le
  rw [h] at g; cases k : d.M.primary
  · rfl
  · rw [k] at g; contradiction

theorem level_base (pr : T.primary = false) :
    audience T.live p.mm (p.income s) = (s.base.b - p.total / 2) * p.total := by
  have t : p.total ≠ 0 := by kgrow [e.std.total]
  rw [e.accord.level pr, add_sub_cancel_left, div_mul_cancel₀ _ t]

theorem level_shift (pr : T.primary = false) :
    audience T.live (p.load z) (p.income s) =
      audience T.live z.m p.centered + (s.base.b - p.total / 2) * (p.total + crowd T.live z.m) := by
  have r i (hi : i ∈ T.live) j ψ :
      p.income s i j ψ = p.centered i j ψ + (s.base.b - p.total / 2) := by
    change p.income s i 0 ψ = _
    rw [Camp.centered, ← e.accord.relative pr (play_live hi)]
    abel
  rw [Camp.load, audience_add_left, e.level_base pr,
    audience_shift (m := z.m) r, mul_add]
  abel

omit e in
private theorem account {t m : K} (h : t + m ≠ 0) (b u v : K) :
    (t + m) / 2 + (u + (b - t / 2) * (t + m) + v)/(t + m) = b + (m / 2 + (u + v)/(t + m)) := by
  rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ h, add_div u]; abel

theorem level (h : d.lock = true) :
    s.readLevel l (s.atZ z) = s.base.b + p.elevation z := by
  have l0 := e.dark fun op => Bool.noConfusion (h.symm.trans op.1)
  have b : (∑ i ∈ Finset.univ.filter s.Active, carWeight 0 i •
      ∑ j, ∫ᶻ ψ, (s.atZ z).m i j ψ * s.offer 0 (s.atZ z) i j ψ ∂circleZ)
      = audience T.live (p.load z) (p.income s + p.raise 0 z) := by
    rw [weighted e.piece.toLayout, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
      integralZ_congr fun ψ _ => ?_
    rw [e.piece.load (play_live hi), e.piece.offer (play_live hi)]; rfl
  simp only [smul_eq_mul] at b
  simp only [l0, Menu.readLevel, e.brightMass]
  rw [b, audience_add, e.level_shift (e.prime h)]
  exact account e.total_ne ..

/-! ## All rows -/

omit e in
theorem energy : (s.atZ z).energy - s.base.energy = z.energy := by
  funext i
  rw [Pi.sub_apply, sub_eq_iff_eq_add, add_comm, Vars.energy, Vars.energy, Vars.energy,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => integralZ_add _ (s.base.m i j) (z.m i j)

theorem bridge :
    s.j d.lock l z = d.reply p l z := by
  apply Vars.ext
  all_goals simp only [Seat.j, Seat.jCore, Seat.excess, Vars.add_m, Vars.add_f,
    Vars.add_u, Vars.add_nu, Vars.add_b, Vars.add_geo, Vars.add_harm, Vars.zero_m,
    Vars.zero_f, Vars.zero_nu, Vars.zero_b, Vars.zero_geo, Vars.zero_harm, add_zero]
  · funext i j ψ
    simp only [Run.m_reply, Troupe.mask, e.accord.play]
    split
    · next hi => exact e.massRow hi j ψ
    · rfl
  · funext i j ψ
    simp only [Run.f_reply, Troupe.mask, e.accord.play]
    split
    · next hi => exact congrFun (e.cadence hi j) ψ
    · rfl
  · funext i j ψ
    simp only [Pi.add_apply, Run.u_reply, Troupe.mask, e.accord.play]
    split
    · next hi => rw [e.accord.u hi, e.piece.transverse hi]; rfl
    · next n =>
        have h : ¬s.Active i := mt (e.accord.play i).mp n
        simp [(e.fit.off h).2.2.1, alongside]
  · funext i
    rw [energy, Run.nu_reply, Troupe.mask]
    split
    · rfl
    · next n =>
        have h : ¬s.Active i := mt (e.accord.play i).mp n
        simp [Vars.energy, (e.fit.off h).1]
        exact integralZ_zero _
  · change s.base.b + z.b - _ = z.b - if d.lock then p.elevation z else 0
    split
    · next h => rw [e.level h, add_sub_add_left_eq_sub]
    · abel
  · funext i k
    simp only [Run.geo_reply, e.accord.pin]
    split
    · next h => exact e.piece.moment h.live.play k
    · rfl
  · exact funext fun w => funext fun j => funext fun ψ => e.harmonicForce w j ψ

end Entry

theorem picture (h : p.Accord s d.M) : Camp.Picture (fun _ => p) d.M 0 :=
  h.picture (.const _) (fun _ _ => .zero)

theorem license (d : Run T) (h : p.Accord s d.M) : License d p s where
  accord := h
  eq := Entry.bridge
  cost e bill := e.voucher bill e.reply_pool
  arc e a b := (Trip.flat (picture h) e a b).arc
  zero := Center.zero h.std

end Stagecraft
end

/-!
# Linearizing the chamber

Differentiate along a sufficiently small line through zero. The
derivative of the trap uses `motion_send` (logarithmic widths,
under-integral state differentiation on soft bands). In reducing
it to score form we exploit:

* linearity of the harmonic test at fixed carrier data;
* orthogonality, selfadjointness and the base eigen-equation;
* exact centering of all pole operators in the base state,
  even at a varying width.

Assemble the nonlinear interface.
-/

section
open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

/-! ## Velocity bookkeeping -/

section
variable [Request] [Design] [Block] {c : K}

namespace Flux
section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A} {a b v w : A}

theorem runSub (h : Flux c f a v) (k : Flux c g b w) :
    Flux c (fun t => f t - g t) (a - b) (v - w) :=
  ⟨h.arc.sub k.arc, congrArg₂ _ h.val k.val, h.dif.sub k.dif⟩

theorem runSum {I : Type} {s : Finset I} {f : K → I → A} {a v : I → A}
    (h : ∀ i ∈ s, Flux c (fun t => f t i) (a i) (v i)) :
    Flux c (fun t => ∑ i ∈ s, f t i) (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

theorem runVal (h : Flux c f a v) (e : a = b) (d : v = w) : Flux c f b w :=
  e ▸ d ▸ h

theorem runEq (h : Flux c f a v) (e : ∀ t ∈ delta, f t = g t) : Flux c g a v :=
  ⟨h.arc.congr e, (e 0 zero_mem_delta).symm.trans h.val, h.dif.congr
    (Filter.eventually_of_mem (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)) e)⟩

end

theorem runId : Flux c (fun t => t) 0 c := ⟨.id, rfl, .id⟩

variable {f g : K → K} {a b v w : K}

theorem runDen [ArcTheory] {q} (h : Flux c f 0 v) (k : Flux c g b w) (s : Steady q g) :
    Flux c (fun t => f t/g t) 0 (v/b) := by
  have n : b ≠ 0 := k.val ▸ s.start.ne'
  rw [show (fun t => f t/g t) = (fun t => f t * (1/g t)) by funext; ring]
  exact (h.mul ((k.vel (div_mul_cancel₀ w n).symm).leftDiv s 1)).runVal (zero_mul _) (by ring)

theorem runHalf (h : Flux c f a v) :
    Flux c (fun t => f t / 2) (a / 2) (v / 2) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (.const _)).vel (by ring)

theorem runRoot [ElemTheory] (h : Flux c f 1 0)
    (a : Arc (fun t => K.sqrt (f t))) :
    Flux c (fun t => K.sqrt (f t)) 1 0 where
  arc := a
  val := by rw [h.val, K.sqrt_one]
  dif := (h.dif.sqrt (by rw [h.val]; exact zero_lt_one)).congr_value (zero_div _)

end Flux

namespace Motion
variable {f g : K → Orbital} {a b v w : Orbital}

theorem runVal (h : Motion c f a v) (e : a = b) (d : v = w) : Motion c f b w :=
  e ▸ d ▸ h

theorem runSub (h : Motion c f a v) (k : Motion c g b w) :
    Motion c (fun t => f t - g t) (a - b) (v - w) :=
  ⟨fun _ m => (h.soft _ m).sub (k.soft _ m), fun y => (h.atY y).runSub (k.atY y)⟩

theorem runSum {I : Type} {s : Finset I} {f : K → I → Orbital} {a v : I → Orbital}
    (h : ∀ i ∈ s, Motion c (fun t => f t i) (a i) (v i)) :
    Motion c (fun t => ∑ i ∈ s, f t i) (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

variable [IntegrationTheory] [KIPTheory]

theorem runAlong (h : Motion c f a v) (k : Motion c g 0 w) :
    Motion c (fun t => alongside (f t) (g t)) 0 (alongside a w) :=
  (h.csmul (h.ip k)).runVal (by simp) (by simp [alongside])

theorem runAcross (h : Motion c f a v) (k : Motion c g 0 w) :
    Motion c (fun t => across (f t) (g t)) 0 (across a w) :=
  (k.runSub (h.runAlong k)).runVal (sub_self _) rfl

end Motion
end

namespace Stagecraft

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
variable {T : Troupe}

section
variable {c : K}

/-- Read pointwise data off a ride. -/
theorem see {B : K → Prop} (h : ∀ x : Dial, B (Camp.screenTime x)) :
    ∀ t ∈ delta, B t :=
  fun _ m => (Camp.screenTime_right (θ := 0) (he := KBound.rfl) m) ▸ h _

theorem steady_of_view {q} {f : K → K → K} {ψ}
    (h : Steady q ((ride 0).view (tap f) ψ true)) :
    Steady q (fun t => f t ψ) := by
  have e t (m : t ∈ delta) : (ride 0).view (tap f) ψ true t = f t ψ := by
    rw [Spot.view, tap, Camp.screenTime_right m, show (ride 0).tilt true t = 0 from rfl, add_zero]
  refine ⟨h.nonneg, (e _ zero_mem_delta) ▸ h.start, fun t m => ?_⟩
  rw [← e _ zero_mem_delta, ← e _ m]
  exact h.high t m

theorem motion_of_ride {f : K → K → Orbital} {q M}
    (h : Orb (ride 0) q M (tap f)) {ψ a} (e : f 0 ψ = a) :
    ∃ v, Motion c (fun t => f t ψ) a v :=
  have i : Arc f := sings_zero.mp (ride_orb_pass h)
  ⟨_, ⟨see (fun x => (h.band x ψ).softZ),
    fun y => ⟨i ψ y, congrFun e y, (i.apply ψ |>.apply y).hasDifZ zero_mem_delta c⟩⟩⟩

end

/-! ## The test line -/

variable {d : Run T} {p : Camp T} {s : Seat} {z : Vars} {c : K} {i : Clr}

abbrev step (c t : K) := t * c⁻¹

abbrev path (c : K) (z : Vars) (t : K) := step c t • z

local notation "X" => path c z
local notation "V" => p.tangent z.u

theorem origin : X 0 = 0 := by simp [path, step]

structure Probe (d : Run T) (p : Camp T) (s : Seat) (c : K) (z : Vars) : Prop where
  nz : c ≠ 0
  trip : Trip d (fun _ => p) (fun _ => s) (fun _ => 0) (path c z) 0
  one : Entry d p s 0 (path c z 1)

theorem probe (a : p.Accord s d.M) (h : d.pool s z) :
    ∃ c, Probe d p s c z := by
  obtain ⟨q, r⟩ := d.finite (k := d.ticket d.usual) h
  change Receipt d s (d.ticket d.usual) q z at r
  let b := mon (d.M.H - q)
  have e t (m : Price 0 t) : Entry d p s 0 (path b⁻¹ z t) := by
    have i : Price (d.M.H - q) (step b⁻¹ t) := by unfold step; rw [inv_inv]; unfold b; kgrow [m]
    have u := r.smul i
    rw [sub_add_cancel] at u
    exact u.entry a .zero (fun h => (h rfl).elim)
  exact ⟨_, inv_ne_zero (mon_pos _).ne', Trip.flat (picture a)
    (fun t m => e t (High.price m)) (.const _) (Gauze.arc fun i => by
      simp only [path, i.smul]; exact (Arc.id.mul (.const _)).smul (.const _)), e 1 .one⟩

namespace Probe
variable (a : Probe d p s c z)
include a

theorem scale : Flux c (step c) 0 1 :=
  (Flux.runId.mul (.const _)).runVal (zero_mul _) (by simp [a.nz])

theorem scalar (k : K) : Flux c (fun t => step c t * k) 0 k :=
  (a.scale.mul (.const k)).runVal (zero_mul _) (by simp)

theorem unscale {A : Type} [AddCommGroup A] [Module K A] (x : A) :
    c • step c 1 • x = x := by simp [step, smul_smul, a.nz]

theorem stage : Stage d (ride 0) (fun _ => p) (fun _ => s) (fun _ => 0) (tap X) :=
  a.trip.stage

theorem mic (hi : T.Play i) (j) : Mic d (ride 0) (tap X) i (fun _ => j) :=
  a.trip.mic_all hi j

theorem std : p.Standard := a.one.std

theorem load (i j ψ) :
    Flux c (fun t => p.load (X t) i j ψ) (p.m i ψ) (z.m i j ψ) :=
  ((Flux.const _).add (a.scalar _)).runVal (add_zero _) (zero_add _)

theorem note (i j ψ) :
    Flux c (fun t => p.note (X t) i j ψ) (p.f i ψ) (z.f i j ψ) :=
  ((Flux.const _).add (a.scalar _)).runVal (add_zero _) (zero_add _)

/-! ## States and widths -/

section
variable (hi : T.Play i) (j : Fin 2) (ψ : K)
include hi

theorem band : Band (d.band (tag i)) (z.u i j ψ) := by
  rw [← a.unscale (z.u i j ψ)]
  exact (a.one.u_band i j ψ).const_smul c

theorem fixed_band : Band (d.band (tag i)) (p.u i ψ) :=
  (a.std.band hi ψ).mono (d.nonneg _) (d.nonneg _)

theorem v_band : Band (d.band (tag i)) (V i j ψ) :=
  (a.band hi j ψ).sub ((a.fixed_band hi ψ).const_mul _)

theorem fixed : Motion c (fun _ => p.u i ψ) (p.u i ψ) 0 :=
  .const (a.std.soft hi ψ)

theorem u : Motion c (fun t => (X t).u i j ψ) 0 (z.u i j ψ) :=
  ((Motion.const (a.band hi j ψ).softZ).smul a.scale).runVal (zero_smul ..) (by simp)

theorem tangent :
    Motion c (fun t => p.tangent (X t).u i j ψ) 0 (V i j ψ) :=
  (a.fixed hi ψ).runAcross (a.u hi j ψ)

theorem room : Flux c (fun t => headroom p (X t) i j ψ) 1 0 :=
  let v := a.tangent hi j ψ
  ((Flux.const _).runSub (v.ip v).re).runVal (by simp) (by simp)

theorem root : Flux c (fun t => K.sqrt (headroom p (X t) i j ψ)) 1 0 :=
  (a.room hi j ψ).runRoot ((sings_zero (f := fun t ψ => K.sqrt (headroom p (X t) i j ψ))).mp
    (ride_pass (a.stage.root (a.mic hi j)).toGem) ψ)

theorem wave :
    Motion c (fun t => p.wave (X t) i j ψ) (p.u i ψ) (V i j ψ) :=
  ((a.tangent hi j ψ).add ((a.fixed hi ψ).smul (a.root hi j ψ))).runVal (by simp) (by simp)

theorem clear : ∀ t ∈ delta, Clear (d.band (tag i)) (p.wave (X t) i j) :=
  see (a.stage.wave (a.mic hi j)).left

theorem steady : Steady (2 * (2 * d.u)) (fun t => p.note (X t) i j ψ) :=
  steady_of_view (f := fun t => p.note (X t) i j) ((a.stage.note (a.mic hi j)).steady ψ true)

theorem span_slow (k) : Steady (2 * d.band k) (fun t => p.spanW (X t) i j ψ) :=
  steady_of_view (f := fun t => p.spanW (X t) i j)
    (((a.stage.span (a.mic hi j)).belt (d.nonneg k) (d.band_le k)).slow ψ true)

theorem span :
    Flux c (fun t => p.spanW (X t) i j ψ) (p.width i ψ)
      (p.shrink z.f i j ψ * p.width i ψ) := by
  let r := T.R (T.room i)
  have k := (a.steady hi j ψ).scale (b := r) (a.std.Rpos _)
  have u := ((Flux.const r).mul (a.note i j ψ)).vel (w := p.ratio z.f i j ψ * (r * p.f i ψ))
    (by rw [mul_left_comm _ r, Camp.ratio, div_mul_cancel₀ _ (a.std.f_pos hi ψ).ne', zero_mul,
      zero_add])
  exact ((u.root k).leftDiv k.root r).vel (by unfold Camp.shrink; rw [neg_div]; rfl)

theorem pair {k} (hk : T.Live k) (l) :
    ∀ t ∈ delta, Match (d.band (tag k)) (d.band (tag i))
      (p.spanW (X t) i j ψ) (p.spanW (X t) k l) :=
  see (fun x => (a.stage.gate (a.stage.span (a.mic hi j)) (d.heard hk) l).localMatch x ψ)

/-! ## Trap derivative -/

theorem call (D) :
    Motion c (fun t => p.call 0 (X t) D i j ψ)
      (p.wall D i ψ (p.u i ψ))
      (p.source z.m z.f V D i ψ + p.target z.f D i j ψ + p.wall D i ψ (V i j ψ)) := by
  unfold Camp.call Camp.sky
  simp only [zero_smul, add_zero]
  unfold Camp.cloud Camp.source Camp.knock Camp.trade Camp.target Camp.wall Camp.onSlot
    Troupe.massOp
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine .runSum fun k hk => .runSum fun l _ => ?_
  have hk' := (T.mem_live _).mp (Finset.mem_filter.mp hk).1
  have m := hk'.play
  refine (motion_send (a.pair hi j ψ hk' l)
    (fun _ h => ((a.trip.entry _ h).load_reg m l).2)
    (a.clear m l) (a.clear m l) (fun _ h => (a.clear hi j _ h).band ψ trivial)
    (a.span_slow hi j ψ _) (fun φ => a.span_slow m l φ _)
    (a.span hi j ψ) (a.span m l) (a.load k l)
    (a.wave m l) (a.wave m l) (a.wave hi j ψ) D _ ψ).vel ?_
  exact (show ∀ h i j k l m : Orbital, h + (i + j + k + l + m) = h + m + (i + j) + l + k by
    intros; abel)
    _ _ _ _ _ _

theorem invoice (D) :
    Flux c (fun t => p.invoice 0 (X t) D i j ψ)
      (p.expect D i ψ)
      (p.voice z.m z.f V D i ψ + p.shrink z.f i j ψ * p.expect (.s::D) i ψ +
        2 * (kip2 (V i j ψ) (p.wall D i ψ (p.u i ψ))).re) := by
  refine ((a.wave hi j ψ).ip (a.call hi j ψ D)).re.vel ?_
  rw [kip2_add_right, kip2_add_right,
    a.std.wall_adj (d.nonneg _) hi (a.v_band hi j ψ) (a.fixed_band hi ψ),
    Camp.target, kip2_real_right,
    ← kip2_conj_symm _ (V i j ψ)]
  simp only [KC.add_re, KC.smul_re, KC.conj_re, Camp.voice, Camp.expect]
  ring

theorem bill :
    Flux c (fun t => p.invoice 0 (X t) [] i j ψ)
      (p.cost i ψ) (p.voice z.m z.f V [] i ψ - p.ratio z.f i j ψ * p.bump i ψ) := by
  refine (a.invoice hi j ψ []).vel ?_
  have h : kip2 (p.u i ψ) (V i j ψ) = 0 := kip_across (a.std.unit hi ψ) _
  rw [a.std.eigen hi, kip2_real_right, ← kip2_conj_symm, h]
  simp only [Camp.bump, Camp.shrink, map_zero, smul_zero, KC.zero_re]
  ring

/-! ## Centered coordinate motions -/

theorem dial (k) :
    ∃ v, Motion c
      (fun t => T.dial i (p.spanD (X t) i j ψ) ψ k (p.wave (X t) i j ψ))
      (p.pole i ψ k (p.u i ψ)) v :=
  motion_of_ride (f := fun t φ => T.dial i (p.spanD (X t) i j φ) φ k (p.wave (X t) i j φ))
    (a.stage.dial (a.mic hi j) k) (by rw [origin, Center.spanD, Center.wave]; rfl)

theorem poke :
    Motion c (fun t => p.poke (X t) i j ψ) 0 (p.click z.geo i ψ) := by
  unfold Camp.poke Camp.click Troupe.press
  rw [show (0 : Orbital) = ∑ _k : Fin 4, 0 from (Finset.sum_const_zero).symm]
  refine .runSum fun k _ => ?_
  obtain ⟨_, h⟩ := a.dial hi j ψ k
  exact (h.smul (a.scalar (z.geo i k))).runVal (zero_smul ..) (by rw [zero_smul, add_zero]; rfl)

theorem poise :
    Flux c (fun t => p.poise (X t) i j ψ) 0 0 :=
  ((a.wave hi j ψ).ip (a.poke hi j ψ)).re.runVal (by simp)
    (by simp [Camp.click, a.std.press_ground hi])

theorem dial_fixed (k) :
    ∃ v, Motion c (fun t => T.dial i (p.spanD (X t) i j ψ) ψ k (p.u i ψ))
      (p.pole i ψ k (p.u i ψ)) v :=
  motion_of_ride (f := fun t φ => T.dial i (p.spanD (X t) i j φ) φ k (p.u i φ))
    ((a.stage.note (a.mic hi j)).dial a.stage.toShade (T.line i) i (a.stage.wing hi) k)
    (by rw [origin, Center.spanD]; rfl)

/-- The pole term, dial variation cancels by symmetry and grounding. -/
theorem aim (k) :
    Flux c (fun t =>
        (kip2 (p.wave (X t) i j ψ)
          (T.dial i (p.spanD (X t) i j ψ) ψ k (p.wave (X t) i j ψ))).re)
      0 (2 * (kip2 (p.pole i ψ k (p.u i ψ)) (V i j ψ)).re) := by
  obtain ⟨_, toWave⟩ := a.dial hi j ψ k
  obtain ⟨_, toFix⟩ := a.dial_fixed hi j ψ k
  have x := a.wave hi j ψ
  have b := a.fixed hi ψ
  have h := (x.runSub b).runVal (sub_self _) (sub_zero _)
  refine ((((h.ip toWave).add (toFix.ip h)).re).runVal (by simp) ?_).runEq fun t m => ?_
  · simp only [kip2_zero_left, kip2_zero_right, zero_add, add_zero]
    rw [KC.add_re, ← kip2_conj_symm, KC.conj_re, two_mul]
  · unfold Troupe.dial
    rw [kip2_sub_left, kip2_sub_right,
      kip2_pinLead _ _ _ _ _ b.soft₀ (x.soft _ m), kip2_pinLead _ _ _ _ _ b.soft₀ b.soft₀]
    rw [show kip2 _ (pinLead _ _ _ _ _ (p.u i ψ)) = 0 from
      a.std.dial_ground hi ψ (p.spanD (X t) i j ψ) ψ k, sub_zero, sub_add_cancel]

theorem moment (k) :
    Flux c (fun t => p.moment (X t) i k) 0 (p.glance V i k) := by
  unfold Camp.moment Camp.glance
  rw [show (0 : K) = ∑ _j : Fin 2, ∫ᶻ _ψ, (0 : K) ∂ circleZ by simp]
  refine .runSum fun l _ => .mean
    (fun φ => ((a.load i l φ).mul (a.aim hi l φ k)).runVal (mul_zero _)
      (by rw [mul_zero, zero_add]))
    (see ?_)
  have m := a.mic hi l
  exact ((a.stage.load m).mul ((a.stage.wave m).ip (a.stage.dial m k)).re).left

/-! ## Row formulas -/

omit a hi in
theorem across_twice {u v w : Orbital} (h : kip2 u u = 1) (k : kip2 u w = 0) :
    across u (across u (v - w)) = across u v - w := by
  rw [across, alongside, kip_across h, zero_smul, sub_zero]
  unfold across alongside
  rw [kip2_sub_right, k, sub_zero]
  abel

theorem station :
    Motion c (fun t => p.station 0 (X t) i j ψ) 0
      (p.stateRow z.m z.f V z.geo i j ψ + p.parallel z.u i j ψ) := by
  have b := a.fixed hi ψ
  have x := a.wave hi j ψ
  have e := (a.poke hi j ψ).runSub ((a.call hi j ψ []).runSub (x.scale (p.cost i ψ)))
  let u := p.click z.geo i ψ - p.source z.m z.f V [] i ψ - p.target z.f [] i j ψ
  have g := e.runVal (b := 0) (by rw [a.std.eigen hi, sub_self, sub_self])
    (w := u - p.diagonal i ψ (V i j ψ)) (by unfold u Camp.diagonal; abel)
  have r := (b.runAcross (x.runAcross g)).vel (across_twice (a.std.unit hi ψ)
    (a.std.diagonal_orth (d.nonneg _) hi (a.v_band hi j ψ) ψ))
  exact (r.add (b.runAlong (a.u hi j ψ))).runVal (zero_add _) rfl

omit hi in
theorem noise (r) :
    Flux c (fun t => p.noiseDelta 0 (X t) r ψ) 0 (p.chorus T.live z.m r ψ) := by
  refine (a.scalar _).runEq fun t _ => ?_
  simp [Camp.noiseDelta, path, Camp.chorus, Camp.classic_smul, Finset.mul_sum, mul_add]

theorem raise :
    Flux c (fun t => p.raise 0 (X t) i j ψ) 0 (p.arrival z.m z.f V i j ψ) :=
  (((a.noise ψ _).add (.const _)).runSub (a.bill hi j ψ)).runVal (by simp)
    (by rw [Camp.arrival, Camp.pitchfork]; abel)

theorem bump :
    Flux c (fun t => p.bumpAt 0 (X t) i j ψ)
      (p.bump i ψ) (p.echoWidth z.m z.f V i j ψ) :=
  ((a.invoice hi j ψ [.s]).runSub (a.poise hi j ψ)).runHalf.runVal
    (by rw [sub_zero]; rfl) (by rw [Camp.echoWidth]; ring)

theorem error :
    Flux c (fun t => p.errorNu (X t) i j ψ) 0 (p.discord z i j ψ / p.f i ψ) :=
  let h := ((a.scalar (z.f i j ψ)).mul (.const (p.h i ψ))).runSub (a.scalar (z.nu i))
  (h.runVal (by simp) (by simp [Camp.discord])).runDen (a.note i j ψ) (a.steady hi j ψ)

theorem fee :
    Flux c (fun t => p.fee 0 (X t) i j ψ) 0 (p.massRow z.m z.f V z.nu z.b i j ψ) :=
  let f := ((a.raise hi j ψ).add (a.poise hi j ψ)).runSub (a.scalar z.b)
  (f.add (a.error hi j ψ)).runVal (by simp)
    (by rw [Camp.arrival, Camp.discord, Camp.ratio, Camp.massRow, Camp.raised]; ring)

theorem pulse :
    Flux c (fun t => p.pulse 0 (X t) i j ψ) 0 (p.clockRow z.m z.f V z.nu i j ψ) := by
  have h := ((a.bump hi j ψ).runSub (.const (p.bump i ψ))).runSub (a.error hi j ψ)
  have g := (a.scalar (z.m i j ψ)).runSub
    ((Flux.const (p.m i ψ / p.f i ψ)).mul (a.scalar (z.f i j ψ)))
  have n := a.note i j ψ
  have s := a.steady hi j ψ
  have y := (a.load i j ψ).mul ((h.runVal (by simp) rfl).runDen n s)
  have x := ((g.runVal (by simp) rfl).runDen n s).mul (.const (p.raised i ψ))
  refine ((y.add x).runVal (by simp) ?_).runEq fun t _ => ?_
  · rw [Camp.discord, Camp.clockRow, Camp.routed, Camp.ratio]; ring
  · rw [Camp.pulse, ← mul_div_assoc, ← div_mul_eq_mul_div]; rfl

theorem clock :
    Flux c (fun t => nc (p.pulse 0 (X t) i j) ψ) 0 (nc (p.clockRow z.m z.f V z.nu i j) ψ) :=
  ((a.pulse hi j ψ).runSub (.mean (a.pulse hi j)
    (fun _ m => ((a.trip.entry _ m).pulse_reg hi j).2))).runVal (by simp) rfl

end

omit a in
theorem crowd_zero (S : Finset Clr) : crowd S 0 = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => integralZ_zero _

omit a in
theorem flow {f : K → Chorus} {m : Chorus} {S : Finset Clr}
    (h : ∀ i ∈ S, ∀ j ψ, Flux c (fun t => f t i j ψ) 0 (m i j ψ))
    (l : ∀ i ∈ S, ∀ j t, t ∈ delta → Lifts (f t i j)) :
    Flux c (fun t => crowd S (f t)) 0 (crowd S m) := by
  rw [← crowd_zero S]
  exact .runSum fun i hi => .runSum fun j _ => .mean (h i hi j) (l i hi j)

theorem people :
    Flux c (fun t => crowd T.live (X t).m) 0 (crowd T.live z.m) :=
  flow (fun _ _ _ _ => a.scalar _) (fun _ _ _ _ h => ((a.trip.entry _ h).m _ _).lifts)

theorem earnings :
    Flux c (fun t => audience T.live (X t).m p.centered) 0
      (audience T.live z.m p.centered) :=
  flow (fun _ _ _ _ => ((a.scalar _).mul (.const _)).runVal (zero_mul _) (by simp))
    (fun _ hi j => see (((a.mic (play_live hi) j).m.mul (a.stage.center (play_live hi) j)).left))

theorem income :
    Flux c (fun t => audience T.live (p.load (X t)) (p.raise 0 (X t))) 0
      (audience T.live p.mm (p.arrival z.m z.f V)) :=
  flow (fun i hi j ψ => ((a.load i j ψ).mul (a.raise (play_live hi) j ψ)).runVal (mul_zero _)
    (by rw [mul_zero, zero_add]))
    (fun _ hi j =>
      let m := a.mic (play_live hi) j
      see ((a.stage.load m).mul (a.stage.raise m)).left)

theorem denominator : Steady 0 (fun t => p.total + crowd T.live (X t).m) := by
  have pos : 0 < p.total := by
    have n : 0 ≤ p.total :=
      Finset.sum_nonneg fun _ h => (mul_pos zero_lt_two (a.std.mass_pos (play_live h))).le
    exact n.lt_of_ne (Ne.symm (by kgrow [a.std.total]))
  have e := a.people.val
  refine ⟨le_rfl, by rw [e, add_zero]; exact pos, fun t m => ?_⟩
  rw [e, add_zero, div_sub_one pos.ne', add_sub_cancel_left]
  kgrow [(a.trip.entry _ m).crowd_pay, a.std.total, d.M.H_pos]

theorem elevation :
    Flux c (fun t => p.elevation (X t)) 0 (p.readout z.m z.f V) :=
  let den := ((Flux.const p.total).add a.people).runVal (add_zero _) (zero_add _)
  (a.people.runHalf.add
    (((a.earnings.add a.income).runVal (add_zero _) rfl).runDen den a.denominator)).runVal
    (by simp) rfl

theorem energy (i) :
    Flux c (fun t => (X t).energy i) 0 (z.energy i) := by
  rw [show (0 : K) = ∑ _j : Fin 2, ∫ᶻ _ψ, (0 : K) ∂ circleZ by simp]
  exact .runSum fun _ _ => .mean (fun _ => a.scalar _) (fun _ m => ((a.trip.entry _ m).m _ _).lifts)

/-! ## Harmonic test -/

/-- Test on an arbitrary harmonic state. -/
def test (p : Camp T) (z : Vars) (w : Word) (ψ : K) (v : Orbital) :=
  let r := T.vox w
  p.pitch 0 z w ψ • v - p.sky 0 z [] r (T.width r (p.fan z w ψ)) ψ v

omit a in
theorem test_scale (p : Camp T) (z w ψ) (k : K) (v) :
    test p z w ψ (k • v) = k • test p z w ψ v := by
  simp only [test, Camp.sky, zero_smul, add_zero, Camp.cloud, Troupe.mass_smul_u]
  rw [smul_sub, smul_comm _ k]

omit a in
theorem test_zero (p : Camp T) (z w ψ) : test p z w ψ 0 = 0 := by
  simpa using test_scale p z w ψ 0 0

omit a in
theorem test_base (p : Camp T) (w ψ v) :
    test p 0 w ψ v = p.resonator w ψ v := by
  simp only [test, Camp.pitch, Camp.fan, Center.note, Center.noise, Center.discord,
    Vars.zero_b, sub_zero, zero_add, add_zero, Center.sky]
  rfl

theorem orb_harm (w j) :
    Orb (ride 0) (d.band (tagH w)) (c * mon d.gain) (fun _ => z.harm w j) :=
  let h := ride_orb (θ := 0) (f := fun _ => (X 1).harm w j) (fun _ _ => a.one.harmonic w j)
    (sings_zero.mpr (.const _)) (fun _ _ => a.one.harm w j)
  (h.smul (Gem.constK .rfl)).congr fun _ _ => a.unscale _

theorem orb_test (w j) :
    Orb (ride 0) (d.band (tagH w)) (c * mon d.gain * d.rent)
      (tap (fun t ψ => test p (X t) w ψ (z.harm w j ψ))) := by
  by_cases e : (X 1).harm w = 0
  · have h : z.harm w = 0 := by
      calc
        _ = c • (X 1).harm w := (a.unscale _).symm
        _ = _ := by rw [e, smul_zero]
    rw [h]
    exact Orb.zero.congr (fun _ _ => (test_zero ..).symm)
  have h := a.one.cue e
  have r : Piece (ride 0) (fun _ => p) (fun _ => w) := piece_const fun _ => h
  have o := a.orb_harm w j
  have g i (k : w i ≠ 0) := a.mic (h.play k)
  exact ((o.smul (a.stage.pitch r g)).mono (by rw [mul_comm])).sub
    (a.stage.sky ((a.stage.fan r g).width a.stage.toShade _) o .nil _)

theorem tremble (w j ψ) :
    Motion c (fun t => p.tremble 0 (X t) w j ψ) 0 (p.resonator w ψ (z.harm w j ψ)) := by
  change Motion c (fun t => test p (X t) w ψ (step c t • z.harm w j ψ)) _ _
  simp only [test_scale]
  obtain ⟨_, h⟩ := motion_of_ride (c := c) (ψ := ψ) (a.orb_test w j)
    (a := p.resonator w ψ (z.harm w j ψ)) (by rw [origin, test_base])
  exact (h.smul a.scale).runVal (zero_smul ..) (by simp)

/-! ## Read the Seat Jacobian -/

theorem jac (hz : d.pool s z) :
    s.jac d.lock z = p.score d.lock z := by
  have h : HasDifZ (fun t => d.reply p 0 (X t)) 0 c (s.jac d.lock z) := by
    have k : HasDifZ (fun t => s.j d.lock 0 (X t)) 0 c (s.jac d.lock z) :=
      ((license d a.one.accord).hasJac hz).congr_line (Filter.Eventually.of_forall fun t => by
        rw [zero_add, zero_add, smul_eq_mul, path, step, mul_inv_cancel_right₀ a.nz])
    exact k.congr (Filter.eventually_of_mem (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta))
      (fun _ m => (a.trip.entry _ m).bridge))
  apply Vars.ext
  · funext i j ψ
    refine ((((Vars.eye_m.hasDifZ h).apply i).apply j).apply ψ).uniq ?_
    dsimp only [Vars.eye_m, Run.reply, Camp.opera, Camp.score, Troupe.script, Troupe.mask]
    split_ifs with hi
    · exact (a.fee hi j ψ).dif
    · exact .const _
  · funext i j ψ
    refine ((((Vars.eye_f.hasDifZ h).apply i).apply j).apply ψ).uniq ?_
    dsimp only [Vars.eye_f, Run.reply, Camp.opera, Camp.score, Troupe.script, Troupe.mask]
    split_ifs with hi
    · exact (a.clock hi j ψ).dif
    · exact .const _
  · funext i j ψ
    refine ((((Vars.eye_u.hasDifZ h).apply i).apply j).apply ψ).uniq ?_
    dsimp only [Vars.eye_u, Run.reply, Camp.opera, Camp.score, Troupe.script, Troupe.mask]
    split_ifs with hi
    · exact (a.station hi j ψ).dif
    · exact .const _
  · funext i
    refine ((Vars.eye_nu.hasDifZ h).apply i).uniq ?_
    dsimp only [Vars.eye_nu, Run.reply, Camp.opera, Camp.score, Troupe.script, Troupe.mask]
    split_ifs with hi
    · exact (a.energy i).dif
    · exact .const _
  · refine (Vars.eye_b.hasDifZ h).uniq ?_
    dsimp only [Vars.eye_b, Run.reply, Camp.opera, Camp.score, Troupe.script]
    exact (a.scalar z.b).dif.sub (by split_ifs; exact a.elevation.dif; exact .const _)
  · funext i k
    refine (((Vars.eye_geo.hasDifZ h).apply i).apply k).uniq ?_
    dsimp only [Vars.eye_geo, Run.reply, Camp.opera, Camp.score, Troupe.script]
    split_ifs with hi
    · exact (a.moment hi.live.play k).dif
    · exact .const _
  · funext w j ψ
    exact ((((Vars.eye_harm.hasDifZ h).apply w).apply j).apply ψ).uniq (a.tremble w j ψ).dif

end Probe

/-! ## Interface -/

theorem overture (a : p.Accord s d.M) (op : d.Open) :
    p.Overture s d.M := by
  have l := license d a
  obtain ⟨eq, pool, clear, box⟩ := l.dose op
  have e := l.axis_entry Price.one (fun _ => op)
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [← op.2]
    exact ⟨pool.1, clear, box⟩
  · rw [← op.1]
    exact eq
  · rw [eq, ← op.2, d.ec, ← op.unison (tag i)]
    exact e.bandOK le_rfl (fun n => (n rfl).elim)

variable {M : Meter} {q : ℝ} {lock rest : Bool}

def run (g : M.Good) (m : Camp.Mode T M q lock rest) : Run T :=
  ⟨⟨M, q, g, m.width⟩, lock, rest, m⟩

theorem makesOpera : OperaTheory where
  toll a n e _ hi := toll_center a n e hi
  prelude a m :=
    (license (run a.sturdy.good m) a).prelude fun _ hz =>
      (probe a hz).elim (fun _ b => b.jac hz)
  overture {T p s M} a n _ :=
    let m : Camp.Mode T M auxTop false false :=
      ⟨a.sturdy.good.top, by simp, by simp, fun h => by
        have u := a.noise h
        rw [a.primary, n] at u; contradiction⟩
    overture (d := run a.sturdy.good m) a ⟨rfl, rfl⟩
  arc {T p s M q lock rest l z} m a pic al az h :=
    let e : Trip (run (a _ zero_mem_delta).sturdy.good m) p s l z 0 :=
      .flat pic (fun t ht => of_ball (a t ht) (h t ht).1 (h t ht).2.1 (h t ht).2.2) al az
    e.arc.congr fun _ ht => (e.entry _ ht).bridge.symm

end Stagecraft
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.makesOpera

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
