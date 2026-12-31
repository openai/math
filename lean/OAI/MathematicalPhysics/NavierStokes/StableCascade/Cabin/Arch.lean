module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Cabin.Cape


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Cabin

open MemoryGeometry Analysis.AsymptoticField
open LocalizedVorticity SDK
open Set Metric
open scoped FastVector Finance Book.Fees

/-! ## Broadcast

Dark, from scalar cut to scalar cut. A keeper with fanout from the
seed location. It's the book copy operation, with the array added
as output space (zero on input).
-/

namespace Broadcast

open Book

variable {I K : Type}

/-- Deliver to the session slots from just the seed; preserve cargo. -/
abbrev take : I ⊕ K → Unit ⊕ K :=
  Sum.elim (fun _ => .inl ()) Sum.inr

abbrev Mixer (I K : Type) := Keeper (Unit ⊕ K) (I ⊕ K)

abbrev Shelf (I K : Type) := Unit ⊕ (I ⊕ K)

abbrev source : Unit ⊕ K → Shelf I K := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
abbrev dst : I → Shelf I K := Sum.inr ∘ Sum.inl

abbrev prim : Shelf I K → Unit ⊕ K := Sum.elim Sum.inl take

/-- For padding. -/
abbrev addZeros (v : Unit ⊕ K → ℂ) : Shelf I K → ℂ :=
  Sum.elim (v ∘ Sum.inl) (Sum.elim 0 (v ∘ Sum.inr))

theorem pad {c E} (b : Shelf I K → R3) (f : Unit ⊕ K → VF) (v : Unit ⊕ K → ℂ) :
    ∃ F, Cord c (c.cut E (b ∘ source)) (c.cut E b)
      (encode f v) (encode (f ∘ prim) (addZeros v)) 1 F := by
  have hi : Function.Injective (source (I := I) (K := K)) :=
    Function.LeftInverse.injective (g := prim) (by rintro (_ | _) <;> rfl)
  let y := encode (f ∘ prim) (addZeros (I := I) v)
  have h : encode f v = y ∘ source := by funext i; cases i <;> rfl
  rw [h]
  refine ⟨_, Cord.pad c (c.cut E b) (y := y) hi ?_⟩
  rintro (a | i | j) off
  · exact (off ⟨.inl a, rfl⟩).elim
  · exact zero_smul ℂ _
  · exact (off ⟨.inr j, rfl⟩).elim

variable [Addr I]

abbrev step : Step (Shelf I K) := .broad (fun _ => ()) Sum.inl dst

theorem valid {slot : Shelf I K → Place} (h : Rect (slot ∘ dst)) :
    step.Valid slot := by
  let : IsEmpty (D Unit) := inferInstanceAs (IsEmpty Empty)
  refine ⟨⟨Function.Embedding.ofIsEmpty, fun _ _ => by contradiction⟩, ?_, h⟩
  let a := slot (.inl ())
  let e : D Unit ↪ Axis × ℕ := Function.Embedding.ofIsEmpty
  exact ⟨a.lane, a.site - digits e (), e, fun _ => by rw [sub_add_cancel]; rfl⟩

theorem fan {slot : Shelf I K → Place} (h : Rect (slot ∘ dst)) :
    Repeat slot (source ∘ prim) := by
  have hs : (source ∘ prim) = Function.extend dst (Sum.inl ∘ fun _ => ()) (id : Shelf I K → _) := by
    funext j
    rcases j with (_ | i | _)
    · exact (Function.extend_apply' _ _ _ (by rintro ⟨_, e⟩; cases e)).symm
    · symm
      exact (Sum.inr_injective.comp Sum.inl_injective).extend_apply _ _ i
    · exact (Function.extend_apply' _ _ _ (by rintro ⟨_, e⟩; cases e)).symm
  rw [hs]
  exact .fan (valid h)

abbrev start : ℝ := 0.135

theorem copies [Fintype I] [Fintype K]
    {c : Caps} [c.Funds] {E : ℝ} {A} {b : Shelf I K → R3} {n slot}
    (book : Stock c E A b n slot)
    (rect : Rect (slot ∘ dst)) (keep : Regions n (range (slot ∘ Sum.inr))) :
    ∃ M, Copies c E (b ∘ source) (b ∘ Sum.inr) take M ∧
      Paid c A start Glass.start M.score := by
  obtain ⟨D, h, p⟩ := book.copy (a := start) (b := Glass.start)
    (bookLength (by constructor <;> norm_num [start, Glass.start]))
    Sum.inr_injective keep (fan rect)
  refine ⟨⟨D.toTip, fun e f => D.gain e (f ∘ prim)⟩,
    ⟨h.toPolished, fun m pf => h.gain m (fun _ => pf _), ?_, ?_⟩, p⟩
  · exact fun t tf m pf => h.test_gain t (fun _ => tf _) m (fun z hz _ => pf z hz _)
  intro e f v m pf hv
  obtain ⟨_, k⟩ := pad (c := c) (E := E) b f v
  have hv' (j : Shelf I K) : ‖addZeros v j‖ ≤ Mid.cap c := by
    rcases j with (_ | _ | _)
    · exact hv _
    · exact norm_zero.le.trans (by finance)
    · exact hv _
  have r := (h.shadow m (fun i => pf (prim i)) hv').pre k
  have eq (j : I ⊕ K) :
      addZeros v (((source (I := I) ∘ prim) ∘ Sum.inr) j) = v (take j) := by cases j <;> rfl
  simp only [one_mul, eq] at r
  exact r

end Broadcast
variable {d : Dim}

open Book (Paid encode pace_zero pace_splice tape_glue)
open Bridge

/-! ## Helpers -/

theorem le_two {x : ℂ} {a : ℝ} (h : ‖x - 1‖ ≤ a) (ha : a ≤ 1) :
    ‖x‖ ≤ 2 :=
  (norm_le_norm_sub_add x 1).trans ((add_le_add (h.trans ha) norm_one.le).trans (by norm_num))
/-- A profile is compared with the reference before storing; the latter
already has thick derivative bounds. Thus even with cheap weather
(no higher derivatives controlled) reset reading sees the reference. -/
theorem stored_read {c : Caps} [c.Funds] (mag : Mag.Valid c) {E : ℝ} {d : Port} {S : MotionSchedule}
    {A : Set R3} {e : Env} {q : Tape} {f : VF}
    (law : Shield.SaveLaw c S A d (c.cell E).regRad)
    (a : c.Allows E) (b : Shield.Breeze c S.I e) (p : Shield.Wide c S.I q)
    (h : c.Canon E f) :
    ‖c.reg.read (Shield.saved c S A e q d (c.cell E).regRad f) - 1‖ ≤ E ^ (-0.5 : ℝ) := by
  have ref := Caps.canon_profile a mag.toGood
  have u := law.near b p h.packet ref.packet h.near (D := c.N) mag.toGood.jets
  rw [← ref.read, ← map_sub]
  exact (mag.toGood.read_bd u).trans (by pay [a, c.read_fee])

namespace Arch

variable {T : Studio d}

local notation "c" => T.caps ResponseSwitch.Phase.early
local notation "E" => T.x.Eo

variable (T)

abbrev rates :=
  Cash c E ∧ 1 ≤ T.x.n ∧ 2 ≤ T.x.n ^ (1e-5 : ℝ) ∧ T.x.n ≤ E ^ (1e-5 : ℝ)

theorem rates_of [(c).Funds] [T.x.Tuned] : rates T :=
  ⟨cash ⟨by weave, by weave⟩, by weave, by weave, by weave⟩

abbrev Cargo (d : Dim) := d.Cargo .early
abbrev Inlet (d : Dim) := Unit ⊕ Cargo d

abbrev lens := (c).cut E T.gr
abbrev storage := (c).cut E (T.ain .early)

abbrev radius := 4 * ((c).cell E).regRad

abbrev slots := Sum.elim T.gr (T.ain .early)

/-! ## Placement -/

abbrev beacon := Sum.elim (fun i => T.finish .early (.inl i)) (slots T)

variable {T}

section
open PacketExpression Book

variable [T.x.Tuned] [T.x.Grain] (p : T.Commission)
include p

theorem jump :
    Bridge.CanJump c (T.reel .early) T.x.Em E T.x.N T.x.n (T.finish .early) (T.seat .early) where
  old := ⟨by weave, by weave⟩
  new := (p.station .ord).allows
  scale := by weave
  Nm_low := by weave
  n_low := by weave
  N_high := by weave
  Nm_high := by weave
  n_high := by weave
  station := p.directRows.station

theorem glass : Glass.Deal c (T.reel .early) T.x.Eo T.x.stand 1 T.gr where
  fits := p.grRows.fits
  allows := p.grRows.allows
  virtual := ⟨by weave, by weave⟩
  bank := p.grRows.bank
  aligned i := by
    obtain ⟨s, _, hs⟩ := p.stand.slots
    have finer : Finer (T.x.h (T.x.Eo ^ 7)) (T.x.g T.x.Eo) :=
      .dyad (by grain) (by weave) (by weave)
    obtain ⟨a, ha⟩ := Aligned.finer finer (show Aligned _ (T.gr i - T.x.stand) from
      ⟨s i, sub_eq_iff_eq_add'.mpr (hs i)⟩)
    exact ⟨a 2, by rw [ha]; rfl⟩

  card := by
    rw [Cubic.card]
    weave [p.pins.gr]

theorem inlet_ok : (inlet T).OK c := by
  have := p.funds .early
  refine ⟨fun i => ?_, fun i => ?_, p.directRows.center, fun i => ?_, p.directRows.cut.ok.card⟩
  · change _ ≤ T.x.h T.x.Em ∧ T.x.h T.x.Em ≤ _
    exact ⟨by weave, by weave⟩
  · change _ ≤ Bridge.entry T.x.N ∧ Bridge.entry T.x.N ≤ _
    exact ⟨by weave, by weave⟩
  · exact rate_fee (jump p).old

abbrev rear (D : Deck d) := (Bundle.singleton D.GR).sum (D.cargo .early)

abbrev halo (D : Deck d) := (D.roll .seed).sum (rear D)

theorem haloWoven : Woven (T.x.g T.x.Eo) 0 (halo T.deck) (beacon T) := by
  refine Patched.join p.direct.inl (Patched.join p.stand_zero p.ain_early ?_) ?_
  · exact fun i j _ => p.gr_ne i (.inr j)
  · rintro i (j | j) _
    · exact Ne.symm (p.gr_ne j (.inl i))
    · exact p.direct.injective.ne (show Sum.inl i ≠ Sum.inr j by simp)

omit [T.x.Grain] in
theorem rearCount : (rear T.deck).count ≤ T.x.lanes := by
  have hb : 1 + T.x.allowance ^ 6 ≤ T.x.lanes := by weave [T.x.lanes_ge]
  exact (Fam.Small.sum (.singleton (A := T.deck.GR) p.quota.session)
    (p.quota.cargo T.deck .early)).count.trans hb

theorem haloDist (i) : dist (beacon T i) 0 ≤ T.x.floor := by
  rcases i with (i | i | i)
  · exact p.directRows.dist_le (.inl i)
  · change dist (T.gr i) 0 ≤ _
    refine (dist_triangle _ T.x.stand _).trans ?_
    rw [dist_zero_right, T.x.stand_norm]
    weave [p.gr_dist i]
  · exact p.directRows.dist_le (.inr i)

theorem mix :
    ∃ M, Copies c E (T.finish .early) (slots T) Broadcast.take M ∧
      Paid c (T.seat .early) Broadcast.start Glass.start M.score := by
  have := p.funds .early
  let : Addr d.GR := T.deck.session
  obtain ⟨w, f⟩ := p.floor
  obtain ⟨L, hL, he⟩ := f.houses (haloWoven p).patch (haloDist p)
  have hr : (rear T.deck).Rects (L ∘ Sum.inr) :=
    (Bundle.rects_sum.mp hL.rects).2
  have st := f.charter.1.roomy hL.inj hL.fits
  rw [he] at st
  rw [show T.finish .early = beacon T ∘ Broadcast.source by funext i; cases i <;> rfl]
  exact Broadcast.copies st
    (Bundle.rects_singleton.mp (Bundle.rects_sum.mp hr).1)
    (hr.regions (rearCount p))

end

variable (T)

/-! ## Entrance solver -/
/-- The solver chain and its layout qualifications. -/
structure Stage where
  jump : Solver (Inlet d)
  mix : Broadcast.Mixer d.GR (Cargo d)
  glass : Glass.Solver d.GR
  reset : Book.Reset (Cargo d)
  cash : rates T
  passes : Passes c T.x.Em E T.x.N T.x.n (T.finish .early) jump
  first : Book.Paid c (T.seat .early) start Broadcast.start jump.score
  copies : Book.Copies c E (T.finish .early) (slots T) Broadcast.take mix
  second : Book.Paid c (T.seat .early) Broadcast.start Glass.start mix.score
  sound : Glass.Sound c E T.gr glass
  third : Book.Paid c T.x.glass Glass.start Glass.stop glass.score
  resets : Book.Resets c E (T.ain .early) ((c).fee E) ((c).fee E) (radius T) 1 reset
  fourth : Book.Paid c (T.seat .early) Glass.stop stop reset.score
  inlet_ok : (inlet T).OK c
  lens_ok : Solid c T.x.glass (lens T)
  seat : T.x.glass ⊆ T.seat .early
  mag : Mag.Valid c
  space : Space c E glass.score T.x.glass (storage T)

variable {T}

theorem timed [(c).Funds] : Book.Length c (stop - Glass.stop) :=
  bookLength (by constructor <;> norm_num [stop, Glass.stop])

theorem order [T.x.Tuned] [T.x.Grain] (p : T.Commission) : Nonempty (Stage T) := by
  have := p.funds .early
  have cash := rates_of T
  have a := cash.1.2.2.2.1
  have f := Book.duty_fee a
  have r : radius T ∈ Icc 1 ((c).N ^ (0.5 : ℝ)) := ⟨by finance [cash], by finance [cash]⟩
  have l := p.grants .early
  obtain ⟨j, hj, jp⟩ := l.bridge.jump (jump p)
  obtain ⟨m, hm, mp⟩ := mix p
  obtain ⟨g, hg, gp⟩ := l.glass (glass p)
  have paid := gp.seat p.grRows.edge
  have h := p.ainRows
  obtain ⟨s, hs, sp⟩ := l.book.reset a h.fits h.bank timed f f r (g := 1)
    (by rw [abs_one]; exact cash.1.1)
  rw [globalize] at hs
  refine ⟨⟨j, m, g, s, cash,
    hj, jp, hm, mp, hg, paid, hs, h.pay sp,
    inlet_ok p, p.grRows.cut, T.inside.glass, l.mag, ?_⟩⟩
  have len : Book.Length c (Glass.stop - Glass.start) :=
    bookLength (by constructor <;> norm_num [Glass.stop, Glass.start])
  refine .of_layout (p.library _) a len paid (T.inside.glass.trans (T.inside.seat _))
    h.cut.ok (fun i x hx => ?_)
  have hi : ‖T.ain .early i‖ ≤ 1 := p.stow.direct_site (.inr i)
  have he : dist T.x.stand x ≤ T.x.e 259 := by rw [dist_comm]; exact hx
  weave [T.x.stand_norm, norm_triangle T.x.stand x,
    norm_triangle x (T.ain .early i), dist_comm x (T.ain .early i), hi, he]

namespace Stage

variable (P : Stage T)

abbrev approach := P.jump.score.seq P.mix.score
abbrev finish := P.glass.score.seq P.reset.score
abbrev score := P.approach.seq P.finish

abbrev ej := (c).clip P.jump.score.J
abbrev em := (c).clip P.mix.score.J
abbrev eg := (c).clip P.glass.score.J

abbrev point (e) := P.jump.profile (P.ej e)
abbrev valuation (e) := P.jump.survey (P.ej e)

abbrev profile (e) := P.mix.profile (P.em e)
abbrev gain (e) := P.mix.gain (P.em e) (P.point e)

/-- Input to the detector at busy reading b. -/
def queue (e : Env) (b : ℂ) : d.GR → VF := fun i =>
  (P.gain e (.inl i) * b) • P.profile e (.inl i)

abbrev flash (e) (b) := P.glass.emission (P.eg e) (P.queue e b)

/-- Input to cargo store (per unit). -/
abbrev cargo (e) := P.profile e ∘ Sum.inr

/-- Input to reset (per stored unit). -/
def pilot (e q) := (storage T).saved c P.glass.score T.x.glass (P.eg e) q (P.cargo e)

abbrev reload (e q i) := P.reset.read e i (P.pilot e q i)
abbrev through (e q i) := P.gain e (.inr i) * P.reload e q i

def solver : Arch d where
  score := P.score
  profile := P.reset.profile
  survey e q i f := P.through e q i * P.valuation e (.inr i) f
  busy e := P.valuation e ∘ Sum.inl
  act e b := splice P.approach.b 0 (splice P.glass.score.b (P.flash e b) 0)
  gain := P.glass.gain

/-! ### Timing -/

theorem left : Book.Consecutive P.jump.score P.mix.score :=
  P.first.consecutive P.second

theorem right : Book.Consecutive P.glass.score P.reset.score :=
  P.third.consecutive P.fourth

theorem stages : Book.Consecutive P.approach P.finish where
  left := P.left.left.trans (P.left.eq.trans_le P.left.right)
  right := P.right.left.trans (P.right.eq.trans_le P.right.right)
  eq := (show P.mix.score.b = P.glass.score.a from P.second.match_time P.third)

theorem slotJ : P.jump.score.J ⊆ P.score.I :=
  Ico_subset_Icc_self.trans (P.left.left_subset.trans P.stages.left_subset)

theorem slotM : P.mix.score.J ⊆ P.score.I :=
  Ico_subset_Icc_self.trans (P.left.right_subset.trans P.stages.left_subset)

theorem slotG : P.glass.score.I ⊆ P.score.I :=
  P.right.left_subset.trans P.stages.right_subset

theorem clipG : P.glass.score.J ⊆ P.score.I :=
  Ico_subset_Icc_self.trans P.slotG

theorem reserve : P.reset.score.I ⊆ P.score.I :=
  P.right.right_subset.trans P.stages.right_subset

include P in
theorem allow : (c).Allows E := P.cash.1.2.2.2.1

/-! ### Locality -/

variable {e g : Env}

theorem busy_local (a : e.Agrees rise g) :
    P.solver.busy e = P.solver.busy g := by
  have ee : P.ej e = P.ej g := Caps.clip_local _
    (by rw [MotionSchedule.J, P.first.1, P.first.2.1]; exact a)
  exact congrArg (fun y => P.jump.survey y ∘ Sum.inl) ee

theorem point_local (a : e.Agrees epoch g) :
    P.point e = P.point g := by
  let I := Ico (0.13425 : ℝ) 0.135
  have s : I ⊆ epoch := Ico_subset_Ico le_rfl (by norm_num [Glass.stop])
  have t : I ⊆ P.jump.score.J := by
    rw [MotionSchedule.J, P.first.1, P.first.2.1]
    exact Ico_subset_Ico (by norm_num [start]) le_rfl
  exact P.passes.recent ((((c).agrees_clip _ e).mono t).symm.trans <|
    (a.mono s).trans (((c).agrees_clip _ g).mono t))

theorem act_local (a : e.Agrees epoch g) :
    P.solver.act e = P.solver.act g := by
  have s : P.mix.score.J ⊆ epoch := by
    rw [MotionSchedule.J, P.second.1, P.second.2.1]
    exact Ico_subset_Ico (by norm_num [Broadcast.start]) (by norm_num [Glass.start, Glass.stop])
  have t : P.glass.score.J ⊆ epoch := by
    rw [MotionSchedule.J, P.third.1, P.third.2.1]
    exact Ico_subset_Ico (by norm_num [Glass.start]) le_rfl
  have em : P.em e = P.em g := Caps.clip_local _ (a.mono s)
  have eg : P.eg e = P.eg g := Caps.clip_local _ (a.mono t)
  have q : P.queue e = P.queue g := by
    unfold Stage.queue Stage.gain Stage.profile
    rw [em, P.point_local a]
  simp only [Stage.solver, Stage.flash, q, eg]

theorem on {b : ℂ} : EqOn (P.solver.act e b) (P.flash e b) P.glass.score.J := by
  rintro t ⟨ha, hb⟩
  exact (ite_eq_right (P.stages.eq.trans_le ha).not_gt).trans (ite_eq_left hb)

theorem during : Ioo Glass.start Glass.stop ⊆ P.glass.score.J := by
  rw [MotionSchedule.J, P.third.1, P.third.2.1]
  exact Ioo_subset_Ico_self

theorem pure {ζ} (p : Glass.Pure c e ζ) : Glass.Pure c (P.eg e) ζ := by
  have a : (P.eg e).Agrees _ e := ((c).agrees_clip _ _).symm.mono P.during
  refine ⟨a.w.trans p.vel, fun t ht => ?_⟩
  rw [Env.ζ, a.ν ht]
  exact p.pulse t ht

theorem forward : Book.Paid c (T.seat .early) start Glass.start P.approach :=
  P.first.seq P.second

variable [(T.caps .early).Funds]

/-! ### Approach to the detector -/

section
variable (m : (T.caps .early).Mild T.x.Eo P.score.I e)
include m

theorem initial : (c).Profiles E (P.point e) :=
  P.passes.profiles (m.mono P.slotJ).clip

theorem profiles : (c).Profiles E (P.profile e) :=
  P.copies.profiles (m.mono P.slotM).clip

theorem profile_sup (i) : SupLe (P.profile e i) 11 :=
  (P.profiles m i).sup P.allow P.mag.toGood

theorem gain_near (i) : ‖P.gain e i - 1‖ ≤ Book.Mid.err E :=
  P.copies.gain (m.mono P.slotM).clip (P.initial m) i

theorem two (i) : ‖P.gain e i‖ ≤ 2 :=
  le_two (P.gain_near m i) (by pay [P.cash])

end

section

variable {m} {e : ℂ → Env} (te : TestEnv m P.score.I e)
variable (adm : ∀ z ∈ disk, (T.caps .early).Mild T.x.Eo P.score.I (e z))
include te adm

theorem test_profile (i) : TestVF m (fun z => P.profile (e z) i) :=
  P.copies.test_profile ((te.mono P.slotM).clip c) (fun z hz => ((adm z hz).mono P.slotM).clip) i

theorem test_gain (i) : Test m (fun z => P.gain (e z) i) :=
  P.copies.test_gain ((te.mono P.slotM).clip c)
    (P.passes.test_profile ((te.mono P.slotJ).clip c) (fun z hz => ((adm z hz).mono P.slotJ).clip))
    (fun z hz => ((adm z hz).mono P.slotM).clip) (fun z hz => P.initial (adm z hz)) i

theorem test_valuation :
    Tested (entry T.x.N) m (fun z => P.valuation (e z)) :=
  P.passes.test_survey ((te.mono P.slotJ).clip c) (fun z hz => ((adm z hz).mono P.slotJ).clip)

end

/-! ### Date with a detector

Event and Test claims directly; no need to schedule cargo storage yet.
-/

section
variable {b : ℂ}
variable (m : (T.caps .early).Mild T.x.Eo P.score.I e) (hb : ‖b‖ ≤ 3)
include m hb

theorem level (i) : ‖P.gain e (.inl i) * b‖ ≤ 6 := by
  rw [norm_mul]
  exact (mul_le_mul (P.two m _) hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem admits : Glass.Admits c E P.glass.score (P.eg e) (P.queue e b) where
  mild := (m.mono P.clipG).clip
  packet i := (P.profiles m _).packet.smul _
  sup i := ((P.profile_sup m (.inl i)).smul _).mono (by pay [P.cash, P.level m hb i])

theorem near (i) : ‖(c).reg.read (P.queue e b i) - b‖ ≤ (c).N⁻¹ := by
  rw [Stage.queue, map_smul, (P.profiles m _).read, smul_eq_mul, mul_one,
    ← sub_one_mul, norm_mul]
  pay [hb, P.cash, P.gain_near m (.inl i)]

theorem event [KernelTheory] :
    Event T P.score e b P.solver.gain (P.solver.act e b) where
  toPlain := by
    have a := (c).agrees_clip P.glass.score.J e
    have f := (P.sound.radiant (P.admits m hb)).congr a.ν a.w (eqOn_refl ..)
    have pos : 0 ≤ E := by pay [P.cash]
    refine (Radiant.Plain.zero ?_ pos).seq
      (f.seq (.zero (duration P.fourth timed) pos) P.right.eq) P.stages.eq
    exact duration P.forward (bookLength (by constructor <;> norm_num [start, Glass.start]))
  off t ht := by
    simp only [Stage.solver, splice, Pi.zero_apply, P.forward.2.1, P.third.2.1]
    split_ifs with a j
    · rfl
    · exact (ht ⟨le_of_not_gt a, j⟩).elim
    · rfl
  pace {k _} hk r w := by
    have pos := bill_nonneg (k := k) r
    have hB := zero_le_one.trans r.1
    refine Book.pace_splice P.stages.eq (Book.pace_zero pos)
      (Book.pace_splice P.right.eq (invoice r ?_) (Book.pace_zero pos))
    refine P.sound.pace (P.admits m hb) hk.2 (reheated r)
      (reheat r ((w.mono P.clipG).clip hB)) (fun i => ?_)
    have u := P.copies.heater (m.mono P.slotM).clip hk.2 (original r)
      ((w.mono P.slotM).clip hB) (.inl i)
    exact (u.jetOn.const_smul (P.gain e (.inl i) * b)).weaken (by pay [r.1, P.cash, P.level m hb i])
  sticker {φ} cp := by
    have r := P.sound.reading (P.admits m hb) cp (hb.trans (by norm_num)) (P.near m hb)
      (P.on.mono P.during)
    exact ⟨r.bound, fun p => r.first (P.pure p), fun p => r.signal (P.pure p)⟩

end

/-! ### Through channel

Cargo measurements with supplied proxy. Calibration; tests.
-/

variable {q : Tape}

section
variable (m : (T.caps .early).Mild T.x.Eo P.score.I e)
include m

theorem cargo_has : (storage T).Has (P.cargo e) :=
  fun _ => (P.profiles m _).packet

theorem cargo_sup (i) : SupLe (P.cargo e i) 11 :=
  P.profile_sup m _

variable (p : (T.caps .early).Proxy P.score.I q)
include p

theorem saved (i) :
    Shield.Saved c P.glass.score (P.eg e) q ((c).cell E).regRad
      (P.cargo e i) (P.pilot e q i) 11 := by
  unfold Stage.pilot
  exact P.space.saved (m.mono P.clipG).clip (p.mono P.slotG) (P.cargo_has m) (P.cargo_sup m) i

theorem pilot_has (i) : IsPacket (radius T) (P.pilot e q i) :=
  (P.saved m p i).packet

theorem pilot_sup (i) : SupLe (P.pilot e q i) (c).N :=
  (P.saved m p i).sup.mono (by pay [P.cash])

theorem reload_near (i) : ‖P.reload e q i - 1‖ ≤ E ^ (-0.3 : ℝ) := by
  have r := P.resets.read (m.mono P.reserve) (P.pilot_has m p i) (P.pilot_sup m p i) i
  rw [Complex.ofReal_one, one_mul] at r
  have s : ‖(c).reg.read (P.pilot e q i) - 1‖ ≤ E ^ (-0.5 : ℝ) := by
    unfold Stage.pilot Board.saved
    exact stored_read P.mag (P.space.saveLaw i) P.allow (P.space.breeze (m.mono P.clipG).clip)
      (p.wide.mono P.slotG) (P.profiles m (.inr i))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add r s).trans (by pay [P.cash]))

theorem through_near (i) : ‖P.through e q i - 1‖ ≤ E ^ (-0.001 : ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.gain e (.inr i)) _).trans ?_
  rw [through, ← mul_sub_one, norm_mul]
  pay [P.cash, P.two m (.inr i), P.gain_near m (.inr i), P.reload_near m p i]

omit p in
theorem measure {ι : Type} (u : ι → Inlet d) (a : ι → ℂ)
    (ha : ∀ i, ‖a i - 1‖ ≤ E ^ (-0.001 : ℝ)) :
    Measurement T (fun i f => a i * P.valuation e (u i) f) := by
  have j := (m.mono P.slotJ).clip
  have lin := P.passes.linear j
  unfold Stage.valuation Stage.ej
  constructor
  · exact
      { smul := by intro i z f pf; erw [lin.smul _ _ pf, mul_left_comm]
        add := by intro i f g pf pg; erw [lin.add _ pf pg, mul_add] }
  · intro f A pf bd i
    rw [norm_mul]
    pay [P.cash, le_two (ha i) (by pay [P.cash]), P.passes.bound j pf bd (u i), bd.nonneg]
  · intro f A pf bd i
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.jump.survey (P.ej e) (u i) f) _).trans ?_
    rw [← sub_one_mul, norm_mul]
    pay [P.cash, bd.nonneg, ha i, P.passes.bound j pf bd (u i), P.passes.near j pf bd (u i)]

end

end Stage

/-! ### Activation -/

variable (T)

theorem packed : (c).cut E (slots T) = (lens T).sum (storage T) := by
  apply Board.ext <;> funext i <;> cases i <;> rfl

private theorem empty_ok : (Board.empty : Board Empty).OK c where
  h i := i.elim
  rad i := i.elim
  center i := i.elim
  fee i := i.elim
  card := by rw [Nat.card_of_isEmpty, Nat.cast_zero]; positivity

variable {T}

namespace Stage

variable (P : Stage T) (e : Env)

/-- Session and storage payload together. -/
abbrev grouped (b) (v) :=
  Sum.elim (P.queue e b) (Book.encode (P.cargo e) v)

variable (x : Inlet d → VF)

/-- Scalars at end of jump. -/
abbrev amount (i) := P.valuation e i (x i)
abbrev b := P.amount e x (.inl ())

/-- Scalars entering storage. -/
abbrev v (i) := P.gain e (.inr i) * P.amount e x (.inr i)

theorem broadcast :
    Book.encode (P.mix.profile (P.em e))
      (fun i => P.mix.gain (P.em e) (P.point e) i * P.amount e x (Broadcast.take i)) =
    P.grouped e (P.b e x) (P.v e x) := by
  funext i
  cases i <;> rfl

variable {x e}
variable [(T.caps .early).Funds]

section
variable (m : (T.caps .early).Mild T.x.Eo P.score.I e)
include m

section
variable (has : (inlet T).Has x)
variable (bd : ∀ i, SupLe (x i) (capacity (T.caps .early)))
include has bd

theorem amount_cap (i) : ‖P.amount e x i‖ ≤ (c).u 220 :=
  (P.passes.bound (m.mono P.slotJ).clip (has i) (bd i) i).trans (by finance [P.cash])

theorem v_cap (i) : ‖P.v e x i‖ ≤ (c).u 250 := by
  rw [Stage.v, norm_mul]
  finance [P.cash, P.two m (.inr i), P.amount_cap m has bd (.inr i)]

theorem approach_shadow :
    Shadow c P.approach (inlet T) ((c).cut E (slots T)) e x
      (P.grouped e (P.b e x) (P.v e x)) 0 ((c).u 1900) ((c).u 71000) := by
  have j := (m.mono P.slotJ).clip
  have k := (m.mono P.slotM).clip
  have u := (P.passes.shadow j has (fun i => (bd i).mono (by finance [P.cash]))).transfer
    j.toRegular ((c).agrees_clip _ e).symm
  have v := (P.copies.shadow k (P.initial m) (v := P.amount e x)
    (fun i => (P.amount_cap m has bd i).trans (by finance [P.cash]))).transfer
    k.toRegular ((c).agrees_clip _ e).symm
  rw [← P.broadcast]
  exact ((u.seq v P.left.eq).congr (fun _ _ => (ite_self _).symm)).mono
    (by finance [P.cash]) (by finance [P.cash])

end

variable {q : Tape} (p : (T.caps .early).Proxy P.score.I q)
include p

theorem store {b : ℂ} {v : Cargo d → ℂ}
    (hb : ‖b‖ ≤ 3) (cap : ∀ i, ‖v i‖ ≤ (c).u 250)
    (ok : EqOn q ((c).proxyOf (P.solver.act e b)) P.score.J) :
    Shadow c P.glass.score ((c).cut E (slots T)) ((storage T).grow 4) e
      (P.grouped e b v) (Book.encode (P.pilot e q) v) (P.flash e b) ((c).u 3000) ((c).u 90000) := by
  have sg : P.glass.score.J ⊆ P.score.J :=
    Ico_subset_Ico (P.stages.left.trans P.stages.eq.le) (P.right.eq.trans_le P.right.right)
  have a := P.admits m hb
  have proxy : EqOn q ((c).proxyOf (P.flash e b)) P.glass.score.J :=
    (ok.mono sg).trans (fun _ ht => congrArg (c).project (P.on ht))
  have combined := P.space.store v a.mild (p.mono P.slotG)
    (P.sound.radiant a).toRadiant proxy
    (P.sound.shadow a) (by finance [P.cash]) (by finance [P.cash])
    P.lens_ok.ok P.lens_ok.within
    (empty_ok T) (fun i => i.elim) (fun i => i.elim)
    (P.cargo_has m) (fun i => (P.cargo_sup m i).mono (by pay [P.cash])) cap
  have trimmed := combined.post (.equiv c _ _ (Equiv.emptySum _ _).symm)
  rw [mul_one] at trimmed
  rw [packed]
  unfold Stage.pilot
  exact trimmed.transfer a.mild.toRegular ((c).agrees_clip _ e).symm

theorem shadow {x} (has : (inlet T).Has x) (bd : ∀ i, SupLe (x i) (capacity c))
    (hb : ‖P.b e x‖ ≤ 3)
    (ok : EqOn q ((c).proxyOf (P.solver.act e (P.b e x))) P.score.J) :
    Shadow c P.score (inlet T) (storage T) e x
      (Book.encode (P.reset.profile e) (fun i => P.solver.survey e q i (x (.inr i))))
      (P.solver.act e (P.b e x)) (Cabin.price c) (Cabin.cost c) := by
  have cap := P.v_cap m has bd
  have store := P.store m p hb cap ok
  let y := Book.encode (P.pilot e q) (P.v e x)
  have r := m.mono P.reserve
  have reset := P.resets.shadow (f := y) r (fun i => (P.pilot_has m p i).smul _)
    (fun i => ((P.pilot_sup m p i).smul _).mono (by finance [P.cash, cap i]))
  have read (i) : P.reset.read e i (y i) = P.solver.survey e q i (x (.inr i)) :=
    (P.resets.smul r (P.pilot_has m p i) i _).trans (mul_right_comm _ _ _)
  rw [← funext read]
  exact ((P.approach_shadow m has bd).seq (store.seq reset P.right.eq) P.stages.eq).mono
    (by finance [P.cash]) (by finance [P.cash])

end

theorem charter [KernelTheory] : Charter T P.solver where
  profiles m := P.resets.profiles (m.mono P.reserve)
  heater m k b w := P.resets.heater (m.mono P.reserve) k b (w.mono P.reserve)
  test_profile te adm :=
    P.resets.test_profile (te.mono P.reserve) (fun z hz => (adm z hz).mono P.reserve)
  inlet_ok := P.inlet_ok
  paid := P.forward.seq ((P.third.seat P.seat).seq P.fourth)
  survey m p := P.measure m Sum.inr _ (P.through_near m p)
  busy m := by
    simpa only [one_mul] using! P.measure m Sum.inl (fun _ => 1)
      (fun _ => by rw [sub_self, norm_zero]; pay [P.cash])
  gain := P.sound.gain
  event m b := P.event m b
  act_local := P.act_local
  busy_local := P.busy_local
  test_busy te adm := ⟨fun tf p b i => (P.test_valuation te adm).test tf p b (.inl i)⟩
  test_act {m e b} te tb adm sz := by
    have t := P.sound.test ((te.mono P.clipG).clip c) (x := fun z => P.queue (e z) (b z))
      (fun i => (P.test_profile te adm (.inl i)).smul ((P.test_gain te adm (.inl i)).mul tb))
      (fun z hz => P.admits (adm z hz) (sz z hz))
    exact Book.tape_glue TestTape.zero (Book.tape_glue t TestTape.zero _) _
  test_survey {m e q} te tq a p := by
    refine ⟨fun tf pf bd i => ?_⟩
    have saved : TestVF m (fun z => P.pilot (e z) (q z) i) := by
      unfold Stage.pilot
      exact P.space.test ((te.mono P.clipG).clip c) (tq.mono P.slotG)
        (w := fun z => P.cargo (e z)) (fun _ => P.test_profile te a _)
        (fun z hz => ((a z hz).mono P.clipG).clip) (fun z hz => (p z hz).mono P.slotG)
        (fun z hz => P.cargo_has (a z hz)) (fun z hz => P.cargo_sup (a z hz)) i
    have r := P.resets.test_read (te.mono P.reserve) saved
      (fun z hz => (a z hz).mono P.reserve)
      (fun z hz => P.pilot_has (a z hz) (p z hz) i)
      (fun z hz => P.pilot_sup (a z hz) (p z hz) i) i
    exact ((P.test_gain te a (.inr i)).mul r).mul ((P.test_valuation te a).test tf pf bd (.inr i))
  shadow m p := P.shadow m p

end Stage

theorem build [KernelTheory] [T.x.Tuned] [T.x.Grain] (p : T.Commission) :
    ∃ D, Charter T D := by
  obtain ⟨P⟩ := order p
  have := p.funds .early
  exact ⟨_, P.charter⟩

end Arch

/-! ## All three gates -/

theorem grant [KernelTheory] :
    WStep (Commissioned) (: Granted) := by
  filter_upwards
  intros
  constructor
  · exact Commissioned.awarded.mono fun _ ⟨_, _, p⟩ => Arch.build p
  · refine Commissioned.awarded.mono fun _ ⟨_, _, p⟩ => ?_
    obtain ⟨D, award, a, b⟩ := (p.grants .late).bridge.voucher (Cape.door p)
    exact ⟨D, award, a, b⟩
  · exact Commissioned.awarded.mono fun _ ⟨_, _, p⟩ => Cape.build p

end StableCascade.Cabin

end

end OAI.MathematicalPhysics.NavierStokes
