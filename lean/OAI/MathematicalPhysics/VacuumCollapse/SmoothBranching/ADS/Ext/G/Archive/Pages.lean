module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Roll

/-!
# G archive: pages

Field machinery instantiated on seeds. This is the part of the state
of the iteration which we update to convergence; thus beyond controls
for archiving (`Page`), we set up precise control of perturbations (`Gap`)
and an independent **fixed** low-order bound (`Pack`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

open ZoomCalc Ultra AxK
open scoped FastInstances Matrix ContDiff
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Reading the clock -/

def meter {α : Type} [Inv α] (b : Ticks α) :=
  (b.data, b.m⁻¹, b.period⁻¹, b.gap⁻¹, b.pitch⁻¹, b.halo⁻¹, b.scale⁻¹, b.slack⁻¹)

section
variable [Zoom]

structure Dial (b : Ticks K) (B : Hy (Ticks ℝ)) : Prop where
  reads : Reads b.data B.data
  good : b.Good
  raw : Ev B.GoodR

open OfScientific in
theorem dec (n : ℕ) (s : Bool) (e : ℕ) :
    Reads (ofScientific n s e : K) (ofScientific n s e) := by
  have h : K.real (ofScientific n s e) = ofScientific n s e := by
    simpa only [Rat.cast_ofScientific] using map_ratCast K.real (ofScientific n s e)
  exact h ▸ Reads.real _

theorem reads_int {a : K} {x : Hy ℝ} (hx : Reads a x) (h : Ev (IsIntegralR x)) : IntK a :=
  let ⟨n,hn⟩ := ev_exists.mp h
  ⟨n,hx.congr hn⟩

variable {b : Ticks K} {B : Hy (Ticks ℝ)}

namespace Dial

variable (h : Dial b B)
include h

theorem m : Reads b.m B.m := h.reads 0
theorem mass : Reads b.mass B.mass := h.reads 1
theorem period : Reads b.period B.period := h.reads 2
theorem gap : Reads b.gap B.gap := h.reads 3
theorem rate : Reads b.rate B.rate := h.reads 4
theorem spin : Reads b.spin B.spin := h.reads 5
theorem halo : Reads b.halo B.halo := h.reads 6
theorem pitch : Reads b.pitch B.pitch := h.reads 7
theorem beats : Reads b.beats B.beats := h.reads 8
theorem yaw : Reads b.yaw B.yaw := h.reads 9
theorem lam : Reads b.lam B.lam := h.reads 10
theorem scale : Reads b.scale B.scale := h.reads 11
theorem start : Reads b.start B.start := h.reads 12
theorem slack : Reads b.slack B.slack := h.reads 13

theorem lam_pos : 0 < b.lam := lt_of_lt_of_le (by norm_num) h.good.lam_mem.1
theorem rate_pos : 0 < b.rate := lt_of_lt_of_le (by norm_num) h.good.rate_mem.1
theorem beats_pos : 0 < b.beats := zero_lt_two.trans_le h.good.beats_ge

theorem period_pos : 0 < b.period := by
  rw [h.good.period_eq]
  exact mul_pos h.lam_pos (mul_pos h.beats_pos K.pi_pos)

theorem meter_reads : Reads (meter b) (meter B) :=
  ⟨h.reads, h.m.inv h.good.m_pos.ne', h.period.inv h.period_pos.ne',
    h.gap.inv h.good.gap_pos.ne', h.pitch.inv h.good.pitch_pos.ne',
    h.halo.inv h.good.halo_pos.ne', h.scale.inv h.good.scale_pos.ne',
    h.slack.inv h.good.slack_pos.ne'⟩

theorem congr {B' : Hy (Ticks ℝ)} (he : Ev (B = B')) : Dial b B' where
  reads := h.reads.congr (he.mono (congrArg _))
  good := h.good
  raw := by filter_upwards [h.raw,he] with _ hr he; rwa [← he]

end Dial

theorem loop_dummy : Loop (dummy : K) dummy :=
  ⟨.ofNat _, fun _ => show (0 : K) < 1000000 by norm_num⟩

theorem loop_pi {ι : Type} [Finite ι] {P : ι → K} {p : Hy (ι → ℝ)}
    (h : ∀ i, Loop (P i) (p i)) : Loop P p :=
  ⟨fun i => (h i).reads, fun i => (h i.1).pos i.2⟩

theorem Loop.pair {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    {P : A} {Q : B} {p : Hy R} {q : Hy S} (hp : Loop P p) (hq : Loop Q q) :
    Loop (P,Q) (p,q) := by
  refine ⟨⟨hp.reads,hq.reads⟩, ?_⟩
  rintro (i|j)
  · exact hp.pos i
  · exact hq.pos j

theorem Dial.space_loop (h : Dial b B) : Loop b.spacePer B.spacePer := by
  apply loop_pi
  intro i
  fin_cases i
  · exact ⟨h.period,fun _ => h.period_pos⟩
  all_goals exact loop_dummy

theorem Dial.opt_time (h : Dial b B) : Loop (b.period/b.m) (B.period/B.m) :=
  ⟨h.period.div h.m h.good.m_pos.ne', fun _ => div_pos h.period_pos h.good.m_pos⟩

theorem Dial.freq_loop (h : Dial b B) : Loop b.freqPer B.freqPer :=
  h.opt_time.pair loop_dummy

theorem Dial.opt_loop (h : Dial b B) : Loop b.optPer B.optPerR := by
  unfold Ticks.optPer Ticks.optPerR
  refine h.opt_time.pair (Loop.pair (loop_pi ?_) (loop_pi (fun _ => loop_dummy)))
  intro i
  fin_cases i
  · exact ⟨(Reads.ofNat 2).mul .pi_const, fun _ => mul_pos zero_lt_two K.pi_pos⟩
  all_goals exact loop_dummy

private theorem positive {a z : K} {x : Hy ℝ} (hx : Reads a x) (hi : Reads z x⁻¹)
    (hp : Ev (0 < x)) : 0 < a := by
  have he := (hx.mul hi).eq .one (hp.mono fun e => mul_inv_cancel₀ e.ne')
  exact (hx.nonneg (hp.mono fun e => e.le)).lt_of_ne (left_ne_zero_of_mul_eq_one he).symm

private theorem around_one {a : K} {x : Hy ℝ} (hx : Reads a x)
    (h : Ev (x ∈ Set.Icc 0.999 1.001)) : a ∈ Set.Icc 0.999 1.001 :=
  ⟨(dec ..).le hx h.left, hx.le (dec ..) h.right⟩

abbrev Meter (α : Type) := (Fin 14 → α) × α × α × α × α × α × α × α

theorem dial_of_meter (hm : Moderate ‖meter B‖) (hr : Ev B.GoodR) :
    ∃ b, Dial b B := by
  obtain ⟨m,hd,im,_,ig,ip,ih,isc,isl⟩ := hm.exists_norm_value (A:=Meter K)
  let b := Ticks.ofData m.1
  have hb : Reads b.data B.data := by
    rw [show b.data = m.1 from Ticks.data_ofData _]
    exact hd
  have rm : Reads b.m B.m := hb 0
  have rmass : Reads b.mass B.mass := hb 1
  have rperiod : Reads b.period B.period := hb 2
  have rgap : Reads b.gap B.gap := hb 3
  have rrate : Reads b.rate B.rate := hb 4
  have rspin : Reads b.spin B.spin := hb 5
  have rhalo : Reads b.halo B.halo := hb 6
  have rpitch : Reads b.pitch B.pitch := hb 7
  have rbeats : Reads b.beats B.beats := hb 8
  have ryaw : Reads b.yaw B.yaw := hb 9
  have rlam : Reads b.lam B.lam := hb 10
  have rscale : Reads b.scale B.scale := hb 11
  have rslack : Reads b.slack B.slack := hb 13
  have hla := around_one rlam (hr.mono (·.lam_mem))
  have hl : 0 < b.lam := lt_of_lt_of_le (by norm_num) hla.1
  have hπ := mul_pos zero_lt_two K.pi_pos
  have rt := (Reads.ofNat 2).mul Reads.pi_const
  refine ⟨b,hb,?_,hr⟩
  exact {
    m_pos := positive rm im (hr.mono (·.m_pos))
    m_le := rm.le (dec ..) (hr.mono (·.m_le))
    gap_pos := positive rgap ig (hr.mono (·.gap_pos))
    gap_le := rgap.le (dec ..) (hr.mono (·.gap_le))
    pitch_pos := positive rpitch ip (hr.mono (·.pitch_pos))
    pitch_le := rpitch.le (dec ..) (hr.mono (·.pitch_le))
    halo_pos := positive rhalo ih (hr.mono (·.halo_pos))
    halo_le := rhalo.le (dec ..) (hr.mono (·.halo_le))
    scale_pos := positive rscale isc (hr.mono (·.scale_pos))
    scale_le := rscale.le (dec ..) (hr.mono (·.scale_le))
    slack_pos := positive rslack isl (hr.mono (·.slack_pos))
    slack_le := rslack.le (dec ..) (hr.mono (·.slack_le))
    mass_mem := around_one rmass (hr.mono (·.mass_mem))
    rate_mem := around_one rrate (hr.mono (·.rate_mem))
    lam_mem := hla
    beats_ge := (Reads.ofNat 2).le rbeats (hr.mono (·.beats_ge))
    beats_int := reads_int (rbeats.div (.ofNat 2) two_ne_zero) (hr.mono (·.beats_int))
    period_eq := rperiod.eq (rlam.mul (rbeats.mul .pi_const)) (hr.mono (·.period_eq))
    yaw_int := reads_int (((ryaw.mul rperiod).div rlam hl.ne').div rt hπ.ne') (hr.mono (·.yaw_int))
    spin_int := reads_int ((rspin.mul rperiod).div rt hπ.ne') (hr.mono (·.spin_int)) }

theorem dial_fixed {B : Ticks ℝ} (h : B.GoodR) : ∃ b, Dial b B :=
  dial_of_meter (.const _) (.of_forall h)

theorem Dial.frugal (h : Dial b B) (hm : ‖meter B‖ ≲[thin] 1) : b.Frugal 0 := by
  have : Price 0 (meter b) := h.meter_reads.price_norm_iff.mpr (by simpa only [stepR_zero])
  obtain ⟨a,b,c,d,e,f,g,i⟩ := this
  exact ⟨a,b,c,d,e,f,g,i⟩

end

open Lean Meta Elab Tactic in
/-- To prove `Ev (S ...)` for an ordinary proposition structure with
nondependent fields, suffices to prove `Ev` of each field. -/
scoped elab "ev_ctor" : tactic => liftMetaTactic fun goal => goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``Ev 1 do throwError "expected an Ev goal"
  let (ctor, full, stages) ← withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    let s := (mkApp target.appArg! i).headBeta
    let .const n us := s.getAppFn | throwError "expected a structure"
    unless isStructure (← getEnv) n do throwError "expected a structure"
    let ctor := (getStructureCtor (← getEnv) n).name
    let f := mkAppN (.const ctor us) s.getAppArgs
    let type ← inferType f
    let mut stages := #[]
    let mut t := type
    while t.isForall do
      let body := t.bindingBody!
      if body.hasLooseBVars || !(← isProp t.bindingDomain!) then
        throwError "expected nondependent propositional fields"
      stages := stages.push (t.bindingName!, ← mkLambdaFVars #[i] t.bindingDomain!,
        ← mkLambdaFVars #[i] body)
      t := body
    return (← mkLambdaFVars #[i] f, ← mkLambdaFVars #[i] type, stages)
  let mut pr := mkApp2 (mkConst ``Ev.of_forall) full ctor
  let mut gs := #[]
  for (name, p, q) in stages do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Ev) p) name
    gs := gs.push g.mvarId!
    pr := mkApp4 (mkConst ``Ev.mp) p q g pr
  goal.assignIfDefEq pr
  return gs.toList

/-! ## Real controls -/

structure Gap (n : ℕ) (d : ℝ) (s t : Seed ℝ) : Prop where
  ticks : s.toTicks = t.toTicks
  charge : dist s.charge t.charge ≤ d
  wall : Diff n d s.wall t.wall
  T : Diff n d s.T t.T
  boost : Diff n d s.boost t.boost
  freq : Diff n d s.freq t.freq
  ink : Diff n d s.ink t.ink
  cloth : Diff n d s.cloth t.cloth
  send : Diff n d s.send t.send
  recv : Diff n d s.recv t.recv
  pot : Diff n d s.pot t.pot
  face : Diff n d s.face t.face
  loft : Diff n d s.loft t.loft

structure Pack (d : ℝ) (s : Seed ℝ) : Prop where
  ticks : ‖meter s.toTicks‖ ≤ d
  charge : ‖s.charge‖ ≤ d
  wall : Cap 1000 d s.wall
  T : Cap 1000 d s.T
  boost : Cap 1000 d s.boost
  freq : Cap 1000 d s.freq
  ink : Cap 1000 d s.ink
  cloth : Cap 1000 d s.cloth
  send : Cap 1000 d s.send
  recv : Cap 1000 d s.recv
  pot : Cap 1000 d s.pot
  face : Cap 1000 d s.face
  loft : Cap 1000 d s.loft

def paper := Check.softPrice false 1

/-- Storage restrictions; the scalar data is controlled separately. -/
structure Page (F : ℝ) (s : Seed ℝ) : Prop where
  ticks : s.GoodR
  wall : Boxed F paper s.spacePer s.wall
  T : Boxed F paper s.spacePer s.T
  boost : Boxed F paper dummy s.boost
  freq : Boxed F paper s.freqPer s.freq
  ink : Boxed F paper s.spacePer s.ink
  cloth : Boxed F paper s.spacePer s.cloth
  send : Boxed F paper s.spacePer s.send
  recv : Boxed F paper s.spacePer s.recv
  pot : Boxed F paper s.spacePer s.pot
  face : Boxed F paper s.optPerR s.face
  loft : Boxed F paper s.optPerR s.loft

section
variable {m n : ℕ} {F c d e : ℝ} {s t u : Seed ℝ}

theorem Page.filed (h : Page F s) : s.Filed where
  ticks := h.ticks
  wall := h.wall.toTiled
  T := h.T.toTiled
  boost := h.boost.toTiled
  freq := h.freq.toTiled
  ink := h.ink.toTiled
  cloth := h.cloth.toTiled
  send := h.send.toTiled
  recv := h.recv.toTiled
  pot := h.pot.toTiled
  face := h.face.toTiled
  loft := h.loft.toTiled

theorem Gap.refl (hd : 0 ≤ d) : Gap n d s s := by
  constructor
  · rfl
  · exact (dist_self _).trans_le hd
  all_goals exact .refl hd

theorem Gap.mono (h : Gap n d s t) (hm : m ≤ n) (he : d ≤ e) : Gap m e s t where
  ticks := h.ticks
  charge := h.charge.trans he
  wall := h.wall.mono hm he
  T := h.T.mono hm he
  boost := h.boost.mono hm he
  freq := h.freq.mono hm he
  ink := h.ink.mono hm he
  cloth := h.cloth.mono hm he
  send := h.send.mono hm he
  recv := h.recv.mono hm he
  pot := h.pot.mono hm he
  face := h.face.mono hm he
  loft := h.loft.mono hm he

theorem Gap.trans (h : Gap n c s t) (g : Gap n d t u) (he : c+d ≤ e) : Gap n e s u where
  ticks := h.ticks.trans g.ticks
  charge := (dist_triangle ..).trans ((add_le_add h.charge g.charge).trans he)
  wall := h.wall.trans g.wall he
  T := h.T.trans g.T he
  boost := h.boost.trans g.boost he
  freq := h.freq.trans g.freq he
  ink := h.ink.trans g.ink he
  cloth := h.cloth.trans g.cloth he
  send := h.send.trans g.send he
  recv := h.recv.trans g.recv he
  pot := h.pot.trans g.pot he
  face := h.face.trans g.face he
  loft := h.loft.trans g.loft he

theorem Pack.grow (h : Pack c s) (g : Gap n d s t) (hn : 1000 ≤ n) (he : c+d ≤ e) :
    Pack e t where
  ticks := by
    rw [← g.ticks]
    exact h.ticks.trans ((le_add_of_nonneg_right (dist_nonneg.trans g.charge)).trans he)
  charge := by
    rw [← dist_zero_left]
    exact (dist_triangle ..).trans ((add_le_add ((dist_zero_left _).trans_le h.charge)
      g.charge).trans he)
  wall := h.wall.grow g.wall hn he
  T := h.T.grow g.T hn he
  boost := h.boost.grow g.boost hn he
  freq := h.freq.grow g.freq hn he
  ink := h.ink.grow g.ink hn he
  cloth := h.cloth.grow g.cloth hn he
  send := h.send.grow g.send hn he
  recv := h.recv.grow g.recv hn he
  pot := h.pot.grow g.pot hn he
  face := h.face.grow g.face hn he
  loft := h.loft.grow g.loft hn he

theorem Pack.mono (h : Pack c s) (he : c ≤ e) : Pack e s :=
  h.grow (.refl le_rfl) le_rfl (by simpa)

end

def finishSeed (s : ℕ → Seed ℝ) : Seed ℝ where
  toTicks := (s 0).toTicks
  charge := finish fun j => (s j).charge
  wall := finishField fun j => (s j).wall
  T := finishField fun j => (s j).T
  boost := finishField fun j => (s j).boost
  freq := finishField fun j => (s j).freq
  ink := finishField fun j => (s j).ink
  cloth := finishField fun j => (s j).cloth
  send := finishField fun j => (s j).send
  recv := finishField fun j => (s j).recv
  pot := finishField fun j => (s j).pot
  face := finishField fun j => (s j).face
  loft := finishField fun j => (s j).loft

private theorem tiled_const {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Deck R]
    (p : Ticks ℝ → R) {b b' : Ticks ℝ} {f : R → S} (he : b = b') (ht : Tiled (p b) f) :
    Tiled (p b') f := he ▸ ht

theorem Plan.complete {n : ℕ → ℕ} {r : ℕ → ℝ} (H : Plan n r)
    {s : ℕ → Seed ℝ} (ht : ∀ j, (s j).Filed)
    (hg : ∀ j, Gap (n j) (r j) (s j) (s (j+1))) :
    ∃ t, t.Filed ∧ ∀ j, Gap (n j) (2*r j) (s j) t := by
  have he (j) : (s j).toTicks = (s 0).toTicks := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hg j).ticks.symm.trans ih
  have hwall := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).wall) (fun j => (hg j).wall)
  have hT := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).T) (fun j => (hg j).T)
  have hboost := H.field
    (fun j => (ht j).boost) (fun j => (hg j).boost)
  have hfreq := H.field
    (fun j => tiled_const Ticks.freqPer (he j) (ht j).freq) (fun j => (hg j).freq)
  have hink := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).ink) (fun j => (hg j).ink)
  have hcloth := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).cloth) (fun j => (hg j).cloth)
  have hsend := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).send) (fun j => (hg j).send)
  have hrecv := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).recv) (fun j => (hg j).recv)
  have hpot := H.field
    (fun j => tiled_const Ticks.spacePer (he j) (ht j).pot) (fun j => (hg j).pot)
  have hface := H.field
    (fun j => tiled_const Ticks.optPerR (he j) (ht j).face) (fun j => (hg j).face)
  have hloft := H.field
    (fun j => tiled_const Ticks.optPerR (he j) (ht j).loft) (fun j => (hg j).loft)
  refine ⟨finishSeed s, {
    ticks := (ht 0).ticks
    wall := hwall.1
    T := hT.1
    boost := hboost.1
    freq := hfreq.1
    ink := hink.1
    cloth := hcloth.1
    send := hsend.1
    recv := hrecv.1
    pot := hpot.1
    face := hface.1
    loft := hloft.1 }, fun j => ?_⟩
  exact {
    ticks := he j
    charge := H.finish_dist (fun i => (s i).charge) (fun i => (hg i).charge) j
    wall := hwall.2 j
    T := hT.2 j
    boost := hboost.2 j
    freq := hfreq.2 j
    ink := hink.2 j
    cloth := hcloth.2 j
    send := hsend.2 j
    recv := hrecv.2 j
    pot := hpot.2 j
    face := hface.2 j
    loft := hloft.2 j }

/-! ## Comparing reading with raw estimates -/

variable [Zoom]

/-- Complete reading of a seed. -/
structure Printed (s : Seed K) (u : Hy (Seed ℝ)) : Prop extends s.Traces u where
  good : s.Good

variable {s t : Seed K} {u v : Hy (Seed ℝ)}

theorem Printed.dial (h : Printed s u) : Dial s.toTicks u.toTicks :=
  ⟨h.ticks,h.good,h.filed.mono (·.ticks)⟩

theorem Printed.replace (h : Printed s u) (ht : Ev v.Filed)
    (hg : ∀ n : ℕ, Ev (Gap n (stepR n) u v)) : Printed s v where
  good := h.good
  filed := ht
  ticks := (h.dial.congr ((hg 0).mono (·.ticks))).reads
  charge := reads_replace h.charge fun n => (hg n).mono (·.charge)
  wall := matches_replace h.wall (h.filed.mono (·.wall)) (ht.mono (·.wall))
    (fun n => (hg n).mono (·.wall))
  T := matches_replace h.T (h.filed.mono (·.T)) (ht.mono (·.T))
    (fun n => (hg n).mono (·.T))
  boost := matches_replace h.boost (h.filed.mono (·.boost)) (ht.mono (·.boost))
    (fun n => (hg n).mono (·.boost))
  freq := matches_replace h.freq (h.filed.mono (·.freq)) (ht.mono (·.freq))
    (fun n => (hg n).mono (·.freq))
  ink := matches_replace h.ink (h.filed.mono (·.ink)) (ht.mono (·.ink))
    (fun n => (hg n).mono (·.ink))
  cloth := matches_replace h.cloth (h.filed.mono (·.cloth)) (ht.mono (·.cloth))
    (fun n => (hg n).mono (·.cloth))
  send := matches_replace h.send (h.filed.mono (·.send)) (ht.mono (·.send))
    (fun n => (hg n).mono (·.send))
  recv := matches_replace h.recv (h.filed.mono (·.recv)) (ht.mono (·.recv))
    (fun n => (hg n).mono (·.recv))
  pot := matches_replace h.pot (h.filed.mono (·.pot)) (ht.mono (·.pot))
    (fun n => (hg n).mono (·.pot))
  face := matches_replace h.face (h.filed.mono (·.face)) (ht.mono (·.face))
    (fun n => (hg n).mono (·.face))
  loft := matches_replace h.loft (h.filed.mono (·.loft)) (ht.mono (·.loft))
    (fun n => (hg n).mono (·.loft))

variable [TransferTheory]

theorem Printed.gap {w w' r₁ r₂ r h q : ℝ} {n : ℕ}
    (a : Printed s u) (b : Printed t v) (ha : s.Ready w r₁) (hb : t.Ready w' r₂)
    (he : Ev (u.toTicks = v.toTicks)) (hg : s.CloseTo t h)
    (hr : r₁ ≤ r) (hr' : r₂ ≤ r) (hs : ∀ (i : ℕ), i ≤ n → q < h-i*r) :
    Ev (Gap n (stepR q) u v) := by
  have esp := he.mono (congrArg Ticks.spacePer)
  have eop := he.mono (congrArg Ticks.optPerR)
  have efr := he.mono (congrArg Ticks.freqPer)
  ev_ctor
  · exact he
  · have hq : q < h := by simpa using hs 0 (Nat.zero_le _)
    exact ((a.charge.sub b.charge).price_norm_raw_iff.mp hg.charge q hq).mono fun h =>
      (dist_eq_norm ..).trans_le h.le
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.wall)) (b.filed.mono (·.wall))
      a.wall b.wall ha.wall hb.wall hr hr' hg.wall hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.T)) (b.filed.mono (·.T))
      a.T b.T ha.T hb.T hr hr' hg.T hs
  · exact diff_of_price loop_dummy (.of_forall rfl) (a.filed.mono (·.boost)) (b.filed.mono (·.boost))
      a.boost b.boost ha.boost hb.boost hr hr' hg.boost hs
  · exact diff_of_price a.dial.freq_loop efr (a.filed.mono (·.freq)) (b.filed.mono (·.freq))
      a.freq b.freq ha.freq hb.freq hr hr' hg.freq hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.ink)) (b.filed.mono (·.ink))
      a.ink b.ink ha.ink hb.ink hr hr' hg.ink hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.cloth)) (b.filed.mono (·.cloth))
      a.cloth b.cloth ha.cloth hb.cloth hr hr' hg.cloth hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.send)) (b.filed.mono (·.send))
      a.send b.send ha.send hb.send hr hr' hg.send hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.recv)) (b.filed.mono (·.recv))
      a.recv b.recv ha.recv hb.recv hr hr' hg.recv hs
  · exact diff_of_price a.dial.space_loop esp (a.filed.mono (·.pot)) (b.filed.mono (·.pot))
      a.pot b.pot ha.pot hb.pot hr hr' hg.pot hs
  · exact diff_of_price a.dial.opt_loop eop (a.filed.mono (·.face)) (b.filed.mono (·.face))
      a.face b.face ha.face hb.face hr hr' hg.face hs
  · exact diff_of_price a.dial.opt_loop eop (a.filed.mono (·.loft)) (b.filed.mono (·.loft))
      a.loft b.loft ha.loft hb.loft hr hr' hg.loft hs

theorem Printed.pack {w r : ℝ} (a : Printed s u) (ha : s.Ready w r) :
    ∃ d > 0, Ev (Pack (freqR d) u) := by
  obtain ⟨z,hz⟩ := exists_price (meter s.toTicks)
  obtain ⟨d,hd⟩ := exists_gt (max (max 0 (-z)) (1000 * |r| - w))
  obtain ⟨hd', h₃⟩ := (max_lt_iff ..).mp hd
  obtain ⟨h₁,h₂⟩ := (max_lt_iff ..).mp hd'
  refine ⟨d,h₁,?_⟩
  have hs (i : ℕ) (hi : i ≤ 1000) : -d < w-i*r := by
    have : (i:ℝ)*r ≤ 1000 * |r| :=
      mul_le_mul_of_nonneg (by exact_mod_cast hi) (le_abs_self r) (by positivity) (abs_nonneg _)
    linarith only [this,h₃]
  have hw : -d < w := by simpa using hs 0 (by decide)
  simp only [freq_step]
  ev_ctor
  · exact (a.dial.meter_reads.price_norm_raw_iff.mp hz (-d) (by linarith only [h₂])).mono (·.le)
  · exact (a.charge.price_norm_raw_iff.mp ha.charge _ hw).mono (·.le)
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.wall)) a.wall
      ha.wall.hol ha.wall.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.T)) a.T
      ha.T.hol ha.T.price hs
  · exact cap_of_hol loop_dummy (a.filed.mono (·.boost)) a.boost
      ha.boost.hol ha.boost.price hs
  · exact cap_of_hol a.dial.freq_loop (a.filed.mono (·.freq)) a.freq
      ha.freq.hol ha.freq.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.ink)) a.ink
      ha.ink.hol ha.ink.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.cloth)) a.cloth
      ha.cloth.hol ha.cloth.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.send)) a.send
      ha.send.hol ha.send.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.recv)) a.recv
      ha.recv.hol ha.recv.price hs
  · exact cap_of_hol a.dial.space_loop (a.filed.mono (·.pot)) a.pot
      ha.pot.hol ha.pot.price hs
  · exact cap_of_hol a.dial.opt_loop (a.filed.mono (·.face)) a.face
      ha.face.hol ha.face.price hs
  · exact cap_of_hol a.dial.opt_loop (a.filed.mono (·.loft)) a.loft
      ha.loft.hol ha.loft.price hs

private theorem fixed_field {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps A R] [RepsCart A R] [Reps B S] [RepsCart B S] [Deck A] [Deck R] [Sheet R] [Port A R]
    {P : A} {p : R} (hp : Loop P p) {g : R → S} (ht : Tiled p g) :
    Matches (shadowZ A B g) g :=
  ⟨(tame_fixed hp ht).models_shadowZ, tame_fixed hp ht⟩

theorem print_fixed {u : Seed ℝ} (hu : u.Filed) : ∃ s, Printed s u := by
  obtain ⟨b,h⟩ := dial_fixed hu.ticks
  obtain ⟨c,hc⟩ := (Moderate.const ‖u.charge‖).exists_norm_value (A:=Charges K)
  refine ⟨{
    toTicks := b
    charge := c
    wall := shadowZ _ _ u.wall
    T := shadowZ _ _ u.T
    boost := shadowZ _ _ u.boost
    freq := shadowZ _ _ u.freq
    ink := shadowZ _ _ u.ink
    cloth := shadowZ _ _ u.cloth
    send := shadowZ _ _ u.send
    recv := shadowZ _ _ u.recv
    pot := shadowZ _ _ u.pot
    face := shadowZ _ _ u.face
    loft := shadowZ _ _ u.loft }, ?_⟩
  exact {
    ticks := h.reads
    good := h.good
    filed := .of_forall hu
    charge := hc
    wall := fixed_field _ h.space_loop hu.wall
    T := fixed_field _ h.space_loop hu.T
    boost := fixed_field _ loop_dummy hu.boost
    freq := fixed_field _ h.freq_loop hu.freq
    ink := fixed_field _ h.space_loop hu.ink
    cloth := fixed_field _ h.space_loop hu.cloth
    send := fixed_field _ h.space_loop hu.send
    recv := fixed_field _ h.space_loop hu.recv
    pot := fixed_field _ h.space_loop hu.pot
    face := fixed_field _ h.opt_loop hu.face
    loft := fixed_field _ h.opt_loop hu.loft }

/-! ## Archiving a seed -/

variable [FilterTheory]

theorem encode_page {r : ℝ} (hr : 0 < r) {B : Hy (Ticks ℝ)} (h : Dial s.toTicks B)
    (ha : s.Ready (Check.softPrice true r) (Check.rate true r)) :
    ∃ u : Hy (Seed ℝ), Printed s u ∧ Ev (u.toTicks = B) ∧ Ev (Page (freqR r) u) := by
  have hq : r * paper < Check.softPrice true r := by
    simp only [paper, Check.softPrice, Bool.cond_false, one_mul, Bool.cond_true]
    exact mul_lt_mul_of_pos_left (by rarith) hr
  obtain ⟨c,hc⟩ := exists_reads s.charge
  obtain ⟨wall, mwall, hwall⟩ := encode hr hq h.space_loop ha.wall
  obtain ⟨T, mT, hT⟩ := encode hr hq h.space_loop ha.T
  obtain ⟨boost, mboost, hboost⟩ := encode hr hq loop_dummy ha.boost
  obtain ⟨freq, mfreq, hfreq⟩ := encode hr hq h.freq_loop ha.freq
  obtain ⟨ink, mink, hink⟩ := encode hr hq h.space_loop ha.ink
  obtain ⟨cloth, mcloth, hcloth⟩ := encode hr hq h.space_loop ha.cloth
  obtain ⟨send, msend, hsend⟩ := encode hr hq h.space_loop ha.send
  obtain ⟨recv, mrecv, hrecv⟩ := encode hr hq h.space_loop ha.recv
  obtain ⟨pot, mpot, hpot⟩ := encode hr hq h.space_loop ha.pot
  obtain ⟨face, mface, hface⟩ := encode hr hq h.opt_loop ha.face
  obtain ⟨loft, mloft, hloft⟩ := encode hr hq h.opt_loop ha.loft
  let u : Hy (Seed ℝ) := {
    toTicks := B
    charge := c
    wall := wall
    T := T
    boost := boost
    freq := freq
    ink := ink
    cloth := cloth
    send := send
    recv := recv
    pot := pot
    face := face
    loft := loft }
  have hp : Ev (Page (freqR r) u) := by
    ev_ctor
    · exact h.raw
    · exact hwall
    · exact hT
    · exact hboost
    · exact hfreq
    · exact hink
    · exact hcloth
    · exact hsend
    · exact hrecv
    · exact hpot
    · exact hface
    · exact hloft
  refine ⟨u, ?_, .of_forall rfl, hp⟩
  exact {
    ticks := h.reads
    good := h.good
    filed := hp.mono Page.filed
    charge := hc
    wall := mwall
    T := mT
    boost := mboost
    freq := mfreq
    ink := mink
    cloth := mcloth
    send := msend
    recv := mrecv
    pot := mpot
    face := mface
    loft := mloft }

omit [TransferTheory] [FilterTheory] in
private theorem relabel {A B R S : Type} [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps A R] [Reps B S]
    {p p' r r' : ℝ} {P : A} {f : A → B} (hf : Stored p r P f)
    (hr : r ≤ r') (hp : ∀ x, Price p' (f x)) :
    Stored p' r' P f :=
  ⟨hp, fun x _ hv hd => hf.hol x hv (fun _ h => disc_anti hr (hd h)), hf.tile, hf.lift⟩

omit [TransferTheory] [FilterTheory] in
theorem lower_ready {p p' r r' : ℝ} (h : s.Ready p r) (hp : p' ≤ p) (hr : r ≤ r') :
    s.Ready p' r' where
  charge := h.charge.mono hp
  wall := relabel h.wall hr fun x => (h.wall.price x).mono hp
  T := relabel h.T hr fun x => (h.T.price x).mono hp
  boost := relabel h.boost hr fun x => (h.boost.price x).mono hp
  freq := relabel h.freq hr fun x => (h.freq.price x).mono hp
  ink := relabel h.ink hr fun x => (h.ink.price x).mono hp
  cloth := relabel h.cloth hr fun x => (h.cloth.price x).mono hp
  send := relabel h.send hr fun x => (h.send.price x).mono hp
  recv := relabel h.recv hr fun x => (h.recv.price x).mono hp
  pot := relabel h.pot hr fun x => (h.pot.price x).mono hp
  face := relabel h.face hr fun x => (h.face.price x).mono hp
  loft := relabel h.loft hr fun x => (h.loft.price x).mono hp

/-- In particular, the underlying model always admits real representatives. -/
theorem first_print {m : Model} (h : m.Good) : ∃ u, m.Realizes u := by
  obtain ⟨p,q,hrdy⟩ := h.ready
  obtain ⟨r,hr⟩ := exists_gt (max (max 0 (-p / (σG/20000))) (q / (σG/2000)))
  obtain ⟨hr',hq⟩ := (max_lt_iff ..).mp hr
  obtain ⟨hr,hp⟩ := (max_lt_iff ..).mp hr'
  have hp' : Check.softPrice true r ≤ p := by
    rw [Check.softPrice,Bool.cond_true,mul_neg]
    exact neg_le.mp ((div_lt_iff₀ (by rarith)).mp hp).le
  have hq' : q ≤ Check.rate true r := ((div_lt_iff₀ (by rarith)).mp hq).le
  obtain ⟨u,ha,he,_⟩ := encode_page hr ⟨h.reads,h.ticks,h.raw⟩ (lower_ready hrdy hp' hq')
  exact ⟨u,ha.toTraces,he⟩

private theorem load_field {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps A R] [RepsCart A R] [Reps B S] [RepsCart B S] [Deck A] [Deck R] [Sheet R] [Port A R]
    {P : A} {p : Hy R} {g : Hy (R → S)} {d : Hy ℝ}
    (hd : d ≲[thin] 1) (hp : Loop P p)
    (hg : Ev (Boxed (freqR 1) paper p g)) (hc : Ev (Cap 1000 d g)) :
    ∃ f : A → B, Matches f g ∧ Stored 0 (σG/1000) P f ∧ Calm f := by
  obtain ⟨f,m,a⟩ := decode (B:=B) one_pos le_rfl hp hg
  obtain ⟨h₁,h₂⟩ := calm_of_cap m hc hd
  exact ⟨f,m,relabel a (by simp [Check.rate]) h₁,h₂⟩

theorem decode_page {d : Hy ℝ} (hd : d ≲[thin] 1)
    (ha : Ev (Page (freqR 1) u)) (hp : Ev (Pack d u)) :
    ∃ s, Printed s u ∧ s.Frugal 0 ∧ s.Ready 0 (σG/1000) ∧ s.Low := by
  have hb : ‖meter u.toTicks‖ ≲[thin] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hp.mono (·.ticks))) hd
  obtain ⟨b,h⟩ := dial_of_meter (Moderate.of_thin (p:=0) (by simpa using hb)) (ha.mono (·.ticks))
  have hc : ‖u.charge‖ ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hp.mono (·.charge))) hd
  obtain ⟨c,mc⟩ := (Moderate.of_thin hc).exists_norm_value (A:=Charges K)
  obtain ⟨wall, mwall, awall, cwall⟩ := load_field K hd h.space_loop
    (ha.mono (·.wall)) (hp.mono (·.wall))
  obtain ⟨T, mT, aT, cT⟩ := load_field (KV 4) hd h.space_loop
    (ha.mono (·.T)) (hp.mono (·.T))
  obtain ⟨boost, mboost, aboost, cboost⟩ := load_field K hd loop_dummy
    (ha.mono (·.boost)) (hp.mono (·.boost))
  obtain ⟨freq, mfreq, afreq, cfreq⟩ := load_field K hd h.freq_loop
    (ha.mono (·.freq)) (hp.mono (·.freq))
  obtain ⟨ink, mink, aink, cink⟩ := load_field (Sq 5 K) hd h.space_loop
    (ha.mono (·.ink)) (hp.mono (·.ink))
  obtain ⟨cloth, mcloth, acloth, ccloth⟩ := load_field (Sq 4 K) hd h.space_loop
    (ha.mono (·.cloth)) (hp.mono (·.cloth))
  obtain ⟨send, msend, asend, csend⟩ := load_field (Bool → KV 4) hd h.space_loop
    (ha.mono (·.send)) (hp.mono (·.send))
  obtain ⟨recv, mrecv, arecv, crecv⟩ := load_field (Bool → KV 4) hd h.space_loop
    (ha.mono (·.recv)) (hp.mono (·.recv))
  obtain ⟨pot, mpot, apot, cpot⟩ := load_field (Potential K) hd h.space_loop
    (ha.mono (·.pot)) (hp.mono (·.pot))
  obtain ⟨face, mface, aface, cface⟩ := load_field K hd h.opt_loop
    (ha.mono (·.face)) (hp.mono (·.face))
  obtain ⟨loft, mloft, aloft, cloft⟩ := load_field K hd h.opt_loop
    (ha.mono (·.loft)) (hp.mono (·.loft))
  exact ⟨{
    toTicks := b
    charge := c
    wall := wall
    T := T
    boost := boost
    freq := freq
    ink := ink
    cloth := cloth
    send := send
    recv := recv
    pot := pot
    face := face
    loft := loft }, {
    ticks := h.reads
    good := h.good
    filed := ha.mono Page.filed
    charge := mc
    wall := mwall
    T := mT
    boost := mboost
    freq := mfreq
    ink := mink
    cloth := mcloth
    send := msend
    recv := mrecv
    pot := mpot
    face := mface
    loft := mloft }, h.frugal hb, {
    charge := mc.price_norm_iff.mpr hc
    wall := awall
    T := aT
    boost := aboost
    freq := afreq
    ink := aink
    cloth := acloth
    send := asend
    recv := arecv
    pot := apot
    face := aface
    loft := aloft }, {
    wall := cwall
    T := cT
    boost := cboost
    freq := cfreq
    ink := cink
    cloth := ccloth
    send := csend
    recv := crecv
    pot := cpot
    face := cface
    loft := cloft }⟩

/-! ## Envelopes understood via finite raw bounds -/

omit [TransferTheory] [FilterTheory] in
theorem envelope_tube {m : Model} {S : Set (Seed ℝ)} (h : Envelope m S)
    (hm : m.Good) (hu : m.Realizes u) :
    ∃ n : ℕ, Ev (∀ v : Seed ℝ, v.Filed → Gap n (stepR n) u v → v ∈ S) := by
  apply uniformize (fun n v => v.Filed → Gap n (stepR n) u v → v ∈ S)
  · have hb : Ev (1 < Zoom.big) := by simpa [freqR] using freq_unlimited (r:=1) one_pos 1
    filter_upwards [hb] with _ hb
    intro v n k hk hn hf hg
    exact hn hf (hg.mono hk (Real.rpow_le_rpow_of_exponent_le hb.le
      (neg_le_neg (Nat.cast_le.mpr hk))))
  intro v
  by_contra! H
  have bad (n : ℕ) : Ev (v.Filed ∧ Gap n (stepR n) u v ∧ v ∉ S) := by
    simpa only [Classical.not_imp] using ev_not.mpr (H n)
  have p : Printed m.seed u := ⟨hu.toTraces,hm.ticks⟩
  have p' := p.replace (bad 0).left (fun n => (bad n).right.left)
  apply ev_not.mp (bad 0).right.right
  apply h
  refine ⟨p'.toTraces, ?_⟩
  filter_upwards [hu.ticks_eq,(bad 0).right.left] with _ he hg using hg.ticks.symm.trans he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
