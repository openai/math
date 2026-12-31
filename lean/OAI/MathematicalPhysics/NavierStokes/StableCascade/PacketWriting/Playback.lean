module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketWritingSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Workspace
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFrame
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PacketWriting

open LocalizedVorticity SDK Book
open PacketExpression MemoryGeometry Set
open ResponseSwitch (sign sign_norm)
open scoped Finance FastVector

variable {d : Dim}

section
/-! ## Playback lemmas -/

variable {ι κ σ : Type}

structure Rates (c : LocalizedVorticity.Caps) (v : Job d) (k : ℕ) (B : ℝ) : Prop where
  order : k ≤ c.depth
  small : B ∈ Icc 1 (c.high ^ (0.01 : ℝ))
  paced : v.Paced k B

abbrev price (c : LocalizedVorticity.Caps) (k : ℕ) (B : ℝ) := c.tax k ^ 10000 * B

abbrev fray (c : LocalizedVorticity.Caps) := c.Q ^ (-0.45 : ℝ)

/-- Playback certificate with seam data. -/
structure Record (c : LocalizedVorticity.Caps) (v : Job d) (E : ℝ) (e : LocalizedVorticity.Env)
    (S : LocalizedVorticity.MotionSchedule) (J : Tape) (f g : LocalizedVorticity.VF)
    (A : LocalizedVorticity.Board ι) (B : LocalizedVorticity.Board κ)
      (x : ι → LocalizedVorticity.VF) (y : κ → LocalizedVorticity.VF)
    (p q : ℝ) : Prop where
  radiant : LocalizedVorticity.Radiant c E S e J
  start : LocalizedVorticity.SupLe (J S.a - f) (fray c)
  finish : LocalizedVorticity.SupLe (J S.b - g) (fray c)
  pace {k X} : Rates c v k X → LocalizedVorticity.Pace S.I k (price c k X) J
  shadow : LocalizedVorticity.Shadow c S A B e x y J p q

variable {c : LocalizedVorticity.Caps} [c.Funds] {v : Job d}
  {E : ℝ} {e : Env} {S : MotionSchedule} {J : Tape}

theorem Rates.box {k B} (h : Rates c v k B) : B ∈ Icc 1 c.high :=
  ⟨h.small.1, h.small.2.trans (by finance)⟩

namespace Record

variable {A : LocalizedVorticity.Board ι} {B : LocalizedVorticity.Board κ} {x : ι →
  LocalizedVorticity.VF} {y : κ → LocalizedVorticity.VF} {p q : ℝ} {f g : LocalizedVorticity.VF}
  (h : Record c v E e S J f g A B x y p q)
include h

theorem seq {T K l} {C : LocalizedVorticity.Board σ} {z p' q'}
    (t : Record c v E e T K g l B C y z p' q') (w : S.b = T.a) :
    Record c v E e (S.seq T)
      (splice S.b J K) f l A C x z (p * p') (q * q') where
  radiant := h.radiant.seq t.radiant w (by
    rw [← sub_sub_sub_cancel_right (J S.b) (K T.a) g]
    exact (h.finish.sub t.start).mono (by finance))
  start := by simpa! only [MotionSchedule.seq, splice, ite_eq_left h.radiant.span] using h.start
  finish := by
    simpa! only [MotionSchedule.seq, splice, ite_eq_right
      (w.trans_le t.radiant.span.le).not_gt] using t.finish
  pace hr := pace_splice w (h.pace hr) (t.pace hr)
  shadow := h.shadow.seq t.shadow w

theorem mono {p' q'} (hp : p ≤ p') (hq : q ≤ q') :
    Record c v E e S J f g A B x y p' q' :=
  { h with shadow := h.shadow.mono hp hq }

theorem weaken {F} (hp : 0 < F) (hl : F ≤ E) :
    Record c v F e S J f g A B x y p q :=
  { h with radiant := h.radiant.weaken hp hl }

theorem transfer {e'} (hm : c.Mild E S.I e) (ha : e.Agrees S.J e') :
    Record c v E e' S J f g A B x y p q :=
  { h with
    radiant := h.radiant.congr ha.symm.ν ha.symm.w (eqOn_refl ..)
    shadow := h.shadow.transfer hm.toRegular ha }

end Record

omit [c.Funds] in
theorem interval (a : Act) {l r A} (h : Paid c A l r S)
    (hl : a.start ≤ l) (hr : r ≤ a.stop) : S.I ⊆ a.I :=
  Icc_subset_Icc (hl.trans_eq h.1.symm) (h.2.1.trans_le hr)

theorem Record.release {A : LocalizedVorticity.Board ι} {B : LocalizedVorticity.Board κ} {x y p q f g}
    (a : Act) (h : Record c v E (v.e a) S J f g A B x y p q)
    {D} (hp : Paid c D a.start a.stop S) (hm : c.Mild E a.I (v.e a))
    (ha : v.Agrees e) :
    Record c v E e S J f g A B x y p q := by
  refine h.transfer (hm.mono (interval a hp le_rfl le_rfl)) ?_
  rw [MotionSchedule.J, hp.1, hp.2.1]
  exact ha a

theorem Job.exists_agrees (v : Job d) : ∃ e, v.Agrees e := by
  let put := fun {α : Type} (f : LocalizedVorticity.Env → ℝ → α) =>
    LocalizedVorticity.splice mid (f (v.e .draft)) (splice last (f (v.e .sky)) (f (v.e .paint)))
  have g {α : Type} (f : Env → ℝ → α) (a : Act) : EqOn (f (v.e a)) (put f) a.J := by
    intro t ht
    cases a
    · exact (ite_eq_left ht.2).symm
    · exact ((ite_eq_right ht.1.not_gt).trans (ite_eq_left ht.2)).symm
    · have h : mid ≤ t := le_trans (by norm_num [mid, Act.start, last]) ht.1
      exact ((ite_eq_right h.not_gt).trans (ite_eq_right ht.1.not_gt)).symm
  exact ⟨⟨put Env.w, put Env.ν⟩, fun a => ⟨g _ _, g _ _⟩⟩

theorem record_desk {a : Act} {β U V : Type*}
    {D : Desk ι κ β U V} {ok TU TV}
    (h : Warm c E D ok TU TV) (sub : D.score.I ⊆ a.I)
    {f u} (hp : Pass c E D.score (v.e a) f none) (hu : ok u)
      {A : LocalizedVorticity.Board ι} {B : LocalizedVorticity.Board κ} {x y r s}
    (shadow : LocalizedVorticity.Shadow c D.score A B (v.e a) x y (D.run (v.e a) f none u).J r s) :
    Record c v E (v.e a) D.score
      (D.run (v.e a) f none u).J 0 0 A B x y r s where
  radiant := (h.plain hp hu).toRadiant
  start := by rw [sub_zero]; exact (h.plain hp hu).start
  finish := by rw [sub_zero]; exact (h.plain hp hu).finish
  pace hr := (h.pace hp hu hr.order hr.box ((hr.paced a).mono sub)).weaken (by finance [hr.box.1])
  shadow := shadow

abbrev mark (c : LocalizedVorticity.Caps) (k : ℕ) (B : ℝ) := c.tax k ^ 20 * B

def Brisk (c : LocalizedVorticity.Caps) (v : Job d) (g : LocalizedVorticity.VF) : Prop :=
  ∀ ⦃k X⦄, Rates c v k X → LocalizedVorticity.Jets k (mark c k X) g

theorem brisk_tip {a : Act} {T : Tip ι}
    (h : Polished c E T) (sub : T.score.I ⊆ a.I)
    (hm : c.Mild E T.score.I (v.e a))
    {b : ℂ} (hb : ‖b‖ ≤ 1) (i) : Brisk c v (b • T.profile (v.e a) i) :=
  fun _ _ r =>
    ((h.heater hm r.order r.box ((r.paced a).mono sub) i).jetOn.const_smul b).weaken
      (by finance [r.box.1, hb])

theorem Brisk.jets {g : LocalizedVorticity.VF} (h : Brisk c v g) {k X} (r : Rates c v k X) :
    LocalizedVorticity.Jets k (price c k X) g :=
  (h r).weaken (by finance [r.box.1])

namespace Sun

variable {a : Act} {D : Terminal.Day ι κ} {A B f}
    (h : Terminal.Sunny c E f A B D) (sub : D.score.I ⊆ a.I)
    {x} (hp : Terminal.Admits c E f A D.score (v.e a) x 1)
include h sub hp

theorem record (hx : ∀ i, Brisk c v (x i))
    {g} (start : LocalizedVorticity.SupLe (A.weight c x - g) (fray c)) :
    Record c v E (v.e a) D.score (D.emission (v.e a) x 1) g
      (B.weight c (D.out (v.e a) x 1)) A B x (D.out (v.e a) x 1)
      (Terminal.price c) (Terminal.cost c) where
  radiant := h.through hp
  start := by rw [h.inlet hp]; exact start
  finish := (h.outlet hp).mono (by finance)
  pace {k X} r := by
    have b : mark c k X ∈ Icc 1 c.high := by constructor <;> finance [r.small.1, r.small.2]
    exact (h.pace hp r.order b
      (((r.paced a).mono sub).weaken (by finance [r.box.1])) (fun i => hx i r)).weaken
      (by finance [r.box.1])
  shadow := h.shadow hp

theorem brisk (i) : Brisk c v (D.out (v.e a) x 1 i) :=
  fun _ _ r =>
    (h.silky hp r.order r.box ((r.paced a).mono sub) i).jetOn.weaken (by finance [r.box.1])

end Sun

/-! ## Dark payload seams -/

open scoped Fees in
theorem stock_seam [Finite ι] {pos : ι → R3} {r}
    (h : c.Allows E) (l : (Terminal.stock c E pos r).Loose c)
    {x} (hx : (Terminal.stock c E pos r).Has x)
      (hb : ∀ i, LocalizedVorticity.SupLe (x i) (Terminal.cap E)) :
    LocalizedVorticity.SupLe ((Terminal.stock c E pos r).weight c x) (fray c) := by
  unfold Terminal.cap at hb
  refine (l.sup_load (α := 1) hx (by finance [h]) hb (W := c.Q⁻¹) ?_ (by finance)).mono
    (by finance [h])
  intro i
  rw [Pi.one_apply, norm_one, one_mul]
  exact (by finance [h] : c.fee E ≤ c.Q⁻¹)

theorem coded_sup (h : c.Allows E) (hr : c.reg.Good c.N)
    {x a} (hx : c.Canon E x) (ha : ‖(a : ℂ)‖ ≤ 2) : SupLe (a • x) 30 :=
  ((hx.sup h hr).smul a).mono ((mul_le_mul_of_nonneg_right ha (by norm_num)).trans (by norm_num))

theorem styled (h : c.Allows E) {x} (hx : c.Canon E x) (a : ℂ) :
    Terminal.Styled c E a (a • x) := by
  rw [Terminal.Styled, ← smul_sub]
  exact (hx.near.smul a).mono (by finance [h])

/-! ## Proxy needed by the Flask -/

theorem pace_proxy (k : Shield.ProxyLaw c)
    (hj : Radiant c c.E0 S e J) {l} (hl : l ≤ c.depth) :
    Pace S.I l (c.tax l) (c.proxyOf J) := by
  intro t ht
  have h := k.jet ((hj.reg.slice t ht).of_le (by decide)) (hj.through t ht).weak l
  have b : 1 ≤ c.V := by finance
  refine (((h.lower 1).scale b).shrink ?_).weaken ?_
  · finance [show (l : ℝ) ≤ c.depth by exact_mod_cast hl]
  · have ht : c.V ^ l ≤ c.tax l := by
      rw [← Real.rpow_natCast, c.tax_eq hl]
      exact Real.rpow_le_rpow_of_exponent_le b (by linarith only [Nat.cast_nonneg (α := ℝ) l])
    finance [ht]

/-! ## Save through the Flask -/

open Shield

theorem brisk_saved {R u f q} (a : Act) (sub : S.I ⊆ a.I)
    (hl : c.Length (S.b - S.a))
    (hq : ∀ k ≤ c.depth, Pace S.I k (c.tax k) q)
    (h : Saved c S (v.e a) q R u f 30) :
    Brisk c v f := by
  intro k X r
  have sub' : S.J ⊆ S.I := Ico_subset_Icc_self
  have b : 1 ≤ c.tax k * X := by finance [r.box.1]
  exact (h.silky r.order hl b
    (((r.paced a).mono (sub'.trans sub)).weaken (by finance [r.box.1]))
    (((hq k r.order).mono sub').weaken (by finance [r.box.1]))).jetOn.weaken (by finance [r.box.1])

theorem styled_saved {A D q} (h : c.Allows E)
    (r : c.reg.Good c.N)
    (s : SaveLaw c S A D (c.cell E).regRad)
    (b : Breeze c S.I e) (w : Wide c S.I q)
    {x} (hx : c.Canon E x) (a : ℂ) :
    Terminal.Styled c E a (saved c S A e q D (c.cell E).regRad (a • x)) := by
  have hy := (Caps.canon_profile h r).packet
  rw [s.smul a b w hx.packet, Terminal.Styled, ← smul_sub]
  exact ((s.near b w hx.packet hy hx.near r.jets).smul a).mono (by finance [h])

end

/-! ## Verification: subintervals -/

variable {T : Studio d} {l : Station → ℝ}

local notation "c" => T.mainCaps
local notation "O" => T.x.Eo
local notation "F" => T.x.Et

namespace Rig

variable (R : Rig T l)

theorem writerI : R.writer.score.I ⊆ Act.draft.I :=
  interval _ R.writers le_rfl le_rfl

theorem roofI : R.roof.score.I ⊆ Act.sky.I :=
  interval _ R.growth le_rfl (by norm_num [Act.stop, last])

theorem rinseI : R.rinse.score.I ⊆ Act.sky.I :=
  interval _ R.washes (by norm_num [Act.start, mid]) (by norm_num [Act.stop, last])

theorem prismI : R.prism.score.I ⊆ Act.sky.I :=
  interval _ R.enters (by norm_num [Act.start, mid]) (by norm_num [Act.stop, last])

theorem sunI : R.sun.score.I ⊆ Act.sky.I :=
  interval _ R.rises (by norm_num [Act.start, mid]) le_rfl

theorem dayI : R.day.score.I ⊆ Act.paint.I :=
  interval _ R.closes le_rfl le_rfl

theorem skyI : R.skyScore.I = Act.sky.I := by
  change Icc R.roof.score.a R.sun.score.b = _
  rw [R.growth.1, R.rises.2.1]

end Rig

/-! ## Run credentials, through spectator release -/

namespace Deed

variable {R : Rig T l} {s : Spec d} {v : Job d} (h : Deed T R.solver s v)
include h

theorem draft_pass : Pass c O R.writer.score (v.e .draft) v.profile none :=
  ⟨(h.mild .draft).mono R.writerI, h.profiles, trivial⟩

theorem vest : (c).Profiles O (R.vest v) :=
  fun _ => R.wrote.profiles h.draft_pass.mild _

theorem store : (c).Profiles O (R.store v) :=
  fun _ => R.wrote.profiles h.draft_pass.mild _

theorem roof_mild : (c).Mild F R.roof.score.I (v.e .sky) :=
  (h.mild .sky).mono R.roofI

theorem rinse_pass :
    Pass c F R.rinse.score (v.e .sky) (R.roof.profile (v.e .sky)) none :=
  ⟨(h.mild .sky).mono R.rinseI, R.grows.profiles h.roof_mild, trivial⟩

theorem prism_pass :
    Pass c F R.prism.score (v.e .sky) (R.rinse.profile (v.e .sky)) none :=
  ⟨(h.mild .sky).mono R.prismI, R.restores.profiles h.rinse_pass.mild, trivial⟩

theorem sky_mild : (c).Mild F R.skyScore.I (v.e .sky) :=
  R.skyI.symm ▸ h.mild .sky

theorem foyer_has : (vestibule T).Has (R.foyer v) :=
  fun _ => (h.vest _).packet.smul _

theorem locked_has : (lockers T).Has (R.locked v) :=
  fun _ => (h.store _).packet.smul _

theorem box : FitsBox 1.5 (Draft.commands T v.w) := by
  suffices ∀ i, ‖v.w i‖ ≤ 1.5 from fun _ _ => this _
  intro i
  exact (PacketExpression.norm_close (h.wand i) (sign_norm _).le).trans (by
    have : O ^ (-0.0105 : ℝ) ≤ 0.5 := by pay [R.money.bank]
    linarith only [this])

theorem spoken : Draft.Spoken T s (R.write v).data := by
  have d := R.wrote.fresh h.draft_pass h.box
  change (R.write v).data.Fresh _ _ at d
  refine ⟨d.close, ?_, d.post⟩
  rw [d.bit]
  exact fun _ _ => h.wand _

theorem hue_ord (i) : Hue T s v.z .ord i (R.pigment v i) :=
  Draft.hue R.money h.spoken h.ok h.z i

theorem bud (i) : ‖R.bud v i - specIdeal T s i‖ ≤ O ^ (-0.010 : ℝ) :=
  Draft.seed_error R.money h.spoken i

theorem bud_norm (i) : ‖R.bud v i‖ ≤ 2 :=
  (PacketExpression.norm_close (h.bud i) (sign_norm _).le).trans (by pay [R.money.bank])

theorem token (i) : ‖R.token v i - specIdeal T s i‖ ≤ 0.1 := by
  change ‖R.roof.survey (v.e .sky) i (R.bud v i • R.vest v i) - _‖ ≤ _
  rw [(R.grows.linear h.roof_mild).smul _ _ (h.vest i).packet, mul_comm]
  refine (blur ..).trans ?_
  pay [h.bud i, h.bud_norm i, R.money.bank, R.grows.near h.roof_mild (h.vest i) i]

theorem tilt : Tilt (Prism.strap T (specIdeal T s)) (R.raw v) := by
  refine ⟨?_, fun _ _ => h.token _⟩
  suffices ∀ b, (sign b : ℂ) = 1 ∨ (sign b : ℂ) = -1 from fun _ _ => this _
  intro b
  cases b <;> simp [sign]

theorem latched : Latched (R.raw v) := ⟨_, h.tilt⟩

theorem near : Prism.Near T s (R.wash v).data.bits := by
  intro i j
  refine (R.restores.bits h.rinse_pass h.tilt i j).trans ?_
  pay [R.money.bank, R.money.tail .spec]

theorem bright : FitsBox 1.5 (R.wash v).data.bits :=
  Latched.inside ⟨_, R.restores.tilt h.rinse_pass h.tilt⟩

theorem hue_spec (i) : Hue T s v.z .spec i (R.gleam v i) :=
  Prism.hue R.money h.ok h.z h.near (R.scattering.fresh h.prism_pass h.bright) i

variable [T.mainCaps.Funds]

theorem foyer_sup (i) : SupLe (R.foyer v i) 30 :=
  coded_sup (R.money.allows .ord) R.register (h.vest _) (h.bud_norm i)

theorem locked_sup (i) : SupLe (R.locked v i) 30 :=
  coded_sup (R.money.allows .ord) R.register (h.store _)
    ((h.hue_ord i).norm.trans (by norm_num))

theorem pose : Terminal.Poses c F (T.paint .spec)
    (fee T l .spec) (regRad T .spec) R.sun (v.e .sky) (R.beam v) 1 := by
  have p := R.scattering.profiles h.prism_pass.mild
  refine ⟨(h.mild .sky).mono R.sunI, ?_, fun i => (p i).packet.smul _, fun i => ?_⟩
  · simpa only [Terminal.Charges, norm_one, one_mul] using R.tariff.2
  · refine (coded_sup (R.money.allows .spec) R.register (p i)
      ((h.hue_spec i).norm.trans (by norm_num))).mono ?_
    unfold Terminal.cap
    pay [R.money.bank]

theorem glitter (i) : Terminal.Ink c F i.1 (R.gleam v i) (R.glitter v i) :=
  R.reveals.ink h.pose
    (styled (R.money.allows .spec) (R.scattering.profiles h.prism_pass.mild i) _)

/-! ## Records through spectator release (solo) -/

theorem write :
    Record c v O (v.e .draft) R.writer.score (R.write v).J 0 0
      (inlet T) ((vestibule T).sum (lockers T))
      v.anchor (Sum.elim (R.foyer v) (R.locked v)) ((c).u 1850) ((c).u 65000) := by
  apply record_desk R.wrote.toWarm R.writerI h.draft_pass h.box
  have hz : FitsBox ((c).u 20) (Draft.notes T v.z) :=
    fun _ _ => (h.z _).trans (by finance [R.money.bank])
  have sh := R.wrote.shadow h.draft_pass h.box hz
  dsimp only at sh
  rw [Draft.ports, Draft.reply] at sh
  have b : (c).cut O (waitPos T) = (vestibule T).sum (lockers T) := by
    apply Board.ext <;> funext i <;> cases i <;> rfl
  have p : encode (R.writer.profile (v.e .draft))
      (Sum.elim (R.bud v) (R.pigment v)) = Sum.elim (R.foyer v) (R.locked v) := by
    funext i; cases i <;> rfl
  rw [← b, ← p]
  exact sh

abbrev landing (T : Studio d) := T.mainCaps.cut T.x.Et T.pocket

theorem roof [KernelTheory] :
    Record c v F (v.e .sky) R.roof.score 0 0 0
      (vestibule T) (landing T)
      (R.foyer v) (encode (R.roof.profile (v.e .sky)) (R.token v))
      (Bridge.price c) (Bridge.cost c) where
  radiant := by
    refine Radiant.zero ?_ (by pay [R.money.bank])
    rw [R.growth.1, R.growth.2.1]
    rw [show 0.162 - mid = 0.003 by norm_num [mid]]
    constructor <;> pay [R.money.bank]
  start := by rw [sub_zero]; exact SupLe.zero.mono (by finance [R.money.bank])
  finish := by rw [sub_zero]; exact SupLe.zero.mono (by finance [R.money.bank])
  pace r := pace_zero (by finance [R.money.bank, r.box.1])
  shadow := R.grows.shadow h.roof_mild h.foyer_has
    (fun i => (h.foyer_sup i).mono (by finance [R.money.bank]))

def washed (R : Rig T l) (v : Job d) :=
  encode (R.rinse.profile (v.e .sky))
    (unroll (satchel T).slot (R.wash v).data.bits)

theorem wash :
    Record c v F (v.e .sky) R.rinse.score (R.wash v).J 0 0
      (landing T) (landing T) (encode (R.roof.profile (v.e .sky)) (R.token v)) (washed R v)
      ((c).u 1900) ((c).u 66000) := by
  apply record_desk R.restores.toWarm R.rinseI h.rinse_pass h.latched
  have sh := R.restores.shadow h.rinse_pass h.latched (s := Prism.quiet T) (fun i => Empty.elim i)
  dsimp only at sh
  rw [show R.raw v = Prism.strap T (R.token v) from rfl, Prism.inlet, Prism.ports] at sh
  exact sh

theorem scatter :
    Record c v F (v.e .sky) R.prism.score (R.scatter v).J 0 0
      (landing T) ((c).cut F (T.paint .spec)) (washed R v) (R.beam v)
      ((c).u 1850) ((c).u 65000) := by
  apply record_desk R.scattering.toWarm R.prismI h.prism_pass h.bright
  have sh := R.scattering.shadow h.prism_pass h.bright (s := Prism.quiet T) (fun i => Empty.elim i)
  dsimp only at sh
  rw [Prism.ports, Prism.unroll_light] at sh
  exact sh

theorem sun :
    Record c v F (v.e .sky) R.sun.score (R.sun.emission (v.e .sky) (R.beam v) 1)
      0 ((shown T l).weight c (R.glitter v))
      ((c).cut F (T.paint .spec)) (shown T l) (R.beam v) (R.glitter v)
      (Terminal.price c) (Terminal.cost c) := by
  apply Sun.record R.reveals.toSunny R.sunI h.pose
  · intro i
    exact brisk_tip R.scattering.toPolished R.prismI h.prism_pass.mild (h.hue_spec i).norm i
  · rw [sub_zero]
    exact stock_seam (R.money.allows .spec)
      R.shown_cut.loose h.pose.has h.pose.sup

theorem solo [KernelTheory] :
    Record c v F (v.e .sky) R.skyScore (R.sky v) 0 ((shown T l).weight c (R.glitter v))
      (vestibule T) (shown T l) (R.foyer v) (R.glitter v)
      ((c).u 2000) ((c).u 80000) := by
  have r := h.scatter.seq h.sun (R.enters.match_time R.rises)
  have r := h.wash.seq r (show _ = R.prism.score.a from R.washes.match_time R.enters)
  exact (h.roof.seq r (show _ = R.rinse.score.a from R.growth.match_time R.washes)).mono
    (by finance [R.money.bank]) (by finance [R.money.bank])

end Deed

/-! ## Storage and joint release -/

namespace Rig

variable (R : Rig T l)

theorem length : (c).Length (R.skyScore.b - R.skyScore.a) := by
  change (c).Length (R.sun.score.b - R.roof.score.a)
  rw [R.rises.2.1, R.growth.1, show last - mid = 0.014 by norm_num [last, mid]]
  constructor <;> pay [R.money.bank]

variable [T.mainCaps.Funds]

include R in
theorem fee_low (i) : ((c).u 100)⁻¹ ≤ (shown T l).fee i := by
  exact le_trans (by finance [R.money.bank]) R.tariff.1

theorem stage : Shield.Stage c R.skyScore (pad T) := by
  refine ⟨R.sky_paid.2.2, ((R.inside.easel _).trans (R.inside.seat _)).trans ?_, R.length.2⟩
  let f := (inferInstance : T.mainCaps.Funds)
  rw [f.round]
  exact Metric.closedBall_subset_closedBall f.outer.2

theorem save (i) :
    Shield.SaveLaw c R.skyScore (pad T) ((lockers T).port i) ((lockers T).rad i) :=
  R.lib.save R.stage (R.shelf.ok.shape i)

end Rig

private theorem swap {ι κ σ : Type} {cap : Caps} {S : MotionSchedule} {A : Board ι} {B : Board κ}
    {C : Board σ} {e x y z J u g} (h : Shadow cap S A (B.sum C) e x (Sum.elim y z) J u g) :
    Shadow cap S A (C.sum B) e x (Sum.elim z y) J u g := by
  have k := h.post (Cord.equiv _ _ _ (Equiv.sumComm _ _))
  have b : (B.sum C).map (Equiv.sumComm _ _) = C.sum B := by
    apply Board.ext <;> funext i <;> cases i <;> rfl
  have f : Sum.elim y z ∘ Equiv.sumComm _ _ = Sum.elim z y := by
    funext i; cases i <;> rfl
  rwa [mul_one, b, f] at k

variable (T l) in
abbrev trayBoard := ((lockers T).grow 4).sum ((shown T l).grow 2)

namespace Deed

variable [T.mainCaps.Funds]

variable {R : Rig T l} {s : Spec d} {v : Job d}
variable (h : Deed T R.solver s v)
include h

theorem spring : (c).Spring univ (c).E0 R.skyScore.I (v.e .sky) :=
  (h.sky_mild.spring (R.money.allows .spec)).lower (by pay [R.money.bank])
    (R.money.allows .spec).1

theorem breeze : Shield.Breeze c R.skyScore.I (v.e .sky) :=
  h.spring.breeze ⟨le_rfl, by pay [R.money.bank]⟩

variable [KernelTheory]

theorem base : Radiant c (c).E0 R.skyScore (v.e .sky) (R.sky v) :=
  h.solo.radiant.weaken (by pay [R.money.bank]) (R.money.allows .spec).1

theorem shade : (c).Proxy R.skyScore.I ((c).proxyOf (R.sky v)) :=
  R.lib.proxy.valid le_rfl h.base

theorem kept (i) : Shield.Saved c R.skyScore (v.e .sky) ((c).proxyOf (R.sky v))
    ((lockers T).rad i) (R.locked v i) (R.kept v i) 30 :=
  (R.save i).saves h.breeze h.shade.wide (h.locked_has i) (h.locked_sup i)

theorem kept_style (i) : Terminal.Styled c O (R.pigment v i) (R.kept v i) := by
  have g := styled_saved (R.money.allows .ord) R.register (R.save i)
    h.breeze h.shade.wide (h.store i) (R.pigment v i)
  rw [show ((c).cell (T.x.E .ord)).regRad = (lockers T).rad i from rfl,
    show R.pigment v i • R.store v i = R.locked v i from rfl] at g
  exact g

theorem kept_sup (i) : SupLe (R.kept v i) (Terminal.cap O) :=
  (h.kept i).sup.mono (by unfold Terminal.cap; pay [R.money.bank])

theorem kept_has : ((lockers T).grow 4).Has (R.kept v) :=
  fun i => (h.kept i).packet

theorem brisk (i) : Brisk c v (R.tray v i) := by
  cases i with
  | inl i =>
    exact brisk_saved .sky (le_of_eq R.skyI) R.length
      (fun _ => pace_proxy R.lib.proxy h.base) (h.kept i)
  | inr i =>
    exact Sun.brisk R.reveals.toSunny R.sunI h.pose i

/-- The flask: keep the ordinary paint across the solo.
The seam field tracks *spectator weight only*; the stored ordinary
paint still has dark fee. -/
theorem sky :
    Record c v F (v.e .sky) R.skyScore (R.sky v)
      0 ((shown T l).weight c (R.glitter v))
      ((vestibule T).sum (lockers T)) (trayBoard T l)
      (Sum.elim (R.foyer v) (R.locked v)) (R.tray v)
      ((c).u 3000) ((c).u 90000) := by
  have r := h.solo
  refine ⟨r.radiant, r.start, r.finish, r.pace, ?_⟩
  have held := R.lib.store R.stage R.length h.spring h.base r.shadow le_rfl le_rfl
    R.entry.ok R.entry.within
    R.rack.ok R.rack.apart R.fee_low
    R.shelf h.locked_has (fun i => (h.locked_sup i).mono (by finance [R.money.bank]))
    h.shade (eqOn_refl ..)
  exact swap held.plain

theorem pose_last : Terminal.Admits c O (· = 1) (trayBoard T l)
    R.day.score (v.e .paint) (R.tray v) 1 := by
  refine ⟨(h.mild .paint).mono R.dayI, rfl, h.kept_has.sum
    (R.rack.ok.loose.has_grow (by norm_num) (R.reveals.has h.pose)), ?_⟩
  rintro (i | i)
  · exact h.kept_sup i
  · exact (h.glitter i).sup.mono (by
      unfold Terminal.cap; pay [R.money.bank, (h.hue_spec i).norm])

theorem canvas : Canvas T.x s v.z (R.output v) := by
  apply canvas_of_imprint R.money
  intro b i
  cases b
  · exact ⟨_, h.hue_ord i, R.paints.here h.pose_last (h.kept_style i)⟩
  · exact ⟨_, h.hue_spec i,
      R.paints.there h.pose_last (R.money.allows .spec) (h.glitter i)⟩

theorem joint_seam :
    SupLe ((trayBoard T l).weight c (R.tray v) - (shown T l).weight c (R.glitter v)) (fray c) := by
  rw [trayBoard, Board.weight_sum]
  change SupLe (((lockers T).grow 4).weight c (R.kept v) +
    (shown T l).weight c (R.glitter v) - _) _
  rw [add_sub_cancel_right]
  exact stock_seam (r := 4 * regRad T .ord) (pos := T.paint .ord)
    (R.money.allows .ord) (R.shelf.ok.widen (by norm_num) (by norm_num))
    h.kept_has h.kept_sup

theorem day :
    Record c v O (v.e .paint) R.day.score (R.finish v)
      ((shown T l).weight c (R.glitter v)) ((tower T l).weight c (R.output v))
      (trayBoard T l) (tower T l)
      (R.tray v) (R.output v) (Terminal.price c) (Terminal.cost c) :=
  Sun.record R.paints.toSunny R.dayI h.pose_last h.brisk h.joint_seam

theorem full {e} (ha : v.Agrees e) :
    Record c v O e R.solver.score (R.emissions v)
      0 ((tower T l).weight c (R.output v))
      (inlet T) (tower T l)
      v.anchor (R.output v) ((c).u 3200) ((c).u 96000) := by
  have w := h.write.release .draft R.writers (h.mild .draft) ha
  have s := (h.sky.release .sky R.sky_paid (h.mild .sky) ha).weaken
    (by pay [R.money.bank]) (R.money.leE .spec)
  have f := h.day.release .paint R.closes (h.mild .paint) ha
  have p := R.writers.match_time R.sky_paid
  exact (w.seq (s.seq f (R.sky_paid.match_time R.closes)) p).mono
    (by finance [R.money.bank]) (by finance [R.money.bank])

theorem flows : Flows c O F R.solver.score (inlet T) (tower T l) v (R.solver.run v) := by
  obtain ⟨_, he⟩ := v.exists_agrees
  have f := h.full he
  refine ⟨R.paints.has h.pose_last, fun ha => (h.full ha).radiant, ?_, ?_,
    f.finish, ?_, fun ha => (h.full ha).shadow⟩
  · intro t ht
    change (c).Light F (R.emissions v t)
    rw [R.sky_zone v ht]
    exact h.sky.radiant.through t (R.skyI.symm ▸ (show t ∈ Act.sky.I from Ico_subset_Icc_self ht))
  · have g := f.start
    rw [sub_zero] at g
    exact g
  · intro k X hk hx hp
    have r : Rates c v k X := ⟨hk.2, hx, hp⟩
    exact ⟨f.pace r, fun i => (Sun.brisk R.paints.toSunny R.dayI h.pose_last i).jets r⟩

end Deed

/-! ## Analyticity -/

theorem test_reply {m Γ} {B : Fam}
    {v : ℂ → Voice Γ B} {s}
    (hv : Voice.Tested m v) (hs : TestValue m s) (p : Prog Γ B) :
    TestValue m (fun z => (v z).reply p (s z)) :=
  fun i j => (hv.post i j).mul (Expr.test_eval hv.vox hs (p i) j)

namespace Rig

variable (R : Rig T l)
variable {m : Mode} {v : ℂ → Job d} (t : TestJob m v)
variable (g : ∀ z ∈ disk, Ready T R.solver (v z))

theorem deed_test (z) (hz : z ∈ disk) : Deed T R.solver ((g z hz).choose) (v z) :=
  (g z hz).choose_spec

include t g

theorem test_draft :
    TestTape m univ (fun z => (R.write (v z)).J) ∧
    (∀ i, TestVF m (fun z => R.foyer (v z) i)) ∧
    (∀ i, TestVF m (fun z => R.locked (v z) i)) := by
  have a := R.deed_test g
  have te := (t.env .draft).mono R.writerI
  have b := fun z hz => (a z hz).draft_pass
  have tx : TestValue m (fun z => Draft.commands T (v z).w) := fun _ _ => t.w _
  obtain ⟨tj, tu⟩ := R.wrote.test te t.profile .closed tx b (fun z hz => (a z hz).box)
  change Voice.Tested m (fun z => (R.write (v z)).data) at tu
  have tp := R.wrote.test_profile te (fun z hz => (b z hz).mild)
  have ts : TestValue m (fun z => Draft.notes T (v z).z) := fun _ => t.z
  have pass : TestValue m (fun z => Draft.pass T (R.write (v z)).data) :=
    fun i j => (tu.post (.inl i) j).mul (tu.vox.bit (Draft.passKey T i) j)
  have tb i : Test m (fun z => R.bud (v z) i) :=
    pass ((satchel T).slot.symm i).1 ((satchel T).slot.symm i).2
  exact ⟨tj, fun i => (tp (.inl i)).smul (tb i),
    fun i => (tp (.inr i)).smul (test_reply tu ts (Draft.draft T) (.inr i.1) i.2)⟩

variable [T.mainCaps.Funds]

theorem test_wash :
    TestTape m univ (fun z => (R.wash (v z)).J) ∧
    TestValue m (fun z => (R.wash (v z)).data.bits) := by
  have tf := (R.test_draft t g).2.1
  have a := R.deed_test g
  have te := t.env .sky
  have e := te.mono R.roofI
  have b := fun z hz => (a z hz).roof_mild
  have tx i : Test m (fun z => R.token (v z) i) :=
    (R.grows.test_survey e b).test (tf i)
      (fun z hz => (a z hz).foyer_has i)
      (fun z hz => (a z hz).foyer_sup i) i
  have tb : TestValue m (fun z => R.raw (v z)) := fun _ _ => tx _
  have h := R.restores.test (te.mono R.rinseI) (R.grows.test_profile e b)
    .closed tb (fun z hz => (a z hz).rinse_pass) (fun z hz => (a z hz).latched)
  exact ⟨h.1, h.2.bits⟩

theorem test_sky :
    TestTape m univ (fun z => R.sky (v z)) ∧
    ∀ i, TestVF m (fun z => R.glitter (v z) i) := by
  obtain ⟨tj, tx⟩ := R.test_wash t g
  have te := t.env .sky
  have e := te.mono R.prismI
  have a := R.deed_test g
  have tf := R.restores.test_profile (te.mono R.rinseI) (fun z hz => (a z hz).rinse_pass.mild)
  have b := fun z hz => (a z hz).prism_pass
  obtain ⟨tk, tu⟩ := R.scattering.test e tf .closed tx b (fun z hz => (a z hz).bright)
  have tp := R.scattering.test_profile e (fun z hz => (b z hz).mild)
  have ts : TestValue m (fun _ => Prism.quiet T) := fun i => Empty.elim i
  have beam i : TestVF m (fun z => R.beam (v z) i) :=
    (tp i).smul (test_reply tu ts (Prism.prism T) i.1 i.2)
  have day := R.reveals.test (te.mono R.sunI) beam .one (fun z hz => (a z hz).pose)
  exact ⟨tape_glue .zero (tape_glue tj (tape_glue tk day.1 _) _) _, day.2⟩

variable [KernelTheory]

theorem test : TestResult m (R.solver.run ∘ v) := by
  obtain ⟨tw, -, tx⟩ := R.test_draft t g
  obtain ⟨tj, tg⟩ := R.test_sky t g
  have a := R.deed_test g
  have tq : TestTape m R.skyScore.I (fun z => (c).proxyOf (R.sky (v z))) :=
    fun _ ht => R.lib.proxy.test_slice (fun z hz => (a z hz).base) ht (tj _ trivial)
  have te := (t.env .sky).mono (le_of_eq R.skyI)
  have tray i : TestVF m (fun z => R.tray (v z) i) := by
    cases i with
    | inr i => exact tg i
    | inl i =>
      exact (R.save i).test
        (fun z hz => (a z hz).breeze)
        (fun z hz => (a z hz).shade.wide)
        (fun z hz => (a z hz).locked_has i)
        (fun z hz => (a z hz).locked_sup i)
        te tq (tx i)
  have day := R.paints.test ((t.env .paint).mono R.dayI) tray .one (fun z hz => (a z hz).pose_last)
  exact ⟨tape_glue tw (tape_glue tj day.1 _) _, day.2⟩

omit t g

theorem solves : Solves T l R.solver where
  paid := R.paid
  canvas h := h.canvas
  flows h := h.choose_spec.flows
  test x y := R.test x y
  embargo := R.embargo

end Rig

open Analysis.AsymptoticField

public theorem issueStep [KernelTheory] :
    WStep (Commissioned) (: Granted) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Commissioned.awarded] with i hi
  obtain ⟨ht, hg, s⟩ := hi
  have : (Studio.current i).mainCaps.Funds := s.funds .early
  intro level hl
  obtain ⟨R⟩ := install s hl
  exact ⟨s.tower_ok hl, s.tower_apart hl, _, R.solves⟩

end StableCascade.PacketWriting

end

end OAI.MathematicalPhysics.NavierStokes
