module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Entrance
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-!
# Perturbing the actual performance

At a single scale, in either chamber. Keep the performance eligible
on a weather-cargo pencil. These perturbations needn't implement an
authorized `FW` recipe: we prove eligibility directly, even at complex
parameters.

* `Ticket`: Entry licensed. For holomorphic performance inputs,
  holomorphic commands and other readings, with values bounded.
* Shrink the disk once: sheet tunes (digital commands) still parse.
  Now Forge honors its output promises.
* In particular we can test on this disk the cue in Main and all feed
  amplitudes in Minus (through any width).
* Shrink again. In Main, preserve wand and cue to writing tolerance.
  In Minus (despite feedback gain), if feed amplitudes are cheap
  at the center then they're cheap enough for Exit on this disk too.

For tying these to the model see `Performance`. We start with common
algebra for real signals and complex perturbations.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.AsymptoticField
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums

open Asymptotic RegularStages MemoryGeometry VorticityPreparation.LocalizedVorticity Cabin SDK Set
open ResponseSwitch (Phase)
open Slate Booth
open Studio (current)
open Grimoire (desk)
open scoped Analysis.AsymptoticField.FastCol Analysis.VectorCalculus.FastVector Arrow.RawVS RawVS

/-! ## Minus relay -/

/-- Mic, queue readings; sensor, internal command and actuating signal. -/
structure Band (d : Dim) (K : Type) where
  r : d.Y → K
  q : d.Cell → K
  y : d.Y → K
  u : d.U → K
  v : d.U → K

namespace Band

variable {d : MemoryGeometry.Dim} (B : ResponseSwitch.Budget)
    (g : Forge.Goods d .late) (b : d.Cargo .late → ℂ)

section
variable {K : Type} (s : Band d K)

abbrev x := d.shift s.y s.u s.q

/-- Each queue signal `x` and command `v`, and unit on other pilots. -/
abbrev level [One K] := Forge.relay s.y s.u s.v s.q

variable [RCLike K] (f : ℂ → K)

def sound (r : d.Y → K) (j) :=
  1 / 100 * (f (g.bill.dr j) * r j) + ∑ c, f (g.bill.lit (.tune c j))

def drive (y : d.Y → K) (q) (j) :=
  B.ctrl * (
    (∑ k, ∑ a, f (g.bill.lit (.ctrlY k j a)) * d.head y q (k, .inl a)) +
     ∑ k, ∑ a, f (g.bill.lit (.ctrlU k j a)) * d.head y q (k, .inr a))

def thrust (u : d.U → K) (j) :=
  f (g.bill.dv j) * u j + B.static * f (g.bill.lit (.static j))

def play : Band d K :=
  let r j := f (Forge.hearing g b ⟨.mic, j⟩)
  let q j := f (Forge.hearing g b ⟨.queue, j⟩)
  let y := sound g f r
  let u := drive B g f y q
  ⟨r, q, y, u, thrust B g f u⟩

end

def ink (i : d.cell .sign) := g.bill.lit (.emit i.1 i.2)

/-- Actual exit amplitudes, in addition to ink. -/
def feed (i : d.Corn) := g.copy i * (play B g b id).level (Dim.cornTag i)

lemma feeds :
    Forge.Feeds B g b (Sum.elim (ink g) (feed B g b)) :=
  let s := play B g b id
  ⟨s.r, s.q, s.y, s.u, s.v, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end Band

/-! ## Combining fees -/

structure Check (m : Mode) (A : ℝ) (x : ℂ → ℂ) : Prop where
  test : Test m x
  fee : ∀ z ∈ disk, ‖x z‖ ≤ A

namespace Check

variable {m : Mode} {x y : ℂ → ℂ} {A B : ℝ}

lemma const (a : ℂ) (h : a.im = 0) : Check m ‖a‖ (fun _ => a) :=
  ⟨Test.const h, fun _ _ => le_rfl⟩

lemma cast (a : ℝ) : Check m |a| (fun _ => (a : ℂ)) :=
  ⟨Test.real _, fun _ _ => (Complex.norm_real _).le⟩

lemma weaken (h : Check m A x) (p : A ≤ B) : Check m B x :=
  ⟨h.test, fun z hz => (h.fee z hz).trans p⟩

lemma add (h : Check m A x) (k : Check m B y) :
    Check m (A + B) (fun z => x z + y z) :=
  ⟨h.test.add k.test, fun z hz =>
    (norm_add_le ..).trans (add_le_add (h.fee z hz) (k.fee z hz))⟩

lemma mul (h : Check m A x) (k : Check m B y) :
    Check m (A * B) (fun z => x z * y z) :=
  ⟨h.test.mul k.test, fun z hz =>
    (norm_mul_le ..).trans (mul_le_mul (h.fee z hz) (k.fee z hz)
      (norm_nonneg _) ((norm_nonneg _).trans (h.fee z hz)))⟩

lemma sum {ι : Type} [Fintype ι] {x : ι → ℂ → ℂ} (h : ∀ j, Check m A (x j)) :
    Check m (Fintype.card ι * A) (fun z => ∑ j, x j z) := by
  refine ⟨Test.sum _ fun j _ => (h j).test, fun z hz => ?_⟩
  simpa using norm_sum_le_of_le Finset.univ (fun j _ => (h j).fee z hz)

lemma cauchy (h : Check .hol A x) {z} (hz : z ∈ disk) :
    ‖x z - x 0‖ ≤ 2 * A * ‖z‖ := by
  simpa only [dist_eq_norm, div_one, sub_zero] using Holo.dist_le zero_lt_one h.test h.fee hz

end Check

/-! ## From Entry -/

variable [Scale] [SeparatedParameters.Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ} {a : ResponseSwitch.Phase}

local notation "T" => current i
local notation "D" => Grimoire.desk i

abbrev Inlet (a : ResponseSwitch.Phase) (i) :=
  (Width.table i).Port a → capsule (landing a) i

/-- One performance call at a single scale. -/
structure Gig (i) (a) where
  e : Env
  x : Load (Width.table i) a

namespace Gig

section
variable (r : Gig i a)

abbrev hears := hear T D a r.e r.x
abbrev call := command T D a r.e r.x
abbrev goods := (strike T D a r.e r.x).data

/-- Entry qualifications. -/
structure Ticket : Prop where
  suit : Suit T a r.e
  inbound : Inbound i a (fun j => r.x (.inl j))
  porter j : Porter i (r.x j)

/-- Forge-qualified. -/
structure Able : Prop extends r.Ticket where
  ready : Forge.Ready r.call

end

private lemma token (f : Floor i) : ‖((T).x.τ : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by bursar f)]
  bursar f

namespace Ticket
variable {r : Gig i a} (h : r.Ticket) (f : Floor i)
include h f

lemma first :
    Radiant ((T).caps a) (entryVol i a) (score D a) (entryClip i a r.e)
      (Drums.first T D a r.e r.x) :=
  h.inbound.radiant f h.suit (token f)

lemma hears : Scan i a r.e (ping T D a r.e r.x) :=
  ⟨h.suit, (f.entryVol a).clear f (h.first f)⟩

lemma fee (j) : ‖r.hears j‖ ≤ fleck i * parcel i :=
  ((h.hears f).detect f).fee (h.porter _).packet (h.porter _).sup _

end Ticket

lemma Able.commence {r : Gig i a} (h : r.Able) (f : Floor i) :
    Commence T D a r.e r.x :=
  ⟨h.suit, fun j => (h.porter j).V f, (h.toTicket.hears f).clear.valid, h.ready,
    fun j => (h.toTicket.fee f _).trans (by
      change _ ≤ (Rental.caps a i).high; rw [Caps.high, Rental.currency]; norm_num; bursar f)⟩

lemma Able.assured {r : Gig i a} (h : r.Able) (f : Floor i) :
    ∃ s, Assured i a s r.goods :=
  let ⟨s, paid⟩ := h.ready
  ⟨s, (f.license.forge a).trusted (h.suit.closed f.license) paid⟩

lemma Able.spark {r : Gig i .early} (h : r.Able) (f : Floor i) :
    Spark T D r.e r.x :=
  ⟨h.commence f, fun j => (h.porter j).packet,
    fun j => (h.porter j).sup.mono (show _ ≤ capacity (Rental.caps .early i) by
      rw [capacity, Rental.currency]; norm_num; bursar f), h.inbound.busy f h.suit⟩

abbrev paint (r : Gig i .late) := Band.ink r.goods
abbrev play (r : Gig i .late) := Band.play ((T).forgeBudget .late) r.goods r.hears id
abbrev feed (r : Gig i .late) := Band.feed ((T).forgeBudget .late) r.goods r.hears

lemma Able.explosion {r : Gig i .late} (h : r.Able) (f : Floor i)
    (b : ∀ j, ‖r.feed j‖ ≤ (T).x.V) :
    Explosion T D r.e r.x r.paint r.feed := by
  obtain ⟨_, price⟩ := h.assured f
  have w (j) : ‖r.paint j‖ ≤ Cape.window T :=
    (price.bill.lit _).trans (by bursar f)
  have swell := f.license.cape.glow (h.suit.arranged f.license) (token f) w
  exact ⟨h.commence f, h.inbound.stocked f, fun j => (h.porter j).packet,
    (fun j => (h.porter j).sup.mono (show _ ≤ (Rental.caps .late i).u 100 by
      rw [Rental.currency]; norm_num; bursar f)),
    Band.feeds .., w,
    (fun j => (b j).trans (show _ ≤ (Rental.caps .late i).u 50 by
      rw [Rental.currency]; norm_num; bursar f)), b,
    ((f.volume .late).clear f swell.toRadiant).valid⟩

/-! ## Checking signals -/

structure Admitted (m : Mode) (r : ℂ → Gig i a) : Prop where
  ticket : ∀ z ∈ disk, (r z).Ticket
  test : TestEnv m univ (fun z => (r z).e)
  inlets j : TestVF m (fun z => (r z).x j)

structure Plays (m : Mode) (r : ℂ → Gig i a) : Prop extends Gig.Admitted m r where
  ready : ∀ z ∈ disk, Forge.Ready (r z).call

variable {m : Mode}

namespace Admitted
variable {r : ℂ → Gig i a} (h : Gig.Admitted m r) (f : Floor i)
include h

omit [Grimoire] in
lemma weather : WeatherTest i a m (fun z => (r z).e) :=
  ⟨fun z hz => (h.ticket z hz).suit, h.test⟩

include f

lemma heard (j) : Check m (fleck i * parcel i) (fun z => (r z).hears j) :=
  let w := (f.feedback a).test (fun z hz => (h.ticket z hz).first f)
    (h.weather.entrySignal f (Test.real _) (fun _ => h.inlets _) (fun _ _ => token f)
      fun z hz => (h.ticket z hz).inbound)
  ⟨(h.weather.scan f w (fun z hz => ((h.ticket z hz).hears f).clear)).test
    (h.inlets _) (fun z hz => ((h.ticket z hz).porter _).packet)
    (fun z hz => ((h.ticket z hz).porter _).sup) j,
   fun z hz => (h.ticket z hz).fee f j⟩

end Admitted

/-- A small cost on sums in the relay formulas. -/
abbrev Counted (i : ℕ) :=
  ∀ c, Fintype.card ((Width.table i).cell c) ≤ (Root.system i).V ^ 3

namespace Plays

local notation "V" => Root.V (Root.system i)
local notation "H" => Root.high (Root.system i)

section
variable {r : ℂ → Gig i a} (h : Gig.Plays m r) (f : Floor i)
include h

lemma able {z} (hz : z ∈ disk) : (r z).Able :=
  ⟨h.ticket z hz, h.ready z hz⟩

include f

lemma goods : Forge.TestGoods m (fun z => (r z).goods) :=
  (h.toAdmitted.weather.ignite f .closed h.ready
    fun _ => (h.toAdmitted.heard f _).test).2

lemma copy (j) : Check m 2 (fun z => (r z).goods.copy j) :=
  ⟨(h.goods f).copy _,
   fun _ hz => ((h.able hz).assured f).elim fun _ g => f.copy_le g j⟩

lemma lit (j) : Check m (10 ^ 8) (fun z => (r z).goods.bill.lit j) :=
  ⟨(h.goods f).bill.lit _,
   fun _ hz => ((h.able hz).assured f).elim fun _ g => g.bill.lit j⟩

lemma hearing (j) : Check m V (fun z => Forge.hearing (r z).goods (r z).hears j) :=
  let r' : Check m 2 (fun z => (r z).goods.cord j) :=
    ⟨(h.goods f).cord _, fun _ hz => ((h.able hz).assured f).elim fun _ g => f.cord_le g j⟩
  (r'.mul (h.toAdmitted.heard f _)).weaken (by bursar f)

end

lemma cue_check {r : ℂ → Gig i .early} (h : Gig.Plays m r) (f : Floor i) (c : Counted i) (j) :
    Check m (H 2) (fun z => cue T D (r z).e (r z).x j) := by
  refine (((Check.cast ((T).forgeBudget .early).launch).mul
    (Check.sum fun _ => (h.lit f _).mul (h.hearing f _))).add
    ((Check.const 2 (by simp)).mul (h.lit f _))).weaken ?_
  have u : Fintype.card (Width.table i).U ≤ V ^ 3 := c .analog
  rw [abs_of_nonneg (by bursar f), Complex.norm_ofNat]
  bursar f [u]

variable {r : ℂ → Gig i .late} (h : Gig.Plays m r) (f : Floor i)
include h f

lemma sensor (j) : Check m (H 1) (fun z => (r z).play.y j) := by
  have dr : Check m 2 (fun z => (r z).goods.bill.dr j) :=
    ⟨(h.goods f).bill.dr _, fun _ hz => ((h.able hz).assured f).elim fun _ g => f.dr_le g j⟩
  refine (((Check.const (1 / 100) (by norm_num)).mul (dr.mul (h.hearing f _))).add
    (Check.sum fun _ => h.lit f _)).weaken ?_
  rw [Fintype.card_fin, norm_div, norm_one, Complex.norm_ofNat]
  norm_num
  bursar f

lemma queue (j) : Check m (H 1) (fun z => (r z).play.q j) :=
  (h.hearing f _).weaken (by bursar f)

lemma head (j) : Check m (H 1) (fun z =>
    (Width.table i).head (r z).play.y (r z).play.q j) := by
  rcases j with ⟨k, j|j⟩
  · cases k using Fin.cases
    · exact h.sensor f _
    · exact h.queue f _
  · exact h.queue f _

variable (c : Counted i)
include c

lemma cmd (j) : Check m (H 939.1) (fun z => (r z).play.u j) := by
  refine ((Check.cast ((T).forgeBudget .late).ctrl).mul ((Check.sum fun _ => Check.sum fun _ =>
    (h.lit f _).mul (h.head f _)).add (Check.sum fun _ => Check.sum fun _ =>
    (h.lit f _).mul (h.head f _)))).weaken ?_
  have n : Fintype.card (Width.table i).Cell ≤ V ^ 3 := c .queue
  rw [abs_of_nonneg (by bursar f), ← mul_add, ← add_mul, ← mul_assoc _ _ (10 ^ 8 * _),
    ← Nat.cast_add, ← Nat.cast_mul, ← Fintype.card_sum, ← Fintype.card_prod]
  bursar f [n]

lemma actuator (j) : Check m (H 939.2) (fun z => (r z).play.v j) := by
  have dv : Check m 2 (fun z => (r z).goods.bill.dv j) :=
    ⟨(h.goods f).bill.dv _, fun _ hz => ((h.able hz).assured f).elim fun _ g => f.dv_le g j⟩
  refine ((dv.mul (h.cmd f c _)).add
    ((Check.cast ((T).forgeBudget .late).static).mul (h.lit f _))).weaken ?_
  rw [abs_of_nonneg (by bursar f)]
  bursar f

lemma level : ∀ j, Check m (H 939.2) (fun z => (r z).play.level j) := by
  rintro ⟨g, j⟩
  have b : H 1 ≤ H 939.2 := by bursar f
  have one : Check m (H 939.2) (fun _ => 1) :=
    (Check.const 1 rfl).weaken (by rw [norm_one]; bursar f)
  cases g
  case queue =>
    rcases j with ⟨k, j|j⟩ <;> cases k using Fin.cases
    · exact (h.sensor f _).weaken b
    · exact (h.queue f _).weaken b
    · exact (h.cmd f c _).weaken (by bursar f)
    · exact (h.queue f _).weaken b
  case analog => exact h.actuator f c _
  all_goals exact one

lemma feed_check (j) : Check m (H 939.3) (fun z => (r z).feed j) :=
  ((h.copy f _).mul (h.level f c _)).weaken (by bursar f)

end Plays

/-! ## Shrinking the pencil -/

abbrev Venue (i : ℕ) (a) := (Weather a).raw i × Inlet a i

abbrev base (w : Venue i a) : Gig i a :=
  ⟨env i a w.1, fun j => vf (w.2 j)⟩

def line (w v : Venue i a) (z : ℂ) : Gig i a :=
  ⟨fieldLine i a w.1 v.1 z, fun j => vfLine (w.2 j) (v.2 j) z⟩

section
omit [Grimoire]

lemma line_zero (w v : Venue i a) : line w v 0 = base w := by
  have e := fieldLine_real w.1 v.1 0
  rw [zero_smul, add_zero, Complex.ofReal_zero] at e
  simp [base, line, vfLine, e]

omit [Roster] [Fleet] in
lemma line_smul (w v : Venue i a) (s : ℝ) (z : ℂ) :
    line w (s • v) z = line w v (z * s) := by
  unfold line
  congr 1
  · cases a
    · refine Env.ext ?_ rfl
      funext t x
      simp only [fieldLine, Hangar.minusLine, Hangar.minus, mul_smul, Complex.coe_smul]
      rw [← map_smul _ s]; rfl
    · exact Hangar.mainLine_smul ..
  · funext j
    rw [vfLine, vfLine, mul_smul, Prod.smul_snd, Pi.smul_apply, vf_smul]

/-- Pick a pencil one size larger to pay for the variation. -/
lemma variation {w : Venue i a} (f : Gig i a → ℂ) {A R : ℝ}
    (paid : ∀ v, ‖v‖ ≤ R → Check .hol A (fun z => f (line w v z)))
    (s : ℝ) (hs : 1 < s) {v} (hv : s * ‖v‖ ≤ R)
    {z} (hz : z ∈ disk) :
    ‖f (line w v z) - f (base w)‖ ≤ 2 * A * (‖z‖ / s) := by
  have pos := zero_lt_one.trans hs
  have e : ‖z / s‖ = ‖z‖ / s := by rw [norm_div, Complex.norm_of_nonneg pos.le]
  have sm : z / s ∈ disk := by
    rw [disk, mem_ball_zero_iff, e]
    exact (div_lt_one pos).mpr ((norm_disk hz).trans_lt hs)
  have h := (paid (s • v) (by rwa [norm_smul, Real.norm_of_nonneg pos.le])).cauchy sm
  rwa [line_zero, line_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr pos.ne'), e] at h

end

abbrev foyerPrice (i) := ((Root.system i).high 929.35)⁻¹
abbrev forgePrice (i) := ((Root.system i).high 929.4)⁻¹

/-- Eligibility plus the room needed at each boundary. -/
structure Primed (w : Venue i a) (s : Forge.Preset (Width.table i)) : Prop where
  admits : ∀ v, ‖v‖ ≤ foyerPrice i → Gig.Admitted .hol (line w v)
  key j : ‖(base w).call j - s.key j‖ ≤ 0.041

namespace Primed
variable {w : Venue i a} {s : Forge.Preset (Width.table i)}

lemma plays (h : Gig.Primed w s) (f : Floor i)
    {v} (hv : ‖v‖ ≤ forgePrice i) : Gig.Plays .hol (line w v) := by
  refine ⟨h.admits v (hv.trans (by bursar f)), fun z hz => ⟨s, fun j => ?_⟩⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine (add_le_add (variation (w := w) (fun r => r.call j)
    (fun _ h' => (h.admits _ h').heard f _) ((T).x.high 1) (by bursar f) (by bursar f [hv]) hz)
    (h.key _)).trans ?_
  refine (add_le_add (show _ ≤ (0.04 : ℝ) from ?_) le_rfl).trans (by norm_num)
  bursar f [norm_disk hz]

lemma pencil {w : Venue i .early} (h : Gig.Primed w s) (f : Floor i) (c : Counted i)
    {v} (hv : ‖v‖ ≤ nib i) :
    Pencil T D (base w).e (base w).x (fun z => (line w v z).e) (fun z => (line w v z).x) := by
  have p := h.plays f (hv.trans (by bursar f))
  have s : (T).x.high 3 * ‖v‖ ≤ forgePrice i := by bursar f [hv]
  refine ⟨fun _ hz => (p.able hz).spark f, fun j z hz => ?_, fun j z hz => ?_,
    fun j => (p.copy f _).test, fun j => (p.cue_check f c _).test⟩
  · exact (variation (w := w) (fun r => r.goods.copy _)
      (fun _ m => (h.plays f m).copy f _) _ (by bursar f) s hz).trans
        (by bursar f [norm_disk hz])
  · exact (variation (w := w) (fun r => cue T D r.e r.x _)
      (fun _ m => (h.plays f m).cue_check f c _) _ (by bursar f) s hz).trans
        (by bursar f [norm_disk hz])

lemma sparks {w : Venue i .late} (h : Gig.Primed w s) (f : Floor i) (c : Counted i)
    (b : ∀ j, ‖(base w).feed j‖ ≤ (T).x.V / 2) :
    Sparks w.1.1 w.2 := by
  intro u v hu hv z hz
  let d : Venue i .late := ((u, 0), v)
  have m : ‖d‖ ≤ wick i := max_le (max_le hu (by rw [norm_zero]; bursar f)) hv
  have s : (T).x.high 940 * ‖d‖ ≤ forgePrice i := by bursar f [m]
  refine ⟨_, _, ((h.plays f (m.trans (by bursar f))).able hz).explosion f (fun j => ?_)⟩
  have r := variation (w := w) (fun r => r.feed j)
    (fun _ m => (h.plays f m).feed_check f c _) _ (by bursar f) s hz
  rw [← add_halves (T).x.V, ← sub_add_cancel ((line w d z).feed j) ((base w).feed j)]
  exact (norm_add_le ..).trans (add_le_add (r.trans (by bursar f [norm_disk hz])) (b j))

end Primed
end Gig
end OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums
