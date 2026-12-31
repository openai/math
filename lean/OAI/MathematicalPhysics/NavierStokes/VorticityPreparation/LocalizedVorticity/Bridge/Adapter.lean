module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DonationStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Route
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Bridge

open Set Metric
open scoped FastNormed FastVector Finance Book.Fees
open Book SDK

section
variable {c : Caps} {l : Reel} {I J : Type} [Fintype J] {s : Slip I J} {A B : Set R3}

/-! ## Scheduling -/

section
variable [c.Funds]

namespace Land
variable (h : Land c l s A B)
include h

theorem ratio : ∃ d : ℕ, (c.cell s.Ei).pitch = (c.cell s.Em).pitch * d := by
  obtain ⟨b, r⟩ := h.dyadic
  use (2 ^ b) ^ 31
  push_cast
  rw [← r]
  unfold Cell.pitch
  pay [h.cash]

theorem grid_slot {k : ℕ} (e : s.W = (c.cell s.Em).pitch * 2 ^ k) (z : s.Pad c) :
    ∃ b, s.mid c z = s.corner + base (c.cell s.Em) b ∧
      ∀ i, 0 ≤ b i ∧ b i < 2 ^ (k + 2) := by
  obtain ⟨d, r⟩ := h.ratio
  use fun i => z.val i * d + 2 * 2 ^ k
  constructor
  · ext i
    simp [Slip.mid, Slip.corner, base_apply, r, e]
    ring
  · intro i
    have h₀ := (le_div_iff₀ h.pitch_pos).mp (z.fits i)
    rw [r, e, mul_left_comm] at h₀
    have h₁ := (mul_le_mul_iff_right₀ (show 0 < (c.cell s.Em).pitch by
      unfold Cell.pitch; pay [h.new])).mp h₀
    have h₂ : |z.val i * (d : ℤ)| ≤ 2 ^ k := by
      rw [abs_mul, Int.abs_natCast]
      exact_mod_cast h₁
    rw [pow_add]
    obtain ⟨_, _⟩ := abs_le.mp h₂
    have h₃ : (0 : ℤ) < 2 ^ k := by positivity
    omega

/-- At the last step, we have space in the Book
to keep the assigned slice and erase the rest.
Slice addresses are as in `CanAward.regions`; pitch ratio
lets us address even the vacant pads in the same cube. -/
theorem keep [Fintype I] (hw : Workshop c l)
    {a : I → s.Pad c} (inj : Function.Injective a) (assign : s.mid c ∘ a = s.dest) :
    ∃ D, Keeps c s.Em (s.mid c) a D ∧ Paid c B 0.0295 0.030 D.score := by
  obtain ⟨k, e⟩ := h.width_grid
  obtain ⟨n, hn, hn', b, hb, hreg⟩ := h.regions
  have space : Space c l s.Em s.corner (s.W * l.m ^ 40) (k + 2) n :=
    ⟨h.new, h.corner_fit, h.refine_m,
      by rw [pow_add, ← mul_assoc, ← e]; pay [h.width],
      by rw [pow_add, ← mul_assoc _ (2 ^ k), ← e]; pay [h.size],
      hn'⟩
  choose v loc fit using h.grid_slot e
  let slot (i) : Place := ⟨0, v i⟩
  have heq : s.mid c = locate (c.cell s.Em) s.corner slot := by
    funext z; simp [loc, locate, slot, point]
  have stock := hw.books space (slot := slot) (by
    intro i j he
    apply h.mid_inj
    rw [heq, locate, locate, he]) (fun i => ⟨hn, fit i⟩)
  rw [← heq] at stock
  have regions : Regions n (range (slot ∘ a)) := by
    convert hreg using 2
    funext i
    have eq : s.mid c (a i) = s.dest i := congrFun assign i
    rw [hb, loc, add_right_inj] at eq
    have : Gate.Cash (c.cell s.Em) := Book.cash h.new
    have b_eq := Sheet.base_inj eq
    simp [slot, b_eq]
  obtain ⟨D, g, p⟩ := stock.keep (a := 0.0295) (b := 0.030)
    (by constructor <;> norm_num; pay) inj regions
  exact ⟨_, g, p.seat h.corner_seat⟩

theorem rate_le : s.spentRate c ≤ Terminal.bill c s.Ei := by
  unfold Slip.spentRate Terminal.bill Terminal.cap
  pay [h.cash]

theorem spent_fee :
    s.τ * s.spentRate c ∈ Icc (c.Q ^ (-2 : ℝ)) (Terminal.bill c s.Ei) := by
  unfold Slip.spentRate Terminal.bill Terminal.cap
  constructor <;> finance [h.cash]

variable {S} (g : Station c l s.Ei s.spent S)
include g

theorem spent_clear : Clear c (s.spentBoard c) := by
  refine h.clear h.old g ⟨h.spent_fee.1, h.spent_fee.2.trans ?_⟩ (by constructor <;> pay)
  unfold Terminal.bill Terminal.cap; pay [h.old]

theorem within : (s.spentBoard c).Within S := by
  obtain ⟨z, R, fits, sub, bank⟩ := g
  intro j
  refine (closedBall_subset_closedBall' ?_).trans sub
  change entry c.N * (c.cell s.Ei).h + dist (s.spent j) z ≤ _
  rw [dist_eq_norm]; pay [bank.inside j, h.two, fits.1, h.old]

theorem afield [Fintype I] :
    Afield c s := by
  have hs := h.spent_clear g
  have hc : Clear c (s.cargoBoard c) :=
    h.clear h.old ⟨_, _, h.cargo⟩ (by constructor <;> finance [h.cash]) (by constructor <;> pay)
  refine ⟨hs, hc, ?_⟩
  apply h.clear h.old h.pad <;> constructor <;> finance [h.old]

end Land

/-- Schedule the five steps. `a` the assignment; seat for erasure. -/
structure Schedule (c : Caps) (s : Slip I J) where
  a : I → s.Pad c
  seat : Set R3
  erase : Terminal.Day J Empty
  start : Reset I
  donate : Donation.Solver I
  back : Bridge.Solver (s.Pad c)
  keep : Keeper (s.Pad c) I

variable [Fintype I]

/-- Availability, clearance and payment. -/
structure Leased (l : Reel) (A B : Set R3) (d : Schedule c s) : Prop where
  land : Land c l s A B
  inj : Function.Injective d.a
  assign : s.mid c ∘ d.a = s.dest
  afield : Afield c s
  seat_in : d.seat ⊆ closedBall 0 (c.L / 8)
  seat_pre : d.seat ⊆ s.pre
  within : (s.spentBoard c).Within d.seat
  shelf : c.Shelf d.seat (s.cargoBoard c)
  erase : Terminal.Eject c s.Ei s.spent (s.τ * s.spentRate c) (entry c.N) d.erase
  start : Resets c s.Ei s.cargo ((s.n ^ 2)⁻¹ * c.fee s.Em) (c.fee s.Ei) (4 * entry c.N) 1 d.start
  donate : Donation.Works c s d.donate
  back : Refines c s.Ei s.Em (s.mid c) d.back
  keep : Keeps c s.Em (s.mid c) d.a d.keep
  p₁ : Paid c d.seat 0.020 0.022 d.erase.score
  p₂ : Paid c s.pre 0.022 0.023 d.start.score
  p₃ : Paid c A 0.023 0.027 d.donate.score
  p₄ : Paid c B 0.027 0.0295 d.back.score
  p₅ : Paid c B 0.0295 0.030 d.keep.score

omit [c.Funds] in
theorem rent (grant : CanAward c l s A B)
    (erasers : Terminal.Lease c l) (books : Workshop c l)
    (donations : Donation.Provides c l) [Ladder.Gear c] :
    ∃ d : Schedule c s, Leased l A B d := by
  obtain ⟨h, e₃, h₃, p₃⟩ := donations grant
  -- Choose the slot assignment once; donation and keeper will agree.
  obtain ⟨a, inj, assign⟩ := h.assignment
  obtain ⟨S, g, inside, seat, clr⟩ := h.spent_lot
  have af := h.afield g
  have win := h.within g
  obtain ⟨_, _, fits, edge, bank⟩ := g
  obtain ⟨e₁, h₁, p₁⟩ := erasers.eject (a := 0.020) (b := 0.022) (r := entry c.N)
    h.old fits (by constructor <;> norm_num; pay) bank h.spent_fee (by constructor <;> pay)
  obtain ⟨e₂, h₂, p₂⟩ := Station.reset (a := 0.022) (b := 0.023) books h.old ⟨_, _, h.cargo⟩
    (s := 4 * entry c.N) (u := (s.n ^ 2)⁻¹ * c.fee s.Em) (k := 1)
    (by constructor <;> finance [h.cash])
    (by constructor <;> pay) (by rw [abs_one]; pay)
    (by constructor <;> norm_num; pay)
  rw [unshift] at h₁
  obtain ⟨k, hk⟩ := h.dyadic
  obtain ⟨e₄, h₄, p₄⟩ := Ladder.back books
    ⟨h.new, h.old, ⟨k, hk ▸ h.scale⟩, h.pad⟩
  obtain ⟨e₅, h₅, p₅⟩ := h.keep books inj assign
  refine ⟨⟨a, _, e₁, e₂, e₃, e₄, e₅⟩, h, inj, assign, af, inside, seat, win,
    ⟨af.cargo.1, clr, ?_⟩, h₁, h₂, h₃, h₄, h₅, p₁.seat edge, p₂, p₃, p₄, p₅⟩
  intro i
  change (s.n ^ 2)⁻¹ * c.fee s.Em ≤ _
  finance [h.cash]

end

/-! ## Solver and tapes -/

theorem dropEmpty {K : Type} (c : Caps) (a : Board Empty) (b : Board K)
    (x : Empty → VF) (y : K → VF) :
    Cord c (a.sum b) b (Sum.elim x y) y 1 (· ∘ Sum.inr) :=
  Cord.equiv c (a.sum b) (Sum.elim x y) (Equiv.emptySum Empty K).symm

namespace Schedule
variable (d : Schedule c s)

/-- Stored cargo packet, after erasure at given proxy. -/
def pilot (e : Env) (q : ℝ → VF) (i : I) : VF → VF :=
  Shield.saved c d.erase.score d.seat e q ((s.cargoBoard c).port i) (entry c.N)

/-- Initial scalar read, on a cargo wire. -/
def head (e : Env) (q : ℝ → VF) : Survey I :=
  fun i f => d.start.read e i (d.pilot e q i f)

/-- Delivery profile, before bridging. -/
def patch (e : Env) := d.donate.out e (d.start.profile e)

/-- Bridge gain on a delivery profile. -/
def factor (e : Env) (i : I) := d.back.survey e (d.a i) (d.patch e i)

/-- Keeper gain on a bridge output profile. -/
def gain (e : Env) := d.keep.gain e (d.back.profile e)

abbrev send := d.erase.score.seq d.start.score

/-- Splice immediately after erasure; the only nonzero disclosure comes from erasure. -/
def voucher : Voucher I J where
  scoreA := d.send.seq d.donate.score
  scoreB := d.back.score.seq d.keep.score
  profile := d.keep.profile
  survey e q i f := d.gain e i * (d.factor e i * d.head e q i f)
  emission e g β := splice d.erase.score.b (d.erase.emission e g (β / s.τ)) 0

end Schedule

namespace Leased
variable {d : Schedule c s} (h : Leased l A B d)
include h

theorem send : Paid c s.pre 0.020 0.023 d.send :=
  (h.p₁.seat h.seat_pre).seq h.p₂

theorem first : Paid c A 0.020 0.027 d.voucher.scoreA :=
  (h.send.seat h.land.pre).seq h.p₃

theorem last : Paid c B 0.027 0.030 d.voucher.scoreB :=
  h.p₄.seq h.p₅

theorem sub {S : MotionSchedule} {a b : ℝ} {X}
    (p : Paid c X a b S) (ha : 0.020 ≤ a) (hb : b ≤ 0.030) : S.I ⊆ d.voucher.score.I :=
  Icc_subset_Icc (h.p₁.1.trans_le (ha.trans p.1.ge))
    (p.2.1.trans_le (hb.trans h.p₅.2.1.ge))

theorem sub₁ : d.erase.score.I ⊆ d.voucher.score.I :=
  h.sub h.p₁ (by norm_num) (by norm_num)

theorem sub₂ : d.start.score.I ⊆ d.voucher.score.I :=
  h.sub h.p₂ (by norm_num) (by norm_num)

theorem sub₃ : d.donate.score.I ⊆ d.voucher.score.I :=
  h.sub h.p₃ (by norm_num) (by norm_num)

theorem sub₄ : d.back.score.I ⊆ d.voucher.score.I :=
  h.sub h.p₄ (by norm_num) (by norm_num)

theorem sub₅ : d.keep.score.I ⊆ d.voucher.score.I :=
  h.sub h.p₅ (by norm_num) (by norm_num)

omit h in
theorem assoc {S T U : MotionSchedule} (h : S.b ≤ T.b) :
    (S.seq T).seq U = S.seq (T.seq U) := by
  unfold MotionSchedule.seq
  congr 1
  funext t
  by_cases g : t < S.b
  · simp [g, g.trans_le h]
  · simp [g]
variable [c.Funds] {e : Env} {g : J → VF} {β : ℂ}

omit [c.Funds] in
theorem token : ‖(s.τ : ℂ)‖ ≤ 1 :=
  (Complex.norm_of_nonneg (by finance [h.land.cash])).trans_le h.land.token.2

theorem admits (he : c.Mild s.Ei d.voucher.score.I e) (hg : s.Stocked c g)
    (hb : ‖β‖ ≤ 1) :
    Terminal.Admits c s.Ei (Terminal.Charges c s.Ei (s.τ * s.spentRate c))
      (s.spentBoard c) d.erase.score e g (β / s.τ) := by
  refine ⟨he.mono h.sub₁, ?_, fun j => (hg j).1, fun j => (hg j).2.mono ?_⟩
  · unfold Terminal.Charges
    rw [norm_div, Complex.norm_of_nonneg (by finance [h.land.cash])]
    refine le_trans ?_ h.land.rate_le
    unfold Slip.spentRate; finance [hb, h.land.cash]
  · unfold Terminal.cap; pay [h.land.old]

theorem emission [KernelTheory]
    (he : c.Mild s.Ei d.voucher.score.I e) (hg : s.Stocked c g) (hb : ‖β‖ ≤ 1) :
    let w := d.voucher.emission e g β
    Radiant c s.Ei d.voucher.score e w ∧ Radiant c s.Ei d.voucher.scoreA e w ∧
    w d.voucher.scoreA.a = (s.spentBoard c).load c (fun _ => β / s.τ) g ∧
    EqOn w 0 d.voucher.scoreB.I ∧ (β = 0 → w = 0) := by
  intro w
  have a := h.admits he hg hb
  have r₁ := h.erase.through a
  have out := h.erase.outlet a
  simp [Board.load] at out
  have pos : 0 ≤ s.Ei := by pay [h.land.old]
  have m := h.p₁.match_time h.p₂
  -- Splice the whole tail (zero) onto the erasure emission,
  -- reassociating the score as needed.
  have go {T : MotionSchedule} (jt : d.erase.score.b = T.a) (len : c.Length (T.b - T.a)) :
      Radiant c s.Ei (d.erase.score.seq T) e w :=
    r₁.seq (.zero len pos) jt (by rw [Pi.zero_apply, sub_zero]; exact out.mono (by finance))
  have h12 := m.trans_le h.p₂.le
  have h13 := h12.trans ((h.p₂.match_time h.p₃).trans_le h.p₃.le)
  have M : d.voucher.scoreA = d.erase.score.seq (d.start.score.seq d.donate.score) :=
    assoc h12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Voucher.score, M, assoc (T := d.start.score.seq d.donate.score) h13]
    refine go m ?_
    change c.Length (d.keep.score.b - d.start.score.a)
    rw [h.p₅.2.1, h.p₂.1]; constructor <;> norm_num; pay
  · rw [M]; refine go m ?_
    change c.Length (d.donate.score.b - d.start.score.a)
    rw [h.p₃.2.1, h.p₂.1]; constructor <;> norm_num; pay
  · exact (ite_eq_left r₁.span).trans (h.erase.inlet a)
  · exact fun _ ht => ite_eq_right (h13.trans ((h.p₃.match_time h.p₄).trans_le ht.1)).not_gt
  · rintro rfl
    rw [zero_div] at a
    dsimp [w, Schedule.voucher]
    rw [zero_div, h.erase.zero a]
    exact splice_self ..

theorem pace {k D} (he : c.Mild s.Ei d.voucher.score.I e) (hg : s.Stocked c g)
    (hb : ‖β‖ ≤ 1) (hk : k ≤ c.depth) (hd : D ∈ Icc 1 c.high)
    (hp : Pace d.voucher.score.I k D e.w) (hj : ∀ j, Jets k D (g j)) :
    Pace d.voucher.score.I k ((c.tax k) ^ 100 * D) (d.voucher.emission e g β) := by
  have p := h.erase.pace (h.admits he hg hb) hk hd (hp.mono h.sub₁) hj
  intro t ht
  dsimp [Schedule.voucher, splice]
  split
  · rename_i g; exact (p t ⟨ht.1, g.le⟩).weaken (by pay [hd.1])
  · exact fun _ _ => JetBoundAt.zero.weaken (by pay [hd.1])

theorem test_emission {m e} {g : ℂ → J → VF} {β : ℂ → ℂ}
    (te : TestEnv m d.voucher.score.I e) (tg : ∀ j, TestVF m (fun z => g z j))
    (tb : Test m β)
    (he : ∀ z ∈ disk, c.Mild s.Ei d.voucher.score.I (e z))
    (hg : ∀ z ∈ disk, s.Stocked c (g z)) (hb : ∀ z ∈ disk, ‖β z‖ ≤ 1) :
    TestTape m univ (fun z => d.voucher.emission (e z) (g z) (β z)) := by
  have t : Test m (fun z => β z / s.τ) := by
    simp_rw [div_eq_mul_inv]; exact tb.mul (.const (by simp))
  have p := h.erase.test (te.mono h.sub₁) tg t
    (fun z hz => h.admits (he z hz) (hg z hz) (hb z hz))
  intro x hx
  dsimp [Schedule.voucher, splice]
  split
  · exact p.1 x hx
  · exact TestVF.zero

omit [c.Funds] in
theorem polished : Polished c s.Em ⟨d.voucher.score, d.voucher.profile⟩ where
  profiles he := h.keep.profiles (he.mono h.sub₅)
  heater he hk hb hp := h.keep.heater (he.mono h.sub₅) hk hb (hp.mono h.sub₅)
  test_profile te he := h.keep.test_profile (te.mono h.sub₅) (fun z hz => (he z hz).mono h.sub₅)

/-! ## Survey -/

variable {q : ℝ → VF}
  (he : c.Mild s.Ei d.voucher.score.I e) (hq : c.Proxy d.voucher.score.I q)

omit [c.Funds] in
theorem stage : Shield.Stage c d.erase.score d.seat :=
  ⟨h.p₁.2.2, h.seat_in, by rw [h.p₁.2.1, h.p₁.1]; norm_num⟩

omit [c.Funds] in
theorem store (i) :
    Shield.SaveLaw c d.erase.score d.seat ((s.cargoBoard c).port i) (entry c.N) :=
  h.land.lib.save h.stage (h.shelf.ok.shape i)

include hq in
theorem wide : Shield.Wide c d.erase.score.I q :=
  (Caps.Proxy.wide hq).mono h.sub₁

omit h in
theorem two {x : ℂ} (hx : ‖x - 1‖ ≤ c.N⁻¹) : ‖x‖ ≤ 2 := by
  refine (norm_le_norm_sub_add x 1).trans ?_
  rw [norm_one, ← one_add_one_eq_two]
  exact add_le_add (hx.trans (by pay)) le_rfl

section
include he

theorem breeze : Shield.Breeze c d.erase.score.I e :=
  ((Env.Small.spring (B := univ) he h.land.old).breeze h.land.old).mono h.sub₁

theorem light : c.Mild s.Em d.voucher.score.I e :=
  Env.Small.lower he (by pay [h.land.new]) (by pay [h.land.cash])

omit [c.Funds] in
theorem start_profile : c.Profiles s.Ei (d.start.profile e) := h.start.profiles (he.mono h.sub₂)

theorem back_profile : c.Profiles s.Em (d.back.profile e) :=
  h.back.profiles ((h.light he).mono h.sub₄)

omit [c.Funds] in
theorem patch (i) : Donation.Reads c (d.patch e i) :=
  h.donate.reads (he.mono h.sub₃) (h.start_profile he) i

theorem patch_wide (i) : IsPacket (4 * awardRadius c) (d.patch e i) :=
  (h.patch he i).packet.mono (by pay)

theorem factor (i) : ‖d.factor e i - 1‖ ≤ c.N⁻¹ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (readChi (d.patch e i)) _).trans ?_
  have z := h.back.near (he.mono h.sub₄) (h.patch_wide he i) (h.patch he i).sup (d.a i)
  unfold Schedule.factor
  pay [z, (h.patch he i).near]

theorem gain (i) : ‖d.gain e i - 1‖ ≤ c.N⁻¹ :=
  (h.keep.gain ((h.light he).mono h.sub₅) (h.back_profile he) i).trans
    (by unfold Mid.err; pay [h.land.new])

include hq

theorem saved {f M} (hf : IsPacket (entry c.N) f) (hb : SupLe f M) (i) :
    Shield.Saved c d.erase.score e q (entry c.N) f (d.pilot e q i f) M :=
  (h.store i).saves (h.breeze he) (h.wide hq) hf hb

theorem linear : Linear (entry c.N) (d.voucher.survey e q) := by
  constructor
  · intro i z f hf; dsimp [Schedule.voucher, Schedule.head, Schedule.pilot]
    rw [(h.store i).smul _ (h.breeze he) (h.wide hq) hf]
    rw [h.start.smul (he.mono h.sub₂)]
    · ring
    · exact (h.saved he hq hf hf.size i).packet
  · intro i f g hf hg; dsimp [Schedule.voucher, Schedule.head, Schedule.pilot]
    rw [(h.store i).add (h.breeze he) (h.wide hq) hf hg, h.start.add (he.mono h.sub₂)]
    · ring
    · exact (h.saved he hq hf hf.size i).packet
    · exact (h.saved he hq hg hg.size i).packet

theorem chop {f M} (hf : IsPacket (entry c.N) f) (hb : SupLe f M) (i) :
    ‖d.head e q i f - c.reg.read (d.pilot e q i f)‖ ≤ s.Ei⁻¹ * (Shield.inflation c * M) := by
  have s := h.saved he hq hf hb i
  simpa [Schedule.head] using h.start.read (he.mono h.sub₂) s.packet s.sup i

theorem head_bound {f M} (hf : IsPacket (entry c.N) f) (hb : SupLe f M) (i) :
    ‖d.head e q i f‖ ≤ c.N ^ (0.00001 : ℝ) * M := by
  refine (norm_le_norm_sub_add _ (c.reg.read (d.pilot e q i f))).trans ?_
  pay [h.chop he hq hf hb i, h.land.reg.read_bd (h.saved he hq hf hb i).sup,
    hb.nonneg, h.land.old, c.read_fee]

theorem bound {f M} (hf : IsPacket (entry c.N) f) (hb : SupLe f M) (i) :
    ‖d.voucher.survey e q i f‖ ≤ c.N ^ (0.001 : ℝ) * M := by
  dsimp [Schedule.voucher]
  rw [norm_mul, norm_mul]
  pay [two (h.factor he i), two (h.gain he i), h.head_bound he hq hf hb i, hb.nonneg]

/-- Pilot is near input, in sup relative to jet budget; head therefore
near fixed read. Each of the two subsequent gains is near one. -/
theorem near {f} (hf : IsPacket (entry c.N) f) (i) :
    ‖d.voucher.survey e q i f - readChi f‖ ≤ c.N ^ (-0.1 : ℝ) * bcNorm 2 f := by
  have j : Jets 2 (bcNorm 2 f) f :=
    (contDiff_bc (hf.smooth.of_le (by decide)) hf.compact).jetOn
  have hb : SupLe f (bcNorm 2 f) := fun x => (j x trivial).norm_le
  have d1 := h.land.reg.read_bd ((h.saved he hq hf hb i).near j)
  rw [map_sub] at d1
  have d2 : ‖d.head e q i f - readChi f‖ ≤ c.N⁻¹ * bcNorm 2 f := by
    rw [← dist_eq_norm]
    refine (dist_triangle4 _ (c.reg.read (d.pilot e q i f)) (c.reg.read f) _).trans ?_
    simp only [dist_eq_norm]
    pay [h.chop he hq hf hb i, d1, h.land.reg.read_close hf.cont hb,
      hb.nonneg, h.land.old, c.read_fee]
  dsimp [Schedule.voucher]
  rw [← dist_eq_norm]
  refine (dist_triangle4 _ (d.factor e i * d.head e q i f) (d.head e q i f) _).trans ?_
  simp only [dist_eq_norm, ← sub_one_mul, norm_mul]
  pay [two (h.factor he i), h.factor he i, h.gain he i, h.head_bound he hq hf hb i, hb.nonneg, d2]

end

theorem test_survey {m e q} (te : TestEnv m d.voucher.score.I e)
    (tq : TestTape m d.voucher.score.I q)
    (he : ∀ z ∈ disk, c.Mild s.Ei d.voucher.score.I (e z))
    (hq : ∀ z ∈ disk, c.Proxy d.voucher.score.I (q z)) :
    Bridge.Tested (entry c.N) m (fun z => d.voucher.survey (e z) (q z)) := by
  constructor
  intro f M t hf hb i
  dsimp [Schedule.voucher]
  refine Test.mul ?_ (Test.mul ?_ ?_)
  · exact h.keep.test_gain (te.mono h.sub₅)
      (h.back.test_profile (te.mono h.sub₄) (fun z hz => (h.light (he z hz)).mono h.sub₄))
      (fun z hz => (h.light (he z hz)).mono h.sub₅)
      (fun z hz => h.back_profile (he z hz)) i
  · apply (h.back.test_survey (te.mono h.sub₄) (fun z hz => (he z hz).mono h.sub₄)).test
      (A := 20) (f := fun z => d.patch (e z) i)
    · exact h.donate.test (te.mono h.sub₃)
        (h.start.test_profile (te.mono h.sub₂) (fun z hz => (he z hz).mono h.sub₂))
        (fun z hz => (he z hz).mono h.sub₃) (fun z hz => h.start_profile (he z hz)) i
    · exact fun z hz => h.patch_wide (he z hz) i
    · exact fun z hz => (h.patch (he z hz) i).sup
  · have save z hz := h.saved (he z hz) (hq z hz) (hf z hz) (hb z hz) i
    exact h.start.test_read (te.mono h.sub₂)
      ((h.store i).test (fun z hz => h.breeze (he z hz)) (fun z hz => h.wide (hq z hz))
        hf hb (te.mono h.sub₁) (tq.mono h.sub₁) t)
      (fun z hz => (he z hz).mono h.sub₂)
      (fun z hz => (save z hz).packet)
      (fun z hz => (save z hz).sup) i

/-! ## Activation -/

variable {f : I → VF}
include he

include hq in
/-- Through the reset, cargo delivers exactly head scalars (in the shadow model). -/
theorem front [Finite I] (hg : s.Stocked c g)
    (eq : EqOn q (c.proxyOf (d.voucher.emission e g s.τ)) d.voucher.scoreA.J)
    (hf : (s.cargoBoard c).Has f) (hb : ∀ i, SupLe (f i) (c.u 100)) :
    Shadow c d.send (s.start c) (c.cut s.Ei s.cargo) e (Sum.elim g f)
      (encode (d.start.profile e) (fun i => d.head e q i (f i)))
      (d.voucher.emission e g s.τ) (c.u 3500) (c.u 95000) := by
  have h₁ := h.admits he hg h.token
  have div : (s.τ : ℂ) / s.τ = 1 :=
    div_self (Complex.ofReal_ne_zero.mpr (show 0 < s.τ by pay [h.land.token]).ne')
  rw [div] at h₁
  have eq' : EqOn q (c.proxyOf (d.erase.emission e g 1)) d.erase.score.J := by
    intro t ht
    have bound : d.erase.score.b ≤ d.donate.score.b :=
      h.p₁.2.1.trans_le (by rw [h.p₃.2.1]; norm_num)
    rw [eq ⟨ht.1, ht.2.trans_le bound⟩]
    dsimp [Schedule.voucher, Caps.proxyOf]
    rw [div, splice, ite_eq_left ht.2]
  have ok : (Board.empty : Board Empty).OK c :=
    ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩), by simp; pay⟩
  have sh := h.land.lib.store h.stage
    (by rw [h.p₁.2.1, h.p₁.1]; constructor <;> norm_num; pay)
    (((he.mono h.sub₁).spring h.land.old).lower (by pay) h.land.old.1)
    ((h.erase.through h₁).weaken (by pay) h.land.old.1)
    (h.erase.shadow h₁) (by finance) (by finance)
    h.afield.spent.1 h.within
    ok (by rintro ⟨⟩) (by rintro ⟨⟩) h.shelf hf
    (fun i => (hb i).mono (by finance))
    (hq.mono h.sub₁) eq'
  have left := sh.post (dropEmpty _ _ _ _ _)
  have w i := h.saved he hq (hf i) (hb i) i
  have right := h.start.shadow (f := fun i => d.pilot e q i (f i))
    (he.mono h.sub₂) (fun i => (w i).packet) (fun i => (w i).sup.mono (by finance))
  have done := left.seq right (h.p₁.match_time h.p₂)
  dsimp only [Schedule.voucher]
  rw [div]
  exact done.mono (by finance) (by finance)

/-- Encoded promised delivery feeds the rear segment, realizing both gains. -/
theorem rear {v : I → ℂ} {y : s.Pad c → VF}
    (bv : ∀ i, ‖v i‖ ≤ c.u 110)
    (slice : y ∘ d.a = encode (d.patch e) v)
    (vac : ∀ j ∉ range d.a, y j = 0) :
    (s.award c).Has y ∧
    Shadow c d.voucher.scoreB ((s.award c).grow 4) (s.finish c) e y
      (encode (d.keep.profile e) (fun i => d.gain e i * (d.factor e i * v i)))
      0 (Bridge.price c) (Bridge.cost c) := by
  have ys i : y (d.a i) = v i • d.patch e i := congrFun slice i
  have r := he.mono h.sub₄
  let w j := d.back.survey e j (y j)
  have val i : w (d.a i) = d.factor e i * v i := by
    rw [mul_comm]
    unfold w
    rw [ys, (h.back.linear r).smul _ _ (h.patch_wide he i)]
    rfl
  have ay j : IsPacket (awardRadius c) (y j) ∧ SupLe (y j) (Bridge.cap c) ∧ ‖w j‖ ≤ Mid.cap c := by
    by_cases mem : j ∈ range d.a
    · obtain ⟨i, rfl⟩ := mem
      rw [val, norm_mul, ys]
      exact ⟨(h.patch he i).packet.smul _, ((h.patch he i).sup.smul _).mono (by finance [bv i]),
        by finance [two (h.factor he i), bv i]⟩
    · have zero := (h.back.linear r).smul j 0 (IsPacket.zero _)
      rw [zero_mul, zero_smul] at zero
      unfold w
      rw [vac j mem, zero, norm_zero]
      exact ⟨.zero _, SupLe.zero.mono (by pay), by pay⟩
  refine ⟨fun j => (ay j).1, ?_⟩
  have first := h.back.shadow r
    (fun j => (ay j).1.mono (by pay)) (fun j => (ay j).2.1)
  have last := h.keep.shadow ((h.light he).mono h.sub₅) (h.back_profile he) (fun j => (ay j).2.2)
  rw [h.assign] at last
  simp_rw [val] at last
  have done := first.seq last (h.p₄.match_time h.p₅)
  rw [splice_self] at done
  exact done.mono (by finance) (by finance)

omit he in
theorem awards [Finite I] [KernelTheory] : Awards c s d.voucher where
  afield := h.afield
  polished := h.polished
  linear he hq := h.linear he hq
  test_survey := h.test_survey
  bound he hq := h.bound he hq
  near he hq := h.near he hq
  emission := h.emission
  pace := h.pace
  test_emission := h.test_emission
  activate {e g q f} he hg hq eq hf hb := by
    let v i := d.head e q i (f i)
    have bv i : ‖v i‖ ≤ c.u 110 :=
      (h.head_bound he hq (hf i) (hb i) i).trans (by finance)
    let y := Function.extend d.a (encode (d.patch e) v) 0
    have slice : y ∘ d.a = encode (d.patch e) v := funext fun _ => h.inj.extend_apply _ _ _
    have vac j (hj : j ∉ range d.a) : y j = 0 := Function.extend_apply' _ _ _ hj
    obtain ⟨has, shadow⟩ := h.rear he bv slice vac
    refine ⟨y, has, ?_, shadow⟩
    intro e' _ eQ
    have meet := h.send.match_time h.p₃
    have gr := h.first.2.2.grade (by
      rw [h.first.2.1, h.first.1]
      constructor <;> norm_num; pay)
    refine Donation.claim h.land h.send meet h.p₃.le gr
      (he.mono (MotionSchedule.left_subset (h.first.match_time h.last) h.last.le))
      (Sum.rec (fun j => (hg j).1) hf)
      h.afield.award (h.emission he hg h.token).2.1 ?_ eQ
    -- Prepend the prefix to the tagged shadow, retaining the ink guarantee.
    have post := h.donate.shadow (he.mono h.sub₃) (h.start_profile he)
      (fun i => (bv i).trans (by finance))
    have board : Donation.dock c s = (s.award c).map d.a := by
      unfold Donation.dock
      rw [← h.assign]
      rfl
    rw [← Schedule.patch, ← slice, board] at post
    have pad := post.post_tagged (tag' := (Donation.Protected c s).tag c d.donate.score)
      (Cord.pad c _ h.inj vac) (fun ht => ht)
    have sh := h.front he hq hg eq hf hb
    refine ((sh.seq_tagged pad meet ?_).congr ?_).mono (by finance) (by finance)
    · intro _ _ _ _ _ _ _ _ _ right u ink
      rw [meet]
      exact right.tagged u (ink.right meet sh.le)
    · intro t ht
      rw [splice]
      split
      · rfl
      · rename_i hl
        exact ite_eq_right (((h.p₁.match_time h.p₂).le.trans h.p₂.le).trans (not_lt.mp hl)).not_gt

end Leased

end

/-! ## Availability -/

public theorem api [KernelTheory]
    [Terminal.API] [Book.API] [Donation.API] [Wash.API] : Bridge.API where
  licensed := by
    refine ((Terminal.API.lease.and Book.API.workshop).and
      (Donation.API.provides.and Ladder.gears)).mono ?_
    rintro c l ⟨⟨t, b⟩, n, _⟩
    refine ⟨routes b t, ?_⟩
    intro I J _ _ slip A B a
    obtain ⟨d, h⟩ := rent a t b n
    exact ⟨_, h.awards, h.first, h.last⟩

end VorticityPreparation.LocalizedVorticity.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
