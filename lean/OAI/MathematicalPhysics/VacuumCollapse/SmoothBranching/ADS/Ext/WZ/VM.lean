module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Accent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair

/-!
# The single response through Picard iteration

Toward leading vacuum coefficient formulae in WKB (ADS bchirp and breact).
Here we fix data for a case of the solver and provide an API
for the vacuum Picard iterates associated with the case.

Next we consider a single degree (wallet of a transaction or
solo pair), under isolation conditions specified by `Single.Holds`.
The wave iteration preserves accent at proper subsets, including
linearity (a statement about families of plays). For example,
at such a degree we have no wave except at the hard axis of
the single and there it is monochrome. At the full subset we
conclude the vacuum leading response is given by a coupon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.VM

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Logic ZoomCalc Score

variable [Zoom] {t : Tune} {σ β ρ : Type}

structure Session (t : Tune) (σ β ρ : Type) where
  H : Hall σ β ρ
  L : Lines t σ β ρ
  G : Cuts t σ β ρ
  k : Inputs t σ β ρ
  b : Cases β ρ

/-- One of the Picard trials or their limit. -/
abbrev Round := Option ℕ

def Round.next (r : Round) : Round := Option.map Nat.succ r

namespace Session
variable (s : Session t σ β ρ)

abbrev score := s.H.score s.L s.b
abbrev ink := s.k s.b
abbrev D := s.H.D
abbrev Λ := s.score.Λ
abbrev Ω := s.H.Ω s.b
abbrev w := s.H.w
abbrev pilot (a) := (s.L a).pilot s.b

def Plays : Prop := s.H.Played s.L s.G s.k

namespace Plays

variable {s} (h : s.Plays)
include h

theorem played : s.H.Played s.L s.G s.k := h
theorem chain : s.H.Chain s.L s.G := h.played.chain
theorem ok : s.H.OK := h.chain.ok
theorem down : MI.Down s.D := h.ok.down

theorem bg (x) : Background s.w (s.ink.lead x) :=
  h.played.allowed.head.vac s.b x

theorem packet_fit (a) :
    (s.L a).Fit s.H (s.G (Set.Iio a.packet)) (s.G (Set.Iic a.packet)) :=
  h.chain.fit a.packet a.idx

theorem pilot_ok (a θ) : (s.pilot a θ).OK s.Λ s.w s.H.gain :=
  (h.packet_fit a).ok s.b θ

theorem pilot_update (a θ z) :
    s.pilot a (Function.update θ a z) = s.pilot a θ :=
  (h.packet_fit a).stable s.b _ _ (fun _ ha => Function.update_of_ne ha.ne' ..)

variable [Finite σ] [Finite ρ] [Score.Theory]

theorem guided : s.H.Guided s.L s.G := h.chain.guided

theorem correct : s.H.Correct s.L s.G s.k := h.played.correct

end Plays

variable [Finite σ]

def threads (r : Round) (b : Cases β ρ) : Threads σ t.key :=
  match r with
  | some k => (s.H.looms s.L b).trial (s.k.meter b) (s.k.seed b) k
  | none => (s.H.score s.L b).wave (s.k b)

/-- Current wave. -/
def y (r : Round) := s.threads r s.b

/-- Current metric and density. -/
def g (r) := stitch s.ink.meter (s.y r)
def d (r) := dens s.Λ (s.g r)

theorem y_none : s.y none = s.score.wave s.ink := rfl

theorem g_none : s.g none = s.score.fabric s.ink := rfl

theorem d_none : s.d none = s.score.dens s.ink := rfl

@[simp]
theorem y_zero (a m) : s.y (some 0) a m = 0 :=
  congrArg (fun (f : Threads σ t.key) => f a m) (s.score.loom.trial_zero ..)

@[simp]
theorem y_head (r a) : s.y r a 0 = 0 := by
  cases r with
  | none => rw [y_none, wave_zero]
  | some k => exact s.score.loom.trial_head ..

theorem g_eq (r m) : s.g r m = inert (s.ink.bed m) + ∑ a, s.y r a m :=
  stitch_apply s.ink.meter _ _

@[simp]
theorem g_head (r) : s.g r 0 = inert s.ink.lead := by
  simp only [g_eq, y_head, Finset.sum_const_zero, add_zero]

abbrev frame := s.H.vac s.L (s.G ∅)
abbrev looms := s.H.looms s.L

namespace Plays

variable [Finite ρ] [Score.Theory] {s} (h : s.Plays)
include h

theorem ready : Ready s.frame s.looms s.k.meter s.k.seed := h.correct.ready
theorem works : Works s.frame s.looms := h.ready.works
theorem master : Master s.D s.frame.G s.w := h.works.master
theorem logic : Correct s.frame s.looms s.k.meter s.k.seed := h.correct.logic
theorem ground : Ground s.frame s.k.meter := h.ready.ground

theorem threads_ok (r) : ThreadOK s.frame (s.threads r) := by
  cases r with
  | none => exact h.logic.solve_ok
  | some k => exact h.logic.trial_ok k

theorem fits (r) : Fits s.D s.frame.G (fun b => stitch (s.k.meter b) (s.threads r b)) :=
  h.works.fits_stitch h.ground (h.threads_ok r)

variable {m : MI σ}

theorem y_only (hm : m ∈ s.D) (r a) : Clocks.Only a (s.y r a m) :=
  ((h.threads_ok r).yok hm a).only s.b

theorem y_limit (hm : m ∈ s.D) (a) :
    Convs (fun k => s.y (some k) a m) (s.y none a m) :=
  (h.logic.limit hm a) |>.limZ |>.apply s.b

theorem d_ok (hm : m ∈ s.D) (r) : OK s.frame.G m
    (fun b => dens (s.H.Λ b) (stitch (s.k.meter b) (s.threads r b)) m) :=
  h.master.ok_dens _ h.works.lambda (h.fits r) hm

theorem saneY (hm : m ∈ s.D) (r a θ) :
    (s.pilot a θ).zone.saneY (Clocks.focus a (s.y r a m) θ) :=
  ((h.threads_ok r).yok hm a).sane s.b θ

theorem saneF (hm : m ∈ s.D) (r a θ) :
    (s.pilot a θ).zone.saneF (Clocks.focus a (Clocks.proj a (s.d r m)) θ) :=
  h.works.sane_proj hm (h.d_ok hm r) s.b a θ

theorem turn (hm : m ∈ s.D) (r a) :
    s.y r.next a m = s.score.loom.turn s.ink.meter s.ink.seed (s.y r) a m := by
  cases r with
  | none => exact h.logic.fp hm s.b a
  | some k =>
    exact congrArg (fun f : Threads σ t.key => f a m) (s.score.loom.trial_succ ..)

theorem next (hm : m ∈ s.D) (r a) :
    s.y r.next a m = s.ink.seed a m + (s.score.loom.ops a).C (s.y r a m) -
      (s.score.loom.ops a).T (Clocks.proj a (s.d r m)) :=
  (h.turn hm r a).trans ((h.logic.turn_eq (h.threads_ok r) hm s.b a).trans
    (s.score.loom.rawTurn_apply ..))

theorem next_zero (hm : m ∈ s.D) {r a} (hs : s.ink.seed a m = 0)
    (hy : s.y r a m = 0) (hf : Clocks.proj a (s.d r m) = 0) :
    s.y r.next a m = 0 := by
  have l : (s.score.loom.ops a).IsLinear (s.frame.zone s.b a) := h.works.linear _ _
  rw [h.next hm, hs, hy, hf, l.C_zero, l.T_zero, add_zero, sub_zero]

theorem focus (hm : m ∈ s.D) (r a θ) :
    Clocks.focus a (s.y r.next a m) θ =
      Clocks.focus a (s.ink.seed a m) θ +
      (s.pilot a θ).ops.C (Clocks.focus a (s.y r a m) θ) -
      (s.pilot a θ).ops.T (Clocks.focus a (Clocks.proj a (s.d r m)) θ) := by
  have he : s.score.loom.ops a = Raw.Ops.act a (fun θ => (s.pilot a θ).ops) := rfl
  rw [h.next hm, Clocks.focus_sub, Clocks.focus_add, he,
    Raw.Ops.focus_act_C, Raw.Ops.focus_act_T] <;>
    intros <;> rw [h.pilot_update]

section
variable [RawTheory]

theorem y_wide (hm : m ∈ s.D) (r a) : UniformZ s.w (s.y r a m) :=
  h.master.ok_uniform hm ((h.threads_ok r).yok hm a).ok s.b

theorem g_wide (hm : m ∈ s.D) (r) : UniformZ s.w (s.g r m) :=
  h.master.ok_uniform hm ((h.fits r).ok hm) s.b

theorem d_wide (hm : m ∈ s.D) (r) : UniformZ s.w (s.d r m) :=
  h.master.ok_uniform hm (h.d_ok hm r) s.b

end

theorem det_wide : UniformZ s.w (fun z : Clocks t.key × K4 => (s.ink.lead z.2).det⁻¹) :=
  h.master.uniform h.down.zero h.ground.fits.det s.b

theorem vol_wide :
    UniformZ s.w (fun z : Clocks t.key × K4 => KC.sqrt (-(s.ink.lead z.2).det)) :=
  h.master.uniform h.down.zero h.ground.fits.vol s.b

/-! ### Independence of a silent prefix -/

open Clocks

theorem proj_g (hm : m ∈ s.D) (r a) : proj a (s.g r m) = s.y r a m :=
  proj_stitch (g := s.ink.meter) (free_inert _) (h.y_only hm r) a

variable {u : Set t.Note} (hu : IsLowerSet u)
include hu

theorem g_free (hm : m ∈ s.D) {r}
    (hy : ∀ a ∈ u, s.y r a m = 0) :
    Free u (s.g r m) :=
  (free_iff_proj_eq_zero hu).mpr fun a ha => (h.proj_g hm r a).trans (hy a ha)

variable {d : MI σ} (hd : d ∈ s.D)
  (hs : ∀ m ≤ d, ∀ a ∈ u, s.ink.seed a m = 0)
include hd hs

theorem past_y (r) : ∀ m ≤ d, ∀ a ∈ u, s.y r a m = 0 := by
  have hh (k) : ∀ m ≤ d, ∀ a ∈ u, s.y (some k) a m = 0 := by
    induction k with
    | zero => exact fun _ _ _ _ => s.y_zero ..
    | succ k ih =>
      intro m hm a ha
      have hf : Free u (s.d (some k) m) :=
        dens_free _ fun _ hn =>
          h.g_free hu (h.down.mem hd (hn.trans hm)) (ih _ (hn.trans hm))
      exact h.next_zero (h.down.mem hd hm) (hs m hm a ha)
        (ih m hm a ha) (hf a ha).proj_eq_zero
  cases r with
  | some k => exact hh k
  | none =>
    intro m hm a ha
    apply (h.y_limit (h.down.mem hd hm) a).uniq
    simp only [hh _ m hm a ha]
    exact .const _

theorem past_g (r) (hm : m ≤ d) : Free u (s.g r m) :=
  h.g_free hu (h.down.mem hd hm) (h.past_y hu hd hs r m hm)

theorem past_d (r) (hm : m ≤ d) : Free u (s.d r m) :=
  dens_free _ fun _ hn => h.past_g hu hd hs r (hn.trans hm)

end Plays

/-! ## Top excision -/

def strip (r) (n : MI σ) := excise n (s.g r)

@[simp] theorem strip_self (r n) : s.strip r n n = 0 := excise_same ..

variable {m n : MI σ}

theorem strip_ne (hm : m ≠ n) (r) : s.strip r n m = s.g r m :=
  excise_of_ne _ hm

theorem strip_head (hn : n ≠ 0) (r) : s.strip r n 0 = inert s.ink.lead :=
  (s.strip_ne hn.symm r).trans (s.g_head r)

theorem dens_strip_lt (hm : m < n) (r) :
    dens s.Λ (s.strip r n) m = s.d r m :=
  dens_causal _ fun _ hi => s.strip_ne (hi.trans_lt hm).ne r

theorem upper_strip_lt (hm : m < n) (r) :
    upper (s.strip r n) m = upper (s.g r) m :=
  funext fun _ => upper_local fun _ hi => congrFun (s.strip_ne (hi.trans_lt hm).ne r) _

open Clocks

theorem strip_free {u : Set t.Note} {r}
    (h : Free u (s.g r m)) (n) :
    Free u (s.strip r n m) := by
  by_cases e : m = n
  · rw [e, strip_self]; exact .zero
  · rw [s.strip_ne e]; exact h

namespace Plays
variable {s} (h : s.Plays)
include h

theorem strip_det (hn : n ≠ 0) (r z) :
    (s.strip r n 0 z).det ≠ 0 := by
  rw [s.strip_head hn]; exact (h.bg _).det_ne

variable [Finite ρ] [Score.Theory]

theorem fits_excise (hn : n ≠ 0) (r) :
    Fits s.D s.frame.G
      (fun b => excise n (stitch (s.k.meter b) (s.threads r b))) := by
  refine (h.fits r).extend (fun _ => excise_of_ne _ hn.symm) ?_
  intro i hi
  by_cases e : i = n
  · subst i
    simp only [excise_same]
    exact h.master.ok_zero hi
  · simp only [excise_of_ne _ e]
    exact (h.fits r).ok hi

variable [RawTheory]

theorem strip_wide (hn : n ≠ 0) (hm : m ∈ s.D) (r) :
    UniformZ s.w (s.strip r n m) :=
  h.master.ok_uniform hm ((h.fits_excise hn r).ok hm) s.b

theorem dens_strip_wide (hn : n ≠ 0) (hm : m ∈ s.D) (r) :
    UniformZ s.w (dens s.Λ (s.strip r n) m) :=
  h.master.ok_uniform hm
    (h.master.ok_dens _ h.works.lambda (h.fits_excise hn r) hm) s.b

theorem upper_strip_wide (hn : n ≠ 0) (hm : m ∈ s.D) (r) :
    UniformZ s.w (upper (s.strip r n) m) :=
  h.master.ok_uniform hm (h.master.ok_upper (h.fits_excise hn r) hm) s.b

variable (hn : n ∈ s.D) (hn0 : n ≠ 0)
include hn hn0

/-- Top excision formula for reaction. -/
theorem reaction (u) :
    s.score.reaction s.ink u n = before u (dens s.Λ (s.strip none n) n) := by
  have hg : ∀ z, Background s.w (s.g none 0 z) := by
    rw [g_head]; exact fun _ => h.bg _
  have hs : Free Set.univ (s.g none 0) := by rw [g_head]; exact free_inert _
  change before u (dens s.Λ (s.g none) n) -
    Raw.lin s.Λ s.ink.lead (before u (s.g none n)) = _
  have he : freeze (s.g none 0) 0 = s.ink.lead := by rw [g_head]; rfl
  rw [dens_eq hg hs hn0, before_add, (h.g_wide hn _).before_lin, he,
    add_sub_cancel_right, quad_of_ne _ _ hn0]
  rfl

theorem reaction_wide (u) :
    UniformZ s.w (s.score.reaction s.ink u n) := by
  rw [h.reaction hn hn0]
  exact (h.dens_strip_wide hn0 hn _).before _

theorem reaction_free (u) :
    Free u (s.score.reaction s.ink u n) := by
  rw [h.reaction hn hn0]
  exact free_before u _

theorem final {u} (hu : IsLowerSet u) (hb : s.ink.bed n = 0) :
    s.score.e s.ink Set.univ n = before Set.univ (s.score.reaction s.ink u n) := by
  rw [h.reaction hn hn0, before_before_left hu (Set.subset_univ u), ← h.reaction hn hn0]
  change _ = s.score.e s.ink Set.univ n -
    Raw.lin _ _ (s.score.h s.ink Set.univ n)
  have e : s.score.h s.ink Set.univ n = inert (s.ink.bed n) := h.correct.h_univ hn s.b
  rw [hb] at e
  rw [show s.score.h s.ink Set.univ n = 0 from e, Raw.lin_zero, sub_zero]

end Plays

end Session
end

section
open ZoomCalc Pen Clocks

/-! ## Single pen

Fix a purse/stamp system and slip data (ink and tile clock still
variable). An act gives an actual session in which this single
leading degree is isolated. We prove preservation of accent for
families of such acts.
-/

variable [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type}

theorem hard_integral [FourierTheory]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] [IsScalarTower K KC B]
    {h : Label} (hn : h ≠ 0) {f : Hard → B}
    (hf : ∀ t, f t = KC.wave (h.band ⬝ᵥ t) • f 0) :
    (∫ᶻ t, f t ∂unitZ) = 0 := by
  have he : f = fun t => waveZ h.band t • f 0 := by
    funext t
    simp only [waveZ, pairZ_pi, pairZ_k]; exact hf t
  rw [he, ← fourierCoeffZ_zero_index,
    fourierCoeffZ_waveZ_smul _ h.whole_band CartInt.zero,
    ite_eq_right (Ne.symm (mt Label.band_eq_zero.mp hn))]

/-- Data kept constant while varying ink and shifts.
The tile shift and ink slots of `l` are unused. -/
structure Single (s : Staff) (t : Tune) (σ : Type) where
  seat : t.Seat .pen
  l : Slip s
  stamp : Coin s.size → σ

structure Offer (t : Tune) (σ β ρ : Type) extends Session t σ β ρ where
  fluid : Clocks t.key → Ink K KC

namespace Single
variable (a : Single s t σ)

abbrev purse := a.l.purse a.stamp
abbrev bill := a.purse.bill
abbrev wallet := a.purse.wallet
abbrev hard := a.seat.hard
abbrev mask := a.seat.mask
abbrev tile := a.seat.tile
abbrev ct (θ : Clocks t.key) := θ a.tile 0

/-- Run the clock at one mask shift. -/
def run (θ : Clocks t.key) (cm : K) :=
  Function.update θ a.mask (fun _ => cm)

/-- Run at mask and hard shifts. -/
abbrev play (θ) (cm) (r : Hard) :=
  Function.update (a.run θ cm) a.hard r

theorem run_self (θ : Clocks t.key) :
    a.run θ (θ a.mask 0) = θ := by
  unfold run
  have he : (fun _ => θ a.mask 0) = θ a.mask :=
    funext fun _ => congrArg _ (Subsingleton.elim (α := Fin 1) ..)
  rw [he, Function.update_eq_self]

theorem run_eq (θ) (r : Clock (Fin 1)) :
    a.run θ (r 0) = Function.update θ a.mask r :=
  congrArg _ (funext fun _ => congrArg r (Subsingleton.elim ..))

@[simp] theorem run_mask (θ cm) :
    a.run θ cm a.mask = (fun _ => cm) :=
  Function.update_self ..

@[simp] theorem run_tile (θ cm) : a.run θ cm a.tile = θ a.tile :=
  Function.update_of_ne a.seat.mask_lt_tile.ne' ..

abbrev atTile (ct : K) := { a.l with ct }

abbrev slip (o : Offer t σ β ρ) (θ) := (a.atTile (a.ct θ)).reink (o.fluid θ)

variable [Chief]

abbrev pilot (ct) := (a.atTile ct).pilot

/-- Static requirements for the single. -/
structure Ready : Prop where
  sound : a.purse.Sound
  snap : a.l.snap.Ready a.l.k
  landed : Landed a.l.k a.l.snap
  C (ct cm) : Follows a.l.snap ct (a.pilot ct cm).zone.saneY (a.pilot ct cm).ops.C
  T (ct cm) : Follows a.l.snap ct (a.pilot ct cm).zone.saneF (a.pilot ct cm).ops.T

/-- Requirements for one occurrence of the single. -/
structure Holds (o : Offer t σ β ρ) : Prop where
  ready : a.Ready
  plays : o.Plays
  lambda : o.Λ = a.l.Λ
  venue : o.ink.lead = a.l.venue
  member : a.bill ∈ o.D
  bed {m} : m ≤ a.bill → m ≠ 0 → o.ink.bed m = 0
  quiet {m} : m ≤ a.bill → ∀ b, b ≠ a.hard → o.ink.seed b m = 0
  pilot (θ cm) : o.pilot a.hard (a.run θ cm) = a.pilot (a.ct θ) cm
  seed (θ cm) {m} : m ≤ a.bill →
    focus a.hard (o.ink.seed a.hard m) (a.run θ cm) =
    a.l.device.emit (a.ct θ) cm 0 a.l.drum (o.fluid θ) a.stamp m
  periodic (θ) : a.l.snap.Periodic (o.fluid θ)
  strike (θ cm i) {j} : s.batch j = a.l.book → ∀ e,
    SoloMode (a.l.label {i}) ((a.slip o θ).strike cm i j e)

/-- Accent requires a finite family of occurrences, for the
linearity calculation. -/
structure Family (t : Tune) (σ β ρ I : Type) where
  o : I → Offer t σ β ρ
  θ : I → Clocks t.key
  ct : K
  weight : I → KC

variable {I : Type} (f : Family t σ β ρ I)

abbrev choir : Choir s I where
  base := a.atTile f.ct
  ink i := (f.o i).fluid (f.θ i)
  weight := f.weight

abbrev verse (cm : K) : Verse s I σ where
  choir := a.choir f
  stamp := a.stamp
  cm := cm

structure Aligned [Fintype I] : Prop where
  holds (i) : a.Holds (f.o i)
  ct (i) : a.ct (f.θ i) = f.ct
  tuned : (a.choir f).Tuned

variable (o : Offer t σ β ρ)

abbrev alone (θ : Clocks t.key) : Family t σ β ρ Unit where
  o _ := o
  θ _ := θ
  ct := a.ct θ
  weight _ := 0

variable {a f o}

namespace Holds
variable (h : a.Holds o)
include h

theorem aligned (θ) : a.Aligned (a.alone o θ) where
  holds _ := h
  ct _ := rfl
  tuned := {
    chord := fun _ _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
    same := fun _ _ _ _ _ _ => rfl
  }

theorem mem {m} (hm : m ≤ a.bill) : m ∈ o.D :=
  h.plays.down.mem h.member hm

theorem sound : a.purse.Sound := h.ready.sound

theorem ne : a.bill ≠ 0 := h.sound.bill_ne

theorem cost (S) : a.wallet S ∈ o.D := h.mem (a.purse.wallet_le _)

theorem quiet_past (m) (hm : m ≤ a.bill) (b) (hb : b ∈ Set.Iio a.hard) :
    o.ink.seed b m = 0 :=
  h.quiet hm b (ne_of_lt hb)

theorem seed_wallet (θ cm S) :
    focus a.hard (o.ink.seed a.hard (a.wallet S)) (a.run θ cm) =
    (a.slip o θ).seed cm S :=
  (h.seed θ cm (a.purse.wallet_le S)).trans
    ((a.slip o θ).emit_wallet h.sound cm S)

variable [Finite σ] [Finite ρ] [Score.Theory]

theorem g_free {m} (hm : m ≤ a.bill) (r) : Free (Set.Iio a.hard) (o.g r m) :=
  h.plays.past_g (isLowerSet_Iio _) h.member h.quiet_past r hm

theorem d_free {m} (hm : m ≤ a.bill) (r) : Free (Set.Iio a.hard) (o.d r m) :=
  h.plays.past_d (isLowerSet_Iio _) h.member h.quiet_past r hm

end Holds

variable [Fintype I]

/-- Accent, sampled with respect to a family at a mask shift. -/
abbrev Heard (a : Single s t σ) (f : Family t σ β ρ I)
    (cm : K) (m : MI σ) (g : I → GM t.key) : Prop :=
  ∀ x, (a.verse f cm).Accent m x (fun i r => g i (a.play (f.θ i) cm r, x))

namespace Aligned
variable (h : a.Aligned f)
include h

theorem strike (cm l j) (hb : s.batch j = a.l.book) (e i) :
    SoloMode (a.l.label {l}) (((a.choir f).slip i).strike cm l j e) := by
  -- Only the tile time in the strike differs.
  have k := (h.holds i).strike (f.θ i) cm l hb e
  unfold slip at k
  rw [h.ct i] at k
  exact k

theorem pilot (cm i) :
    (f.o i).pilot a.hard (a.run (f.θ i) cm) = a.pilot f.ct cm := by
  rw [← h.ct i]; exact (h.holds i).pilot _ _

variable [Nonempty I]

theorem ready : a.Ready := (h.holds (Classical.arbitrary I)).ready

theorem seed (cm) {m} (hm : m ≤ a.bill) :
    a.Heard f cm m (fun i => (f.o i).ink.seed a.hard m) := by
  intro x
  have e (i) :
      focus a.hard ((f.o i).ink.seed a.hard m) (a.run (f.θ i) cm) =
      a.l.device.emit f.ct cm 0 a.l.drum ((f.o i).fluid (f.θ i)) a.stamp m := by
    rw [← h.ct i]; exact (h.holds i).seed _ _ hm
  change (a.verse f cm).Accent m x (fun i r =>
    focus a.hard ((f.o i).ink.seed a.hard m) (a.run (f.θ i) cm) (r, x))
  simp_rw [e]
  exact (a.verse f cm).emit h.ready.sound h.tuned h.ready.landed
    (fun i => (h.holds i).periodic _) x (fun l j hb e i r => h.strike cm l j hb e i r x) hm

end Aligned

/-! ### Consequences for a single member

Assertions for all aligned families include assertions for a
single occurrence through all shifts, using the family consisting
of one member. In particular we get through-wallet monochrome at
the hard axis. Combined with independence of the earlier clocks,
this makes the projections trivial at proper-wallet degrees.
-/

abbrev Always (a : Single s t σ) (o : Offer t σ β ρ) (m : MI σ) (g : GM t.key) :=
  ∀ θ cm, a.Heard (a.alone o θ) cm m (fun _ => g)

namespace Always
variable {m : MI σ} {g : GM t.key} {S : Finset a.l.Leaves}

omit [Chief]

set_option backward.isDefEq.respectTransparency.types false in
theorem legal (h : a.Always o m g) (hn : ¬ a.purse.Legal m) : g = 0 := by
  funext ⟨θ, x⟩
  have k : g (a.play θ (θ a.mask 0) (θ a.hard), x) = 0 :=
    (h θ (θ a.mask 0) x).legal hn () _
  rwa [play, run_self, Function.update_eq_self] at k

theorem mode (h : a.Always o (a.wallet S) g) (θ) :
    SoloMode (a.l.label S) (focus a.hard g θ) := by
  rw [← a.run_self θ]
  exact fun r x => ((h θ _ x).sings (S := S) rfl).wave () r

theorem shows (h : a.Always o (a.wallet S) g) {θ cm r x} (hn : g (a.play θ cm r, x) ≠ 0) :
    (a.slip o θ).Shows cm S x :=
  not_not.mp fun he => hn (((h θ cm x).sings (S := S) rfl).shows (i := ()) he)

theorem only [FourierTheory] (h : a.Always o (a.wallet S) g) (hs : Proper S)
    (hf : Free (Set.Iio a.hard) g) : Only a.hard g where
  free := hf
  mean_zero := funext fun z =>
    hard_integral (a.l.label_proper hs)
      (f := fun r => focus a.hard g z.1 (r, z.2)) (fun r => h.mode z.1 r z.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem skip (h : a.Always o a.bill g) : Skip a.hard g := by
  intro θ r x
  have e (r) : focus a.hard g θ (r, x) = focus a.hard g θ (0, x) := by
    refine (h.mode θ r x).trans ?_
    rw [a.l.label_full, Label.band_zero, zero_dotProduct, KC.wave_zero, one_smul]
    rfl
  exact (e r).trans ((e (θ a.hard)).symm.trans (by simp [focus]))

end Always

/-! ## Picard induction for a single -/

open Logic

variable [Finite σ]

/-- Wave accent at one Picard stage, for one family.
The invariant for Picard induction is quantified over *all* aligned
families, so that we can use the single-member consequences at each
stage. -/
def Here (a : Single s t σ) (f : Family t σ β ρ I) (r : Round) : Prop :=
  ∀ cm, ∀ ⦃m⦄, m < a.bill → ∀ b, a.Heard f cm m (fun i => (f.o i).y r b m)

omit [Chief] in
theorem initial (a : Single s t σ) (f : Family t σ β ρ I) : a.Here f (some 0) := by
  intro cm m _ b x
  simp only [Session.y_zero]
  exact .zero

def Loop (a : Single s t σ) (β ρ : Type) (r : Round) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] [Nonempty I] {f : Family t σ β ρ I},
    a.Aligned f → a.Here f r

variable [Nonempty I] {r : Round} {m : MI σ}

/-! ### Metric, density, upper -/

namespace Here

variable (p : a.Here f r) (h : a.Aligned f)
include p h

theorem g (cm) (hm : m < a.bill) : a.Heard f cm m (fun i => (f.o i).g r m) := by
  intro x
  have hs := h.ready.sound
  by_cases e : m = 0
  · subst m
    simp only [Session.g_head, (h.holds _).venue]
    exact Verse.Accent.const (v := a.verse f cm) hs (a.l.venue x)
  simp only [Session.g_eq, (h.holds _).bed hm.le e, Pi.add_apply, Finset.sum_apply]
  exact .add .zero (.sum fun b _ => p cm hm b x)

theorem strip (cm) (hm : m ≤ a.bill) :
    a.Heard f cm m (fun i => (f.o i).strip r a.bill m) := by
  rcases hm.eq_or_lt with e|hm
  · subst m
    simp only [Session.strip_self]
    exact fun _ => .zero
  · simp only [Session.strip_ne _ hm.ne]
    exact p.g h cm hm

end Here

abbrev grammar (a : Single s t σ) (f : Family t σ β ρ I) (cm) :=
  (a.verse f cm).grammar (fun i => a.play (f.θ i) cm)

namespace Aligned
variable (h : a.Aligned f)
include h

omit [Finite σ] in
theorem law [RawTheory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory] (cm) :
    Law (a.grammar f cm) :=
  (a.verse f cm).law _ h.ready.snap h.ready.sound

omit [Nonempty I] in
theorem strip_det (r i z) : ((f.o i).strip r a.bill 0 z).det ≠ 0 :=
  (h.holds i).plays.strip_det (h.holds i).ne r z

end Aligned

variable [Finite ρ] [Score.Theory] [RawTheory]

namespace Here

variable (p : a.Here f r) (h : a.Aligned f)
include p h

theorem fits (cm) :
    Fits (Set.Iic a.bill) (strong (fun i => (f.o i).w) (a.grammar f cm))
      (fun i => (f.o i).strip r a.bill) where
  ok hm j k := by
    refine ⟨((a.verse f cm).ok_iff _).mpr (p.strip h cm hm) j k, fun i => ?_⟩
    have u := h.holds i
    have w := u.plays.strip_wide u.ne (u.mem hm) r
    exact RawTheory.uniform_matrix.mp w j k

  det := by
    simp only [Session.strip_head _ h.ready.sound.bill_ne]
    refine ⟨?_, fun i => (h.holds i).plays.det_wide⟩
    simp only [(h.holds _).venue]
    exact fun x => Verse.Accent.const (v := a.verse f cm) h.ready.sound (a.l.venue x).det⁻¹
  vol := by
    simp only [Session.strip_head _ h.ready.sound.bill_ne]
    refine ⟨?_, fun i => (h.holds i).plays.vol_wide⟩
    simp only [(h.holds _).venue]
    exact fun x => Verse.Accent.const (v := a.verse f cm) h.ready.sound
      (KC.sqrt (-(a.l.venue x).det))

end Here

variable [ArcTheory] [SpotTheory] [Stave.ShadeTheory]

namespace Here
variable (p : a.Here f r) (h : a.Aligned f)
include p h

theorem dens_strip (cm) (hm : m ≤ a.bill) :
    a.Heard f cm m (fun i => dens (f.o i).Λ ((f.o i).strip r a.bill) m) := by
  simp only [(h.holds _).lambda]
  exact ((a.verse f cm).ok_iff _).mp
    ((h.law cm).dens (MI.down_le a.bill) (p.fits h cm) (h.strip_det r) _ hm)

theorem upper_strip (cm) (hm : m ≤ a.bill) :
    a.Heard f cm m (fun i => upper ((f.o i).strip r a.bill) m) :=
  ((a.verse f cm).ok_iff _).mp
    ((h.law cm).upper (MI.down_le a.bill) (p.fits h cm) (h.strip_det r) hm)

theorem d (cm) (hm : m < a.bill) : a.Heard f cm m (fun i => (f.o i).d r m) := by
  simp only [← Session.dens_strip_lt _ hm]
  exact p.dens_strip h cm hm.le

end Here

/-! ### All shifts -/

namespace Loop
variable (p : a.Loop β ρ r) (h : a.Holds o)
include p h

section
omit [Finite ρ] [Score.Theory] [RawTheory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory]

omit [Finite σ] p in
-- (seed accent at an occurrence)
theorem seed (hm : m ≤ a.bill) : a.Always o m (o.ink.seed a.hard m) :=
  fun θ cm => (h.aligned θ).seed cm hm

theorem y (hm : m < a.bill) (b) : a.Always o m (o.y r b m) :=
  fun θ cm => p (h.aligned θ) cm hm b

theorem g (hm : m < a.bill) : a.Always o m (o.g r m) :=
  fun θ cm => (p (h.aligned θ)).g (h.aligned θ) cm hm

theorem strip (hm : m ≤ a.bill) : a.Always o m (o.strip r a.bill m) :=
  fun θ cm => (p (h.aligned θ)).strip (h.aligned θ) cm hm

end

theorem d (hm : m < a.bill) : a.Always o m (o.d r m) :=
  fun θ cm => (p (h.aligned θ)).d (h.aligned θ) cm hm

theorem dens_strip (hm : m ≤ a.bill) : a.Always o m (dens o.Λ (o.strip r a.bill) m) :=
  fun θ cm => (p (h.aligned θ)).dens_strip (h.aligned θ) cm hm

theorem upper_strip (hm : m ≤ a.bill) : a.Always o m (upper (o.strip r a.bill) m) :=
  fun θ cm => (p (h.aligned θ)).upper_strip (h.aligned θ) cm hm

theorem next_illegal (hm : m < a.bill) (hn : ¬ a.purse.Legal m) (b) :
    o.y r.next b m = 0 := by
  refine h.plays.next_zero (h.mem hm.le) ?_ ((p.y h hm b).legal hn) ?_
  · by_cases hb : b = a.hard
    · subst b; exact (seed h hm.le).legal hn
    · exact h.quiet hm.le b hb
  · rw [(p.d h hm).legal hn, proj_zero]

variable [FourierTheory] {S : Finset a.l.Leaves} (hs : Proper S)
include hs

section
omit [RawTheory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory]

theorem g_only : Only a.hard (o.g r (a.wallet S)) :=
  (p.g h (h.sound.wallet_lt hs.2)).only hs (h.g_free (a.purse.wallet_le _) r)

theorem y_hard : o.y r a.hard (a.wallet S) = o.g r (a.wallet S) :=
  (h.plays.proj_g (h.cost S) r a.hard).symm.trans (p.g_only h hs).proj_eq

end

theorem d_only : Only a.hard (o.d r (a.wallet S)) :=
  (p.d h (h.sound.wallet_lt hs.2)).only hs (h.d_free (a.purse.wallet_le _) r)

theorem next_quiet {b} (hb : b ≠ a.hard) : o.y r.next b (a.wallet S) = 0 :=
  h.plays.next_zero (h.cost S) (h.quiet (a.purse.wallet_le _) b hb)
    ((h.plays.proj_g (h.cost S) r b).symm.trans ((p.g_only h hs).proj_eq_zero hb))
    ((p.d_only h hs).proj_eq_zero hb)

end Loop

/-! ### Preservation by the update -/

variable [FourierTheory]

namespace Loop

variable (p : a.Loop β ρ r)
include p

section
variable (h : a.Aligned f)
include h

private theorem step_hard {S} (hs : Proper S) (cm x) :
    (a.choir f).Sings cm S x (fun i z =>
      (f.o i).y r.next a.hard (a.wallet S) (a.play (f.θ i) cm z, x)) := by
  let m := a.wallet S
  let q (i) := a.run (f.θ i) cm
  let k := a.pilot f.ct cm
  let Y (i : I) : MP (Fin 23) := focus a.hard ((f.o i).y r a.hard m) (q i)
  let F (i : I) : MP (Fin 23) := focus a.hard ((f.o i).d r m) (q i)
  let u (i : I) : MP (Fin 23) := focus a.hard ((f.o i).ink.seed a.hard m) (q i)
  have hsY (i) : k.zone.saneY (Y i) := by
    unfold k
    rw [← h.pilot cm i]
    exact (h.holds i).plays.saneY ((h.holds i).cost S) r a.hard _
  have heF (i) : proj a.hard ((f.o i).d r m) = (f.o i).d r m :=
    (p.d_only (h.holds i) hs).proj_eq
  have hsF (i) : k.zone.saneF (F i) := by
    unfold k F
    rw [← h.pilot cm i, ← heF i]
    exact (h.holds i).plays.saneF ((h.holds i).cost S) r a.hard _
  have he (i) : focus a.hard ((f.o i).y r.next a.hard m) (q i) =
      u i + k.ops.C (Y i) - k.ops.T (F i) := by
    have hm : m ∈ (f.o i).D := (h.holds i).cost S
    dsimp only [k]
    rw [(h.holds i).plays.focus hm, ← h.pilot cm i, heF]
    rfl
  have hm : m < a.bill := h.ready.sound.wallet_lt hs.2
  have hu : (a.choir f).Sings cm S x (fun i z => u i (z, x)) :=
    (h.seed cm hm.le x).sings (S := S) rfl
  have hY (x) : (a.choir f).Sings cm S x (fun i z => Y i (z, x)) :=
    (p h cm hm a.hard x).sings (S := S) rfl
  have hF (x) : (a.choir f).Sings cm S x (fun i z => F i (z, x)) :=
    ((p h).d h cm hm x).sings (S := S) rfl
  let i := Classical.arbitrary I
  have ok : k.OK (f.o i).Λ (f.o i).w (f.o i).H.gain := by
    unfold k
    rw [← h.pilot cm i]
    exact (h.holds i).plays.pilot_ok _ _
  have hr : (a.choir f).base.snap.Ready (a.choir f).base.k := h.ready.snap
  change (a.choir f).Sings cm S x
    (fun i z => focus a.hard ((f.o i).y r.next a.hard m) (q i) (z, x))
  simp only [he]
  exact (hu.add (Choir.sings_C hr hY ok hsY (h.ready.C _ _) x)).sub
    (Choir.sings_T hr hF ok hsF (h.ready.T _ _) x)

private theorem step_here : a.Here f r.next := by
  intro cm m hm b x
  by_cases hz : m = 0
  · simp only [hz, Session.y_head]
    exact .zero
  constructor
  · intro hn i z
    dsimp only
    rw [p.next_illegal (h.holds i) hm hn]
    rfl
  · intro S e
    change m = a.wallet S at e
    subst m
    have hs : Proper S := ⟨h.ready.sound.wallet_ne.mp hz, fun e => hm.ne (congrArg _ e)⟩
    by_cases hb : b = a.hard
    · subst b
      exact p.step_hard h hs cm x
    · simp only [p.next_quiet (h.holds _) hs hb]
      exact .zero

end

theorem step : a.Loop β ρ r.next :=
  @fun _ _ _ _ h => p.step_here h

end Loop

/-- Preservation of accent by the vacuum solve. -/
theorem loop (a : Single s t σ) (r) : a.Loop β ρ r := by
  have p (k) : a.Loop β ρ (some k) := by
    induction k with
    | zero => exact @fun _ _ _ _ _ => a.initial _
    | succ _ ih => exact ih.step
  cases r with
  | some k => exact p k
  | none =>
    intro I _ _ f h cm m hm b x
    refine Verse.Accent.lim (fun k => p k h cm hm b x) ?_
    intro i z
    have u := h.holds i
    exact (u.plays.y_limit (u.mem hm.le) b).limZ.apply _

/-! ## Extracting coupons -/

abbrev sheet (a : Single s t σ) (o : Offer t σ β ρ) :=
  o.strip none a.bill

abbrev inked (a : Single s t σ) (o : Offer t σ β ρ) :=
  dens o.Λ (a.sheet o)

/-- The coupon associated with an offer. -/
def coupon (a : Single s t σ) (o : Offer t σ β ρ)
    (θ : Clocks t.key) : Coupon (a.slip o θ) where
  y cm S := freeze (a.sheet o (a.wallet S)) (a.play θ cm 0)

namespace Holds
variable (h : a.Holds o)
include h

theorem records (θ cm) :
    (a.coupon o θ).Records a.stamp cm (a.play θ cm 0) (a.sheet o) where
  injective := h.sound
  legal {m} hm hn := by
    have he : a.sheet o m = 0 := ((a.loop none).strip h hm).legal hn
    rw [he]; rfl
  eq _ := rfl
  venue := by
    unfold sheet; rw [Session.strip_head _ h.ne, h.venue]; rfl
  det x := by
    change (a.l.venue x).det ≠ 0
    rw [← h.venue]
    exact (h.plays.bg x).det_ne

theorem F (θ cm S) : (a.coupon o θ).F cm S =
    freeze (a.inked o (a.wallet S)) (a.play θ cm 0) := by
  unfold inked; rw [h.lambda]; exact ((h.records θ cm).F S).symm

theorem YMode (θ cm S) : (a.coupon o θ).YMode cm S =
    focus a.hard (a.sheet o (a.wallet S)) (a.run θ cm) := by
  have k := (a.loop none).strip h (a.purse.wallet_le S)
  exact funext fun z => (k.mode _ _ _).symm

theorem FMode (θ cm S) : (a.coupon o θ).FMode cm S =
    focus a.hard (a.inked o (a.wallet S)) (a.run θ cm) := by
  unfold Coupon.FMode
  rw [h.F]
  have k := (a.loop none).dens_strip h (a.purse.wallet_le S)
  exact funext fun z => (k.mode _ _ _).symm

section
variable (θ : Clocks t.key) (cm : K) {S : Finset a.l.Leaves}

theorem Y_proper (hs : Proper S) : (a.coupon o θ).YMode cm S =
    focus a.hard (o.score.wave o.ink a.hard (a.wallet S)) (a.run θ cm) := by
  have he : a.sheet o (a.wallet S) = o.score.wave o.ink a.hard (a.wallet S) :=
    (o.strip_ne (h.sound.wallet_lt hs.2).ne _).trans ((a.loop none).y_hard h hs).symm
  exact (h.YMode θ cm S).trans (congrArg (fun g => focus a.hard g (a.run θ cm)) he)

theorem F_proper (hs : Proper S) : (a.coupon o θ).FMode cm S =
    focus a.hard (proj a.hard (o.score.dens o.ink (a.wallet S))) (a.run θ cm) := by
  have he : a.inked o (a.wallet S) = proj a.hard (o.score.dens o.ink (a.wallet S)) :=
    (o.dens_strip_lt (h.sound.wallet_lt hs.2) _).trans
      ((a.loop none).d_only h hs).proj_eq.symm
  exact (h.FMode θ cm S).trans (congrArg (fun g => focus a.hard g (a.run θ cm)) he)

theorem fp (hs : Proper S) :
    let l := a.slip o θ
    let p := l.pilot cm
    let y := (a.coupon o θ).YMode cm S
    let b := (a.coupon o θ).FMode cm S
    p.zone.saneY y ∧ p.zone.saneF b ∧ p.strict b ∧
      y = l.seed cm S + p.ops.C y - p.ops.T b := by
  have ep : (a.slip o θ).pilot cm = o.pilot a.hard (a.run θ cm) := (h.pilot θ cm).symm
  dsimp only
  rw [ep, h.Y_proper θ cm hs, h.F_proper θ cm hs, ← h.seed_wallet]
  obtain ⟨hy, hb, e⟩ := h.plays.correct.focus (h.cost S) o.b a.hard (a.run θ cm)
  exact ⟨hy, hb, h.plays.correct.strict (h.cost S) o.b a.hard _, e⟩

theorem y_shows {x} (hne : (a.coupon o θ).y cm S x ≠ 0) :
    (a.slip o θ).Shows cm S x :=
  ((a.loop none).strip h (a.purse.wallet_le S)).shows (r := 0) hne

theorem F_shows {x} (hne : (a.coupon o θ).F cm S x ≠ 0) :
    (a.slip o θ).Shows cm S x := by
  rw [h.F] at hne
  exact ((a.loop none).dens_strip h (a.purse.wallet_le S)).shows (r := 0) hne

end

/-! ### Reaction -/

theorem inked_free : Free (Set.Iio a.mask) (a.inked o a.bill) := by
  have hp : Free (Set.Iio a.hard) (a.inked o a.bill) :=
    dens_free _ fun _ hm => o.strip_free (h.g_free hm _) _
  have he : Set.Iio a.mask = Set.Iic a.hard := a.seat.hard_mask.symm
  rw [he]
  intro b hb
  rcases (show b ≤ a.hard from hb).eq_or_lt with rfl|hb
  · exact ((a.loop none).dens_strip h le_rfl).skip
  · exact hp b hb

theorem reaction :
    o.score.reaction o.ink (Set.Iio a.tile) a.bill = mean a.mask (a.inked o a.bill) := by
  have he : Set.Iio a.tile = Set.Iic a.mask := a.seat.mask_tile.symm
  rw [h.plays.reaction h.member h.ne, he, before_Iic]
  exact congrArg (mean a.mask) h.inked_free.before_eq

theorem vac_eq (θ) :
    (a.coupon o θ).vac =
      freeze (o.score.reaction o.ink (Set.Iio a.tile) a.bill) θ := by
  rw [h.reaction]
  have e : (fun z : Clock (Fin 1) × K4 => (a.coupon o θ).F (z.1 0) Finset.univ z.2)
      = focus a.mask (a.inked o a.bill) θ := by
    funext ⟨z, x⟩
    rw [h.F]
    have he := h.inked_free a.hard a.seat.hard_lt_mask (a.run θ (z 0)) 0 x
    refine he.trans ?_
    rw [run_eq]; rfl
  rw [Coupon.vac, e]
  rfl

end Holds

/-! ### Linearity -/

namespace Aligned
variable (h : a.Aligned f)
include h

theorem chord_F (cm x) :
    ∑ i, f.weight i • (a.coupon (f.o i) (f.θ i)).F cm Finset.univ x = 0 := by
  simp only [(h.holds _).F]
  have u := (a.loop none h).dens_strip h cm (le_refl _) x
  exact (u.sings (S := Finset.univ) rfl).chord (Finset.mem_univ _) 0

theorem chord_vac : ∑ i, f.weight i • (a.coupon (f.o i) (f.θ i)).vac = 0 := by
  have e (c : KC) (v : MP (Fin 1)) : c • Clock.mean v = Clock.mean (c • v) :=
    funext fun x => map_integralZ unitZ (fun t => v (t, x)) (c • LinearMap.id)
  unfold Coupon.vac
  simp only [e, ← Clock.mean_sum]
  refine (congrArg Clock.mean ?_).trans Clock.mean_zero
  funext z
  rw [Finset.sum_apply]
  exact h.chord_F (z.1 0) z.2

theorem linear : ∑ i, f.weight i • freeze
    ((f.o i).score.reaction (f.o i).ink (Set.Iio a.tile) a.bill) (f.θ i) = 0 := by
  simpa only [(h.holds _).vac_eq] using h.chord_vac

end Aligned
end Single
end

/-!
## Peel sealing for a single

Finishing the vacuum coupon in an isolated single. We interact with
the insertion bonus **at the pen page**, not necessarily at the
fastest grammar. In particular, this will also work for a single at
an early packet when there are other, still faster packets.

We only need free-prefix and monochrome assertions in one scenario
at a time, whereas the insertion grammar can span many scenarios at
once. So, for instance, instead of asserting hard-only grammar
membership of a proper-wallet field directly, we can send it through
the hard projection (which leaves it unchanged in the scenario in
question).
-/

open ZoomCalc DSL Logic Clocks

variable [Zoom] {t : Tune} {σ β ρ : Type}

namespace Session

variable (o : Session t σ β ρ)

/-- Member at fastest grammar here (the grade is immaterial). -/
def Entry (f : Scalar t.key) : Prop :=
  ∃ m ∈ o.D, ∃ F, (o.G ∅).sliced m F ∧ F o.b = f

def Entries (f : GM t.key) : Prop :=
  ∀ i j, o.Entry (fun z => f z i j)

variable {o}

theorem entries {m} (hm : m ∈ o.D) {f}
    (hf : OK (o.G ∅).sliced m f) :
    o.Entries (f o.b) :=
  fun i j => ⟨m, hm, _, hf i j, rfl⟩

namespace Plays
variable [Finite σ] [Finite ρ] [Score.Theory]
variable (h : o.Plays)
include h

theorem lower {f} (he : o.Entry f) {s} (hs : IsLowerSet s)
    (hf : Free (t.cut s) f) :
    ∃ m ∈ o.D, ∃ F, o.G s m F ∧ F.slice o.b = f := by
  obtain ⟨m, hm, F, hF, rfl⟩ := he
  have l := h.guided.link isLowerSet_empty hs (Set.empty_subset _)
  exact ⟨m, hm, _, l.sliced_lower hm hF, hf.before_eq⟩

theorem lower_only {f} (he : o.Entry f) {a}
    (hf : Only a f) {s} (hs : IsLowerSet s) (ha : t.cut s ⊆ Set.Iio a) :
    ∃ m ∈ o.D, ∃ F, o.G s m F ∧ (∀ b, Only a (F b)) ∧ F.slice o.b = f := by
  obtain ⟨m, hm, F, hF, rfl⟩ := he
  have l := h.guided.link isLowerSet_empty hs (Set.empty_subset _)
  have hi := h.master.proj hm hF a
  have ho (b) : Only a (Sheet.gather (fun i => proj a (F i)) b) := by
    rw [Sheet.gather_proj]; exact only_proj ..
  exact ⟨m, hm, _, l.of_free hm hi (fun b => (ho b).free.mono ha), ho, hf.proj_eq⟩

theorem entry_proj {f} (he : o.Entry f) (a) : o.Entry (proj a f) := by
  obtain ⟨m, hm, F, hF, rfl⟩ := he
  exact ⟨m, hm, _, h.master.proj hm hF a, rfl⟩

theorem strip_entries {n m} (hn : n ≠ 0) (hm : m ∈ o.D) (r) :
    o.Entries (o.strip r n m) :=
  entries hm ((h.fits_excise hn r).ok hm)

theorem dens_entries [RawTheory] {n m} (hn : n ≠ 0) (hm : m ∈ o.D) (r) :
    o.Entries (dens o.Λ (o.strip r n) m) :=
  entries hm (h.master.ok_dens _ h.works.lambda (h.fits_excise hn r) hm)

end Plays
end Session

open Pen

namespace Single

variable {s : Staff} (a : Single s t σ)

def listen (f : Scalar t.key) (θ : Clocks t.key) (h : Label) (cm : K) : K4 → KC :=
  Clock.mode (focus a.hard f (a.run θ cm)) h.band

def Pulse (f : Scalar t.key) : Prop :=
  ∀ θ x, PeriodicZ (fun cm => f (a.run θ cm, x))

/-- Badge for grammar entries at a single. -/
structure Badge (o : Offer t σ β ρ) : Prop where
  hard {f} : o.Entry f → Only a.hard f → ∀ θ h,
    a.l.snap.HReads a.l.k (a.ct θ) h (a.listen f θ h)
  hardP {f} : o.Entry f → Only a.hard f → a.Pulse f
  maskP {f} : o.Entry f → Only a.mask f → a.Pulse f

/-- When untiled. -/
def Calm (o : Offer t σ β ρ) : Prop :=
  ∀ ⦃f⦄, o.Entry f → Free (Set.Iio a.hard) f → Skip a.tile f

theorem play_eq (θ cm r) :
    a.play θ cm r = a.run (Function.update θ a.hard r) cm :=
  Function.update_comm a.seat.hard_lt_mask.ne' ..

variable {a} {o : Offer t σ β ρ}

namespace Pulse
variable {f g : Scalar t.key}

theorem add (hf : a.Pulse f) (hg : a.Pulse g) : a.Pulse (f+g) :=
  fun θ x t z hz => congrArg₂ (·+·) (hf θ x t z hz) (hg θ x t z hz)

theorem skip (hf : Skip a.mask f) : a.Pulse f :=
  fun θ x _ _ _ => (hf θ _ x).trans (hf θ _ x).symm

theorem play (hf : a.Pulse f) (θ r x) :
    PeriodicZ (fun cm => f (a.play θ cm r, x)) := by
  simp only [play_eq]; exact hf _ _

end Pulse

theorem Badge.period [Finite σ] [Finite ρ] [Score.Theory]
    (h : a.Badge o) (p : o.Plays) {f} (he : o.Entry f)
    (hf : Free (Set.Iio a.hard) f) :
    a.Pulse f := by
  have eq : Set.Iic a.hard = Set.Iio a.mask := a.seat.hard_mask
  have e : f = proj a.hard f + (proj a.mask f + before (Set.Iic a.mask) f) := by
    rw [proj_eq, proj_eq, eq, sub_add_cancel, sub_add_cancel, hf.before_eq]
  rw [e]
  exact (h.hardP (p.entry_proj he _) (only_proj ..)).add
    ((h.maskP (p.entry_proj he _) (only_proj ..)).add (.skip (free_before _ _ _ (le_refl a.mask))))

section
variable (a) (θ : Clocks t.key) {w : ℝ}

theorem play_high (r) {cm cm'} (h : High w (cm'-cm)) :
    High w (a.play θ cm' r - a.play θ cm r) := by
  rw [play_eq, play_eq]
  refine high_pi_iff.mpr fun i => ?_
  rw [Pi.sub_apply]
  by_cases e : i = a.mask
  · subst i; rw [run_mask, run_mask]; exact high_pi_iff.mpr fun _ => h
  · rw [run, run, Function.update_of_ne e, Function.update_of_ne e, sub_self]
    exact .zero

theorem play_wide {X R : Type} [Arcs X] [Reps X R] [Sub X] [Prices X]
    (r) {c : X → K} (hc : UniformZ w c) :
    UniformZ w (fun x => a.play θ (c x) r) := by
  simp only [play_eq]
  refine UniformZ.pi fun i => ?_
  by_cases e : i = a.mask
  · subst i; simp only [run_mask]; exact UniformZ.pi fun _ => hc
  · simp only [run, Function.update_of_ne e]; exact .const _

theorem sample_wide {f : GM t.key} (hf : UniformZ w f) :
    UniformZ w (fun z : K × K4 => f (a.play θ z.1 0, z.2)) :=
  hf.comp ((a.play_wide θ 0 (.fst .id)).pair (.snd .id))
    (fun _ _ he => (a.play_high θ 0 (High.fst he)).pair (High.snd he))

end

/-! ### A criterion for sealing -/

theorem hard_coeff [FourierTheory] {f : Hard → KC} {h : Label}
    (hf : ∀ r, f r = KC.wave (h.band ⬝ᵥ r) • f 0) :
    fourierCoeffZ f h.band = f 0 := by
  have e : f = fun r => waveZ h.band r • f 0 := funext fun r => by
    simp only [waveZ, pairZ_pi, pairZ_k]; exact hf r
  nth_rw 1 [e]
  rw [fourierCoeffZ_waveZ_smul _ h.whole_band h.whole_band, ite_eq_left rfl]

theorem Always.listen [FourierTheory] {S} {g}
    (h : a.Always o (a.wallet S) g) (θ cm x i j) :
    a.listen (fun z => g z i j) θ (a.l.label S) cm x =
      g (a.play θ cm 0, x) i j :=
  hard_coeff (f := fun r => g (a.play θ cm r, x) i j) (fun r =>
    congrArg (fun m : KM => m i j) (h.mode (a.run θ cm) r x))

/-- Data extracted from a wallet coefficient. -/
structure Record (a : Single s t σ) (o : Offer t σ β ρ)
    (S : Finset a.l.Leaves) (g : GM t.key) : Prop where
  accent : a.Always o (a.wallet S) g
  free : Free (Set.Iio a.hard) g
  entries : o.Entries g
  wide : UniformZ o.w g
  bounded : ∃ p : ℝ, Price p g
  symm : Mirror g

theorem free_entry {u : Set t.Note} {g : GM t.key} (hf : Free u g)
    (i j) : Free u (fun z => g z i j) :=
  fun a ha θ r x => congrArg (fun m : KM => m i j) (hf a ha θ r x)

theorem Badge.sealed [Finite σ] [Finite ρ] [Score.Theory] [FourierTheory]
    (h : a.Badge o) (p : o.Plays)
    {g : Finset a.l.Leaves → GM t.key} (hg : ∀ S, a.Record o S (g S)) (θ) :
    Coupon.Sealed (a.slip o θ)
      (fun cm S => freeze (g S) (a.play θ cm 0)) where
  uniform S := ⟨_, a.sample_wide θ (hg S).wide⟩
  bounded S := (hg S).bounded.imp fun _ hb _ => hb _
  symm _ S _ := (hg S).symm _
  shows {_ S _} hn := (hg S).accent.shows hn
  periodic S cm z hz := by
    funext x
    ext i j : 1
    exact (h.period p ((hg S).entries i j)
      (free_entry (hg S).free i j)).play θ 0 x cm z hz
  peel {S} e l hs ht i j := by
    have ho := only_matrix.mp ((hg S).accent.only hs (hg S).free) i j
    have r := h.hard ((hg S).entries i j) ho θ (a.l.label S)
    have eq : a.listen (fun z => g S z i j) θ (a.l.label S) =
        fun cm x => g S (a.play θ cm 0, x) i j :=
      funext fun _ => funext fun _ => (hg S).accent.listen ..
    rw [eq] at r
    exact r.peel e l ht

end Single

variable [Finite σ] [Finite ρ] [Score.Theory]

namespace Session.Plays
variable {o : Session t σ β ρ} (h : o.Plays)
include h

variable [RawTheory] [Logic.Theory] {n m : MI σ}

theorem strip_lit (hn : n ≠ 0) (hm : m ∈ o.D) :
    ∃ t : Tariff σ, m ∈ t.D ∧ t.Modest o.w ∧ Lit t o.w (o.strip none n) := by
  obtain ⟨t, ht, hf⟩ := h.ready.exists_funds hm
  have p := hf o.b
  refine ⟨t, ht, p.valid.modest, fun hi => h.strip_wide hn (p.sub hi) _, ?_, ?_⟩
  · rw [strip_head _ hn]
    exact fun _ => h.bg _
  · intro i hi hi0
    by_cases e : i = n
    · rw [e, strip_self]
      exact .zero
    · rw [o.strip_ne e]
      exact (h.ready.fabric_lit p).paid hi hi0

theorem strip_bound (hn : n ≠ 0) (hm : m ∈ o.D) :
    ∃ p : ℝ, Price p (o.strip none n m) :=
  let ⟨_, hm, r, l⟩ := h.strip_lit hn hm
  ⟨_, ((l.refl (d := 0)).pairSeries r.width hm).left⟩

theorem upper_bound (hn : n ≠ 0) (hm : m ∈ o.D) :
    ∃ p : ℝ, Price p (upper (o.strip none n) m) :=
  let ⟨_, hm, r, l⟩ := h.strip_lit hn hm
  ⟨_, ((l.refl (d := 0)).upper r hm).left⟩

theorem dens_bound [ArcTheory] (hn : n ≠ 0) (hm : m ∈ o.D) :
    ∃ p : ℝ, Price p (dens o.Λ (o.strip none n) m) :=
  let ⟨_, hm, r, l⟩ := h.strip_lit hn hm
  ⟨_, ((l.refl (d := 0)).dens r (h.works.lambda_price o.b) hm).left⟩

end Session.Plays

namespace Single.Holds

variable [Chief] {s : Staff} {a : Single s t σ} {o : Offer t σ β ρ}
  {m : MI σ} (h : a.Holds o)
include h

theorem sheet_symm (hm : m ≤ a.bill) : Mirror (a.sheet o m) := by
  unfold sheet
  by_cases e : m = a.bill
  · rw [e, Session.strip_self]; exact .zero
  rw [o.strip_ne e]
  by_cases hz : m = 0
  · rw [hz, Session.g_head]
    exact fun _ => (h.plays.bg _).symmetric
  rw [Session.g_eq, h.bed hm hz]
  exact .add (.zero) (.sum fun _ _ => h.plays.correct.wave_symm (h.mem hm) o.b _)

theorem sheet_free (hm : m ≤ a.bill) : Free (Set.Iio a.hard) (a.sheet o m) :=
  o.strip_free (h.g_free hm none) _

variable [RawTheory]

theorem inked_wide (hm : m ≤ a.bill) : UniformZ o.w (a.inked o m) :=
  h.plays.dens_strip_wide h.ne (h.mem hm) _

theorem inked_entries (hm : m ≤ a.bill) : o.Entries (a.inked o m) :=
  h.plays.dens_entries h.ne (h.mem hm) _

theorem sheet_wide (hm : m ≤ a.bill) : UniformZ o.w (a.sheet o m) :=
  h.plays.strip_wide h.ne (h.mem hm) _

variable [ArcTheory]

theorem inked_symm (hm : m ≤ a.bill) : Mirror (a.inked o m) :=
  dens_symm (fun _ hi => h.sheet_symm (hi.trans hm))
    (fun _ hi => h.sheet_wide (hi.trans hm)) _

variable [Logic.Theory] [FourierTheory] [SpotTheory] [Stave.ShadeTheory]

theorem sheet_record (S) : a.Record o S (a.sheet o (a.wallet S)) :=
  let w := a.purse.wallet_le S
  { accent := (a.loop none).strip h w
    free := h.sheet_free w
    entries := h.plays.strip_entries h.ne (h.cost S) _
    wide := h.sheet_wide w
    bounded := h.plays.strip_bound h.ne (h.cost S)
    symm := h.sheet_symm w }

theorem inked_record (S) : a.Record o S (a.inked o (a.wallet S)) :=
  let w := a.purse.wallet_le S
  { accent := (a.loop none).dens_strip h w
    free := dens_free _ fun _ hi => h.sheet_free (hi.trans w)
    entries := h.inked_entries w
    wide := h.inked_wide w
    bounded := h.plays.dens_bound h.ne (h.cost S)
    symm := h.inked_symm w }

theorem good (badge : a.Badge o)
    (tests : arity a.l.solo ≤ a.l.snap.mill.tests)
    (accepts : a.l.snap.Accepts a.l.k a.l.venue) (θ) :
    (a.coupon o θ).Good where
  ready := h.ready.snap
  tests := tests
  background := by
    change ∃ w, 0 < w ∧ UniformZ w a.l.venue ∧ ∀ x, Background w (a.l.venue x)
    have g := h.plays.g_wide h.plays.down.zero none
    rw [Session.g_head] at g
    rw [← h.venue]
    exact ⟨_, h.plays.ok.w_pos, g.freeze 0, h.plays.bg⟩
  accepts := accepts
  empty cm := by
    change freeze (o.strip none a.bill (a.purse.wallet ∅)) _ = a.l.venue
    rw [Purse.wallet_empty, Session.strip_head _ h.ne, h.venue]
    rfl
  full cm := by
    change freeze (o.strip none a.bill a.bill) _ = 0
    rw [Session.strip_self]; rfl
  y := badge.sealed h.plays h.sheet_record θ
  F := by
    rw [funext fun cm => funext (h.F θ cm)]
    exact badge.sealed h.plays h.inked_record θ
  saneY cm _ hs := (h.fp θ cm hs).1
  saneF cm _ hs := (h.fp θ cm hs).2.1
  strict cm _ hs := (h.fp θ cm hs).2.2.1
  fp cm _ hs := (h.fp θ cm hs).2.2.2

omit [ArcTheory] [Logic.Theory] [FourierTheory] [SpotTheory] [Stave.ShadeTheory] in
theorem calm (c : a.Calm o) :
    Skip a.tile (o.score.reaction o.ink (Set.Iio a.tile) a.bill) := by
  have fr : Free (Set.Iio a.hard) (a.inked o a.bill) :=
    dens_free _ fun _ hm => h.sheet_free hm
  have sk : Skip a.tile (a.inked o a.bill) := by
    intro θ r x
    ext i j : 1
    exact c (h.inked_entries le_rfl i j) (free_entry fr i j) θ r x
  rw [h.plays.reaction h.member h.ne]
  exact sk.before _

end Single.Holds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.VM
