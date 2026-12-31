module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Divergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Halo certification

We prove `HaloTheory` including comparison and recovery credentials.
See also `mobile_of` for the year-frame motion principle.

## Optical play

We use events from the crew and
the service guarantee from the crown. Run a sharp event to play
through thin grades on a given tape; a broad event without
tape through full grades.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Cabinet

open ZoomCalc
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable [Pen.Press] [Pen.Chief]

variable {b : Cabinet}
variable {σ β ρ : Type} [Finite σ] [Finite ρ]

theorem Optical.snap_ready [CrewTheory] [Crown.Theory] (h : b.Open) (a : Sky) {l}
    (hl : l ∈ b.cells) : (b.snap a l).Ready (b.y.key l) := by
  obtain ⟨_, ha⟩ := h.event (b.fit_solo Empty a)
  let i := b.leaf l hl
  have k := ha.license.approved.ready i ((), 0)
  change ((b.scene.stage ((), a)).snap (i.year b.m).menu l).Ready ((i.year b.m).key l) at k
  rwa [b.year_leaf] at k

namespace Event

/-- Through-validation. -/
structure Show (e : b.Event σ β ρ) (G : e.agency.Root) (pages : e.agency.board.Stack) :
    Prop extends e.Admit G where
  built : (e.user G).Built 0 pages

theorem show_of_admit [Crown.Theory] {e : b.Event σ β ρ}
    (license : ∃ G, e.Admit G) : ∃ G pages, e.Show G pages := by
  obtain ⟨G, ha⟩ := license
  obtain ⟨_, hi⟩ := ha.booking.build ha.license e.agency.allows_zero
  exact ⟨_, _, ha, hi⟩

theorem show_exists [CrewTheory] [Crown.Theory] (h : b.Open)
    {e : b.Event σ β ρ} (fit : e.Fit) : ∃ G pages, e.Show G pages :=
  show_of_admit (h.event fit)

namespace Show

open Lucid

variable {e : b.Event σ β ρ} {G : e.agency.Root} {pages : e.agency.board.Stack}
variable (k : e.Show G pages)
variable {r : b.studio.Scene σ β ρ}
include k

omit [Finite ρ] in
theorem played (hr : e.Script r) :
    e.agency.hall.Played (e.lines G) (e.agency.board.cuts pages) (b.colors r) := by
  have hi := k.built
  rw [← Script.ink hr G]
  exact hi.played (k.play hr)

variable [Score.Theory]

private theorem start (hr : e.Script r) :
    (e.agency.hall.opt (e.agency.board.cuts pages Set.univ)).Start (b.colors r).q
      (fun i => (b.score (r i).sky).ham (b.color (r i)) Set.univ) := by
  have x := (k.played hr).correct.ham isLowerSet_univ isLowerSet_univ (Set.subset_univ _)
  simp only [k.score hr] at x
  exact x

theorem head (hr : e.Script r) (i) :
    Set.EqOn (b.look.ham (r i) 0) (Score.Q (b.venue (r i).sky)) (rim b.y) := by
  rw [← show (r i).g 0 = b.venue _ from hr.fine.head i]
  exact fun z hz => (k.start hr).lead i (x := (0, z)) hz

/-- Terminal grammar on the ground. This is a *joint* color
conclusion for a scene of takes. -/
theorem color [HullTheory] (hr : e.Script r) {d} (hd : d ∈ e.degrees) :
    b.look.Color b.y e.sky (G ⊤ d) (fun i => b.look.ham (r i) d) := by
  simp only [ham_eq]
  refine View.Color.of_tint ((k.start hr).ok d hd) 0 (fun _ => id) ?_
  intro f hf
  have hi := k.built
  have ht := (hi.stack.valid isLowerSet_univ).read_top hd hf
  rw [hi.last] at ht
  obtain ⟨g, hg, rfl⟩ := ht
  exact hg

end Show
end Event

/-! ## Qualitative and width consequences -/

namespace Optical

variable [CrewTheory] (h : b.Open)
include h

theorem backdrop : ∀ f ∈ b.back, Avg.Well (b.y.x * c 72) (Avg.over (rim b.y))
    (Function.uncurry f) := by
  intro f hf
  obtain ⟨⟨_, hu⟩, hh⟩ := h.backdrop
  exact ⟨(hu f hf).lifts.mono (Set.subset_univ _), fun _ => hh f hf _ _⟩

variable [Score.Theory] [Crown.Theory]

theorem head {t : b.studio.Take σ} (ht : t.Fine) :
    Set.EqOn (b.look.ham t 0) (Score.Q (b.venue t.sky)) (rim b.y) := by
  obtain ⟨_, _, k⟩ := Event.show_exists h (b.fit_solo σ t.sky)
  exact k.head (solo_script ht rfl) ((), 0)

variable [HullTheory] {r : b.studio.Scene σ β ρ}

theorem color {π P} (deck : b.studio.Deck π P) (hr : r.Script π P) {d}
    (hd : d ∈ b.studio.thin σ) :
    b.look.Color b.y π (P d) (fun i => b.look.ham (r i) d) := by
  obtain ⟨_, _, k⟩ := Event.show_exists h (fit_sharp deck)
  exact (k.color hr hd).mono (fun _ => k.respects hd)

theorem joint [Lucid.LucidTheory] (hr : r.Fine) (m : Mild (fun i => (r i).sky)) {d}
    (hd : d.size ≤ b.studio.cap) :
    View.WideShow b.y (b.y.x * c 195) (fun i => b.look.ham (r i) d) := by
  obtain ⟨_, _, k⟩ := Event.show_exists h (b.fit_broad (σ := σ) m)
  apply (k.color (broad_script hr (fun _ => rfl)) hd).wide m _ _ (backdrop h)
  · intro g hg i z
    have u : UniformZ (b.y.x * c 190) (g i) := k.booking.terminal.width hd hg i
    exact (u.hol _).mono (disc_anti (by eprice [b.y.pos]))
  · eprice [b.y.pos]
  · eprice [b.y.pos]

end Optical

/-! ## Symmetry and expensive waves via crew calls -/

namespace Optical

open Rotate

variable [CrewTheory] (h : b.Open)
include h

theorem pair {t t' : b.studio.Take σ} (ht : t.Fine) (ht' : t'.Fine) (hp : t.Pair t')
    {d} (hd : d.size ≤ b.studio.cap) {z} (hz : z ∈ rim b.y) :
    conj (b.look.ham t d z) = b.look.ham t' (b.studio.flip d) z := by
  have e := (h.pair ht ht' hp).ham isLowerSet_univ hd (.zero _) hz
  rw [← Map.real, Map.lift_real, Map.scalar_real, one_pow, one_smul] at e
  exact e.symm

theorem sync {a a' i} (hf : b.Facing a a' i) : b.look.Sync b.y a a' i where
  resp ht ht' sky sky' cov := by
    subst a a'
    constructor
    intro d hd z hz
    have e := (h.face hf ht ht' cov).ham isLowerSet_univ hd (.zero _) hz
    rw [Map.lift, Map.scalar_apply, one_pow, one_smul, one_smul] at e
    exact e.symm

theorem flashy : b.look.Flashy b.y b.k b.drive (b.rich b.k) where
  toFancy := h.fancy
  flesh_ham ht _ hd _ hz hn := h.flesh ht hd (θ := 0) hz hn

theorem flashy_all : b.look.Flashy b.y b.j b.drive b.studio.txn where
  toFancy := h.mint.fancy
  flesh_ham ht d hd _ hz hn :=
    let r := (flashy h).flesh_ham ht hd hz hn
    let e := b.studio.count_mono_set (flashy h).txn d
    ⟨fun x => (r.one x).trans e, fun x => (r.two x).trans e, r.solo⟩

end Optical

/-! ## Coefficient prices

Use the score pricing theorem with a tariff reserving only half
the studio fee. The fee is large even relative to the width used
on the optical side. -/

namespace Optical

variable {t t' : b.studio.Take σ} {p : MI (b.studio.Tag σ) → ℝ} {e : ℝ}

private theorem numeric (b : Cabinet) :
    0 ≤ b.studio.w ∧ b.studio.w ≤ b.world.w ∧ 10^6 * b.world.w ≤ b.studio.fee / 2 := by
  change (0 ≤ b.y.x * c 190 ∧ b.y.x * c 190 ≤ b.y.x * c 191 ∧
    10^6 * (b.y.x * c 191) ≤ b.y.x * c 195 / 2)
  exact ⟨by eprice [b.y.pos], by eprice [b.y.pos], by eprice [b.y.pos]⟩

private def tariff (b : Cabinet) (p : MI (b.studio.Tag σ) → ℝ) :
    Logic.Tariff (b.studio.Tag σ) where
  D := b.studio.domain σ
  p d := p d + b.studio.fee/2
  reserve := b.studio.fee/2

private theorem plan (a : Sky) (h : b.studio.Budget p) :
    (b.solo σ a).agency.hall.PricePlan (tariff b p) b.world.w where
  balanced := {
    down := b.studio.down_domain
    add hd hn hm := by
      dsimp only [tariff]
      linarith only [h.add hd hn hm] }
  through := .rfl
  vac := (numeric b).2.1
  opt := le_rfl
  reserve := (numeric b).2.2

variable [CrewTheory] (h : b.Open)
include h

private theorem funds (ht : t.Fine) (paid : t.Paid p) :
    (b.color t).Funds (tariff b p) b.world.w where
  bed hd hn := (paid.g hd hn).mono (by dsimp only [tariff]; linarith only [numeric b])
  seed hd hn a := (h.mint.seed_pays ht paid a hd hn).mono (by
    dsimp only [tariff]; linarith only [numeric b])

private theorem close (ht : t.Fine) (ht' : t'.Fine) (paid : t.Paid p) (paid' : t'.Paid p)
    (sh : t.Shift t' p e) :
    (b.color t).Close (b.color t') (tariff b p) b.world.w e where
  lead := by
    change Price _ (t.g 0 - t'.g 0)
    rw [ht.head, ht'.head, sh.sky, sub_self]; exact Price.zero
  bed hd hn := (sh.g hd hn).mono (by dsimp only [tariff]; linarith only [numeric b])
  seed hd hn a := (h.mint.seed_lip ht ht' paid paid' sh a hd hn).mono (by
    dsimp only [tariff]; linarith only [numeric b])

open Raw (PriceOn)

variable [Score.PriceTheory] [Crown.Theory]

theorem price (ht : t.Fine) (paid : t.Paid p) {d} (hd : d.size ≤ b.studio.cap) (hn : d ≠ 0) :
    PriceOn (rim b.y) (p d) (b.look.ham t d) := by
  obtain ⟨_, _, k⟩ := Event.show_exists h (b.fit_solo σ t.sky)
  have sc := solo_script ht rfl
  have r := (k.played sc).cost (b := ((), 0)) (plan _ paid.budget) (funds h ht paid) hd hn
  rw [k.score sc] at r
  exact fun z hz => (r.ham isLowerSet_univ (0, z) hz).mono (by
    dsimp only [tariff]; linarith only [numeric b])

theorem lip [Score.Theory] (ht : t.Fine) (ht' : t'.Fine) (paid : t.Paid p) (paid' : t'.Paid p)
    (sh : t.Shift t' p e) {d} (hd : d.size ≤ b.studio.cap) :
    PriceOn (rim b.y) (p d + e) (b.look.ham t d - b.look.ham t' d) := by
  by_cases hn : d = 0
  · intro z hz
    rw [hn, Pi.sub_apply, head h ht hz, head h ht' hz, sh.sky, sub_self]
    exact Price.zero
  obtain ⟨_, _, k⟩ := Event.show_exists h (b.fit_solo σ t.sky)
  have sc := solo_script ht rfl
  have r := (k.played sc).delta (k.played (solo_script ht' sh.sky.symm)) (b := ((), 0))
    (plan _ paid.budget) (funds h ht paid) (funds h ht' paid') (close h ht ht' paid paid' sh) hd hn
  rw [k.score sc] at r
  rw [ham_eq, ham_eq, ← sh.sky]
  exact fun z hz => (r.ham isLowerSet_univ (0, z) hz).mono (by
    dsimp only [tariff]; linarith only [numeric b])

end Optical
/-! ## Motion criterion -/

open Rotate

/-- Through-wing matching criterion. No exchange of wings, and no
mirror of clocks; may include momentum dilation and conjugation. -/
structure Match (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K)
    (π : Equiv.Perm (b.studio.Tag σ)) (t t' : b.studio.Take σ) : Prop where
  domains : Domains φ U Y c b.port b.port
  tokens : TokenMatch φ (Equiv.refl _) π (b.stamps σ) (b.stamps σ)
  bed : InSync π (b.studio.domain σ) (FieldMatch φ U) t.g t'.g
  cell : ∀ l ∈ b.cells, CellMatch φ U Y c b.y b.scene.leaflet l
    false true (b.lobby t.sky) (b.lobby t'.sky)
  ink : ∀ l ∈ b.cells, InkMatch φ U (b.y.pen l 20000) false true
    ((b.lobby t.sky).stave l) ((b.lobby t'.sky).stave l) b.staff (b.ink t.f l) (b.ink t'.f l)

/-- Motion benefit (proved from rotation of crown calls). -/
def Mobile (b : Cabinet) (σ : Type) [Finite σ] : Prop :=
  ∀ ⦃φ U Y c π⦄ ⦃t t' : b.studio.Take σ⦄, t.Fine → t'.Fine → Match φ U Y c π t t' →
    ScoreSync φ U Y c (fun _ => false) π (b.studio.domain σ)
      (b.score t.sky) (b.score t'.sky) (b.color t) (b.color t')

namespace Match

omit [Pen.Press] [Pen.Chief] in
private theorem near_port ⦃z⦄ (hz : z ∈ b.port) : NearZ z b.port :=
  ⟨_, wide_rim _ _ hz⟩

omit [Pen.Press] [Pen.Chief] in
theorem domains_full (b : Cabinet) (φ : Map) : Domains φ Set.univ b.port 1 b.port b.port where
  near _ _ := .univ
  proj _ _ := trivial
  phase := by
    refine ⟨one_ne_zero, near_port, .rfl, ?_⟩
    intro z hz
    rw [Map.lift, one_smul]
    exact View.iso_mem_rim _ hz

private theorem bed_ident (t : b.studio.Take σ) (U) :
    InSync (Equiv.refl _) (b.studio.domain σ) (FieldMatch .ident U) t.g t.g := by
  intro d _ x _
  rw [Map.iso_ident, Iso.pos_ident, Map.mat_ident]; rfl

/-! ### Local erasure -/

private abbrev lit (b : Cabinet) (U : Set K4) :=
  b.port ∩ Prod.fst ⁻¹' U

omit [Pen.Press] [Pen.Chief] in
private theorem domains_local {U} (u : ∀ ⦃x⦄, x ∈ U → NearZ x U) :
    Domains .ident U (lit b U) 1 b.port b.port where
  near := u
  proj _ hz := hz.2
  phase := by
    refine ⟨one_ne_zero, fun z hz => ?_, Set.inter_subset_left, fun _ hz => ?_⟩
    · refine (near_port hz.1).inter ?_
      obtain ⟨q, hq⟩ := u hz.2
      exact ⟨q, fun _ hw => hq (mem_disc.mpr (mem_disc.mp hw).fst)⟩
    rw [Map.lift_ident]; exact hz.1

private theorem local_erase {a g f U} (h : b.Live a f U) :
    Match .ident U (lit b U) 1 (Equiv.refl _)
      (b.studio.single a g f) (b.studio.single a g 0) where
  domains := domains_local h.near
  tokens := .refl _
  bed := bed_ident (b.studio.single a g f) U
  cell l hl := .refl_of (h.trail l hl)
  ink l _ := {
    solo i e q _ _ hi _ hx := by
      erw [b.ink_lane, b.ink_lane, Map.scalar_ident]
      unfold Roster.field
      split
      · rename_i he
        exact (h.solo ⟨l, i, e, q, he.1, he.2⟩ hi hx).symm
      · rfl
    txn i e q _ _ _ hi _ hx := by
      erw [b.ink_lane, b.ink_lane, Map.scalar_ident]
      unfold Roster.field
      split
      · rename_i he
        exact (h.txn ⟨l, i, e, q, he.1, he.2⟩ hi hx).symm
      · rfl
    left _ _ _ _ _ ht := by cases ht
    right _ _ _ _ _ ht := by cases ht }

end Match

theorem Mobile.erase [Logic.Theory] [RawTheory] (hm : b.Mobile Unit)
    (hh : b.look.Halo b.y b.j b.drive) {a g f} (ht : (b.studio.single a g f).Fine)
    {U : Set K4} (live : b.Live a f U) :
    let t := b.studio.single a g f
    Set.EqOn t.F t.F1 U ∧ Set.EqOn (b.look.H t) (b.look.H1 t) (rim b.y ∩ (Prod.fst ⁻¹' U)) := by
  have ht' : (b.studio.single a g 0).Fine := {
    head := ht.head
    g_uniform := ht.g_uniform
    g_bounded := ht.g_bounded
    f_uniform := fun _ => .const _
    f_bounded := fun _ => ⟨0, Price.zero⟩ }
  have hp := hm ht ht' (Match.local_erase live)
  constructor
  · intro x hx
    rw [hh.single_F1 ht, Take.F, Series.eval, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MI.mem_cap] at hd
    split
    · rfl
    next hk =>
      have e := hp.e Set.univ hd (.zero _) hx
      rw [Map.iso_ident, Iso.pos_ident, Map.mat_ident] at e
      exact e.symm.trans (congrFun (hh.eff_blank ht' hh.distinct (fun _ _ => rfl) hd
        (zero_lt_one.trans (lt_of_not_ge hk))) x)
  · intro z hz
    rw [View.H1, View.H, Series.eval, Finset.sum_apply, Finset.sum_apply]
    symm
    classical
    refine Finset.sum_subset (Finset.filter_subset ..) (fun d hd hn => ?_)
    have hk : ¬ b.studio.Keep d := fun hk => hn (Finset.mem_filter.mpr ⟨hd, hk⟩)
    rw [MI.mem_cap] at hd
    have e := hp.ham isLowerSet_univ hd (.zero _) hz
    rw [Map.lift_ident, one_pow, one_smul, Map.scalar_ident] at e
    exact e.symm.trans (hh.ham_blank ht' hh.distinct (fun _ _ => rfl) hd
      (zero_lt_one.trans (lt_of_not_ge hk)) hz.1)

/-! ### Dilation -/

namespace Match

private abbrev overlap (b : Cabinet) (c : K) :=
  b.port ∩ {z | (z.1, c • z.2) ∈ b.port}

omit [Pen.Press] [Pen.Chief] in
private theorem domains_dilate {w : K} (hw : 0 < w) :
    Domains .ident Set.univ (overlap b w) w b.port b.port where
  near _ _ := .univ
  proj _ _ := trivial
  phase := by
    refine ⟨hw.ne', fun z hz => (near_port hz.1).inter ?_, Set.inter_subset_left, ?_⟩
    · obtain ⟨p, hp⟩ := exists_price w
      refine ⟨b.y.x * c 70 - p, fun a ha => ?_⟩
      have h2 : (a.1, w • z.2) ∈ b.port := hz.2
      apply wide_rim _ _ h2
      rw [disc_prod]
      refine ⟨by simp, mem_disc.mpr ?_⟩
      rw [← smul_sub]
      have high := hp.smul_high (mem_disc.mp ha).snd
      rw [add_sub_cancel] at high
      exact high
    intro z hz
    rw [Map.lift, Map.iso_ident, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec]
    exact hz.2

private theorem dilate (h : b.Open) (t : b.studio.Take σ) {w : K} (hw : 0 < w) :
    Match .ident Set.univ (overlap b w) w (Equiv.refl _) t t where
  domains := domains_dilate hw
  tokens := .refl _
  bed := bed_ident ..
  cell l hl := {
    nom := .refl ..
    stave := .refl_of (.univ _)
    glass := by
      apply GlassMatch.dilate ((h.deserves (b.leaf l hl) ()).test t.sky) hw
      intro z hz
      change Low b.toll.charge z.2 ∧ Low b.toll.charge (w • z.2)
      rw [h.charge]
      exact ⟨hz.1.2, hz.2.2⟩ }
  ink _ _ := .self _

end Match

theorem Mobile.euler (hm : b.Mobile σ) (h : b.Open) {t : b.studio.Take σ} (ht : t.Fine)
    {d} (hd : d.size ≤ b.studio.cap) :
    View.Euler b.y (b.look.ham t d) := by
  intro w hw x p hz hz'
  have hp := hm ht ht (Match.dilate h t hw)
  have e := hp.ham isLowerSet_univ hd (.zero _) (z := (x, p)) ⟨hz, hz'⟩
  rw [Map.lift, Map.iso_ident, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec, Map.scalar_ident] at e
  exact e

/-! ### Mobility from year-frame rotation -/

private theorem Match.crown (h : b.Open) {φ U Y c π} {t t' : b.studio.Take σ}
    (m : Match φ U Y c π t t') (G G') :
    CrownMatch φ U Y c .off (fun _ => true) (Equiv.refl _) π (b.studio.domain σ)
      ((b.solo σ t.sky).user G) (b.plays t.solo) ((), 0)
      ((b.solo σ t'.sky).user G') (b.plays t'.solo) ((), 0) where
  domains := m.domains
  years := rfl
  leaflet _ := rfl
  cell i := by
    change CellMatch _ _ _ _ (i.year b.m) ..
    rw [b.year_leaf]
    exact m.cell _ (b.cell_mem i)
  guest v := (b.no_visits v).elim
  tone v := (b.no_rings v).elim
  coverage := ⟨b.studio.down_domain, fun _ => id, by
    intro d hd
    change (perm π d).size ≤ b.studio.cap
    rwa [size_perm]⟩
  token := m.tokens
  lambda := by change b.Λ = φ.scalar b.Λ; simp [Map.scalar_apply, h.real]
  bed := m.bed
  pen i _ _ _ := by
    change InkMatch _ _ ((i.year b.m).pen ..) _ _ _ _
      (Pen.Print.staff (i.year b.m).menu) (b.ink t.f i.cell) (b.ink t'.f i.cell)
    rw [b.year_leaf]
    exact m.ink _ (b.cell_mem i)
  guestSeed v := (b.no_visits v).elim
  toneSeed v := (b.no_rings v).elim

/-- Year-frame rotation implies general mobility of this cabinet
once we have admissions for solo events. -/
theorem mobile_of [CrownTheory] (h : b.Open) (adm : ∀ a, ∃ G, (b.solo σ a).Admit G) :
    b.Mobile σ := by
  intro φ U Y c π t t' ht ht' m
  obtain ⟨G, k⟩ := adm t.sky
  obtain ⟨G', k'⟩ := adm t'.sky
  have s := solo_script ht rfl
  have s' := solo_script ht' rfl
  have sync := (m.crown h G G').sync k.license k.booking (k.play s)
    k'.license k'.booking (k'.play s')
  rw [s.score, s'.score, s.ink_at, s'.ink_at, funext Switch.note_off] at sync
  exact sync

theorem Open.mobile [CrewTheory] [CrownTheory] (h : b.Open) :
    b.Mobile σ :=
  mobile_of h (fun a => h.event (b.fit_solo σ a))

end Cabinet
end

/-!
## Recovery

Here we transfer invoice credentials to the cabinet, and in particular
give windows of recovery.

On a purification region, smallness of the effective density leads to:

* smallness of the density after restoration to the very same price
  (through a ceiling);
* smallness of the divergence of the effective density with **gain**.

The divergence argument deliberately uses metric comparison after
recovering the density. This exploits the high wave prices in this
chamber, beyond generic invoice recovery.
-/

section
namespace Cabinet

open ZoomCalc Score
open Set
open Raw (PriceOn)
open Invoice

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
variable {b : Cabinet} {σ : Type} [Finite σ] (t : b.studio.Take σ)

/-! ## Invoice credentials -/

structure Voucher (o : Order b.plan) : Prop where
  panel : ∀ i θ, o.panel i θ = b.panel t.sky t.f i.cell
  valid : o.Valid b.world
  audit : (b.score t.sky).Audit (b.color t) b.studio.cap o.receipts b.world

def PaidUp (b : Cabinet) : Prop :=
  ∀ ⦃σ : Type⦄ [Finite σ] ⦃t : b.studio.Take σ⦄, t.Audible b.y → ∃ o, Voucher t o

namespace Voucher

variable {t} {o : Order b.plan} (v : Voucher t o)
include v

theorem ledger (θ) : o.ledger θ = b.ledger t.sky t.f := by
  simp only [Order.ledger, Ledger.collection, Ledger.visit, dite_eq_right b.no_visits, List.append_nil,
    v.panel]
  have form (s) :
      Ledger.cells (b.plan.cells s) (fun l _ => .pen (b.panel t.sky t.f l)) =
        if b.stand = s then b.ledger t.sky t.f else [] := by
    by_cases q : b.stand = s
    · rw [b.cells_eq, ite_eq_left q, ite_eq_left q]
    · rw [b.cells_eq, ite_eq_right q, ite_eq_right q]; exact sortedMap.empty
  exact (congrArg₂ (· ++ ·) (form .ahead) (form .now)).trans (by cases b.stand <;> simp)

end Voucher

/-! ### Evaluations -/

theorem base_eval :
    (b.color t).base b.studio.cap = t.g0 := rfl

theorem eff_eval :
    (b.score t.sky).eff (b.color t) b.studio.cap univ 0 = t.F := by
  funext x
  rw [Score.eff, freeze, Take.F, Series.eval, Series.eval,
    Finset.sum_apply, Finset.sum_apply]
  rfl

theorem action_eval :
    (b.score t.sky).action (b.color t) b.studio.cap univ 0 = b.look.H t := by
  funext z
  rw [Score.action, freeze, View.H, Series.eval, Series.eval,
    Finset.sum_apply, Finset.sum_apply]
  rfl

theorem restored (θ) :
    (b.score t.sky).eff (b.color t) b.studio.cap ∅ θ = freeze t.E θ := by
  rw [Score.eff, e_empty]; rfl

theorem inert_eval (θ) :
    freeze (t.meter.eval b.studio.cap) θ = t.g0 := by
  funext x
  rw [freeze, Take.g0, Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem metric_gap [BonusTheory] (mint : b.studio.Mint b.y b.j b.drive) (ht : t.Audible b.y) (θ) :
    Price (0.999 * b.y.cheap b.j)
      (t.g0 - (b.score t.sky).metric (b.color t) b.studio.cap ∅ θ) := by
  have g := (mint.gap ht.fine ht.warm).h.eval.neg
  rw [Series.eval_sub, neg_sub] at g
  rw [metric, h_empty, ← inert_eval t θ]
  intro x; exact g (θ, x)

variable {t} [RawTheory]

theorem Voucher.answer {o} (v : Voucher t o) :
    Answer (b.ledger t.sky t.f) b.world t.g0 t.F (b.look.H t) := by
  have e := v.valid.answer v.audit b.no_rings 0
  rwa [base_eval, eff_eval, action_eval, v.ledger] at e

theorem PaidUp.answer (h : b.PaidUp) (ht : t.Audible b.y) :
    Answer (b.ledger t.sky t.f) b.world t.g0 t.F (b.look.H t) :=
  let ⟨_, v⟩ := h ht
  v.answer

omit [RawTheory] [Zoom] [Pen.Press] [Pen.Chief] in
private theorem width_cheap (y : Year) (j : Year.Rank) :
    10^10 * (y.x * c 191) ≤ y.cheap j := by
  eprice [y.pos, j.isLt]

/-! ## Recovery -/

section Rec
variable [Peel.DirtyTheory] [RawTune] [BonusTheory]

theorem Voucher.recovers {o} (v : Voucher t o) (ht : t.Audible b.y)
    (mint : b.studio.Mint b.y b.j b.drive) {U q} (le : q + b.world.w ≤ b.world.e)
    (purified : (b.ledger t.sky t.f).bill.Purified b.world U (q + b.world.w)) :
    t.Rec U q (gain b.y b.j) := by
  rw [← v.ledger 0, ← v.valid.stable.bill_univ b.no_rings] at purified
  intro p hp
  have restore (θ) : PriceOn U (min p q)
      ((b.score t.sky).eff (b.color t) b.studio.cap ∅ θ) := by
    apply v.audit.price_cut isLowerSet_univ isLowerSet_empty (empty_subset _) purified le
    · exact add_le_add_left (min_le_right ..) _
    · rw [eff_eval]
      exact hp.mono (min_le_left ..)
    intro a h; exact (h trivial).elim
  refine ⟨?_, fun ⟨θ, x⟩ hx => by have f := restore θ; erw [restored] at f; exact f x hx⟩
  rw [t.F_mean]
  intro x hx
  have uni := v.audit.uniform_e isLowerSet_empty
  rw [e_empty] at uni
  apply Raw.div_before_price (F := t.E) uni
  intro θ
  erw [← restored]
  refine Raw.price_div_move (v.answer.patch x)
    (v.audit.patch isLowerSet_empty θ x) (fun y _ => metric_gap t mint ht θ y)
    (restore θ x hx) (((v.audit.bare θ).2.1 x trivial).mono ?_) ?_
  · exact (min_le_left ..).trans ((le_add_of_nonneg_right v.audit.ok.pos.le).trans le)
  have pos : 0 ≤ gain b.y b.j := by eprice [b.y.pos, b.j.isLt]
  have gainle : gain b.y b.j ≤ 0.999 * b.y.cheap b.j - 10000 * b.world.w := by
    change _ ≤ _ - 10000 * (b.y.x * c 191)
    unfold gain at pos ⊢
    linarith only [width_cheap b.y b.j, pos]
  rw [add_min]
  apply le_min
  · exact (min_le_right ..).trans (by rwa [add_comm p, add_le_add_iff_right])
  · exact (min_le_left ..).trans (le_add_of_nonneg_left (pos.trans gainle))

end Rec

/-! ## Comparison -/

section Comparison

omit [RawTheory] in
private theorem panel_good {a f} (v : (b.ledger a f).Valid b.world)
    {l} (hl : l ∈ b.cells) : (b.panel a f l).Good :=
  (show (b.panel a f l).Valid b.world from v _ (b.mem_ledger.mpr ⟨l, hl, rfl⟩)).toGood

omit [RawTheory] [Zoom] [Pen.Press] [Pen.Chief] in
private theorem gain_mono (y : Year) {j k : Year.Rank} (h : j ≤ k) :
    gain y j ≤ gain y k := by
  have h' : j.val ≤ k.val := h
  unfold gain Year.cheap Year.p
  have hy := y.f_pos
  gcongr
  norm_num

omit [RawTheory] [Zoom] [Pen.Press] [Pen.Chief] in
private theorem gain_cap (y : Year) (j : Year.Rank) : gain y j ≤ y.cap := by
  eprice [y.pos, j.isLt]

variable [Guarantee]

theorem PaidUp.H_price [RawTune] (hp : b.PaidUp) (h : b.Open)
    (ht : t.Audible b.y) :
    PriceOn (rim b.y) (gain b.y b.j) (b.look.H t - Q t.g0) := by
  have a := hp.answer ht
  refine (a.expensive (gain_cap b.y b.j) ?_).2
  intro e he
  obtain ⟨l, hl, rfl⟩ := b.mem_ledger.mp he
  exact (panel_good a.valid hl).expensive99.mono (gain_mono b.y (h.layers.first hl))

variable {σ' : Type} [Finite σ'] {b' : Cabinet} {t' : b'.studio.Take σ'}

theorem PaidUp.compare (hp : b.PaidUp) (hp' : b'.PaidUp)
    (ht : t.Audible b.y) (ht' : t'.Audible b'.y) {q} (hq : q ≤ b.y.cap)
    (same : t.g0 = t'.g0) (lambda : b.Λ = b'.Λ) (year : b.y = b'.y)
    (leaflet : b.scene.leaflet = b'.scene.leaflet) (lobby : b.lobby t.sky = b'.lobby t'.sky)
    (left : ∀ l ∈ b.cells, l ∉ b'.cells → q ≤ gain b.y l.rank)
    (right : ∀ l ∈ b'.cells, l ∉ b.cells → q ≤ gain b'.y l.rank)
    (ink : ∀ l ∈ b.cells, l ∈ b'.cells → b.ink t.f l = b'.ink t'.f l) :
    Price q (t.F - t'.F) ∧ PriceOn (rim b.y) q (b.look.H t - b'.look.H t') := by
  have a := hp.answer ht
  have a' := hp'.answer ht'
  have cut := a'.changeE (show q ≤ b'.y.cap by rwa [← year])
  rw [← world_eq year lambda] at cut
  rw [← Raw.priceOn_univ]
  refine (a.changeE hq).agree_of_eq cut (World.wide_univ _) (World.views_univ _) ?_ same
  refine Align.cells ?_ ?_ ?_
  · exact fun l hl hn => .expensive ((panel_good a.valid hl).expensive99.mono (left l hl hn))
  · exact fun l hl hn => .expensive ((panel_good a'.valid hl).expensive99.mono (right l hl hn))
  · intro l hl hl'
    have same_panel : (b.panel t.sky t.f l).Same (b'.panel t'.sky t'.f l) :=
      ⟨year, rfl, leaflet, congrArg _ lobby,
        congrArg (fun o => o.stave l) lobby, congrArg (fun o => o.glass l) lobby⟩
    exact .pair (.pen (same_panel.pair (ink l hl hl') (.univ _) (b.panel_visible _ _ l)))

end Comparison

/-! ## Purity from simple criteria -/

section Purity

omit [RawTheory]

private theorem fee_bound (b : Cabinet) (a f l) :
    (b.panel a f l).fee ≤ b.world.w := by
  change b.y.pen l 900000 ≤ b.y.x * c 191
  exact (b.y.width_bounds _ _).2.le.trans (by eprice [b.y.pos])

omit [Pen.Press] [Pen.Chief] in
private theorem margin {b : Cabinet} {q : ℝ} (hq : q ≤ 0.99 * b.y.cap) :
    q + b.world.w + 10^6 * b.world.w ≤ b.y.cap := by
  have c : 10^10 * b.world.w ≤ b.y.cap := by
    change 10^10 * (b.y.x * _) ≤ _
    eprice [b.y.pos]
  have p : 0 ≤ b.world.w := by
    change 0 ≤ b.y.x * _
    eprice [b.y.pos]
  linarith only [hq, c, p]

private theorem purity [Guarantee] {a f U q} (v : (b.ledger a f).Valid b.world)
    (wide : Avg.Wide (b.y.x * c 75) U)
    (hq : q ≤ 0.99 * b.y.cap)
    (test : ∀ l ∈ b.cells,
      (∀ x ∈ U, (b.snap a l).Pale b.y.cap (b.ink f l) (b.drum l) x) ∨ q ≤ gain b.y l.rank) :
    q + b.world.w ≤ b.world.e ∧ (b.ledger a f).Pure b.world U (q + b.world.w) := by
  have p : 0 ≤ b.world.w := by
    change 0 ≤ b.y.x * _
    eprice [b.y.pos]
  have m := margin hq
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans m, ?_⟩
  intro e he
  obtain ⟨l, hl, rfl⟩ := b.mem_ledger.mp he
  have fcost := fee_bound b a f l
  rcases test l hl with pale | costly
  · left
    constructor
    · intro x hx y hy
      apply wide x hx (disc_anti _ hy)
      change _ ≤ b.y.pen l 0
      exact le_trans (by eprice [b.y.pos]) (b.y.width_bounds _ _).1
    · exact fun x hx => (pale x hx).mono (by linarith only [m, p, fcost])
  · right
    refine ⟨m, (panel_good v hl).expensive.mono ?_⟩
    change _ ≤ b.y.cheap l.rank - _
    have c : 10^10 * b.world.w ≤ b.y.cheap l.rank := width_cheap ..
    unfold gain at costly
    linarith only [costly, c, p, fcost]

end Purity

/-! ## Year deposit -/

section

omit [RawTheory]

omit [Zoom] [Pen.Press] [Pen.Chief] in
private theorem warm_enough (y : Year) (d : ℕ) (hd : 0 < d) :
    y.spin * d + 2 * y.reserve ≤ cool y * d := by
  eprice [y.pos, hd]

theorem pays (ht : t.Audible b.y) {G} :
    ((b.solo σ t.sky).user G).Paid (b.plays t.solo) ((), 0) := by
  refine .ordinary ⟨⟨fun _ => id, fun h => ht.symm h, ?_, fun v => (b.no_visits v).elim,
    fun _ _ v => (b.no_rings v).elim⟩, ?_⟩
  · intro i θ
    change (b.ink t.f i.cell).Pays (Pen.Print.staff (i.year b.m).menu) b.y.netDues
    rw [b.year_leaf, show b.y.netDues = cool b.y by unfold Year.netDues cool; norm_num]
    intro l e q y
    erw [b.ink_lane]
    unfold Roster.field
    split
    · exact ht.warm.f _ _
    · exact Price.zero
  · intro d hd hn
    exact (ht.warm.g hd hn).mono (warm_enough _ _ (MI.size_pos.mpr hn))

theorem paidUp [CrewTheory] [Crown.Theory] [Invoice.Theory] (h : b.Open) :
    b.PaidUp := by
  intro τ _ s hs
  obtain ⟨G, _, k⟩ := Event.show_exists h (b.fit_solo τ s.sky)
  have sc := solo_script hs.fine rfl
  let v : Visit b.plan := fun w => (b.no_visits w).elim
  have nv : v.Fits ((b.solo τ s.sky).user G) ((), 0) := .absent b.no_visits
  have st := (nv.riders b.no_rings _).statement k.built (k.play sc) (pays hs) (fun _ _ _ _ => rfl)
  have au := st.audit
  rw [sc.score, sc.ink_at] at au
  refine ⟨_, ?_, st.valid, au⟩
  intro i θ
  change Invoice.Panel.mk (i.year b.m) i.cell _ (b.ink s.f i.cell) = _
  rw [b.year_leaf]; rfl

end

/-! ## Halo theory -/

end Cabinet
end

open ZoomCalc Cabinet

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable [CrewTheory] [RawTheory] [RawTune]

variable [Crown.Theory] [Invoice.Theory] [Invoice.Guarantee]

section

variable [Peel.DirtyTheory] [BonusTheory]
variable [SkipTheory]

private theorem recover [Zoom] {b : Cabinet} (h : b.Open)
    {a f U q} (cond : (b.ledger a f).Valid b.world →
      q + b.world.w ≤ b.world.e ∧ (b.ledger a f).Pure b.world U (q + b.world.w)) :
    b.studio.Window b.y b.j a f U q where
  recover t sky prog fine symm warm := by
    subst a f
    have ht : t.Audible b.y := ⟨fine, warm, symm⟩
    obtain ⟨_, v⟩ := paidUp h ht
    obtain ⟨le, pure⟩ := cond v.answer.valid
    exact v.recovers ht h.mint le (pure.purified v.answer.valid v.audit.ok)

end

variable [HullTheory] [Lucid.LucidTheory] [Score.Theory] [Score.PriceTheory]
variable [Rotate.CrownTheory]

private theorem halo [Zoom] {b : Cabinet} (h : b.Open) :
    b.look.Halo b.y b.j b.drive where
  toMint := h.mint
  back_uniform := h.backdrop.1
  backdrop := Optical.backdrop h
  head_ham := Optical.head h
  joint_ham := Optical.joint h
  color := Optical.color h
  pair_ham := Optical.pair h
  euler_ham := h.mobile.euler h
  flashy := Optical.flashy_all h
  price_ham := Optical.price h
  lip_ham := Optical.lip h
  H_price fine warm symm := (paidUp h).H_price h ⟨fine, warm, symm⟩

theorem haloTheory [Peel.DirtyTheory] [BonusTheory] [Logic.Theory] [SkipTheory] :
    HaloTheory where
  halo := halo
  flashy := Optical.flashy
  sync_look := Optical.sync
  erase h := h.mobile.erase (halo h)
  snap_ready := Optical.snap_ready
  answer h := (paidUp h).answer
  window_pure h _ _ _ _ _ hq hp := recover h fun _ => ⟨hq, hp⟩
  window h _ _ _ _ w q c := recover h fun v => purity v w q c
  compare h h' := (paidUp h).compare (paidUp h')

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Studio.haloTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
