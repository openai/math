module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalKinship
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Underwriting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Badge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Wealth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Guarantees for a synthetic solve

We prove price, width, symmetry and other guarantees.

* Blackout: the solutions give exactly the vacuum outputs in absence
  of flashes. Compare with a clone score without seeds by the exact
  rotation theorem.
* Read width and probe estimates off the terminal grammars.
* The ordinary symmetries are also by rotation. For the extra
  symmetry via an echo, rotate to an auxiliary call and rotate back
  out of a different scenario, using an exact agreement within the
  auxiliary effective algebra.
* The price estimates are already available (`Billing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Ultra ZoomCalc Radial Crown Counter
open Rotate hiding Theory
open scoped Matrix

/-! ## Blackout

First clone the score without seeds.
-/

namespace Clone
open Score

variable [Zoom] {t : Tune} {σ β ρ : Type}

section
variable {a : t.Note} {l : Line σ β ρ a} {g : Gr t σ β ρ}

def line (l : Line σ β ρ a) : Line σ β ρ a := {l with takes := (· = 0)}

theorem strip {n y} (hy : (line l).YOK g n y) : l.YOK g n y := ⟨hy.ok, hy.only, hy.sane⟩

theorem wrap {n y} (hy : l.YOK g n y) : (line l).YOK g n y := ⟨hy.ok, hy.only, hy.sane⟩

theorem fit {H j u} (h : l.Fit H g j) (s : H.Stage u g) :
    (line l).Fit H g j where
  stable := h.stable
  ok := h.ok
  linear := h.linear
  closure := {
    sane := h.closure.sane
    T := fun h₁ h₂ h₃ => wrap (h.closure.T h₁ h₂ h₃)
    C := fun hn hy => wrap (h.closure.C hn (strip hy))
    lim := fun hn hv => h.closure.lim hn (fun k => strip (hv k))
    seed_zero := by rintro _ rfl b; rfl
    seed := by
      rintro _ rfl n hn
      exact ⟨fun _ _ => (s.sound.stable hn).zero, fun _ => .zero,
        fun b θ => (h.ok b θ).contracts.linear.zeroY⟩ }
  safe := h.safe
  optical := h.optical

end

def lines (l : Lines t σ β ρ) : Lines t σ β ρ := fun j => line (l j)
def erase (k : Inputs t σ β ρ) : Inputs t σ β ρ :=
  fun b => { k b with seed := 0 }

variable {H : Hall σ β ρ} {l : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}

theorem play (h : H.Played l G k) : H.Played (lines l) G (erase k) where
  chain := { h.chain with
    fit := fun p i => fit (h.chain.fit p i) (h.chain.stage (isLowerSet_Iio _)) }
  allowed := { h.allowed with
    takes := fun _ => rfl
    seed_bound := fun _ => ⟨0, fun _ _ => Price.zero⟩ }

variable [Finite σ]

open Logic

theorem lead_density (g : Meter σ t.key) (z) (hz : (g 0 z).det ≠ 0) (Λ : KC) :
    Logic.dens Λ g 0 z = Raw.E Λ (freeze (g 0) z.1) z.2 := by
  change (pack (Logic.dens Λ g) z).map Series.head = _
  rw [pack_dens, EE.map_density]
  have a : Series.head (point (volume g) z) = _ := volume_zero hz
  have b : (pack (upper g) z).map Series.head = _ := upper_zero hz
  have c : Series.head (Series.C Λ : Series σ KC) = Λ := Series.C_zero _
  rw [a, b, c]
  rfl

theorem e_zero (s : Score t) (w : Score.Ink t σ) (ok : ∀ x, (w.lead x).det ≠ 0) :
    s.e w Set.univ 0 = inert (Raw.E s.Λ w.lead) := by
  have d : s.dens w 0 = inert (Raw.E s.Λ w.lead) := by
    funext z
    rw [Score.dens, lead_density _ z (by rw [fabric_zero]; exact ok _), fabric_zero]
    rfl
  change Clocks.before _ (s.dens w 0) = _
  rw [d, Clocks.before_inert]

end Clone

section
variable [Zoom] {U : Set K4} {Y : Avg.Port} {f f' : MF × OH}

theorem Kin.e {x} (h : Kin .ident U Y 1 f f') (hx : x ∈ U) : f.1 x = f'.1 x := by
  simpa using (h.estate hx).symm

theorem Kin.ham {z} (h : Kin .ident U Y 1 f f') (hz : z ∈ Y) : f.2 z = f'.2 z := by
  simpa using (h.energy hz).symm

end

namespace Clone
open Score

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
  {H : Hall σ β ρ} {l : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}
  {b : Cases β ρ} {U : Set K4} {Y : Avg.Port} {flip : t.Note → Bool}

theorem vanishes [Score.Theory] [Score.PriceTheory] [Rotate.Theory]
    (h : H.Played l G k) {d} (hd : ∀ ⦃n⦄, MI.size n ≤ d → n ∈ H.D)
    (m : ScoreMatch .ident U Y 1 flip (Equiv.refl σ) H.D H l k b H l k b)
    (ok : ∀ x, ((k b).lead x).det ≠ 0)
    (bed : ∀ n, n ≠ 0 → (k b).bed n = 0)
    (dark : ∀ a n θ, ∀ x ∈ U, (k b).seed a n (θ,x) = 0) :
    let f := reply d (H.score l b) (k b)
    (∀ x ∈ U, f.1 x = Raw.E (H.Λ b) (k b).lead x) ∧
    (∀ z ∈ Y, f.2 z = Q (k b).lead z) := by
  have mc : ScoreMatch .ident U Y 1 flip (Equiv.refl σ) H.D H l k b H (lines l) (erase k) b :=
    { m with
      seed := by
        intro a n _ θ _ _ x hx
        rw [dark a n θ x hx, Map.mat_ident]
        rfl }
  have c := play h
  have bond := reply_kin (mc.sync h c) hd
  have rest (n) (hn : n ∈ MI.cap d) (hne : n ≠ 0) :=
    c.rest (hd (MI.mem_cap.mp hn)) b (· = 0) rfl (by rintro _ _ _ rfl rfl; exact zero_add _)
      (fun m _ => bed m) (fun _ _ _ _ => rfl) hne
  constructor
  · intro x hx
    refine (bond.e hx).trans ?_
    dsimp only [reply, Series.eval]
    rw [Finset.sum_eq_single_of_mem 0 (by simp [MI.mem_cap]) (fun n hn hne =>
      (rest n hn hne).e isLowerSet_univ), e_zero _ (erase k b) ok]
    rfl
  · intro z hz
    refine (bond.ham hz).trans ?_
    have hz' : (0,z) ∈ Avg.over (Θ := Clocks t.key) (H.Ω b) := m.domains.phase.sub hz
    dsimp only [reply, Series.eval]
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem 0 (by simp [MI.mem_cap])
      (fun n hn hne => (rest n hn hne).ham isLowerSet_univ hz')]
    exact (c.correct.ham isLowerSet_univ isLowerSet_univ (Set.subset_univ _)).lead b hz'

end Clone

section
open Pen
variable [Zoom] {U : Set K4}

theorem Black.safe {s} (h : Black s U) : TrailSafe s U :=
  fun e _ _ _ hz ha hx => (h e _ ha _ hz hx).elim

variable {s : Staff} {p : Snap s K} {d : Device s} {k : Key}
variable [SpotTheory]

theorem Black.base (h : Black p.stave U) (r : p.Ready k) (st : Static k p d)
    {x n} (hx : x ∈ U) (hn : Nib.Active n) (ct cm c) :
    (d.page ct cm c x n).base = 0 := by
  by_contra ne
  obtain ⟨_, ⟨rfl, _⟩, face, _⟩ := st.foot hn ne
  exact h _ _ (.of_face face) _ (offsets_of_face r face) hx

theorem Black.seed {t : Tune} {σ : Type} (h : Black p.stave U)
    (r : p.Ready k) (st : Static k p d)
    {x} (hx : x ∈ U) (a : t.Seat .pen) (f D i stamp j) (m : MI σ) (θ) :
    d.seed a f D i stamp j m (θ,x) = 0 := by
  rw [Device.seed]
  split
  · dsimp only [Device.hardSeed, Device.emit]
    apply Finset.sum_eq_zero
    intro n _
    split
    · rename_i on
      erw [Glyph.write, h.base r st hx on.2.1, smul_zero]
    · rfl
  · rfl

end

section Unary
variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Zoom]
  {d : Docket} {i : Ink} {g : Sheet}

namespace Docket

theorem Ready.dark [Crew.Theory] [Crown.Theory] [ReceiptTheory] [Pen.SpotTheory]
    [ct : CrownTheory] [Score.Theory] [Score.PriceTheory]
    (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g)
    (v U) (wide : Avg.Wide d.top U)
    (black : ∀ s, ∀ a ∈ d.cells s, Black (d.stave s a v) U) :
    (∀ x ∈ U, d.load i g (v, x) = 0) ∧
    (∀ x ∈ U, ∀ p, ExactPrice 0 p → d.energy i g v (x, p) = quadForm (g (v, x)) p) := by
  have : Rotate.Theory := ct.forScore
  obtain ⟨u, c⟩ := h.check h.toValid.bills
  obtain ⟨_, k⟩ := c.booking.build c.license (Agency.allows_zero _)
  let b := here v
  have geom : CrownGeometry .ident U (over U) 1 .off (fun _ => false) u b u b :=
    ⟨areas_over _ wide, rfl, fun _ => rfl,
      fun j => .refl_of (black _ _ (Cells.active j)).safe,
      fun v => (d.cells.no_guest v).elim, fun v => (d.cells.no_tone v).elim⟩
  let w := u.ink 0 (d.screenplay i g).plays b
  have lead : w.lead = Crew.complexify (slice g v) := Series.single_same ..

  have ok (x) : (w.lead x).det ≠ 0 := by
    rw [lead, Crew.complexify]
    intro e
    have bad := congrArg KC.re e
    rw [Roster.det_re, KC.zero_re] at bad
    exact (hg.det_neg _).ne bad
  have shade (a n θ) (x) (hx : x ∈ U) : w.seed a n (θ, x) = 0 := by
    cases a using d.plan.noteCases with
    | pen j =>
      rw [show w = (u.tape b).ink _ _ _ _ from rfl, Tape.seed_pen]
      exact Black.seed (black _ _ (Cells.active j))
        (k.approved.ready j b) (k.approved.static j b) hx ..
    | guest v => exact (d.cells.no_guest v).elim
    | tone v => exact (d.cells.no_tone v).elim
  obtain ⟨e,f⟩ := Clone.vanishes (k.played (c.buy hi hg)) (d := d.y.depth) (fun _ h => h)
    (geom.scoreMatch_self c.license _ _) ok
    (fun _ hn => Series.single_ne hn _) shade
  have film := film_reply h.toValid h.toValid.bills u i g v
  rw [k.score, ← film, lead] at e f
  constructor
  · intro x hx
    refine Matrix.ext fun a b => (hg.re_load i v x a b).symm.trans ?_
    change (∀ x ∈ U, _ = Raw.E d.lam _ x) at e
    rw [Pi.sub_apply, e x hx, sub_self]
    exact KC.zero_re
  · intro x hx p hp
    rw [energy, f _ ⟨hp, hx⟩, quad_eq _ _ (hg.det_neg _)]
    exact KC.ofK_re _

end Docket

/-! ## Reading the terminal grammar

Extract at every order. This implies joint regularity and a
separate test for exact agreement.
-/

namespace Harvest
open Score (Cases)

variable {σ β ρ : Type} [Finite σ] {p : Plan} {a : Agency p σ β ρ}
  (u : User a) (k : Plays p σ β ρ)

def showpiece (b) := reply a.cap (u.score b) (u.ink 0 k b)

def strip (n) (b) := (u.score b).e (u.ink 0 k b) Set.univ n
def tint (n) (b) := (u.score b).ham (u.ink 0 k b) Set.univ n

def gr (n : MI σ) (i j : Fin 4) : DSL.Ground β ρ :=
  fun b z => strip u k n (b, z.1) (0, z.2) i j

theorem show_fst (b x) : (showpiece u k b).1 x =
    ∑ n ∈ MI.cap a.cap, strip u k n b (0, x) :=
  Finset.sum_apply ..

theorem show_snd (b z) : (showpiece u k b).2 z =
    ∑ n ∈ MI.cap a.cap, tint u k n b (0, z) :=
  Finset.sum_apply ..

structure Full : Prop where
  license : a.Licensed
  cap : ∀ n ∈ MI.cap a.cap, n ∈ a.D
  root {n} : n ∈ MI.cap a.cap → ∀ i j, u.root ⊤ n (gr u k n i j)
  ham {n} : n ∈ MI.cap a.cap → Lucid.tint a.ether (a.last u.root ⊤ n) a.Ω (tint u k n)
  symm (b) : (u.ink 0 k b).Symmetric a.D → ∀ x, ((showpiece u k b).1 x).IsSymm

variable {u k} [Finite ρ]

theorem full [Crown.Theory] [Score.Theory] (ha : a.Licensed) (hu : u.Booking) (hk : u.Use k)
    (cap : ∀ n ∈ MI.cap a.cap, n ∈ a.D) : Full u k := by
  obtain ⟨G, h⟩ := hu.build ha (Agency.allows_zero _)
  have f := (h.played hk).correct
  have endpt : a.board.sub (a.board.cuts G Set.univ) (a.last u.root ⊤) := by
    rw [← h.last]
    exact (h.stack.valid isLowerSet_univ).read_top
  refine ⟨ha, cap, ?_, ?_, ?_⟩
  · intro n hn i j
    obtain ⟨g, hg, e⟩ := endpt (cap n hn) (f.e isLowerSet_univ isLowerSet_univ
      (Set.subset_univ _) (cap n hn) i j)
    suffices g = gr u k n i j from this ▸ hg
    funext b z
    dsimp only [gr, strip]
    rw [← h.score]
    exact congrFun (congrFun e b) (0,z)
  · intro n hn
    unfold tint
    rw [← funext h.score]
    exact Lucid.tint.mono
      ((f.ham isLowerSet_univ isLowerSet_univ (Set.subset_univ _)).ok _ (cap n hn))
      (fun _ hg => endpt (cap n hn) hg)
  · intro b hb x
    rw [show_fst]
    refine Finset.sum_induction _ Matrix.IsSymm (fun _ _ => Matrix.IsSymm.add)
      Matrix.isSymm_zero (fun n hn => ?_)
    rw [strip, ← h.score]
    change Matrix.IsSymm (Clocks.before Set.univ _ (0,x))
    refine Matrix.IsSymm.ext (fun i j => ?_)
    rw [Clocks.before_apply_apply, Clocks.before_apply_apply]
    exact congrArg (fun g => Clocks.before Set.univ g (0,x))
      (funext fun z => (f.dens_symm hb n (cap n hn) z).apply i j)

variable [Lucid.LucidTheory]

theorem Full.spike (h : Full u k) (b c)
    (agr : ∀ n f, u.root ⊤ n f → ∀ x, f b.1 (b.2,x) = f c.1 (c.2,x)) :
    (showpiece u k b).1 = (showpiece u k c).1 ∧
    ∀ z ∈ a.Ω b, z ∈ a.Ω c → (∀ f, a.ether f → f b.1 (b.2,z) = f c.1 (c.2,z)) →
      (showpiece u k b).2 z = (showpiece u k c).2 z := by
  constructor
  · funext x
    rw [show_fst, show_fst]
    exact Finset.sum_congr rfl fun n hn =>
      Matrix.ext (fun i j => agr n _ (h.root hn i j) x)
  · intro z hz hz' air
    rw [show_snd, show_snd]
    refine Finset.sum_congr rfl fun n hn => (h.ham hn).eqAt hz hz' air ?_
    rintro _ ⟨_, hg, rfl⟩
    exact agr n _ hg _

end Harvest

/-! ## Sharp statements -/

namespace Docket
open Harvest

variable {W : Zones.Weather} {w : ℝ}

abbrev act (d : Docket) (i : Ink) (g : Sheet) :=
  (d.screenplay i g).plays (σ := d.letter d.z)

structure Win {W : Zones.Weather} (u : User (d.relay d.z W)) (w : ℝ)
    (i : Ink) (g : Sheet) : Prop extends Full u (d.act i g) where
  receipt : d.Receipt d.z W w u
  valid : d.Valid
  band : d.Band w

theorem win [ReceiptTheory] [Crown.Theory] [Score.Theory]
    (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g)
    (hW : d.Windy W) (hw : d.Band w) (ht : d.Thin i w) (wt : UniformZ w g)
    (wi : d.Worn i (W.probes 0)) (wg : On (W.probes 0) g) :
    ∃ u, Win (d := d) (W := W) u w i g := by
  obtain ⟨u,c⟩ := h.receipt h.toValid.bills hW hw
  exact ⟨_, full c.license c.booking (c.use hi hg ht wt wi wg)
    (fun _ hn => MI.mem_cap.mp hn), c, h.toValid, hw⟩

namespace Win
variable {u : User (d.relay d.z W)} (h : Win u w i g)
include h

theorem film_eq (v) : d.film i g v = showpiece u (d.act i g) (here v) :=
  film_reply h.valid h.valid.bills u i g v

theorem symm_real (hi : d.Usable i) (hg : d.Trusted g) :
    symmetric (d.estate i g) := by
  intro x
  change (((d.film _ _ _).1 x.2).map KC.re).IsSymm
  rw [h.film_eq]
  exact (h.symm _ ((hg.wellPaid h.valid h.valid.bills hi u _).deposit.symm _) _).map _

theorem eco (x j k) :
    d.estate i g x j k =
    (∑ n ∈ MI.cap d.y.depth, gr u (d.act i g) n j k 0 (fun _ => x.1, x.2)).re := by
  change ((d.film _ _ _).1 x.2 j k).re = _
  rw [h.film_eq, show_fst, Matrix.sum_apply]
  rfl

theorem estate_arc {x : K → Spot}
    (path : ∀ n f, n ∈ (d.relay d.z W).D → u.root ⊤ n f →
      Arc (fun t => f 0 (fun _ => (x t).1, (x t).2))) :
    Arc (fun t => d.estate i g (x t)) := by
  intro j k
  simp only [h.eco]
  exact (Arc.sum fun n hn => path _ _ (h.cap n hn) (h.root hn j k)).re

theorem estate_width : UniformZ (w + d.fee) (d.estate i g) where
  lifts := by
    refine LiftsOn.matrix fun j k => ?_
    simp only [h.eco]
    refine (LiftsOn.sum fun n hn =>
      (h.receipt.porch.width (h.cap n hn) (h.root hn j k) 0).lifts.comp
        ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd)
        (fun _ _ => Set.mem_univ _)).re
  hol x _ a hx :=
    h.estate_arc fun _ _ hn hf => (h.receipt.porch.width hn hf 0).hol
      (fun _ => x.1, x.2) ((show Arc _ from fun _ => a.fst).pair a.snd)
      (fun _ ht => (high_pi_iff.mpr fun _ => High.fst (hx ht)).pair (High.snd (hx ht)))

variable [Lucid.LucidTheory]

theorem lifts :
    LiftsOn (Function.uncurry (d.energy i g)) {z | z.2 ∈ phase} := by
  unfold Function.uncurry energy
  simp only [h.film_eq, show_snd]
  exact (LiftsOn.sum fun n hn => ((h.ham hn).lifts 0).comp
    ((LiftsOn.const 0).pair ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd))
    (fun _ hz => hz)).re

theorem arc {x : K → Spot} {p : K → K4}
    (xa : Arc x) (pa : Arc p) (mem : ∀ t ∈ delta, ExactPrice 0 (p t))
    (path : ∀ n f, n ∈ (d.relay d.z W).D → u.root ⊤ n f →
      Arc (fun t => f 0 (fun _ => (x t).1, (x t).2)))
    (air : ∀ f, (d.relay d.z W).ether f →
      Arc (fun t => f 0 (fun _ => (x t).1, (x t).2, p t))) :
    Arc (fun t => d.energy i g (x t).1 ((x t).2, p t)) := by
  simp only [energy, h.film_eq, show_snd]
  refine Arc.re (Arc.sum fun n hn => ?_)
  refine (h.ham hn).arc (b := 0) (u := fun t => (0,(here (x t).1).2,(x t).2,p t))
    ((Arc.const 0).pair ((show Arc _ from fun _ => xa.fst).pair (xa.snd.pair pa)))
    (fun _ ht => mem _ ht) air ?_
  rintro _ ⟨_, hf, rfl⟩
  exact path _ _ (h.cap n hn) hf

theorem width : d.Width i g (w + d.fee) where
  estate := h.estate_width
  hol z hz y a mem := by
    have lift : Arc (fun t => (here (y t).1).2) := fun _ => a.fst
    have tilt (t) (ht : t ∈ delta) :
        High (w + d.fee) ((here (y t).1).2 - (here z.1).2) :=
      high_pi_iff.mpr fun _ => High.fst (mem ht)
    have le := (h.band.air h.valid).trans (le_add_of_nonneg_right d.fee_pos.le)
    have zero : 0 ≤ 1000 * d.toll.charge :=
      mul_nonneg (by norm_num) h.valid.toll.charge_pos.le
    unfold Function.uncurry
    refine h.arc (x := fun t => ((y t).1, (y t).2.1)) (p := fun t => (y t).2.2)
      (a.fst.pair a.snd.fst) a.snd.snd ?_ ?_ ?_
    · exact fun _ ht => phase_wide z.2 hz (disc_anti (zero.trans le) (High.snd (mem ht)))
    · intro n f hn hf
      exact (h.receipt.porch.width hn hf 0).hol ((here z.1).2, z.2.1) (lift.pair a.snd.fst)
        (fun _ ht => (tilt _ ht).pair (High.snd (mem ht)).fst)
    · intro f hf
      exact h.license.aperture.bandwidth.broad f hf (here z.1) z.2 hz (lift.pair a.snd)
        (fun _ ht => disc_anti le ((tilt _ ht).pair (High.snd (mem ht))))

theorem breeze [ArcTheory] (hW : d.Windy W) : d.Breeze i g (W.probes d.travel) where
  estate _ hx := h.estate_arc fun _ _ _ hf => h.receipt.feeds hf 0 _ hx
  energy {x p} hx pa mem glide := by
    refine h.arc ((hW.ok.test _).arc _ hx) pa mem
      (fun _ _ _ hf => h.receipt.feeds hf 0 _ hx) (fun f hf => ?_)
    refine Pool.arc hf (b := fun t => here (x t).1) (z := fun t => ((x t).2, p t)) pa ?_ ?_
    · obtain ⟨_, wid⟩ := h.license.aperture.bandwidth.fluid.width
      intro s hs c z
      exact ((wid _ (h.license.aperture.takes s hs) c.1).holAt (c.2,z)).comp
        ((HolAt.const _).pair HolAt.id)
    · rintro _ (⟨⟨j,k⟩,rfl⟩|⟨⟨j,k⟩,rfl⟩)
      · exact (glide _ _ (Cells.active j) k).mono fun _ g => g.1.ofK
      · exact (glide _ _ (Cells.active j) k).mono fun _ g => g.2.ofK

end Win

theorem Ready.win [ReceiptTheory] [Crown.Theory] [Score.Theory]
    (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g)
    (hw : d.Band w) (ht : d.Thin i w) (wt : UniformZ w g) :
    ∃ u, Win (d := d) (W := .empty) u w i g :=
  Docket.win h hi hg h.empty hw ht wt
    (fun _ _ _ _ _ _ _ _ h => h.elim) (fun _ h => h.elim)

end Docket

/-! ## Symmetry from exact rotation -/

section
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

abbrev mirrorMap : Map := ⟨.ident, true⟩

theorem conjugate {x : KC} (h : x = mirrorMap.scalar x) : x = x.re := by
  have e := congrArg KC.im h
  rw [Map.scalar_apply] at e
  change _ = (star x).im at e
  rw [KC.star_def, KC.conj_im] at e
  apply KC.ext
  · rw [KC.ofK_re]
  · rw [KC.ofK_im]; linarith only [e]

end

namespace Docket
variable [ReceiptTheory] [CrownTheory]

theorem Ready.mirror (h : d.Ready) (hi : d.Charged i) (hg : d.Trusted g) (v) :
    Kin mirrorMap Set.univ phase 1 (d.film i g v) (d.film i g v) := by
  have r := h.validPlot hi.toUsable hg h.toValid.bills v
  refine Plot.Like.kin (flip := fun _ _ => false) (full := fun _ _ => true) ?_ r r
  refine ⟨areas _, rfl, .refl .., fun _ _ => rfl, fun _ _ _ => .of_ident_iso rfl (.univ _), ?_⟩
  intro s a ha
  refine .global fun l e n z x => ?_
  rw [Map.scalar_apply]
  change i v s a l (xor e false) (xor n true) (z, Iso.ident.pos x) = star (i v s a l e n (z, x))
  rw [Bool.xor_false, Bool.xor_true, Iso.pos_ident]
  exact hi.real s a ha v l e n _

theorem Ready.real_estate (h : d.Ready) (hi : d.Charged i) (hg : d.Trusted g) (v) :
    (d.film i g v).1 = Crew.complexify (slice (d.estate i g) v) := by
  funext x
  have m := (h.mirror hi hg v).estate (Set.mem_univ x)
  rw [Map.mat_apply, show mirrorMap.iso = Iso.ident from rfl, Iso.mat_ident, Iso.pos_ident] at m
  exact Matrix.ext fun j k => conjugate (Matrix.ext_iff.mpr m j k)

theorem Ready.real_energy (h : d.Ready) (hi : d.Charged i) (hg : d.Trusted g) (v z)
    (hz : z ∈ phase) : (d.film i g v).2 z = d.energy i g v z := by
  apply conjugate
  simpa only [show mirrorMap.lift = Map.ident.lift from rfl, Map.lift_ident, one_pow, one_smul]
    using (h.mirror hi hg v).energy hz

theorem Ready.symmetry (h : d.Ready) (hi : d.Charged i) (hg : d.Trusted g)
    {v v' : K} {iso : Iso}
    (m : Kin ⟨iso,false⟩ Set.univ phase 1 (d.film i g v) (d.film i g v')) :
    d.Symmetry i g v v' iso where
  estate x := by
    have k := m.estate (Set.mem_univ x)
    rw [h.real_estate hi hg v, h.real_estate hi hg v', Crew.complexify,
      Crew.complexify, mat_complex] at k
    exact Matrix.ext (fun j k' => by
      have e := congrArg KC.re (Matrix.ext_iff.mpr k j k')
      simpa only [Matrix.map_apply, KC.ofK_re, slice] using e)
  energy x p hp := by
    have k := m.energy (show (x,p) ∈ phase from hp)
    rw [Map.lift, one_pow, one_smul, one_smul, Map.scalar_apply] at k
    exact congrArg KC.re k

theorem Ready.dilate (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g)
    (v x p a) (hp : ExactPrice 0 p) (ha : High 0 (a - 1)) :
    d.energy i g v (x, a • p) = a ^ 2 * d.energy i g v (x,p) := by
  have one : ExactPrice 0 (1:K) := .one
  have pa : ExactPrice 0 a := ⟨by simpa only [sub_add_cancel] using ha.price.add one.price,
    fun low => one.low (by simpa only [sub_sub_cancel] using low.sub ha)⟩
  have pos : 0 < a := by
    have k := ha.abs_lt one.low
    rw [abs_one, abs_lt] at k
    linarith only [k]
  obtain ⟨u, c⟩ := h.check h.toValid.bills
  have s := (CrownGeometry.dilate c.license pos (b := here v) (u := u) (phase_domain _ pa)
    (fun v => (d.cells.no_guest v).elim) (fun v => (d.cells.no_tone v).elim)).sync_self
    c.license c.booking (Agency.allows_zero _) (c.buy hi hg)
  have k := (reply_kin s (d := d.y.depth) fun _ h => h).energy
    (show (x,p) ∈ phase from hp)
  rw [← film_reply h.toValid h.toValid.bills u, Map.lift, Map.iso_ident,
    Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec, Map.scalar_ident] at k
  rw [energy, energy, k, KC.smul_re]

end Docket

/-! ## The extra symmetry -/

variable {v v' : K} {iso : Iso}

namespace Mirror
open Harvest

variable {ρ ρ' : Type} {e : Scenes ρ} {z z' : ρ → K}

abbrev Block (d : Docket) (i : Ink) (g : Sheet) (v : K) (e : Scenes ρ) (z : ρ → K) (f) :=
  Plot.Valid d.cells d.m
    ⟨fun s => (e s).stage ((), z), i v, d.lam, slice g v, f⟩

theorem actual [ReceiptTheory] (h : d.Ready) (hi : d.Usable i) (hg : d.Trusted g) (v) :
    Block d i g v d.scene (fun _ => v) (d.film i g v) :=
  h.validPlot hi hg h.toValid.bills v

theorem match_blocks [CrownTheory] {e' : Scenes ρ'} {z₂ : ρ' → K} {flip f f'}
    (hi : d.Usable i)
    (face : d.Faces e z e' z₂ iso flip)
    (turn : d.Turns i v v' iso flip)
    (bed : NomMatch iso Set.univ (slice g v) (slice g v'))
    (p : Block d i g v e z f) (q : Block d i g v' e' z₂ f') :
    Kin ⟨iso,false⟩ Set.univ phase 1 f f' := by
  refine Plot.Like.kin (full := fun _ _ => false) (flip := flip) ?_ p q
  refine ⟨areas _, rfl, bed, face.leaflet, face.cell, fun s a ha =>
      .of_solo ?_ (fun l => (hi.funded s a ha v l).txn)
        (fun l => (hi.funded s a ha v' l).txn)⟩
  intro l b n z x _ _ _
  rw [Map.scalar_apply, show xor n false = n by simp]
  exact turn s a ha l b n z x

theorem on_both [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [DSL.ChartTheory] [HullTheory] [CupTheory]
    [Lucid.LucidTheory] [Crown.Theory] [Score.Theory]
    (valid : d.Valid) (m : d.Echo e z z') (l : Left d v e z)
    (hi : d.Usable i) (hg : d.Trusted g) :
    ∃ f f', Block d i g v e z f ∧ Block d i g v e z' f' ∧
      f.1 = f'.1 ∧ Set.EqOn f.2 f'.2 phase := by
  obtain ⟨h, a, b, u, lic, bk, play, eq⟩ := bridge valid m l hi hg
  have at_scen (y) (hy : ∀ x, h (y, x) = g (v, x)) :
      Block d i g v e y (showpiece u (double d i v h).plays ((),y)) :=
    ⟨inferInstance, Unit, ρ, inferInstance, _, u, double d i v h, ((), y),
      ⟨lic, rfl, rfl, rfl, bk, play, rfl, congrArg Crew.complexify (funext hy), rfl⟩, rfl⟩
  obtain ⟨h₁,h₂⟩ := (full lic bk play (fun _ hn => MI.mem_cap.mp hn)).spike
    ((),z) ((),z') (eq _)
  exact ⟨_, _, at_scen z a, at_scen z' b, h₁, fun x hx =>
    h₂ x hx hx (fun _ hf => agree m hf x hx)⟩

end Mirror

open Marshal.Mirror Rotate.Mirror

variable [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [DSL.ChartTheory] [HullTheory] [CupTheory]
  [Lucid.LucidTheory] [Crown.Theory] [Score.Theory] [ReceiptTheory] [CrownTheory]

namespace Docket

theorem Ready.aligned (h : d.Ready) (hi : d.Charged i) (hg : d.Trusted g)
    (align : d.Aligned i v v' iso)
    (bed : NomMatch iso Set.univ (slice g v) (slice g v')) :
    d.Symmetry i g v v' iso := by
  apply h.symmetry hi hg
  have a := hi.toUsable
  have calls := actual h a hg
  rcases align with ⟨_, face, turn⟩|⟨⟨_, _, _, echo, l, r⟩, turn⟩
  · exact match_blocks a face turn bed (calls v) (calls v')
  obtain ⟨f, f', p, q, e, m⟩ := on_both h.toValid echo l a hg
  have front : Kin .ident Set.univ phase 1 (d.film i g v) f :=
    match_blocks a l
      (fun _ _ _ _ _ _ _ _ => by rw [Bool.xor_false, Iso.pos_ident]) (.refl ..) (calls v) p
  have back := match_blocks a r turn bed q (calls v')
  constructor
  · intro x hx
    rw [front.e hx, e]
    exact back.estate hx
  · intro z hz
    rw [front.ham hz, m hz]
    exact back.energy hz

end Docket
end Unary

public theorem merits
    [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [ArcTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [DSL.ChartTheory] [HullTheory] [CupTheory]
    [Lucid.LucidTheory] [Crown.Theory] [Score.Theory] [ReceiptTheory] [CrownTheory]
    [Crew.Theory] [Pen.SpotTheory] [Score.PriceTheory]
    [Invoice.Theory] [Invoice.Guarantee] [RawTheory] [RawTune] : Marshal.Theory where
  paid := by
    intro _ d i g h hi hg
    have a := hi.toUsable
    have w := h.toValid.band_top
    obtain ⟨_, k⟩ := h.win a hg w a.thin hg.width
    refine {
      film_estate := h.real_estate hi hg
      film_energy := h.real_energy hi hg
      symm := k.symm_real a hg
      load := fun x => (h.fund a hg x.1).load x.2 (Set.mem_univ _)
      price := fun v z hz => (h.fund a hg v).wave z ⟨hz, Set.mem_univ _⟩
      lifts := k.lifts
      width := fun wt it gt =>
        let ⟨_, m⟩ := h.win a hg wt it gt
        m.width
      breeze := fun windy worn ok =>
        let ⟨_, m⟩ := Docket.win h a hg windy w a.thin hg.width worn ok
        m.breeze windy
      dilate := h.dilate a hg
      aligned := h.aligned hi hg
      blackout := h.dark a hg
      lip := fun hg' v p hp x => ?_ }
    exact (h.constant (v := v) (U := Set.univ) a
      (fun _ _ => Set.subset_univ _) (fun _ _ _ _ _ _ _ => Set.mem_univ _)
      hg hg' (fun y _ => hp y)).load x (Set.mem_univ _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Marshal.merits

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
