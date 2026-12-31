module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortSong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImageHang
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Jewel

/-!
# Ordinary cells: rank and selected responses

Reflecting proof. (ADS hcell.) Apply the minstrel lemmas using detuning and
 density estimates and estimates for the momentum variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Variations of angular momentum

(ADS hcell.) At probe responses, to leading order momentum detects the axial signed input.
-/

section
open ZoomCalc

open Pack

open Ultra Pr Piper Screen

variable [Request] [Design] [Block] [Loom]

namespace Stem

theorem dEars_congr {s : Stem} {y z : Bud}
    (hl : y.lam = z.lam) (hx : y.X = z.X) : s.dEars y = s.dEars z := by
  apply difZ_congr_line
  refine Filter.Eventually.of_forall fun t => ?_
  funext i
  simp only [ears, Bud.σ, wave, put, Bud.add_X, Bud.add_lam, Bud.smul_X, Bud.smul_lam, hl, hx]

theorem Buffer.off [Through] [BarTheory] {s : Stem} {b q i} (h : s.Buffer b q)
    {y : Bud} (f : y.Fits s.can false q) (n : ¬s.Active i) :
    s.dEars y i = 0 := by
  have w : y.X (car i) = 0 :=
    not_not.mp fun nz => n ((port_car_positive h.deck.valid.basic i).mp (f.X.shot nz))
  have d : i ≠ 1 := by rintro rfl; exact n h.pin.1
  unfold dEars difZ
  split
  · rename_i e
    rw [← (e.choose_spec.apply i).difZ, ← difZ_dir_zero (fun x => (s.put x).ears i) s.toBud]
    apply difZ_congr_line
    refine Filter.Eventually.of_forall fun t => ?_
    simp [ears, wave, put, d, w]
  · exact (BarTheory.rack h).ear n

end Stem

namespace Seat.Minstrel

variable [Through]

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Sheaves] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]
variable [SolTheory] [Tide] [Chime] [PulseClearTheory] [FloodLaw]
variable [WhiskLaw]
variable {s : Seat} {M : Meter} (h : s.Minstrel M)
include h
variable {t : Tune} {χ : Signal}
local notation "z" => s.solve M
local notation "E" => ember s M.primary z
local notation "a" => Stem.reply E M.primary t χ
local notation "y" => s.refrain M t χ

theorem momentum
    (p : t.Play (E).can M.r s.ell χ) (k : Price M.k t.ears) :
    (E).dΩ (a).y = (E).dΩ (s.whiff z (0, y)) ∧
      (E).dEars (s.whiff z (0, y)) = t.ears := by
  have c := h.concert
  obtain ⟨α, x⟩ := (h.trill p).X
  rw [h.lam p] at x
  let d := s.dress z (0, y)
  let b := (E).swivel α
  have r := has_zero (h.pulse p k).fit
  have m := (c.dressed r).fits
  have l : (a).y.lam = (d.y + b.y).lam := by
    change _ = (s.whiff z (0, y)).lam + 0
    rw [h.lam p, c.whiff_lam r, add_zero]
  have v := WhiskLaw.variation c.ready (Bool.false_le _)
  constructor
  · rw [Stem.dΩ_congr l x, v.dΩ_add m (c.bend _).fits, show (E).dΩ b.y = 0 from v.dΩ_phase _, add_zero]
    rfl
  have g := h.kick_hum p
  have u := h.gig.perfect.kit (Bool.false_le _) (Bool.false_le _) le_rfl h.gig.top_r
  rw [← show (t.kick E χ).y.nu = t.ears by cases t <;> rfl]
  funext i
  by_cases e : (E).Active i
  · rw [← u.out_back g.fits, Stem.port_nu, ite_eq_left e, ← Stem.reply, Stem.dEars_congr l x]
    change (E).dEars d.y i = (E).dEars (d+b).y i
    have lift (j : Aux) : (E).dEars j.y i = ((E).out false j).y.nu i := by
      rw [Stem.port_nu, ite_eq_left e]
    rw [lift, lift, c.exam.out_add _ m (c.bend α).fits, c.ready_up.angle c.solved]
    exact (add_zero _).symm
  · have n : ¬s.Active i := by
      change ¬(s.board.flag i ≠ 0)
      rw [← h.flag]; exact e
    exact (c.buffer.off m e).trans (g.nu n).symm

end Seat.Minstrel

end

/-!
## Voices and angular donors

(ADS hcell.) At ordinary solved cells.
-/

section
open ZoomCalc

open Pack

open Ultra Pr Piper Screen WGeo Hart Tone Palette Angle
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Through]
variable [Book] [Prime] [Selection] [Limit] [Hart.Theory]

theorem makeEmberTone [Palette] [Deck] [Developed] : EmberTone where
  get hq e ht hs α := by
    obtain ⟨p, h⟩ := Developed.get hq ht hs
    rw [h.stem, ← h.ell]
    refine ⟨_, p.front α, p.drift α, h.reach.ell_price, ?_, rfl⟩
    have u : p.sat = p.r := by
      rw [Reel.sat, h.ts, e, valZ_top_iff.mpr rfl, EReal.toReal_top, add_zero]
    simpa only [u] using (Deck.station h.reach α).hot

variable [Dens.Theory] [Image] [WhiskLaw]

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitTheory] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]
variable [SolTheory] [Tide] [Chime] [PulseClearTheory] [FloodLaw]

namespace Reel

private theorem probe_soft {t : Tune} (e : t.Probe) : softTune t := by
  cases t <;> trivial

variable {p : Reel} {α : K}
local notation "s" => p.front α
local notation "X" => p.stem α
local notation "m" => p.meter

theorem Station.pitch (h : p.Station α) (z : p.knob 0 = 0) : (s).Minstrel m :=
  ⟨h.head, h.dial z, h.half⟩

theorem Station.voice (h : p.Station α) (z : p.knob 0 = 0) :
    (X).Voice false p.r p.ell table p.reed :=
  (h.pitch z).voice h.stage.spaced fun _ i e =>
    Dens.Theory.notes h.reach _ _ i (probe_soft e)

theorem Station.sings (h : p.Station α) {i} (w : p.used i) : (X).Active (col i) :=
  (h.active _).mpr ⟨i, w, rfl⟩

/-- Exposed portions of endpoint data. -/
structure Choir (p : Reel) (α : K) (q : Port) (x : Dye) : Prop where
  station : p.Station α
  zero : p.knob 0 = 0
  finish : p.Finish q.vert
  stem : x.stem = p.stem α
  beta : x.beta = p.beta
  ell : p.ell = q.ell

namespace Choir
variable {q : Port} {x : Dye} (h : Choir p α q x)
include h

theorem minstrel : (s).Minstrel m := h.station.pitch h.zero

theorem active : x.stem.Active 1 ∧ x.stem.Active 2 := by
  rw [h.stem]
  exact ⟨h.station.sings (i := .narrow) (.inl (by decide)),
    h.station.sings (i := .broad) (.inl (by decide))⟩

theorem impact_narrow : (s).β 1 = 1 :=
  wire_col (p := p) (i := .narrow) (.inl (by decide)) 1 Species.σ

theorem impact_broad : (s).β 2 = -1 :=
  wire_col (p := p) (i := .broad) (.inl (by decide)) 1 Species.σ

theorem delta : x.deltaEar = (2 * x.beta)⁻¹ := by
  rw [Dye.deltaEar, h.stem]
  change (_ * (s).board.impact 1)⁻¹ = _
  have a : (s).Active 1 := h.station.sings (i := .narrow) (.inl (by decide))
  rw [h.station.hot.beta a, h.impact_narrow, mul_one]

theorem mass : ExactPrice 0 p.σ := by
  rw [← h.station.mass]
  exact h.minstrel.concert.sigma.2

theorem beta_exact (e : q.vert = 1) : ExactPrice (-1+a₀/2) x.beta := by
  rcases h.finish.2 with g|g
  · rw [h.beta, Reel.beta, g.1]
    simpa only [zero_add] using h.mass.mul (.mon (-1+a₀/2))
  · exact (one_ne_zero (e.symm.trans g.1)).elim

theorem delta_exact (e : q.vert = 1) : ExactPrice (-(-1+a₀/2)) x.deltaEar := by
  rw [h.delta]
  simpa only [zero_add] using (two_exact.mul (h.beta_exact e)).inv

theorem soft {t : Tune} (w : t.Allowed x q) : softTune t := by
  cases t
  case shove =>
    rw [w.2.2.2]
    exact (h.delta_exact w.2.1).price.high (by price [])
  all_goals trivial

theorem cost {t : Tune} (w : t.Allowed x q) : Price (m).k t.ears := by
  have r := h.station.reach
  have d : p.height ≤ -(-1+a₀/2) := by
    obtain ⟨_, v⟩ := exists_exact r.k_ne
    rw [Reel.height, exactPrice_iff_valZ.mp v, EReal.toReal_coe]
    exact neg_le_neg (r.k_price.le v.low)
  cases t
  case shove =>
    rw [w.2.2.2, Tune.ears]
    have u (i : Clr) : Price (m).k (Pi.single i x.deltaEar : Word) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact (h.delta_exact w.2.1).price.mono d
      · exact Price.zero
    exact (u _).sub (u _)
  all_goals exact Price.zero

omit h in
private theorem rot (r : KS3) : r.rotate * r.rotateᵀ = 1 := by
  apply mul_eq_one_comm.mpr
  ext i j
  have k := r.rotate_dot (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm, Pi.single_apply, Matrix.mulVec, dotProduct]
    using k

theorem axis : x.beta * (s).massAxis (Tune.shove x.deltaEar).ears =
    (2 * x.beta) / (2 * x.beta) := by
  have u : (1 : Clr) ≠ 0 := mt (col_injective (a₁ := .narrow) (a₂ := .sat)) (by decide)
  have v : (2 : Clr) ≠ 0 := mt (col_injective (a₁ := .broad) (a₂ := .sat)) (by decide)
  simp [Seat.massAxis, Tune.ears, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, u, v,
    h.impact_narrow, h.impact_broad, h.delta]
  ring

variable {t : Tune} {χ : Signal}
variable (w : t.Allowed x q) (g : t.Play x.stem.can p.r q.ell χ)
include g

theorem play : t.Play ((s).ember (m).primary ((s).solve m)).can (m).r (s).ell χ := by
  rw [h.stem, ← h.ell] at g
  exact g

theorem fits : t.Fits (s).board := h.minstrel.fits_board (h.play g)

include w

theorem score : p.reed.sound x.stem.can q.ell t (x.stem.reply false t χ) := by
  rw [h.stem, ← h.ell]
  exact h.minstrel.score h.station.stage.spaced (h.play g) (h.cost w)
    (Dens.Theory.notes h.station.reach α t (h.fits g) (h.soft w))

theorem image :
    (s).Print m X ((s).whiff (p.drift α) (0, (s).refrain m t χ)) 0 ((s).hammer t) :=
  h.station.imprint (h.fits g) (h.soft w) (h.minstrel.pulse (h.play g) (h.cost w))

theorem note : Pastiche p.ell ((s).stave t) (x.note t χ) := by
  have u : (X).dρ ((X).reply false t χ).y = _ := h.minstrel.density (h.play g)
  rw [Dye.note, h.stem, u]
  exact (h.image w g).pastiche

theorem momentum :
    High 0 (x.beta • x.stem.dΩ (x.stem.reply false t χ).y -
      (x.beta * (s).massAxis t.ears) • x.stem.body 2) := by
  rw [h.stem]
  have d := (h.image w g).dΩ rfl
  have uv := h.minstrel.momentum (h.play g) (h.cost w)
  let a := (s).whiff (p.drift α) (0, (s).refrain m t χ)
  change (X).dΩ ((X).reply false t χ).y = (X).dΩ a ∧ (X).dEars a = _ at uv
  rw [uv.1]
  rw [uv.2] at d
  have b : Price (-1+a₀/2) x.beta := by
    rw [h.beta]
    simpa only [zero_add, Reel.beta] using h.mass.price.mul h.station.reach.right
  have l : 0 < -1+a₀/2 + (0 + ((m).r - 40*(m).H)) := by
    simp only [Meter.H, Meter.a, Reel.meter, Bool.false_eq_true, ↓reduceIte]
    price [h.station.reach.r_lo]
  have u := (b.smul ((port_rotate (X).can.frm).mulVec d)).high l
  have col (v : K) :
      KS3.rotate (X).can.frm *ᵥ Pi.single 2 v = v • (X).body 2 := by
    ext i
    simp [Matrix.mulVec, Stem.body, mul_comm]
  rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, rot, Matrix.one_mulVec, col, smul_sub,
    smul_smul] at u

omit g w

theorem encore :
    x.Encore q p.σ p.r (Dens.Theory.broad p.ell p.ts) p.reed := by
  have r := Dens.Theory.readings h.station.reach h.finish α
  have o : Pastiche p.ell ((s).paint 0 0) (x.stem.bodyRead x.stem.ρ) := by
    rw [h.stem]
    exact h.station.portrait.pastiche
  have sky : Tune.sky.Play x.stem.can p.r q.ell 0 := by
    constructor; · trivial
    all_goals intro e; cases e
  have c := h.note (by trivial) sky
  refine {
    active := h.active
    sound := h.score
    momentum := ?_
    clean := by rw [← h.ell]; exact r.clean o c
    add_tap := fun e k => by
      rw [← h.ell]
      exact r.add_tap o c (h.fits e) (h.note (by trivial) e) k
    probe := ?_
    hush := fun e => by rw [← h.ell]; exact r.hush (h.note (by trivial) e)
    shove := ?_ }
  · intro t χ w g
    have u := h.momentum w g
    cases t
    case shove δ =>
      obtain rfl : δ = x.deltaEar := w.2.2.2
      rw [h.axis, div_self (mul_ne_zero two_ne_zero (h.beta_exact w.2.1).ne_zero), one_smul] at u
      exact u
    all_goals simpa only [Tune.ears, Seat.massAxis, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_smul] using u
  · intro t χ a i g k
    have w : t.Allowed x q := by cases t <;> trivial
    rw [← h.ell]
    exact r.probe (h.fits g) (probe_soft i) (h.note w g) k
  · intro δ w
    have g : (Tune.shove δ).Play x.stem.can p.r q.ell 0 := by
      constructor; · exact h.active
      all_goals intro e; cases e
    rw [← h.ell]
    exact r.shove (h.soft w) (h.note w g)

end Choir
end Reel

variable [Palette] [PaletteAngle] [PaletteGlue] [Deck] [Developed]

@[instance_reducible] def makeProbeTone : ProbeTone where
  table := Reel.table
  static := by rw [Reel.table, ite_eq_left rfl]
  get {q t σ r} hq ht hs e α := by
    obtain ⟨p, u⟩ := Developed.get hq ht hs
    rw [← u.ell] at e
    obtain rfl : r = p.r := by rw [Reel.r, exactPrice_iff_valZ.mp e, EReal.toReal_coe]
    have h := Deck.station u.reach α
    dsimp only
    rw [u.stem]
    refine ⟨h.sings (i := .outer (true, true)) (.inl (by decide)), p.reed, ?_, fun _ w _ => ?_⟩
    · rw [← u.ell]
      exact h.voice u.knob
    · have z : p.Choir α q (go q t σ α) := ⟨h, u.knob, u.finish w, u.stem α, u.beta α, u.ell⟩
      rw [PaletteGlue.broad, ← u.ell, ← u.ts]
      simpa only [u.mass] using z.encore

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Mem.makeEmberTone
  SmoothBranching.ADS.Wave.Mem.makeProbeTone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
