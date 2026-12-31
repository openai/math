module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Playing in the hard band

Proof of `LongTheory`.

* First set up the stage, with seats at nearby pitches. Playing at
  a long word is the vacant case below; playing a short primary
  with a slot gives better control.
* `Platform.pinned`: in the latter case the pin sits on a narrow
  sector at the oval level and contributes no non-characteristic
  packets.
* So both cases meet the dual recital conditions; get `Transit`.
* And in both cases we can do better when the source itself
  respects the oval. Thus runs are available also with insertions.
* The off-turn packet cost follows directly from the mode
  approximation by planes and the carrier amplitude calculation:
  retune exactly and obtain the correct cost even in the longitudinal
  components. For retuning we use uniqueness after light elimination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
section

open ZoomCalc
open scoped Matrix

/-! ## The junction setting -/

section StageSection
variable [Zoom] [Request] [Design] [Forecast]

/-- The smaller width cost here, as in the thin sectors of
`Mode.Ensemble` at a timber. -/
abbrev margin (s : Stage) := s.fy s.b'

abbrev dilation (s : Stage) := s.fy ((1 - s.β)/2)

abbrev vacantLoss (s : Stage) := s.fy 0.1 + s.overhead

theorem margin_le (s : Stage) : margin s ≤ s.bandN/4 := by eprice [s.weight_pos]

theorem band_pos (s : Stage) : 0 < s.bandN := by eprice [s.weight_pos]

theorem small_margin (s : Stage) : margin s ≤ s.bandN/2 := by
  linarith only [margin_le s, band_pos s]

theorem pitch_nonneg (s : Stage) : 0 ≤ s.pitchR := by eprice [s.weight_pos]

theorem dilution (s : Stage) : 19*s.pitchR + 6*margin s < dilation s := by
  eprice [s.weight_pos]

theorem transit_cost (s : Stage) {loss} (small : loss ≤ vacantLoss s) :
    detectPrice s.bandN s.pitchR + reachPrice s.bandN s.pitchR loss ≤ s.fy 0.2 := by
  suffices detectPrice s.bandN s.pitchR +
      reachPrice s.bandN s.pitchR (vacantLoss s) ≤ s.fy 0.2 by
    unfold reachPrice at *
    linarith only [small, this]
  unfold detectPrice reachPrice fee
  eprice [s.weight_pos]

theorem pinned_loss (s : Stage) : s.pinLoss ≤ vacantLoss s := by eprice [s.weight_pos]

theorem vacant_lo (s : Stage) : 0 ≤ s.fy 0.1 := by eprice [s.weight_pos]

structure Platform (s : Stage) (t : Keyboard) : Prop where
  law : StageLaw s
  valid : t.G.Valid
  hall {y} (hy : Price (-s.pitchR) y) : Hall s.toPlane (margin s) (t.G.site s.toPlane y)
  tau : Price (-s.fy s.geom) s.τ
  board : Mode.Board s t
  hard : HardLaws s t

variable {s : Stage}

theorem platform [ProfileTheory] [HardTheory] [ModeTheory]
    (hs : s.Valid) {G} (hg : s.Timber G) :
    Platform s (s.keys G) := by
  have law := hs.fieldStage
  have tape := law.plane.fieldTape
  have α : ExactPrice (dilation s) s.α := .mon _
  have coat := tape.coat_pen hg α
  refine ⟨law, coat.toValid, ?_, hs.frame.drift.τ_price,
    (ModeTheory.ensemble hs).keys hg, HardTheory.actual hs hg⟩
  have m : 0 ≤ margin s := law.plane.nonneg
  have r := pitch_nonneg s
  have d := dilution s
  intro y hy
  have here := coat.field.site law.plane
    (hy.mono (by change margin s - dilation s - margin s ≤ _; linarith only [m, r, d]))
  have small : margin s - dilation s ≤ margin s := by linarith only [m, r, d]
  have bound : s.pitchR + 6*margin s < dilation s := by linarith only [r, d]
  have bridge := fun (X : X4) (hx : Price 0 (X 2)) =>
    tape.tape_site hg α le_rfl r bound hy (hx.mono (neg_nonpos.mpr r))
  exact hall law.plane tape here.toValid here.toValid.fieldCost here.field small bridge r
    (by change 18*s.pitchR < dilation s - s.pitchR - 6*margin s; linarith only [d])

variable {n : Note} {l : Label} {y : K}

theorem quiet (hn : s.Tuned n) : Quiet s.toPlane s.bandN n :=
  ((Price.mon _).mul hn.near).high (by eprice [s.weight_pos])

theorem spin (hn : s.Tuned n) : Price 0 n.spin := by
  rcases (show n.spin = 1 ∨ n.spin = -1 from hn.valid.spin) with h|h
  · exact h.symm ▸ Price.one
  · exact h.symm ▸ Price.one.neg

theorem voice (hn : s.Tuned n) : Voice.Valid n.lab n.2 :=
  ⟨hn.valid.spin, hn.valid.int, hn.valid.nonneg,
    by change IntK (n.key - n.key); rw [sub_self]; exact .zero⟩

theorem denZero (s : Stage) (y : K) : s.siteDen y (0 : MF) = 0 := by
  funext
  simp [Plane.siteDen]

abbrev seatOf (s : Stage) (y : K) (l : Label) :=
  Seat s.toPlane (margin s) s.bandN s.pitchR y l

structure Position (s : Stage) (t : Keyboard) (y : K) (l : Label) (Y : MF)
    (loss : ℝ) : Prop
    extends Recital s.toPlane (margin s) s.bandN s.pitchR y l t.G Y loss where
  cost : loss ≤ vacantLoss s

variable {t : Keyboard}

namespace Platform

variable [ProfileTheory] (d : Platform s t)
include d

theorem seated (loud : Loud s.bandN (s.retune y l)) (hy : Price (-s.pitchR) y) :
    seatOf s y l :=
  ⟨⟨loud, d.law.plane, band_pos s, small_margin s⟩,
    d.law.plane.fieldTape, d.law.plane.fieldSite, pitch_nonneg s, hy⟩

theorem seat (aud : s.Audible l) (charge : ExactPrice (-s.bandN) l.q)
    (near : Price 0 (l.pitch-y)) : seatOf s y l := by
  refine d.seated ⟨charge, ?_⟩ ?_
  · rwa [s.pitch_retune y charge.ne_zero]
  · simpa using aud.pitch.sub (near.mono (neg_nonpos.mpr (pitch_nonneg s)))

variable [PlaneTheory] [SW.Theory] [IntegrationTheory] [GenericTheory] [ArcTheory]
  [FilterTheory] [TransferTheory] [FourierTheory]

theorem position (seat : seatOf s y l) {Y : MF} {loss : ℝ}
    (pass : t.G.Pass l Y (s.hard l) loss)
    (pure : Pure s.bandN (Null s.toPlane) (s.siteDen y Y))
    (bound : loss ≤ vacantLoss s) : Position s t y l Y loss :=
  ⟨⟨seat, pass, d.valid.field.toCovarianceLaw, (d.hall seat.at_y).valid.field.toCurrentLaw,
    (d.hall seat.at_y).law seat.width, pure⟩, bound⟩

theorem vacant (seat : seatOf s y l)
    (aud : s.Audible l) (gap : s.Gap l (s.fy 0.1)) :
    Position s t y l 0 (vacantLoss s) ∧
      ∀ a, AnchorLevel s.toPlane (margin s) s.bandN l t.G 0 a := by
  refine ⟨d.position seat (d.hard.vacant aud (vacant_lo s) le_rfl gap) ?_ le_rfl,
    fun a => ⟨0, ?_⟩⟩
  · rw [denZero]
    exact fun _ h => h.zero.elim
  · intro f sym hard L W lo hi sec
    exact (d.board.vacant aud (vacant_lo s) le_rfl gap).sector a 0 lo hi
      (d.law.wide aud hard) sym (fun _ => rfl) sec

variable [PacketTheory] [ModeTheory] [ElemTheory]

theorem pinned {i : Voice} (seat : seatOf s y l)
    (v : i.Valid l) (hn : s.Tuned (l.note i)) :
    Position s t y l (t.pin (l.note i)) s.pinLoss ∧
      AnchorLevel s.toPlane (margin s) s.bandN l t.G (t.pin (l.note i)) i.level := by
  have aud : s.Audible l := ⟨hn.audible.top, hn.audible.low, hn.audible.pitch⟩
  have pass := d.hard.pinned v hn
  have retained := d.board.retained v hn
  have pin := seat.narrow (quiet hn) rfl (spin hn) pass.slot retained.pin_sector
  refine ⟨d.position seat pass (fun hx h => (pin.2 hx h).1) (pinned_loss s), i.key, ?_⟩
  intro f sym hard L W lo hi sec
  exact retained.sector lo hi (d.law.wide aud hard) sym (fun _ => rfl) sec

end Platform

/-! ## Packet transfer -/

theorem transit_neg {u f} (tr : Transit s u (-f)) : Transit s u f where
  elliptic hx h low := (tr.elliptic hx h low).neg
  characteristic hx h high := by
    obtain ⟨X, k, a, b, g⟩ := tr.characteristic hx h high
    exact ⟨X, k, a, b, g.neg⟩

namespace Position

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [FourierTheory]

variable {Y : MF} {loss : ℝ}

theorem transit (d : Position s t y l Y loss) {u f}
    (h : (Port.atSite s.bandN s.toPlane y l t.G Y).Response f u) :
    Transit s u f where
  elliptic hx g low := d.off h hx g low
  characteristic hx g high := by
    obtain ⟨X, k, a, b, g⟩ := d.characteristic h hx g high
    exact ⟨X, k, a, b, g.mono (by rw [add_assoc]; exact add_le_add_right (transit_cost s d.cost) _)⟩

theorem transfer (d : Position s t y l Y loss) : Transfer s t.G y l Y :=
  fun _ hard sym => d.transit (d.answer hard sym)

theorem residual [ProfileTheory]
    (d : Position s t y l (0 : MF) loss) (hh : Hall s.toPlane (margin s) (t.G.site s.toPlane y))
    {u} (light : Light u) (hard : s.hard l (s.siteF (-y) u)) :
    Transit s u (keepOff 1 ((t.G.site s.toPlane y).L u)) := by
  refine transit_neg (d.transit (Port.residual hh d.gap.le hh.valid.field.toHessLaw ?_ ?_ light))
  · simp only [Port.atSite, denZero, keepOff_zero]
  · have h := d.F_iff.mpr hard
    rw [← d.site.add_siteF, neg_add_cancel, d.site.zero_siteF] at h
    exact h

end Position

/-! ## Carriers and insertions -/

theorem Runs.add_smul {u v} (hu : Runs s y n l u) (hv : Runs s y n l v)
    (c : KC) : Runs s y n l (u + c • v) where
  hard := hu.hard.add (hv.hard.const_smul c)
  oval hx h := by
    have e : s.siteF y (u + c • v) = s.siteF y u + c • s.siteF y v := by
      funext
      simp [Plane.siteF, add_mul, mul_add]
    obtain ⟨p, hp⟩ := exists_price c
    rw [e] at h
    exact h.add.elim (hu.oval hx) (fun h => hv.oval hx (h.smul hp))

namespace Platform

variable (d : Platform s t) (hn : s.Tuned n)
include d hn

theorem Xhard : s.hard n.lab (t.X n) :=
  (d.hard.pinned (voice hn) hn).maps .zero .zero
    (fun e => (d.hard.pin_ne hn e).elim)

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [FourierTheory]

variable (seat : seatOf s y n.lab)
include seat

theorem ring : Pure s.bandN
    (Ringing s.toPlane s.bandN (s.retune y n.lab) n.level)
    (s.siteF y (t.X n)) :=
  (seat.narrow (quiet hn) rfl (spin hn) (d.Xhard hn)
    (d.board.retained (voice hn) hn).X_sector).1

theorem wave : Runs s y n n.lab (t.X n) :=
  seat.runs (d.Xhard hn) hn.level (.self seat.toLoud) (d.ring hn seat)

variable [ProfileTheory]

/-- Insert a slow perturbation, asking for zero slot reading.
The label may change but not the two large frequency components
at leading order in the seat frame. -/
theorem perturb {H} (reg : Reg H) (sym : SymF H) {l' : Label}
    (flo : Flo l' H) (hol : InsertHol s y H) (ptr : n.lab + l' = l)
    (uni : Unison s.bandN (s.retune y l) (s.retune y n.lab))
    {Y loss} (pos : Position s t y l Y loss)
    (anchor : AnchorLevel s.toPlane (margin s) s.bandN l t.G Y n.level) :
    let f := t.G.D2 H (t.X n)
    let a := t.G.answer Y f 0
    Runs s y n l a.1 ∧ t.G.Clean l Y f 0 a.1 a.2 := by
  have tone := seat.F_iff.mpr (d.Xhard hn)
  have r : Pure s.bandN (Ringing s.toPlane s.bandN (s.retune y l) n.level)
      (s.siteF y (t.X n)) :=
    fun hx h => (uni.ring seat.toLoud (venue seat.plane hx)
      seat.pos.le hn.level (tone.freq h)).mpr (d.ring hn seat hx h)
  have x := (d.board.playing hn).clean
  have ⟨hf, sf, rf⟩ :=
    pos.drive (d.hall seat.at_y) pos.cov d.valid.field.toHessLaw
      (margin_le s) (by linarith only [seat.pos]) reg sym flo hol ptr x.profile tone x.light.1 r
  exact ⟨pos.runs (pos.solve.maps hf sf (fun _ => rfl)) hn.level uni
    (pos.ring (pos.answer hf sf) anchor rf), pos.solve.solves hf sf (fun _ => rfl)⟩

variable [SW.Theory]

theorem var {H} (reg : Reg H) (sym : SymF H) (still : Still H) (hol : InsertHol s y H) :
    Runs s y n n.lab (t.XVar H n) := by
  obtain ⟨pos, anchor⟩ := d.pinned seat (voice hn) hn
  change Position _ _ _ _ (t.pin n) _ at pos
  obtain ⟨run, clean⟩ := d.perturb hn seat reg sym still.flo hol (add_zero _)
    (.self seat.toLoud) pos anchor
  have law := d.valid.field
  have eq := law.answer_of_clean (law.clean_add clean
    (law.clean_smul (d.board.playing hn).clean (t.a H (t.reed n))))
  rw [smul_zero, add_zero, mul_one, zero_add] at eq
  rw [Keyboard.XVar, eq]
  exact run.add_smul (d.wave hn seat) _

theorem beat {H} (reg : Reg H) (sym : SymF H) (flo : Flo l H) (hol : InsertHol s y H)
    (q : Price (-s.bandN / 4) l.q) (b : Price (-s.bandN / 4) (s.retune y l).b)
    (aud : s.Audible (n.lab + l)) (gap : s.Gap (n.lab + l) (s.fy 0.1)) :
    Runs s y n (n.lab + l) (t.XBeat H n) := by
  have uni : Unison s.bandN (s.retune y (n.lab+l)) (s.retune y n.lab) := by
    have e : -s.bandN < -s.bandN / 4 := by linarith only [seat.pos]
    rw [s.retune_add]
    exact .plus seat.toLoud (b.high e) (q.high e)
  obtain ⟨pos, anchor⟩ := d.vacant
    (d.seated (uni.loud seat.toLoud) seat.at_y) aud gap
  exact (d.perturb hn seat reg sym flo hol rfl uni pos (anchor _)).1

end Platform

end StageSection

/-! ## Retuning the plane wave

We give a short proof avoiding detailed transformations of the
longitudinal terms in a wave. A circular extension is determined
by its screen components and by the fact that its projected linear
density is a screen polarization (recovery after eliminating the
auxiliary equations). These conditions transport to any site.
-/

section Retune

variable [Zoom]

def Transverse (A : KM) : Prop :=
  ∀ ⦃i j⦄, (i = 3 ∨ j = 3 ∨ i = 1 ∨ j = 1) → A i j = 0

theorem transverse_circ (σ a : K) : Transverse (Plane.circ σ a) := by
  rintro i j (rfl|rfl|rfl|rfl) <;> simp [Plane.circ, Plane.pol]

theorem pair_single (A : KM) (i j) :
    EE.pair (Matrix.single i j 1) A = A i j := by
  simp [EE.pair, Matrix.single_apply, ite_and, Finset.sum_ite_irrel]

variable {w : ℝ} {p : Plane} {n : Note} {l : Label} {σ : K}

section
variable [PlaneTheory] (hp : p.Valid w)
include hp

theorem jac_screen (y X) {i j} (hi : i ≠ 1) (hj : j ≠ 3) :
    fwd p y X i j = (1 : KM) i j := by
  rw [fwd, hp.geometry.site_jac, Matrix.map_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | rw [ite_eq_left rfl]; exact map_one _
    | rw [ite_eq_right (by decide)]; exact map_zero _

theorem screen_site (y X) (u : MF)
    (zero : ∀ Z i j, (i = 1 ∨ j = 1) → u Z i j = 0)
    {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    p.siteF y u X i j = u (p.site y X) i j := by
  let B := u (p.site y X)
  suffices p.siteF y u X i j = ((1 : KM)ᵀ * B * (1 : KM)) i j by simpa using this
  rw [Seat.F_eq]
  simp only [wrap, Plane.centered, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, B]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = 1 ∨ a = 1
  · simp [zero _ _ _ h]
  push Not at h
  rw [jac_screen hp _ _ h.1 hi, jac_screen hp _ _ h.2 hj]

theorem transverse_site (y X) (u : MF)
    (zero : ∀ Z i j, (i = 1 ∨ j = 1) → u Z i j = 0)
    {A} (h : Transverse A) :
    EE.pair (p.siteF y u X) A = EE.pair (u (p.site y X)) A := by
  rw [EE.pair, EE.pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = 3
  · rw [h (.inl hi), mul_zero, mul_zero]
  by_cases hj : j = 3
  · rw [h (.inr (.inl hj)), mul_zero, mul_zero]
  rw [screen_site hp _ _ _ zero hi hj]

theorem component_site (y σ) {u} (hu : Light u) :
    p.component σ (p.siteF y u) = p.centered y (p.component σ u) := by
  funext
  rw [Plane.centered, Plane.component, EE.pair_comm,
    transverse_site hp _ _ _ _ (transverse_circ ..), EE.pair_comm]
  · rfl
  · rintro Z i j (rfl|rfl)
    · exact hu.row ..
    · exact hu.col ..

variable [ProfileTheory]

theorem den_site (y) {v} (hv : ∀ X, Transverse (v X)) :
    keepOff 1 (p.siteDen y v) = p.centered y v := by
  ext X i j : 2
  rw [keepOff, Matrix.of_apply]
  split
  · next e => exact (hv _ (.inr (.inr e))).symm
  next e =>
    let f : MF := fun _ => Matrix.single i j 1
    have eq := hp.fieldSite.pair_site (p.siteF (-y) f) v y X
    push Not at e
    have zero : ∀ Z a b, (a = 1 ∨ b = 1) → f Z a b = 0 := by
      rintro Z a b (rfl|rfl) <;> simp [f, e.1, e.2]
    rw [← hp.fieldSite.add_siteF, neg_add_cancel, hp.fieldSite.zero_siteF,
      transverse_site hp _ _ _ zero (hv _)] at eq
    simpa only [f, Plane.centered, pair_single] using eq

theorem toneDen_site (y σ v) :
    keepOff 1 (p.siteDen y (p.toneDen σ v)) =
      p.toneDen σ (p.centered y v) := by
  rw [den_site hp]
  · rfl
  · intro X i j e
    rw [Plane.toneDen, Matrix.smul_apply, Matrix.smul_apply, transverse_circ _ _ e]
    simp

end

/-- Characterization by screen components and projected density. -/
structure Extension (p : Plane) (l : Label) (σ : K) (v : K4 → KC) (u : MF) : Prop where
  profile : Profile l u
  light : Light u
  pos : p.component σ u = v
  neg : p.component (-σ) u = 0
  density : ∃ r, keepOff 1 (p.rest.L u) = p.toneDen σ r

variable {v : K4 → KC} {u : MF}

theorem extension (law : p.LightLaws l) (spin : σ = 1 ∨ σ = -1)
    (pr : Profile l v) :
    Extension p l σ v (p.extend l σ v) :=
  ⟨(law.extension spin pr).1, (law.extension spin pr).2,
    (law.component_ext spin v).1, (law.component_ext spin v).2,
    _, law.density spin pr⟩

theorem toneDen_zero (p : Plane) (σ) : p.toneDen σ 0 = 0 := by
  funext; simp [Plane.toneDen]

theorem Extension.recover (h : Extension p l σ v u)
    (law : p.LightLaws l) (spin : σ = 1 ∨ σ = -1) :
    u = p.aux l 0 + p.extend l 1 (p.component 1 u) +
      p.extend l (-1) (p.component (-1) u) := by
  obtain ⟨r, eq⟩ := h.density
  have : ∃ a b, keepOff 1 (p.rest.L u + 0) = p.toneDen 1 a + p.toneDen (-1) b := by
    rcases spin with rfl|rfl
    · exact ⟨r, 0, by simp [eq, toneDen_zero]⟩
    · exact ⟨0, r, by simp [eq, toneDen_zero]⟩
  obtain ⟨_, _, E⟩ := this
  exact (law.recover .zero .zero h.profile h.light E).1

theorem Extension.unique {u'} (h : Extension p l σ v u) (k : Extension p l σ v u')
    (law : p.LightLaws l) (spin : σ = 1 ∨ σ = -1) : u = u' := by
  rw [h.recover law spin, k.recover law spin]
  have a := h.pos.trans k.pos.symm
  have b := h.neg.trans k.neg.symm
  rcases spin with rfl|rfl
  · rw [a, b]
  · rw [neg_neg] at b
    rw [a, b]

variable [PlaneTheory] [ProfileTheory]

theorem Extension.site (h : Extension p l σ v u) (hp : p.Valid w) (y) :
    Extension p (p.retune y l) σ (p.centered y v) (p.siteF y u) where
  profile := hp.fieldSite.profile_siteF h.profile _
  light := hp.fieldSite.light_siteF h.light _
  pos := by rw [component_site hp _ _ h.light, h.pos]
  neg := by rw [component_site hp _ _ h.light, h.neg]; rfl
  density := by
    obtain ⟨r, eq⟩ := h.density
    have he := hp.geometry.valid.field.L_site hp y h.profile.reg h.light.sym
    rw [hp.fieldTape.site] at he
    exact ⟨p.centered y r, by
      rw [he, ← hp.fieldSite.keepOff_siteDen, eq, toneDen_site hp]⟩

variable [ModeTheory]

theorem site_extend (hp : p.Valid w) (q : l.q ≠ 0)
    (spin : σ = 1 ∨ σ = -1) (pr : Profile l v) (y) :
    p.siteF y (p.extend l σ v) = p.extend (p.retune y l) σ (p.centered y v) :=
  have law := ModeTheory.plane hp
  have law' := law.light (l := p.retune y l) q
  ((extension (law.light q) spin pr).site hp y).unique
    (extension law' spin (hp.fieldSite.profile_centered pr y)) law' spin

theorem wave_site (hp : p.Valid w) (q : n.q ≠ 0) (valid : n.Valid) (y) :
    p.siteF y (p.wave n) = p.wave (retuneNote p y n) := by
  have law := ModeTheory.spectral hp
  have sp : n.spin = 1 ∨ n.spin = -1 := valid.spin
  have pr := (law.basis q valid.int valid.nonneg).profile
  rw [Plane.wave, site_extend hp (l := n.lab) q sp pr y, law.site_basis q y]
  rfl

theorem dual_site (hp : p.Valid w) (q : n.q ≠ 0) (y) :
    keepOff 1 (p.siteDen y (p.dual n)) = p.dual (retuneNote p y n) := by
  rw [den_site hp]
  · funext X
    have e : p.basis n (p.site y X) = p.basis (retuneNote p y n) X :=
      congrFun ((ModeTheory.spectral hp).site_basis q y) X
    rw [Plane.centered, Plane.dual, e]
    rfl
  · intro X i j h
    rw [Plane.dual, Matrix.smul_apply, Matrix.smul_apply, transverse_circ _ _ h]
    simp

end Retune

/-! ## Off a turn -/

section

variable [Zoom]

/-- Locally, at a seat point. -/
structure Clear (N : ℝ) (X : X4) (f : X4 → KC) : Prop where
  reg : UniformZ N f
  price : ∀ x ∈ disc 0 X, Price 0 (f x)

variable {M N : ℝ} {p : Plane} {X : X4} {l : Label} {σ : K}

theorem Clear.radial [ArcTheory]
    (v : Venue p M X) (small : M ≤ N)
    (loud : Loud N l) (spin : Price 0 σ) {f} (h : Clear N X f) :
    ∀ x ∈ disc 0 X, Price (-N) (p.circD l σ f x) := by
  intro x hx
  rw [Plane.circD]
  have bx := (v.B.mul v.x).freeze hx
  apply Price.sub
  · have val : ∀ y ∈ disc N x, Price 0 (f y) :=
      fun y hy => h.price y (by
        rw [← disc_eq hx]; exact disc_anti (v.nonneg.trans small) hy)
    have d : Price 0 (Pi.single 2 1 : X4) := fun i => by
      rw [Pi.single_apply]; split
      · exact .one
      · exact .zero
    change Price _ (difZ f x (Pi.single 2 1))
    simpa using (h.reg.hol x).price_difZ_disc val mem_disc_self d
  · have e := bx.left.mul loud.charge.price
    rw [zero_add] at e
    simpa using ((spin.mul (loud.b.sub e)).div (v.unitA x).low).smul (h.price x hx)

theorem Clear.middle [ArcTheory] [FilterTheory] [TransferTheory]
    (v : Venue p M X) (small : M ≤ N)
    (loud : Loud N l) (spin : Price 0 σ) {f} (h : Clear N X f) :
    Clear N X (fun x => KC.I * p.circD l σ f x / l.q) where
  reg := by
    have w := (v.B.mul v.x).reg.mul' (.const l.q)
    have w' := ((UniformZ.const σ).mul' ((UniformZ.const l.b).sub' w)).div v.A.reg v.unitA
    have wf : UniformZ N (p.circD l σ f) := by
      unfold Plane.circD
      simp only [Algebra.smul_def]
      exact (h.reg.difZ_dir _).sub' ((w'.ofK.mono' small).mul' h.reg)
    exact ((UniformZ.const KC.I).mul' wf).div (.const _) (fun _ => loud.charge.ofK)
  price x hx := by
    simpa using (Price.I.mul (h.radial v small loud spin x hx)).div loud.charge.ofK.low

theorem pol_price {a} (hs : Price 0 σ) (ha : Price 0 a) :
    Price 0 (Plane.pol σ a) := by
  intro i
  fin_cases i
  · exact ((hs.mul ha).smul Price.I).mono (by simp)
  · exact .zero
  · exact .one
  · exact .zero

theorem sym_price {a b : Fin 4 → KC} (ha : Price 0 a) (hb : Price 0 b) :
    Price 0 (EE.sym a b) := by
  intro i j
  exact (((ha.apply i).mul (hb.apply j)).add ((hb.apply i).mul (ha.apply j))).mono (by simp)

theorem half_price {z : KC} (h : Price 0 z) : Price 0 (z / 2) := by
  simpa using h.div two_unit.ofK.low

theorem circ_price {a} (hs : Price 0 σ) (ha : Price 0 a) :
    Price 0 (Plane.circ σ a) := by
  have h := pol_price hs ha
  exact fun i j => half_price (((h.apply i).mul (h.apply j)).mono (by simp))

theorem Clear.extend [ArcTheory] [FilterTheory] [TransferTheory]
    (v : Venue p M X) (small : M ≤ N)
    (loud : Loud N l) (spin : Price 0 σ) {f} (h : Clear N X f) :
    Price 0 (p.extend l σ f X) := by
  let u x := KC.I * p.circD l σ f x / l.q
  let a := p.A (X 3)
  let d := difZ p.A (X 3) 1 / a
  have m := h.middle v small loud spin
  have n := v.nonneg.trans small
  have val := h.price X mem_disc_self
  have A := v.unitA X
  have g : Price (-N) (d • f X) :=
    ((v.A'.price.div A.low).smul val).mono (by simpa)
  have w : Price 0 (KC.I * (p.circD l σ u X + d • f X) / l.q) :=
    ((Price.I.mul ((m.radial v small loud spin X mem_disc_self).add g)).div
      loud.charge.ofK.low).mono (by simp)
  have quarter {z : KC} (h : Price 0 z) : Price 0 (z / 4) := by
    rw [show (4 : KC) = 2*2 by norm_num, div_mul_eq_div_div]
    exact half_price (half_price h)
  have e : Price 0 ![0, 0, 0, (1 : KC)] := by
    intro i; fin_cases i <;> first | exact .zero | exact .one
  exact (((val.smul (circ_price spin A.price)).add
    ((half_price (m.price X mem_disc_self)).smul (sym_price (pol_price spin A.price) e))).add
    ((quarter w).smul (sym_price e e))).mono (by simp)

theorem radial_price [HermiteTheory] {q h x}
    (large : Radial.Large N |q| h) (low : Low 0 (Radial.energy |q| h x)) :
    Price 0 (Hermite.scaled q h x) := by
  have f := (HermiteTheory.laws N 0 large.large le_rfl
    (div_nonneg large.large.le (by norm_num))).formula large
  rw [show Hermite.scaled q h x = Hermite.scaled |q| h x by simp [Hermite.scaled]]
  rcases lt_or_gt_of_ne low.ne_zero with l|l
  · rw [f.forbidden l low]
    exact .zero
  · rw [f.form ⟨l, low⟩]
    exact (two_unit.price.mul ((f.price ⟨l, low⟩).mul (Price.phase _)).re).mono (by simp)

variable [ArcTheory] [PlaneTheory] [HermiteTheory] [IntegrationTheory]
variable [FilterTheory] [TransferTheory] [ModeTheory] [ElemTheory]

/-- Unit cost for the full wave, locally off a turn. -/
theorem wave_price {n : Note} (hp : p.Valid M) (small : M ≤ N) (pos : 0 < N)
    (valid : n.Valid)
    (loud : Loud N n.lab) (level : ExactPrice (-N) n.level) (spin : Price 0 n.spin)
    (quiet : Quiet p N n)
    (hx : Price 0 (X 2))
    (low : Low 0 (energyOf n - p.xiCoord n.pitch X ^ 2)) :
    ∀ x ∈ disc 0 X, Price 0 (p.wave n x) := by
  have res : Price (-N) (p.Λ n) := by
    have h : Price 0 (mon N * p.Λ n) := High.price quiet
    simpa [(ExactPrice.mon N).ne_zero] using h.div (ExactPrice.mon N).low
  have key := (key_iff hp pos.le loud spin level.price).mpr res
  have tone := basis_tone hp small valid.int valid.nonneg loud spin level.price key
  have large : Radial.Large N |n.q| n.level :=
    ⟨pos, loud.charge.abs, level, abs_pos.mpr loud.ne,
      lt_of_le_of_ne valid.nonneg (Ne.symm level.ne_zero), valid.int⟩
  have v := venue hp hx
  have be := Blend.same (energyOf_price pos.le loud.charge.abs.low level.price)
  have price x (d : x ∈ disc 0 X) : Price 0 (p.basis n x) := by
    have rad := radial_price large ((be.sub ((v.z loud.pitch).freeze d).sq).low low)
    have root := ((v.unitA x).mul (v.unitρ x)).sqrt
      (mul_pos (hp.A_pos _) (hp.ρ_pos _)).le
    exact ((rad.div root.low).smul (Price.phase _)).mono (by simp)

  intro x d
  have h : Clear N x (p.basis n) := ⟨tone.width, by rw [disc_eq d]; exact price⟩
  exact h.extend (venue hp (radial_disc le_rfl hx d)) small loud spin

end

section
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {t : Keyboard} {y : K} {n : Note}

namespace Platform
variable (d : Platform s t) (hn : s.Tuned n)
include d hn

/-- Enough precision in X to control it off turn. -/
theorem precision : Low (s.tuning - fee s.pitchR) (t.r₀ (t.reed n)) := by
  let r := t.reed n
  have a : Mode.Calibration s t r := d.board.calibration (d.board.playing hn).reed
  have s₀ := (two_unit.price.mul (show Price (-s.bandN) r.q from hn.audible.top)).mul d.tau
  have slope := (a.slope.mono (by eprice [s.weight_pos])).add s₀
  rw [sub_add_cancel] at slope
  have z : K.sqrt |t.slope r| ≠ 0 := (K.sqrt_pos.mpr (abs_pos.mpr a.slope_ne)).ne'
  exact (slope.abs.sqrt.inv z).mono (by unfold fee; eprice [s.weight_pos])

variable [IntegrationTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PlaneTheory] [ElemTheory] [ModeTheory]
variable [PacketTheory] [ProfileTheory] [HermiteTheory]

theorem off (seat : seatOf s y n.lab)
    (level : ExactPrice (-s.bandN) n.level)
    {X k : X4} {p : ℝ} (hx : Price 0 (X 2))
    (h : GrabM s.bandN (s.siteF y (t.X n)) X k p)
    (low : Low 0 (turn s.toPlane n y X)) :
    ¬Price p (t.r₀ (t.reed n)) := by
  intro pr
  have g := seat.F_iff.mpr (d.Xhard hn)
  obtain ⟨i, j, h⟩ := h
  obtain ⟨x, hx', bad⟩ := h.point (g.screen X i j)
  let r := t.r₀ (t.reed n)
  have err : Price p (s.siteF y (t.X n) x - r • s.siteF y (s.wave n) x) := by
    rw [show s.siteF y (t.X n) x - r • s.siteF y (s.wave n) x =
        s.siteF y (t.X n - r • s.wave n) x by simp [Plane.siteF, mul_sub, sub_mul]]
    refine (seat.forward.transpose.cost seat.forward (radial_disc le_rfl hx hx')
      (u := s.centered y (t.X n - r • s.wave n)) ?_).mono (pr.le (d.precision hn))
    exact (d.board.playing hn).X_close.apply _
  have q : n.q ≠ 0 := seat.q.ne_zero
  let m := retuneNote s.toPlane y n
  have qm : Quiet s.toPlane s.bandN m := by
    rw [Quiet, Λ_retune _ _ q]; exact quiet hn
  have val : Price 0 (s.siteF y (s.wave n) x) := by
    have a : m.Valid := ⟨hn.valid.spin, hn.valid.int, hn.valid.nonneg⟩
    rw [wave_site seat.plane q hn.valid]
    refine wave_price seat.plane seat.gap.le seat.pos a seat.toLoud
      level (spin (n := n) hn) qm hx ?_ x hx'
    have pitch : m.pitch = n.pitch-y := s.pitch_retune y (l := n.lab) q
    rw [pitch]
    exact low
  change Price p r at pr
  have v := err.add ((pr.smul val).mono (by simp))
  rw [sub_add_cancel] at v
  exact bad (v.entry i j)

variable [SW.Theory] [GenericTheory] [FourierTheory]

theorem running (seat : seatOf s y n.lab) : Running s t y n where
  wave := d.wave hn seat
  var := d.var hn seat
  beat reg sym _ flo hol := d.beat hn seat reg sym flo hol
  off_turn := d.off hn seat

omit hn

theorem long : LongLaws s t where
  site aud q _ near _ hard := by
    have seat := d.seat aud q near
    have f := seat.F_iff.mpr hard
    have g := seat.D_iff.mpr hard
    exact ⟨f.width, g.width, f.support, g.support⟩
  screen aud q _ near _ hard X := by
    have seat := d.seat aud q near
    exact ⟨(seat.F_iff.mpr hard).screen X, (seat.D_iff.mpr hard).screen X⟩
  elliptic hy _ _ _ hx := (d.hall hy).law (small_margin s) hx
  vacant q _ near aud gap := (d.vacant (d.seat aud q near) aud gap).1.transfer
  residual q _ near aud gap _ light hard := by
    have seat := d.seat aud q near
    exact (d.vacant seat aud gap).1.residual (d.hall seat.at_y) light hard
  pinned {l} q _ near _ v tuned := by
    have a := tuned.audible
    exact (d.pinned (d.seat (l := l) ⟨a.top, a.low, a.pitch⟩ q near) v tuned).1.transfer
  running tuned q _ near := d.running tuned (d.seat tuned.audible q near)

end Platform

end

/-! ## Assembly -/

public theorem longTheory
    [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
    [ElemTheory] [FourierTheory] [SW.Theory]
    [PlaneTheory] [ModeTheory] [ProfileTheory] [PacketTheory] [HardTheory] [HermiteTheory] :
    LongTheory where
  zero_freq := zero_frequency
  zero_freq' := zero_frequency'
  wave_site p _ q := wave_site p q
  dual_site p _ q _ y := dual_site p q y
  actual hs _ hg := (platform hs hg).long

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.longTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
