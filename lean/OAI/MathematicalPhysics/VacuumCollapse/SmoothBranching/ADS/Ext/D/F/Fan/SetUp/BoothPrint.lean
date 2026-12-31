module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Meridian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Printing cards

Issuing the phase dictionaries needed after splitting (ADS demit).
Cap and fee per ledger unit are fixed. A card is local to one Cartesian
disc: the observer reads all its points on one pocket branch, with
a passive shift fixed. Each allowed axial index comes from one definite
letter heard at this observer's center; this supplies phase, pitch,
and sparsity through the underlying ray dictionary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable {p : SetUp}

open Geo
namespace Print

/-- Disc center data including pocket branch and deck choice. -/
structure Form (p : SetUp) where
  X : K4
  t : K
  fee : ℝ
  q : K4 → K4
  r : KV 2

namespace Form
open scoped XPay

variable (f : Form p)
abbrev radius := Card.radius p.t.y f.fee
abbrev discAt := disc f.radius f.X
abbrev broad := disc (400 * p.t.w) f.X

def eye (v : K) (z : K4) : Spot := p.pose f.r ![f.t, v] (f.q z)

abbrev center := f.eye 0 f.X

structure Good : Prop where
  upper : p.t.b.level f.X ≤ 1e-9 * p.t.L
  lower : mon (0.273*p.t.ω) ≤ p.t.b.level f.X
  price : ExactPrice f.fee (p.t.b.level f.X)
  hol : Hol f.q f.broad
  into : Set.MapsTo f.q f.broad (disc (100*p.t.w) (f.q f.X))
  left : Set.LeftInvOn f.q p.t.b.pocketChart (disc (400*p.t.w) (f.q f.X))
  right : Set.RightInvOn f.q p.t.b.pocketChart f.broad
  bare : p.Bare f.center
  view : p.View f.center

variable {f}

theorem obtain_card [ArcTheory] (h : p.OK) (t : K) (X : K4)
    (l : mon (0.273*p.t.ω) ≤ p.t.b.level X) (u : p.t.b.level X ≤ 1e-9*p.t.L)
    (e : ℝ) (w : ExactPrice e (p.t.b.level X)) :
    ∃ f : Form p, f.t = t ∧ f.X = X ∧ f.fee = e ∧ Good f := by
  have pos := (mon_pos _).trans_le l
  have a : Price (2*p.t.db) (1e-9*p.t.L) := by zprice [p.t.L_exact]
  obtain ⟨q, b, rfl⟩ := Door.exists_pocket h.regular
    (h.valid.halo_tube (p.t.db_halo₂ (a.of_le pos.le u)))
  let n := p.pose 0 ![t, 0] q
  have s : p.Bare n := by
    refine ⟨⟨(p.scene.wake_iff h.valid).mpr (.of_le ?_),
      (Frame.within_iff (by positivity)).mpr (.of_le ?_)⟩, by simp [n]⟩
    · exact le_trans (neg_nonpos.mpr ((Door.level_chart h.regular b) ▸ pos.le : 0 ≤ q 2))
        (p.scene.base_pos h.valid _).le
    · exact ((Door.level_chart h.regular b) ▸ u : q 2 ≤ _).trans (by gcongr; norm_num)
  obtain ⟨m, d, v⟩ := h.view s.1
  have k := s.also h d
  obtain ⟨i, H, M, L, R⟩ := Spring.branch h.regular
    ((h.depth k.1).high (by xpay p.t.y.pos []))

  let f : Form p := ⟨p.t.b.pocketChart m.q, t, e, i, p.shift m⟩
  have r : f.q f.X = m.q := L mem_disc_self
  have z : f.center = m := by
    have w : ![f.t, 0] = m.2.1 := by obtain ⟨_, _, _, _, rfl⟩ := d; rfl
    rw [center, eye, r, w]; exact Prod.ext (sub_add_cancel ..) rfl
  have j : f.X = _ := h.chart_also s.1 d
  exact ⟨f, rfl, j, rfl,
    ⟨j.symm ▸ u, j.symm ▸ l, j.symm ▸ w, H, by rw [r]; exact M, by rw [r]; exact L,
    R, z.symm ▸ k, z.symm ▸ v⟩⟩

structure Stamp (f : Form p) : Prop extends f.Good where
  ok : p.OK

namespace Stamp

variable (h : f.Stamp) {z : K4}
include h

theorem shelf : p.Shelf f.center.q := h.bare.1

theorem depth : f.q f.X 2 = p.t.b.level f.X := by
  have d := Door.level_chart h.ok.regular (h.ok.shelf_pocket h.shelf)
  erw [h.right (show f.X ∈ f.broad from mem_disc_self)] at d
  exact d.symm

theorem fee_lo : 2*p.t.db ≤ f.fee :=
  (h.ok.depth h.shelf).le (show Low _ (f.q f.X 2) from h.depth.symm ▸ h.price.low)

theorem fee_hi : f.fee ≤ 0.273*p.t.ω :=
  (h.price.price.of_le (mon_pos _).le h.lower).le (by zprice [])

theorem rad_lo : 7.9*p.t.db ≤ f.radius :=
  le_trans (by xpay p.t.y.pos []) (add_le_add_left h.fee_lo (6*p.t.db))

theorem rad_hi : f.radius ≤ 0.274*p.t.ω :=
  le_trans (add_le_add_left h.fee_hi (6*p.t.db)) (by xpay p.t.y.pos [])

theorem sub : f.discAt ⊆ f.broad := disc_anti (le_trans (by xpay p.t.y.pos []) h.rad_lo)

theorem cut : p.bandFee (f.q f.X) ≤ f.fee :=
  ((h.ok.radius_exact (f.q f.X)).price.of_le
    ((mon_pos _).le.trans h.lower) (h.depth ▸ le_max_left _ _)).le h.price.low

theorem hol_delta : Hol (fun z => f.q z-f.q f.X) f.broad :=
  h.hol.sub (.const _)

theorem price_delta : ∀ z ∈ f.broad, Price (100*p.t.w) (f.q z-f.q f.X) :=
  fun _ z => (mem_disc.mp (h.into z)).price

theorem view_v (v) : p.View (f.eye v f.X) := by
  rintro a ⟨_, ⟨i, w, b, t, rfl⟩, l⟩
  exact h.view ⟨p.deck f.center i w, .deck b t, l⟩

variable [ArcTheory]

theorem point {m} (d : z ∈ f.discAt) (r : High m (z-f.X)) :
    High (100*p.t.w + m - 400*p.t.w) (f.q z-f.q f.X) := by
  simpa using h.hol_delta.high_sub_disc h.price_delta (h.sub d) mem_disc_self r

theorem near (d : z ∈ f.discAt) : High (5*p.t.db) (f.q z-f.q f.X) :=
  (h.point d (mem_disc.mp (disc_anti h.rad_lo d))).mono (by xpay p.t.y.pos [])

theorem visit (v) (d : z ∈ f.discAt) : p.Visit (f.eye v f.X) (f.eye v z) := by
  refine ⟨h.near d, ?_, (high_pi_iff.mp (h.point d d) 2).mono ?_, by simp [eye]⟩
  · change High _ (![f.t, v]-![f.t, v]); simp
  · refine (add_le_add_left h.cut _).trans ?_
    have t : width p.t.y + 400*p.t.w ≤ 100*p.t.w+6*p.t.db := by xpay p.t.y.pos []
    unfold radius Card.radius
    linarith only [t]

theorem cone (v) (d : z ∈ f.discAt) : f.eye v z ∈ p.cone (f.eye v f.X) :=
  (h.visit v d).cone h.ok h.shelf

theorem hol_eye (v) : Hol (f.eye v) f.discAt :=
  h.ok.hol_pose (n := f.eye v f.X) h.shelf (.const _) (.const _) (h.hol.mono h.sub)
    (fun _ => h.cone v)

theorem bare_eye [ElemTheory] (v) (d : z ∈ f.discAt) : p.Bare (f.eye v z) :=
  (h.visit v d).bare h.ok h.bare

end Stamp

/-! ## Labels -/

variable (f)

/-- Allowed index (letter heard at center). -/
def label (k : ℕ) : Set K :=
  {j | ∃ a ∈ p.allows k, p.here f.center a ∧ a.ax = j}

def castAt (a : p.S.Letter) (z : K4) :=
  2*K.pi*p.sound a (f.eye 0 z)

def arcAt (a : p.S.Letter) (z : K4) :=
  f.castAt a z - f.castAt a f.X

def pick (j : K) : p.S.Letter :=
  if e : ∃ a : p.S.Letter, p.here f.center a ∧ a.ax = j then e.choose else 0

def card : Card := ⟨f.label, fun j => f.arcAt (f.pick j)⟩

namespace Stamp

variable {f} (h : f.Stamp)
variable {a : p.S.Letter} {c : p.S.Clause} {k : ℕ} {j : K}
include h

theorem pick (l : p.here f.center a) : f.pick a.ax = a := by
  let e : ∃ u : p.S.Letter, p.here f.center u ∧ u.ax = a.ax := ⟨_, l, rfl⟩
  rw [Form.pick, dite_eq_left e]
  exact (h.ok.desk h.shelf).unique h.ok.book e.choose_spec.1 l e.choose_spec.2

theorem play (l : p.here f.center a) :
    f.card.phase a.ax = f.arcAt a :=
  congrArg f.arcAt (h.pick l)

theorem neg (u : j ∈ f.label k) :
    -j ∈ f.label k ∧ f.card.phase (-j) = -f.card.phase j := by
  obtain ⟨a, b, l, rfl⟩ := u
  have r : p.here f.center (-a) := h.ok.book.here_neg l
  rw [← h.ok.book.ax_neg, h.play r, h.play l]
  refine ⟨⟨_, h.ok.neg_short b, r, rfl⟩, ?_⟩
  funext z; simp [arcAt, castAt, h.ok.sound_neg]; ring

theorem add {m i} (u : i ∈ f.label k) (v : j ∈ f.label m)
    (le : k+m ≤ Card.allowance p.t.y) :
    i+j ∈ f.label (k+m) ∧ f.card.phase (i+j) = f.card.phase i + f.card.phase j := by
  obtain ⟨a, b, l, rfl⟩ := u
  obtain ⟨a', b', l', rfl⟩ := v
  have e : k*toll p.t.chance + m*toll p.t.chance ≤ long p.t.y := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ le).trans (by eprice [])
  obtain ⟨d, g, r, w⟩ := h.ok.rule_short e (h.ok.band (shelf_star.mpr h.shelf)) b b' l l'
  rw [← w.ax, h.play (show p.here f.center d from r), h.play l, h.play l']
  refine ⟨⟨_, by rw [allows, Nat.add_mul]; exact g, r, rfl⟩, ?_⟩
  funext z
  simp only [arcAt, castAt, sound, w.theme, Pi.add_apply]
  ring

theorem zero : f.card.phase 0 = 0 := by
  erw [h.play (show p.here f.center 0 from trivial)]
  funext z; change _*0 - _*0 = 0; simp

theorem slow (l : p.here f.center (.ink c)) :
    f.radius + 10*p.t.db ≤ 0.97*p.t.slow c := by
  have m : f.radius + 10*p.t.db ≤ 0.97*fast p.t.y :=
    (add_le_add_left h.rad_hi _).trans (by xpay p.t.y.pos [])
  by_cases e : 2*p.t.db < f.fee
  · have t : (p.starPt f.center) 2 ≤ 0.1*p.S.depth := by
      rw [starPt_x]
      change f.q f.X 2 ≤ _
      rw [h.depth]
      by_contra! b
      have g := h.ok.ready.ruling
      exact e.not_ge ((h.price.price.of_le (by positivity [g.depth_pos]) b.le).le
        (by change Low _ (0.1 * p.t.S.depth); zprice [g.depth_exact]))
    obtain ⟨_, _, _, d⟩ := h.ok.ready.out.exit (here_ink.mp l) t
    rw [Theater.slow, d.1.1]; exact m
  · have d := le_of_not_gt e
    unfold Theater.slow; split
    · exact m
    · exact (add_le_add_left (add_le_add_left d _) _).trans (by xpay p.t.y.pos [])

theorem ax (l : p.here f.center (.ink c)) :
    Low (-(f.radius + 10*p.t.db)) (p.S.ax c) :=
  (h.ok.carrier c).ax_low.mono (by rw [neg_mul]; exact neg_le_neg (h.slow l))

variable [ArcTheory]

theorem hol_cast (l : p.here f.center a) : Hol (f.castAt a) f.discAt :=
  (Hol.const _).mul ((h.ok.hol_sound h.shelf l).comp (h.hol_eye 0)
    (fun _ => h.cone 0))

theorem hol_arc (l : p.here f.center a) : Hol (f.arcAt a) f.discAt :=
  (h.hol_cast l).sub (.const _)

/-! ## Recording -/

variable [ElemTheory]

theorem read {D u} (t : p.Screening (p.allows k) D u) (v)
    (b : Set.MapsTo (f.eye v) f.discAt D) :
    f.card.Raw k id f.discAt (fun z ζ => u (![f.t, ζ, v], z)) := by
  have black {z j} (i : IntK j) (n : j ∉ f.label k) (d : z ∈ f.discAt) :
      p.hue u j (f.eye v z) = 0 :=
    t.black (n := f.eye v f.X) h.ok h.shelf (h.view_v v) i (fun a g e l => n ⟨a, g, l, e⟩)
      (b d) (h.cone v d)
  suffices f.card.Raw k id f.discAt (fun z => p.one u (f.eye v z)) from
    this.congr fun z d => by
      change (fun ζ => u (![f.t, ζ, v], p.t.b.pocketChart (f.q z))) = _
      rw [h.right (h.sub d)]
  refine ⟨fun _ d => t.regular (b d), fun _ d _ i e =>
    by_contra fun n => e (black i n d), ?_⟩
  intro j i
  change Hol (fun z => KC.phase (-f.card.phase j z) * p.hue u j (f.eye v z)) _
  by_cases l : j ∈ f.label k
  · obtain ⟨a, -, l, rfl⟩ := l
    let g := (t.clear (b mem_disc_self) l).comp (h.hol_eye v)
      (fun _ d => ⟨h.cone v d, b d⟩)
    refine ((Hol.const (KC.phase (f.castAt a f.X))).mul g).congr ?_
    intro z _
    dsimp only
    rw [← mul_assoc, KC.wave, ← KC.phase_add, h.play l, arcAt, neg_sub, castAt, castAt,
      mul_neg, ← sub_eq_add_neg]
    rfl

  · exact (Hol.const 0).congr (fun _ d => by rw [black i l d, mul_zero])

theorem coat (top : 0.5e-10 * p.t.L ≤ p.t.b.level f.X) {band u}
    (sub : Card.pocketOver p.t.b f.discAt ⊆ band) (c : p.C.Coat p.t.y p.t.b band u)
    (v) (l : ∀ z ∈ f.discAt, Lifts (fun ζ => u 0 ![f.t, ζ, v] z)) :
    f.card.Raw 1 id f.discAt (fun z ζ => u 0 ![f.t, ζ, v] z) := by
  refine h.read (Lobby.coat_screen h.ok c (D := f.eye v '' f.discAt) ?_ ?_ ?_ ?_) v
    (Set.mapsTo_image _ _)
  · rintro _ ⟨z, d, rfl⟩; exact h.bare_eye v d
  · rintro _ ⟨z, d, rfl⟩
    exact sub ⟨h.ok.shelf_pocket (h.bare_eye v d).1,
      show p.t.b.pocketChart (f.q z) ∈ _ from (h.right (h.sub d)).symm ▸ d⟩
  · rintro _ ⟨z, d, rfl⟩
    change p.S.depth ≤ f.q z 2
    have g := h.ok.ready.ruling
    have a : f.q f.X 2-f.q z 2 ≤ p.S.depth := by
      by_contra! e
      apply g.depth_exact.low
      refine Price.high (.of_le ?_ g.depth_pos.le e.le) (show _ < 5*p.t.db by xpay p.t.y.pos [])
      rw [← neg_sub]
      exact (high_pi_iff.mp (h.near d) 2).price.neg
    have b : p.S.depth < 1e-20*p.t.L := g.depth_small
    linarith only [a, h.depth, b, top, p.t.L_pos]
  · rintro _ ⟨z, d, rfl⟩
    change Lifts (fun ζ => u 0 ![f.t, ζ, v] (p.t.b.pocketChart (f.q z)))
    rw [h.right (h.sub d)]
    exact l z d

end Stamp

/-! ## Phase velocities -/

namespace Stamp

variable {f} (h : f.Stamp) {q : K4} {F : KMat 4 4}
include h

theorem tilt : ExactPrice (0.4*p.t.db) p.t.l.h := by
  have d : ExactPrice (p.t.db/5) p.t.l.τ := h.ok.ready.cast.lamp.price
  rw [Lamp.h, show 0.4*p.t.db = 2*(p.t.db/5) by ring]
  simpa using d.pow 2

theorem tip : Price (0.4*p.t.db) (p.t.l.k - 1) := by
  have H : High 0 (p.t.l.h^2) := (h.tilt.price.pow 2).high (by xpay p.t.y.pos [])
  have d : p.t.l.h^2 ≤ 1 := by simpa using H.abs_lt_mon.le
  have e : |p.t.l.k - 1| ≤ |p.t.l.h^2| := by
    rw [Lamp.k, abs_le, abs_of_nonneg (sq_nonneg _)]
    let x := 1-p.t.l.h^2
    have hx : 0 ≤ x := sub_nonneg.mpr d
    have g := K.sq_sqrt hx
    have m : x.sqrt ≤ 1 := by unfold x at *; nlinarith
    constructor
    · have : x ≤ x.sqrt :=
        by nlinarith [K.sqrt_nonneg x]
      unfold x at *; linarith
    · unfold x at *; nlinarith
  exact ((h.tilt.price.pow 2).of_abs_le e).mono (by xpay p.t.y.pos [])

variable {c : p.S.Clause} {v : K4}

theorem pace (m : q ∈ p.t.window (p.S.ray c))
    (b : Lamp.Triad (p.t.b.gPocket q) F) (w : Price 0 v) :
    Price (0.3*p.t.db)
      (p.t.mult F / p.S.ax c * difZ (p.t.base c) q (F *ᵥ v) - (v 0-v 3)) := by
  obtain ⟨a, r, g⟩ := (h.ok.carrier c).slope m b
  have k : Price 0 a := by
    rw [← sub_add_cancel a 1]
    exact (r.mono (by xpay p.t.y.pos [])).add Price.one
  have d : Price (0.4*p.t.db) (p.t.l.h * v 1 - (p.t.l.k - 1)*v 3) :=
    Price.sub (by zprice [h.tilt, w]) (by zprice [h.tip, w])
  have e : Price 0 (v 0-v 3) := by zprice [w]
  have k₁ := (k.mul d).mono (show 0.3*p.t.db ≤ _ by xpay p.t.y.pos [])
  have k₂ := (r.mul e).mono (show 0.3*p.t.db ≤ _ by xpay p.t.y.pos [])
  convert ((g w).mono (show 0.3*p.t.db ≤ _ by xpay p.t.y.pos [])).add (k₁.add k₂) using 1
  ring

variable [OrthoTheory]
open Geo.Meridian

theorem isOrtho (m : q ∈ p.t.b.pocketBand) : IsOrtho (p.t.b.gPocket q) :=
  OrthoTheory.isOrtho (Cove.close h.ok.regular m)

theorem diag (m : q ∈ p.t.b.pocketBand) (i) :
    0.99 ≤ ortho (p.t.b.gPocket q) i i := by
  have d := (abs_le.mp ((h.isOrtho m).bound i i)).1
  rw [Matrix.one_apply_eq] at d; linarith

omit [Request] [Design] [Forecast] h [OrthoTheory] in
theorem mink_eq : mink = keta 4 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem triad (m : q ∈ p.t.b.pocketBand) :
    Lamp.Triad (p.t.b.gPocket q) (ortho (p.t.b.gPocket q)) :=
  have b := h.isOrtho m
  ⟨b.basis.trans mink_eq, b.ez _ (by decide), ⟨b.et_x, b.et_y⟩,
    ⟨b.ez _ (by decide), b.ez _ (by decide)⟩, b.ey, fun i => lt_of_lt_of_le (by norm_num) (h.diag m i)⟩

theorem unique (m : q ∈ p.t.b.pocketBand) (b : Lamp.Triad (p.t.b.gPocket q) F) :
    F = ortho (p.t.b.gPocket q) := by
  refine ortho_unique (Cove.close h.ok.regular m) (b.gram.trans mink_eq.symm) b.positive ?_
    b.fiber₀.1 b.fiber₀.2 b.tangent
  intro i hi
  fin_cases i
  · exact b.axial
  · contradiction
  · exact b.fiber₁.1
  · exact b.fiber₁.2

theorem price_F (m : q ∈ p.t.b.pocketBand) (b : Lamp.Triad (p.t.b.gPocket q) F) :
    Price 0 F := by
  rw [h.unique m b]
  refine price_matrix_iff.mpr (fun i j => ?_)
  rw [← sub_add_cancel (ortho _ i j) ((1 : KMat 4 4) i j)]
  refine Price.add (.of_abs_le Price.one (((h.isOrtho m).bound i j).trans (by norm_num))) ?_
  rw [Matrix.one_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem diag_low (m : q ∈ p.t.b.pocketBand) (b : Lamp.Triad (p.t.b.gPocket q) F) :
    Low 0 (F 1 1) := by
  rw [h.unique m b]
  rintro ⟨r, v, d⟩
  exact v.not_ge ((d.of_le (by norm_num) (h.diag m 1)).le (by zprice []))

theorem mult (m : q ∈ p.t.b.pocketBand) (b : Lamp.Triad (p.t.b.gPocket q) F) :
    Price 0 (p.t.mult F) ∧ Low p.t.db (p.t.mult F) := by
  let y := Spring.unit h.ok.regular
  have three : ExactPrice 0 (3 : K) := by zprice []
  exact ⟨(((h.tilt.mul three).price.div ((Spring.low_unit h.ok.regular).mul (h.diag_low m b)))
      |>.mono (by xpay p.t.y.pos [])),
    (((h.tilt.mul three).low.div (y.val.mul (price_matrix_iff.mp (h.price_F m b) 1 1))
      (mul_ne_zero y.pos.ne' (b.positive 1).ne')) |>.mono (by xpay p.t.y.pos []))⟩

theorem express (m : q ∈ p.t.b.pocketBand) (b : Lamp.Triad (p.t.b.gPocket q) F)
    (w : Price 0 v) :
    ∃ u, Price 0 u ∧ v = F *ᵥ u := by
  have e : F * (keta 4 * (Fᵀ * p.t.b.gPocket q)) = 1 := by
    rw [mul_eq_one_comm, mul_assoc, b.gram, keta, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  have π : Price 0 Fᵀ :=
    price_matrix_iff.mpr (fun i j => price_matrix_iff.mp (h.price_F m b) j i)
  have η : Price 0 (keta 4) := price_matrix_iff.mpr fun i j => by
    rw [keta, Matrix.diagonal_apply]
    split_ifs <;> zprice []
  exact ⟨(keta 4 * (Fᵀ * p.t.b.gPocket q)) *ᵥ v,
    by zprice [η, π, Spring.price_metric h.ok.regular m, w],
    by rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]⟩

theorem base_price (d : q ∈ p.t.window (p.S.ray c)) (w : Price 0 v) :
    Price (-(2*fast p.t.y)) (difZ (p.t.base c) q v) := by
  have m : q ∈ p.t.b.pocketBand := by
    apply (h.ok.geometry c).band
    rwa [h.ok.window] at d
  have b := h.triad m
  obtain ⟨u, r, rfl⟩ := h.express m b w
  have y := (h.pace d b r).mono (show 0 ≤ _ by xpay p.t.y.pos [])
  have g : Price 0 (u 0 - u 3) := by zprice [r]
  replace y := y.add g
  rw [sub_add_cancel] at y

  have k := (h.mult m b).2.div (h.ok.ax_price (.ink c)) (h.ok.book.roster.ne c)
  have a := y.div k
  erw [mul_div_cancel_left₀ _ k.ne_zero] at a
  exact a.mono (by xpay p.t.y.pos [])

end Stamp

abbrev star (z) := p.starPt (f.eye 0 z)
abbrev line (c) (z) := p.t.base c (f.star z)
def error (c) (z) := 2*K.pi*(p.tail c (f.eye 0 z)-p.tail c f.center)

theorem arc_eq (c) :
    f.arcAt (.ink c) = fun z => (f.line c z - f.line c f.X) + f.error c z := by
  funext z
  simp only [arcAt, castAt, sound_base, eye, pose_shift, line, star, error, center]
  rw [add_sub_add_comm, ← mul_sub, add_sub_add_left_eq_sub]

theorem star_sub (z) :
    f.star z-f.star f.X = f.q z-f.q f.X := add_sub_add_right_eq_sub ..

namespace Stamp

variable {f} (h : f.Stamp) {c : p.S.Clause} {z : K4}
variable [ArcTheory]
include h

omit h [ArcTheory] in
theorem ball_in (l : p.here f.center (.ink c)) :
    disc (5*p.t.db) (f.star f.X) ⊆ p.t.window (p.S.ray c) := by
  have e : f.star f.X ∈ _ := (here_ink.mp l).window
  intro q d
  have w := high_pi_iff.mp (mem_disc.mp d)
  constructor
  · rw [← sub_add_cancel (q 2) ((f.star f.X) 2)]
    exact ((w 2).price.mono (by xpay p.t.y.pos [])).add e.1
  · rw [← sub_add_sub_cancel _ ((f.star f.X) 3)]
    exact ((w 3).price.mono (by xpay p.t.y.pos [])).add e.2

theorem ball_star (d : z ∈ f.discAt) : f.star z ∈ disc (5*p.t.db) (f.star f.X) := by
  rw [mem_disc, star_sub]
  exact h.near d

omit [ArcTheory] in
theorem hol_ball (l : p.here f.center (.ink c)) :
    Hol (p.t.base c) (disc (5*p.t.db) (f.star f.X)) :=
  (h.ok.hol_base c).mono (ball_in l)

omit [ArcTheory] in
theorem hol_star : Hol f.star f.discAt :=
  (h.hol.mono h.sub).add (.const ![f.t/(p.t.b.red*p.t.b.pocketUnit), 0, 0, 0])

theorem hol_line (l : p.here f.center (.ink c)) :
    Hol (f.line c) f.discAt :=
  (h.hol_ball l).comp h.hol_star (fun _ => h.ball_star)

theorem hol_error (l : p.here f.center (.ink c)) :
    Hol (f.error c) f.discAt :=
  (Hol.const _).mul (((h.ok.hol_tail h.shelf l).comp (h.hol_eye 0)
    (fun _ => h.cone 0)).sub (.const _))

theorem price_error (l : p.here f.center (.ink c)) :
    ∀ z ∈ f.discAt, Price 0 (f.error c z) := by
  intro z d
  simpa using! (show Price 0 (2*K.pi) by zprice []).mul
    ((h.visit 0 d).tail h.ok h.shelf l).price

section
variable [OrthoTheory]

theorem price_arc {a} (l : p.here f.center a) (d : z ∈ f.discAt) :
    Price (-(2*fast p.t.y)) (f.arcAt a z) := by
  cases a with
  | zero => erw [← h.play l, h.zero]; exact Price.zero
  | ink c =>
    rw [arc_eq]
    exact (((h.hol_ball l).high_sub_of_difZ
      (fun _ e _ => h.base_price (ball_in l e))
      (h.ball_star d) mem_disc_self (h.ball_star d)).price.mono (by xpay p.t.y.pos [])).add
        ((h.price_error l _ d).mono (by xpay p.t.y.pos []))

theorem coherent :
    f.card.Coherent (Card.allowance p.t.y) f.discAt where
  mono _ _ le _ := by
    rintro ⟨a, b, t⟩
    exact ⟨a, p.short_mono (Nat.mul_le_mul_right _ le) b, t⟩
  bound := ⟨_, by rintro _ _ ⟨a, -, -, rfl⟩; exact h.ok.ax_price a⟩
  zero := ⟨0, zero_short .., trivial, rfl⟩
  phase_bound := ⟨_, by rintro _ _ ⟨a, -, l, rfl⟩ z d; rw [h.play l]; exact h.price_arc l d⟩
  phase_zero := h.zero
  hol := by rintro _ _ ⟨a, -, l, rfl⟩; rw [h.play l]; exact h.hol_arc l
  neg u := h.neg u
  add u v e := h.add u v e

theorem width [ElemTheory] {a} (l : p.here f.center a) :
    Hol (fun z => KC.phase (f.card.phase a.ax z)) (disc p.t.F75 f.X) := by
  rw [h.play l]
  have sub : disc p.t.F75 f.X ⊆ f.discAt :=
    disc_anti (h.rad_hi.trans (by xpay p.t.y.pos []))
  refine (hol_phase (f.arcAt a f.X)).comp ((h.hol_arc l).mono sub) (fun _ d =>
    ((h.hol_arc l).high_sub_disc (fun _ y => h.price_arc l y)
      (sub d) mem_disc_self d).mono ?_)
  exact sub_nonneg.mpr (h.rad_hi.trans (by xpay p.t.y.pos []))

end

/-! ### Through any deck in pocketBand -/

variable [ElemTheory]

local notation "pC" => p.t.b.pocketChart
local notation "band" => p.t.b.pocketBand

theorem here_pocket (d : z ∈ f.discAt) : f.q z ∈ band :=
  h.ok.shelf_pocket (h.bare_eye 0 d).1

variable {q : K4}

theorem peer (m : q ∈ band) (d : pC q ∈ f.discAt) :
    Peer p.t.b q (f.q (pC q)) :=
  Peer.of_chart h.ok.regular m (h.here_pocket d) (h.right (h.sub d)).symm

theorem inv_near (m : q ∈ band) (d : pC q ∈ f.discAt)
    {a} (y : a ∈ disc (400*p.t.w) q) :
    f.q (pC a) = a + (f.q (pC q)-q) := by
  let b := a + (f.q (pC q)-q)
  have hug : High (400*p.t.w) (b-f.q (pC q)) := by
    rw [show b - _ = a-q from by dsimp only [b]; abel]; exact y
  have near : b ∈ disc (400*p.t.w) (f.q f.X) := by
    rw [mem_disc, ← sub_add_sub_cancel _ (f.q (pC q))]
    exact hug.add ((h.near d).mono (by xpay p.t.y.pos []))
  have mb : b ∈ band := by
    apply Cove.band h.ok.regular
    rw [← sub_add_cancel (b 2) (f.q f.X 2)]
    exact ((high_pi_iff.mp (mem_disc.mp near) 2).mono (by xpay p.t.y.pos [])).add
      ((h.ok.depth h.shelf).high (by xpay p.t.y.pos []))

  have ma : a ∈ band := by
    have e : b 2 = a 2 := by
      change a 2 + (f.q (pC q) 2 - q 2) = _
      rw [← (h.peer m d).depth, sub_self, add_zero]
    change p.t.b.Wide (p.t.b.atDepth (a 2))
    rw [← e]; exact mb
  have e : pC b = pC a := by
    refine (h.ok.regular.chart_eq (q := p.t.b.pocket b) (r := p.t.b.pocket a) mb ma).mpr ?_
    have w : p.t.b.pocket b - p.t.b.pocket a =
        p.t.b.pocket (f.q (pC q)) - p.t.b.pocket q := by
      dsimp only [b]
      generalize f.q (pC q) = i
      funext j
      fin_cases j <;> simp [Ann.pocket, Ann.atDepth] <;> ring
    rw [w]
    exact (h.ok.regular.chart_eq (h.here_pocket d) m).mp (h.right (h.sub d))
  exact e ▸ h.left near

theorem unchart (m : q ∈ band) (d : pC q ∈ f.discAt) (v) :
    difZ f.star (pC q) (difZ pC q v) = v := by
  have g : HolAt pC q := ((Spring.chart h.ok.regular).hol _ m).atZ (.disc ..)
  rw [← (h.hol_star.atZ ((WideZ.disc ..).near d)).difZ_comp g]
  let b := (f.q (pC q)-q) + ![f.t/(p.t.b.red*p.t.b.pocketUnit), 0, 0, 0]
  refine (difZ_congr (g := fun x => x + b) ?_ _).trans ?_
  · filter_upwards [mem_nhdsZ.mpr (.disc (400*p.t.w) q)] with a y
    exact (congrArg (·+_) (h.inv_near m d y)).trans (add_assoc ..)
  · rw [HolAt.id.difZ_add (.const _), difZ_id, difZ_const, add_zero]

variable {F : KMat 4 4} {v : K4}

theorem dif_arc (l : p.here f.center (.ink c)) (m : q ∈ band)
    (d : pC q ∈ f.discAt) (v) :
    difZ (f.arcAt (.ink c)) (pC q) (difZ pC q v) =
      difZ (p.t.base c) (f.star (pC q)) v +
      difZ (f.error c) (pC q) (difZ pC q v) := by
  have x := (WideZ.disc ..).near d
  have y := (WideZ.disc ..).near (h.ball_star d)
  rw [arc_eq, (((h.hol_line l).atZ x).sub (.const _)).difZ_add ((h.hol_error l).atZ x),
    ((h.hol_line l).atZ x).difZ_sub (.const _), difZ_const, sub_zero]
  unfold line
  rw [((h.hol_ball l).atZ y).difZ_comp (h.hol_star.atZ x), h.unchart m d]

variable [OrthoTheory] [PocketTheory]

theorem pay (m : q ∈ band) (d : pC q ∈ f.discAt)
    (b : Lamp.Triad (p.t.b.gPocket q) F) (w : Price 0 v) :
    let e := p.t.mult F • difZ pC q (F *ᵥ v)
    Price (-p.t.db) e ∧
    ∀ k j, j ∈ f.card.label k → j ≠ 0 →
      Price (0.3*p.t.db) (difZ (f.card.phase j) (pC q) e / j - (v 0 - v 3)) := by
  have r := (Spring.chart h.ok.regular).price_difZ m
    (show Price 0 (F *ᵥ v) by zprice [h.price_F m b, w])
  have t := (h.mult m b).1
  refine ⟨(t.smul r).mono (by xpay p.t.y.pos []), ?_⟩
  rintro _ _ ⟨(_ | c), -, l, rfl⟩ nz
  · exact (nz rfl).elim
  have a : Lamp.Triad (p.t.b.gPocket (f.star (pC q))) F := by
    have g : Peer p.t.b (f.star (pC q)) q :=
      (Peer.of_slide ..).trans (h.peer m d).symm
    rwa [g.metric h.ok.regular m]
  have x := (WideZ.disc ..).near d
  rw [h.play l, ((h.hol_arc l).atZ x).difZ_dir_smul, h.dif_arc l m d,
    smul_eq_mul, mul_add, add_div, add_sub_right_comm, mul_div_right_comm]
  refine (h.pace (ball_in l (h.ball_star d)) a w).add ?_
  have y := (h.hol_error l).price_difZ_disc (h.price_error l) d r
  refine ((t.mul y).div (h.ax l)).mono ?_

  have : 0.3*p.t.db + 3*p.t.w ≤ 10*p.t.db := by xpay p.t.y.pos []
  linarith only [this]

end Stamp

/-! ## Sparse dictionary -/

open scoped ZoomCalc.Tablet
section
variable [IntegrationTheory] [FourierTheory] [GenericTheory]

omit [Request] [Design] [Forecast] in
theorem sparse_table {A R : Type} [Reps A R] [Tabular A] {L : Set K} {loss q : ℝ}
    {x : A → K} (l : Lifts x) (i : Function.Injective x)
    (k : ∀ a, IntK (x a)) (b : ∀ a, Price q (x a))
    (s : L ⊆ Set.range x) (c : Price (-loss) (tabCard A)) :
    Card.Sparse L loss := by
  intro u t n p hp ζ
  let I := gridBoxZ (-mon (q-1)) (mon (q-1))
  let y (j : K) := waveZ j (ζ/(2*K.pi)) * Card.coeff u j
  have m : ∀ a, x a ∈ I.set := fun a => mem_gridBoxZ_set_k.mpr
    ⟨k a, abs_le.mp ((b a).high (by linarith)).abs_lt_mon.le⟩
  have g : Lifts y := by
    simp only [y, waveZ, pairZ_k]
    exact (LiftsOn.id.mul (.const _)).wave.mul t.lifts_coeff
  have v {j} (e : CartInt j) (z : y j ≠ 0) :=
    s (n j (cartInt_k.mp e) (right_ne_zero_of_mul z))
  have grid : GridSupportZ (Card.coeff u) :=
    ⟨q, fun j e z => by obtain ⟨a, rfl⟩ := s (n j (cartInt_k.mp e) z); exact b a⟩
  have lift := g.comp l (fun _ _ => trivial)
  rw [← t.synth_coeff grid, Card.synth, synthZ_apply]
  change Price _ (integralZ gridZ y)

  have e : integralZ gridZ y = integralZ I y := by
    refine gridZ_eq_gridBoxZ (g.mono (Set.subset_univ _)) ?_
    intro j e z; obtain ⟨a, rfl⟩ := v e z; exact m a
  rw [e, ← tabInt_gridBox_inj l i m lift (fun _ => rfl) (fun _ e z =>
    not_ne_iff.mp (fun nz => z (v e.1 nz))), sub_eq_add_neg, add_comm]
  refine price_tabInt c lift (fun a => ?_)
  have h : Price p (Card.coeff u (x a)) :=
    if e : Card.coeff u (x a) = 0 then e.symm ▸ Price.zero else
      hp _ (n _ (k a) e) (k a)
  exact zero_add p ▸ (Price.waveZ _ _).mul h

end

namespace Stamp

open J

variable {f} (h : f.Stamp)
  {P : p.S.Clause → Prop}
include h

/-- A liftable restriction to one ray and at most one transaction (together
with the clauses of the old ray), covering all labels here. -/
theorem pool :
    ∃ P : p.S.Clause → Prop, Lifts P ∧ (∀ c, p.here f.center (.ink c) → P c) ∧
      (∀ c c', P c → P c' → p.S.ray c = p.S.ray c') ∧
        ∃ t, ∀ c, P c → p.S.atTx c = none ∨ p.S.atTx c = t := by
  by_cases e : ∃ c, p.here f.center (.ink c)
  · obtain ⟨c, l⟩ := e
    obtain ⟨T, -, g⟩ := (h.ok.desk h.shelf).host h.ok.book (here_ink.mp l)
    have a := h.ok.ready.cast.published.ray
    have r := h.ok.ready.stage.public_
    refine ⟨fun d => p.S.ray d = p.S.ray c ∧ (p.S.atTx d = none ∨ p.S.atTx d = T),
      ((r.part.post a).eq (.const _)).and
        ((r.atTx.eq (.const _)).or (r.atTx.eq (.const _))),
      ?_, fun _ _ y z => y.1.trans z.1.symm, T, fun _ y => y.2⟩
    intro d v
    have w := g (.ink d) v
    refine ⟨w.1, ?_⟩
    cases eq : p.S.atTx d with
    | none => exact .inl rfl
    | some t => exact .inr (w.2 t eq).symm
  · exact ⟨_, .const False, not_exists.mp e, fun _ _ z => z.elim, none, fun _ z => z.elim⟩

variable (ray : ∀ c c', P c → P c' → p.S.ray c = p.S.ray c')
  (tx : ∃ t, ∀ c, P c → p.S.atTx c = none ∨ p.S.atTx c = t)
include ray tx

theorem tagged {c d} (m : P c) (n : P d)
    (i : p.C.code (p.S.part c) = p.C.code (p.S.part d))
    (k : p.S.key c = p.S.key d) : c=d := by
  have r := ray _ _ m n
  have e := h.ok.ready.cast.code_inj r i
  have a := h.ok.book.roster
  apply a.unique r
  by_cases b : p.S.key c = 0
  · rw [(a.old ((a.bare c).mpr b)).1, (a.old ((a.bare d).mpr (k.symm.trans b))).1, e]
  obtain ⟨t, g⟩ := tx
  have z := mt (a.bare c).mp b
  have u := (g _ m).resolve_left z
  have w := (g _ n).resolve_left (mt (a.bare d).mp (fun l => b (k.trans l)))
  cases t with
  | none => exact (z u).elim
  | some t => rw [(a.new u).2.1, (a.new w).2.1, e, k]

/-- Bound by the ray-local code count times a standard finite
multiplicity (possible keys). -/
theorem sparse_count [Tabular (Subtype P)] :
    Price (-(0.001*p.t.db)) (tabCard (Subtype P)) := by
  let S := {k : Charge | Small k (long p.t.y)}
  have : Fintype S := by
    refine Set.Finite.fintype ((Set.finite_Icc (a := fun _ => -(long p.t.y : ℤ))
      (b := fun _ => (long p.t.y : ℤ))).subset ?_)
    intro k y
    have g (i) : - (long p.t.y : ℤ) ≤ k i ∧ k i ≤ long p.t.y := by have := y i; omega
    exact ⟨fun i => (g i).1, fun i => (g i).2⟩
  have : Tabular S := .finite
  let m := mon (-(0.001*p.t.db))
  let b := Zed.floor m
  let id (c) : Zed := ⟨_, h.ok.ready.cast.code (p.S.part c)⟩
  have slot (c) : |id c| ≤ b := Zed.le_floor.mpr (by
    rw [Zed.val_abs]
    exact ((h.ok.ready.cast.code_price _).high
      (show -(0.001*p.t.db) < _ by xpay p.t.y.pos [])).abs_lt_mon.le)
  let no (c : Subtype P) : b.set × S :=
    (⟨id c, slot c⟩, ⟨_, h.ok.book.roster.small c⟩)
  have i : Function.Injective no := by
    intro c d e
    exact Subtype.ext (h.tagged ray tx c.prop d.prop
      (congrArg (fun u => u.1.val.val) e) (congrArg (fun u => u.2.val) e))
  have li : Lifts id := Zed.lifts_val_iff.mp
    (h.ok.ready.stage.public_.part.post h.ok.ready.cast.published.code)
  have l : Lifts no :=
    (LiftsOn.id.val.post li).pair (LiftsOn.id.val.post h.ok.ready.stage.public_.key)
  refine Price.of_le ?_ tabCard_nonneg (tabCard_le_of_inj l i)
  rw [tabCard_prod, Zed.card_set, tabCard_fintype]
  have t : Price (-(0.001*p.t.db)) m := by unfold m; zprice []
  have e : b.val ≤ m := K.floor_le m
  have g : Price (-(0.001*p.t.db)) (max (b.val+b.val+1) 0) :=
    ((t.add t).add (Price.one.mono (by xpay p.t.y.pos []))).of_le (le_max_right ..)
      (max_le (by gcongr) (by have : 0 < m := mon_pos _; positivity))
  simpa using g.mul (Price.natCast (Fintype.card S))

omit ray tx
variable [GenericTheory] [IntegrationTheory] [FourierTheory]

theorem sparse (k : ℕ) : Card.Sparse (f.label k) (0.001*p.t.db) := by
  obtain ⟨P, l, v, r, t⟩ := h.pool
  have := Tabular.subtype l
  refine sparse_table (q := -1.03*fast p.t.y)
    (x := Sum.elim (fun _ : Fin 1 => 0) (fun c : Subtype P => p.S.ax c))
    (lifts_sum_elim (.const _) (LiftsOn.id.val.post h.ok.ready.stage.public_.ax))
    ?_ ?_ ?_ ?_ ?_
  · rintro (a|c) (b|d) e
    · exact congrArg _ (Subsingleton.elim ..)
    · exact (h.ok.book.roster.ne d e.symm).elim
    · exact (h.ok.book.roster.ne c e).elim
    · exact congrArg _ (Subtype.ext (h.ok.book.roster.unique (r _ _ c.prop d.prop) e))
  · exact fun | .inl _ => IntK.zero | .inr c => (h.ok.carrier c).index
  · exact fun | .inl _ => Price.zero | .inr c => h.ok.ax_price (.ink c)
  · rintro _ ⟨(_|c), -, u, rfl⟩
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inr ⟨c, v _ u⟩, rfl⟩

  · rw [tabCard_sum, tabCard_fin, Nat.cast_one]
    exact (Price.one.mono (by xpay p.t.y.pos [])).add (h.sparse_count r t)

variable [ArcTheory] [ElemTheory] [PocketTheory] [OrthoTheory]

theorem ready {q} (m : q ∈ p.t.b.pocketBand)
    (d : p.t.b.pocketChart q ∈ f.discAt) :
    f.card.Ready p.t.l p.t.b q f.radius p.t.db where
  pos := by xpay p.t.y.pos []
  sparse := h.sparse
  freq := by
    rintro _ _ ⟨(_|c), -, l, rfl⟩ nz
    · exact (nz rfl).elim
    · exact h.ax l
  pay _ _ := h.pay m d

theorem records [HullTheory] :
    f.card.Records p.t.y p.t.b p.C p.stubs f.t f.X f.fee where
  toCoherent := h.coherent
  leap m d := (h.ready m d).leap (cap := Card.allowance p.t.y) (by
    erw [disc_eq d]; exact h.coherent)
  width := by rintro _ _ ⟨a, -, l, rfl⟩; exact h.width l
  ledger _ u v := h.read (h.ok.stubs_read u).toScreening v fun _ => h.bare_eye v
  coat top := h.coat top

end Stamp
end Form
end Print

public theorem OK.issue [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [FourierTheory] [HullTheory] [OrthoTheory] [PocketTheory] (h : p.OK) :
    Card.Issue p.t.y p.t.b p.C p.stubs := by
  intro t X l u r w
  obtain ⟨f, rfl, rfl, rfl, g⟩ := Print.Form.obtain_card h t X l u r w
  exact ⟨_, (Print.Form.Stamp.mk g h).records⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
