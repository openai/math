module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunLip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunReed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# At the listening point

For the final splitting axial solver. We set up the link between
the window seen on the sky-axial Fourier coefficient on a Penrose
chart, and the boosted amplitudes, including local regularity.
This is also needed by the controls (jet calculation).

The chart, with fixed passive clocks and spectator, gives a
section through the amplitude variables (termed Air).
On an active clause, these variables recover the table at
`listenAt`, up to **one** oscillation accounting for both:

* leftover passive twist (constant along this section),
* in the sideband case, old modulation (`over`).

Thus even in that case we have an honest calibrated window, albeit
with a different rate.

We will later have to enable just the *average* over the second clock
on old clauses. This requires some care: the clock average should be
taken on the table, but can also be seen on the Sky coefficient.
Here we do the basic geometry and unaveraged link.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open scoped XPay

open Pin Pane
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Window room needed to keep site and table holomorphic.
Independent of even the old axial frequency. -/
abbrev roomAir := 0.018*p.t.db

theorem roomAir_pos : 0 < p.roomAir := by xpay p.t.y.pos []

/-- After stripping primary oscillations, but *without*
stripping the secondary phase. Relative to full `humid`
we pay a worse rate in X and s. -/
def airy : Fin 6 → ℝ :=
  ![time p.t.y, time p.t.y, width p.t.y, width₂ p.t.y, extra p.t.y, extra p.t.y]

theorem humid_airy : p.humid ≤ p.airy := by
  have g : width p.t.y ≤ extra p.t.y := by xpay p.t.y.pos []
  intro i
  fin_cases i <;> simp [airy, humid, g]

def hissPhase (c : p.S.Clause) (w : Air) := p.S.secondary p.t.y c (w 3) (stub w)

omit [Request] [Design] [Forecast] in
theorem stub_hol {U} : Hol stub U := by
  rw [hol_pi_iff]
  intro i; fin_cases i
  · exact Hol.const 0
  · exact Hol.const 0
  · exact Hol.id.apply 4
  · exact Hol.id.apply 5

theorem hissPhase_hol (c) {U} : Hol (p.hissPhase c) U := by
  refine (p.hol_second c Set.univ).comp
    (f := fun w : Air => (w 3,stub w)) ?_ (Set.mapsTo_univ ..)
  intro f hf e
  exact ⟨hf.apply 3, stub_hol hf e⟩

variable {p} {c : p.S.Clause} {w w' : Air}

namespace OK

variable (h : p.OK)
include h

theorem slit_raw (hw : p.OnAir c w) {t} (e : p.S.atTx c = some t) :
    Price (slit p.t.y) (w 3 - p.S.slot t) :=
  h.ready.separation.slot (h.site_at hw) e

theorem hissPhase_high (hw : p.OnAir c w) (u : w' ∈ box p.airy w) :
    High 0 (p.hissPhase c w' - p.hissPhase c w) := by
  have g := h.onAir_move hw (box_anti p.humid_airy u)
  refine h.secondary_sub (fun _ => h.slit_raw hw) g.1 ?_ (u 3)
  exact high_pi_iff.mpr (by intro i; fin_cases i; exact u 4; exact u 5)

theorem devent [ElemTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
    {f : Air → A}
    (hol : Hol (fun u => KC.wave (-p.hissPhase c u) • f u) (box p.humid w))
    (sup : ∀ u, f u ≠ 0 → p.OnAir c u) :
    Hol f (box p.airy w) := by
  by_cases g : p.OnAir c w
  · have e := (hol_wave (p.hissPhase c w)).comp (p.hissPhase_hol c)
      (U:=box p.airy w) (fun _ hu => h.hissPhase_high g hu)
    refine (e.smul' (hol.mono (box_anti p.humid_airy))).congr (fun u _ => ?_)
    dsimp only
    rw [KC.wave_neg,smul_inv_smul₀ (KC.wave_ne_zero _)]
  · refine (Hol.const 0).congr fun u hu => Eq.symm (by
      by_contra v
      have wu : w ∈ box p.airy u := (box_eq hu).symm ▸ mem_box_self
      exact g (h.onAir_move (sup u v) (box_anti p.humid_airy wu)))

theorem airy_hol [ElemTheory] {A} (g : p.Packed A) (c w) :
    Hol (A c) (box p.airy w) :=
  h.devent (g.hol c w) (g.support c)

theorem iris (c) : p.Eye (p.pane c) where
  toOK := h
  geo := by
    have g := h.geometry c
    rw [g.eye_eq]
    exact g
  ink := h.stage_ink c

theorem listen_hol (c r v) : Hol (p.listenAt c r v) Glass.patch := by
  rw [hol_pi_iff]
  have g := h.iris c
  intro i; fin_cases i
  · exact g.geo.hol.apply 0
  · exact Hol.const v
  · exact (Hol.const (r 0)).add g.tock_hol
  · exact (Hol.const (r 1)).add g.also_hol
  · exact Hol.id.apply 2
  · exact Hol.id.apply 3

theorem listen_on (v) {r z} :
    p.OnAir c (p.listenAt c r v z) ↔ p.Grounded c r z :=
  h.onAir v

end OK

variable {z z' : K4} {r : KV 2}

theorem left_key (p : SetUp) (c r z) :
    p.localKey c (p.ells c r z 0) (p.ells c r z 1) z = r := by
  rw [localKey, sub_eq_iff_eq_add]
  change ![_,_] = p.ells c r z
  ext i; fin_cases i <;> rfl

theorem right_key (p : SetUp) (c ξ η z) :
    p.ells c (p.localKey c ξ η z) z = ![ξ,η] := by rw [ells,localKey,sub_add_cancel]

namespace OK

variable (h : p.OK)
include h

theorem hear_on (hw : p.OnAir c w) :
    ∃ r v z, p.Grounded c r z ∧ p.listenAt c r v z = w := by
  refine ⟨p.localKey c (w 2) (w 3) (p.site c w), w 1, p.site c w, ?_, ?_⟩
  · rw [Grounded,p.right_key]
    exact h.site_air hw
  · rw [listenAt,p.right_key]
    exact h.air_site _ hw.1

omit h in
private theorem paid_room (p : SetUp) :
    time p.t.y ≤ p.roomAir + 0.89*p.t.db ∧
    width p.t.y ≤ -p.firstSpeed + p.roomAir ∧
    width₂ p.t.y ≤ -hiss p.t.y + p.roomAir ∧ extra p.t.y ≤ p.roomAir := by
  xpay p.t.y.pos []

theorem listen_move [ArcTheory] (hz : z ∈ Glass.patch) (u : z' ∈ disc p.roomAir z) (c r v) :
    p.listenAt c r v z' ∈ box p.airy (p.listenAt c r v z) := by
  have g := h.iris c
  have i := Eye.patch hz
  have v0 := disc_anti p.roomAir_pos.le u
  have hx := (g.tock_hol.mono i).high_sub_of_difZ (fun _ e _ => g.tock_price (i e))
    v0 mem_disc_self (mem_disc.mp u)
  have hy := (g.also_hol.mono i).high_sub_of_difZ (fun _ e _ => g.also_price (i e))
    v0 mem_disc_self (mem_disc.mp u)
  obtain ⟨T,X,Y,S⟩ := paid_room p
  intro j; fin_cases j
  · exact ((g.geo.drift_fiber hz (i v0) p.roomAir_pos.le u).apply 0).mono T
  · exact show High _ (v - v) by rw [sub_self]; exact .zero
  · change High _ (r 0 + _ - (r 0 + _))
    rw [add_sub_add_left_eq_sub]
    exact hx.mono X
  · change High _ (r 1 + _ - (r 1 + _))
    rw [add_sub_add_left_eq_sub]
    exact hy.mono Y
  · exact ((mem_disc.mp u).apply 2).mono S
  · exact ((mem_disc.mp u).apply 3).mono S

theorem ground_move [ArcTheory] (hz : p.Grounded c r z) (u : z' ∈ disc p.roomAir z) :
    p.Grounded c r z' := by
  rw [← h.listen_on 0]
  exact h.onAir_move ((h.listen_on 0).mpr hz)
    (box_anti p.humid_airy (h.listen_move hz.1 u _ _ _))

theorem locate [ArcTheory] [ElemTheory] {A}
    (hz : p.Grounded c r z) (hp : p.Packed A) (v) :
    (∀ z' ∈ disc p.roomAir z, p.Grounded c r z') ∧
    Hol (A c ∘ p.listenAt c r v) (disc p.roomAir z) :=
  ⟨fun _ => h.ground_move hz,
   (h.airy_hol hp _ _).comp ((h.listen_hol ..).mono
      (fun _ u => (h.ground_move hz u).1)) (fun _ u => h.listen_move hz.1 u _ _ _)⟩

theorem fiber_depth (c) (hz : z ∈ Glass.patch) :
    (p.pane c).port ![0,0,z 2,z 3] 2 = (p.pane c).port z 2 :=
  congrFun ((h.geometry c).slice_eq hz) 2

theorem fiber_roi (c) (hz : z ∈ Glass.patch) :
    (p.stagePlate c).chart ![0,0,z 2,z 3] ∈ p.b.roi ↔
    (p.stagePlate c).chart z ∈ p.b.roi := by
  let F (x : K) := Fuzzy p.b.goal x ∧ Fuzzy x (2*p.b.z.dial.Ldiam)
  have q {x : K4} (hx : x ∈ Glass.patch) :
      (p.stagePlate c).chart x ∈ p.b.roi ↔ F ((p.pane c).port x 2) := by
    rw [← (h.iris c).level hx]
    rfl
  rw [q (show ![0,0,z 2,z 3] ∈ Glass.patch from ⟨hz.1,hz.2⟩), q hz, h.fiber_depth c hz]

theorem bright_roi (hw : p.OnAir c w) (g : (p.stagePlate c).chart (stub w) ∈ p.b.roi) :
    p.Bright c w := by
  refine ⟨hw.1,hw.2.1,?_⟩
  rw [← (h.iris c).level hw.1]
  exact g.1.nonneg h.lawful.goal_pos.le

end OK

theorem OK.lift_ray (h : p.OK) : Lifts p.S.ray :=
  h.ready.cast.published.ray.comp h.ready.stage.public_.part (Set.mapsTo_univ ..)

theorem OK.dressed (h : p.OK) [Factory] [TransferTheory] [FilterTheory] :
    p.Dressed := by
  have v : LiftsOn (fun a : p.S.Clause × K4 => (p.S.ray a.1,a.2)) {a | a.2 ∈ Glass.patch} :=
    (h.lift_ray.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair LiftsOn.id.snd
  have m := h.lifts_M.comp v (fun _ e => e)
  have u := h.lifts_vol.comp v (fun _ e => e)
  exact ⟨h,h.stage_ink,m,u⟩

/-! ### At the window -/

variable (p)

/-- Disc width for a window, strictly better than needed by the rate. -/
def spotFee (c : p.S.Clause) : ℝ :=
  match p.role c with
  | .side .. => 1.5 * old p.t.y
  | _ => p.roomAir

theorem spotFee_room (c) :
    p.roomAir ≤ p.spotFee c ∧ p.spotFee c < p.rate c := by
  unfold spotFee rate
  cases p.role c <;> dsimp only <;> xpay p.t.y.pos []

theorem spotFee_pos (c) : 0 < p.spotFee c :=
  p.roomAir_pos.trans_le (p.spotFee_room c).1

abbrev bedWindow (c : p.S.Clause) (z : K4) := disc (p.spotFee c) z

/-- Window at clause c, centered at z. None of the data of the
window depend on the center, except its domain. -/
def lilt (c : p.S.Clause) (z : K4) : Axis.Window := p.loop c (p.bedWindow c z)

theorem bed_wide (c z) : (p.lilt c z).Wide (p.bedWindow c z) := fun _ hy =>
  (disc_anti (p.spotFee_room c).2.le).trans (disc_eq hy).subset

theorem bed_patch (c) (hz : z ∈ Glass.patch) :
    p.bedWindow c z ⊆ Glass.patch :=
  (disc_anti (p.spotFee_pos _).le).trans (Eye.patch hz)

theorem bed_air (c z) : p.bedWindow c z ⊆ disc p.roomAir z :=
  disc_anti (p.spotFee_room c).1

variable {p}

theorem OK.lilt [Factory] (h : p.OK) (hz : p.Grounded c r z) :
    p.Perched (p.pane c) z (p.lilt c z) := by
  have b := h.leadPhase_ready (c:=c) (p.bed_patch _ hz.1) (p.bed_wide c z)
  have m : p.speedLog c ≤ p.t.f := by xpay p.t.y.pos [h.speed_range c]
  exact (h.iris c).perch (s:=p.carrierScene c (p.bedWindow c z)) hz.1 hz.2.1
    (p.spotFee_pos c).le (p.spotFee_room c).2 rfl b m

theorem OK.bed_ground [ArcTheory] (h : p.OK) (hz : p.Grounded c r z)
    (hx : z' ∈ p.bedWindow c z) : p.Grounded c r z' :=
  h.ground_move hz (p.bed_air _ _ hx)

/-! ### Modulation -/

variable (p)

def beatSide (c : p.S.Clause) (r : KV 2) (z : K4) : KC :=
  KC.wave ((p.over c).base z + (p.S.phase c).k * r 0)

theorem beat_exact (c r z) : ExactPrice 0 (p.beatSide c r z) := .wave _

theorem beat_price (c r z) {a : Type} [Prices a] [AddCommGroup a] [Module KC a]
    [PriceSMul KC a] (q) (x : a) :
    Price q (p.beatSide c r z • x) ↔ Price q x := by
  have e := p.beat_exact c r z
  constructor
  · intro m
    simpa only [neg_zero,zero_add,inv_smul_smul₀ e.ne_zero] using e.inv.1.smul m
  · intro m
    simpa only [zero_add] using e.1.smul m

theorem beat_dif [ElemTheory] (c r z v) :
    HasDifZ (p.beatSide c r) z v
      (p.beatSide c r z * KC.I * (2 * ↑K.pi) * ↑((p.over c).cov z ⬝ᵥ v)) := by
  have a := ((p.over c).diff_base z v).add (HasDifZ.const ((p.S.phase c).k * r 0))
  rw [add_zero] at a
  exact a.wave

variable {p}

theorem side_cases (p : SetUp) (c) :
    (∃ t i n, p.role c = .side t i n) ∨ p.over c = 0 := by
  cases e : p.role c
  case side => exact .inl ⟨_,_,_,rfl⟩
  all_goals right; simp [over,leadPhase,e]

namespace OK

variable (h : p.OK)
include h

theorem over_norm {t i n} (e : p.role c = .side t i n) (hz : z ∈ Glass.patch) :
    Price 0 ((p.over c).normalized z) := by
  have m := (h.side_over e).plane.close z hz
  have v := price_rayMom (h.old_vz (p.S.ray c)) (h.ready.cutting.vx (p.S.ray c))
  unfold rayMom at v
  simpa only [sub_add_cancel] using (m.mono (by xpay p.t.y.pos [])).add v

theorem over_price (c) (hz : z ∈ Glass.patch) :
    Price (-p.spotFee c) ((p.over c).cov z) := by
  obtain (⟨_,_,_,e⟩|e) := p.side_cases c
  · have a := h.side_over e
    have k : Low 0 (2*K.pi) := by zprice []
    have b := a.price.div k
    rw [mul_div_cancel_left₀ _ k.ne_zero,sub_zero] at b
    have q := b.smul (h.over_norm e hz)
    rw [Phase.normalized,smul_inv_smul₀ (right_ne_zero_of_mul a.low.ne_zero)] at q
    unfold spotFee
    rw [e]
    dsimp only
    exact q.mono (by xpay p.t.y.pos [])
  · rw [e,Phase.cov_zero]
    exact .zero

theorem beatHol [ArcTheory] [ElemTheory] (c r) (hz : z ∈ Glass.patch) :
    Hol (p.beatSide c r) (p.bedWindow c z) := by
  have hol := (p.over c).hol_base.mono (Set.subset_univ (p.bedWindow c z))
  refine (hol_wave ((p.over c).base z + (p.S.phase c).k * r 0)).comp (hol.add (.const _)) ?_
  intro x hx
  dsimp only
  rw [mem_disc,add_sub_add_right_eq_sub]
  refine (hol.high_sub_of_difZ (p := -p.spotFee c) ?_ hx mem_disc_self
    (mem_disc.mp hx)).mono (by simp)
  intro y hy u v
  rw [((p.over c).diff_base y u).difZ]
  have g := h.over_price c (p.bed_patch c hz hy)
  zprice [g,v]

end OK

/-! ### Spindle operations on Air -/

variable (p)

/-- At stub coordinates. -/
def needle (c : p.S.Clause) (w : Air) := p.spindle c (stub w)

abbrev Surface := Air → KM
abbrev Stereo := Air → Lane

def tt (c : p.S.Clause) (A : Surface) : Stereo :=
  fun w => (p.needle c w).label (A w)

def rest (c : p.S.Clause) (A : Surface) : Surface :=
  fun w => (p.needle c w).rest (A w)

def lead (c : p.S.Clause) (F : Surface) : Surface :=
  fun w => (p.needle c w).lead (F w)

def make (c : p.S.Clause) (F : Surface) : Stereo :=
  fun w => (p.needle c w).make (F w)

def checkAir (c : p.S.Clause) (F : Surface) : Surface :=
  fun w => SW.test (p.needle c w).p (p.needle c w).v (F w)

def trimmed (c : p.S.Clause) (A : Surface) : Prop :=
  ∀ w, SW.Slice (p.needle c w).v (A w)

/-! ### Microphone (actual view of table amplitudes) -/

structure Mic (c : p.S.Clause) where
  r : KV 2
  v : K
  z : K4
  here : p.Grounded c r z

variable {p}

namespace Mic
variable (m : p.Mic c)

abbrev win := p.lilt c m.z
abbrev dom := p.bedWindow c m.z
theorem center : m.z ∈ m.dom := mem_disc_self
abbrev loc := p.listenAt c m.r m.v

/-- Supply the modulation. -/
def strike {A : Type} [SMul KC A] (f : Air → A) (z : K4) : A :=
  p.beatSide c m.r z • f (m.loc z)

theorem priced {A : Type} [Prices A] [AddCommGroup A] [Module KC A]
    [PriceSMul KC A] {f : Air → A} {q} :
    Price q (m.strike f z) ↔ Price q (f (m.loc z)) := p.beat_price ..

theorem strike_sub {A : Type} [AddCommGroup A] [Module KC A] (f g : Air → A) (z) :
    m.strike (f - g) z = m.strike f z - m.strike g z := smul_sub ..

theorem priced_sub {A : Type} [Prices A] [AddCommGroup A] [Module KC A]
    [PriceSMul KC A] {f g : Air → A} {q} :
    Price q (m.strike f z - m.strike g z) ↔ Price q (f (m.loc z) - g (m.loc z)) :=
  m.strike_sub f g z ▸ (m.priced (f := f-g))

/-- The local relation to a metric. -/
def Metric (y : MF) (A : Surface) :=
  Set.EqOn (m.win.Y y) (m.strike A) m.dom

/-- The local relation to a density. -/
def Source (f : MF) (A : Surface) :=
  Set.EqOn (m.win.F f) (m.strike A) m.dom

/-- All set for this window. -/
structure Live : Prop extends p.Perched (p.pane c) m.z m.win where
  loc {z : K4} : z ∈ m.dom → p.OnAir c (m.loc z)
  needle {z : K4} : z ∈ m.dom → p.needle c (m.loc z) = p.spindle c z
  ticket : (p.carrierPlate c).Ticket (p.carrierScene c m.dom)

namespace Live
variable {m} (h : m.Live) {f : MF} {A : Surface}
include h

theorem label (y : m.Metric f A) (u : z ∈ m.dom) :
    m.win.label f z = m.strike (p.tt c A) z := by
  have e : m.win.Y f z = _ := y u
  exact (p.loop_label _ _ _ _).trans (by
    change (p.spindle c z).label (m.win.Y f z) = _
    rw [← h.needle u, e]
    exact (p.needle c _).lin_label.map_smul _ _)

theorem rest (y : m.Metric f A) (u : z ∈ m.dom) :
    m.win.rest f z = m.strike (p.rest c A) z :=
  (p.loop_rest _ _ _ _).trans (by
    change (p.spindle c z).rest (m.win.Y f z) = _
    rw [← h.needle u, y u]
    exact (p.needle c _).lin_rest.map_smul _ _)

theorem principal (y : m.Source f A) (u : z ∈ m.dom) :
    m.win.principal f z = m.strike (p.lead c A) z :=
  (p.loop_principal _ _ _ _).trans (by
    change (p.spindle c z).lead (m.win.F f z) = _
    rw [← h.needle u, y u]
    exact (p.needle c _).lin_lead.map_smul _ _)

theorem make (y : m.Source f A) (u : z ∈ m.dom) :
    m.win.make f z = m.strike (p.make c A) z :=
  (p.loop_make _ _ _ _).trans (by
    change (p.spindle c z).make (m.win.F f z) = _
    rw [← h.needle u, y u]
    exact (p.needle c _).lin_make.map_smul _ _)

theorem tested (y : m.Source f A) (u : z ∈ m.dom) :
    m.win.tested f z = m.strike (p.checkAir c A) z :=
  (p.loop_tested _ _ _ _).trans (by
    change SW.test (p.spindle c z).p _ (m.win.F f z) = _
    rw [← h.needle u, y u]
    exact (SW.lin_test _ _).map_smul _ _)

theorem sliced (y : m.Metric f A) (a : p.trimmed c A) :
    m.win.Sliced f := by
  intro z u
  have v : m.win.v z = _ := p.loop_v _ _ _
  rw [v,← h.needle u,y u]
  exact (a _).smul _

theorem weight (y : m.Metric f A) {q}
    (main : Price q A) (rest : p.sec c = true → Price (q+m.win.premium) (p.rest c A)) :
    m.win.Weight m.dom q f where
  main z u := by rw [y u]; exact m.priced.mpr (main _)
  rest e z u := by rw [h.rest y u]; exact m.priced.mpr (rest e _)

theorem at_roi (u : z ∈ m.dom) :
    (p.stagePlate c).chart (stub (m.loc z)) ∈ p.b.roi ↔
    m.win.chart z ∈ p.b.roi :=
  h.fiber_roi c (h.into u)

theorem bright (u : z ∈ m.dom) (roi : m.win.chart z ∈ p.b.roi) :
    p.Bright c (m.loc z) :=
  h.bright_roi (h.loc u) ((h.at_roi u).mpr roi)

end Live

theorem modulation (z : K4) :
    p.beatSide c m.r z * (KC.wave (p.primary c m.r z))⁻¹ = (m.win.e z)⁻¹ := by
  change _ = (KC.wave ((p.leadPhase c).base z))⁻¹
  have d : (p.over c).base z = _ := (Phase.baseHom z).map_sub (p.S.phase c) (p.leadPhase c)
  rw [beatSide, ← KC.wave_neg, ← KC.wave_neg, ← KC.wave_add, primary, d]
  change KC.wave ((p.S.phase c).base z - (p.leadPhase c).base z + _ + _) = _
  congr 1
  abel

/-- Orbit observed at this mic. -/
def voice (f : Braid) : MF := orbit f 0 m.v m.r (p.S.ax c)

namespace Live
variable {m} (h : m.Live)
include h

theorem readback [ArcTheory] {f : Braid} (i : Role) (law : p.CodeLaw i)
    (hf : p.AxHard f) (u : z ∈ m.dom) :
    m.strike (p.code i f c) z = (m.win.e z)⁻¹ •
      boost i (p.stagePlate c) z (m.voice f (m.win.chart z)) := by
  have e := law.site hf (h.bed_ground m.here u) m.v
  rw [read,p.left_key] at e
  change p.code i f c (m.loc z) = _ at e
  rw [strike,e,smul_smul,m.modulation]
  rfl

theorem bead [ArcTheory] {f} (law : p.CodeLaw .metric) (hf : p.AxHard f) :
    m.Metric (m.voice f) (p.codeY f c) := by
  intro z u
  have e : m.win.jac z = _ := h.ticket.jac z
  rw [Axis.Window.Y, Axis.Window.metric,e, codeY, h.readback .metric law hf u]
  rfl

theorem density [ArcTheory] {f} (law : p.CodeLaw .source) (hf : p.AxHard f) :
    m.Source (m.voice f) (p.codeF f c) := by
  intro z u
  have e : m.win.jac z = _ := h.ticket.jac z
  rw [Axis.Window.F, e, mul_smul, codeF, h.readback .source law hf u]
  rfl

theorem listen_reg {B : Type} [Arcs B] [ArcTheory]
    {A : Air → B} (reg : Hol A (box p.airy (m.loc m.z))) :
    Hol (A ∘ m.loc) m.dom :=
  reg.comp ((h.listen_hol ..).mono (fun _ => h.into))
    (fun _ u => h.listen_move m.here.1 (p.bed_air _ _ u) _ _ _)

theorem strike_reg {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [Cart B] [Module KC B] [IsScalarTower K KC B] [SMulCommClass K KC B]
    [ArcTheory] [ElemTheory]
    {A : Air → B} (reg : Hol A (box p.airy (m.loc m.z))) :
    Hol (m.strike A) m.dom :=
  (h.beatHol c m.r m.here.1).smul' (h.listen_reg reg)

end Live

end Mic

theorem OK.mic (h : p.OK) (hw : p.OnAir c w) :
    ∃ m : p.Mic c, m.loc m.z = w := by
  obtain ⟨r,v,z,e,d⟩ := h.hear_on hw
  exact ⟨⟨r,v,z,e⟩,d⟩

theorem Dressed.live [Factory] [ArcTheory] (h : p.Dressed) (m : p.Mic c) :
    m.Live where
  toPerched := h.lilt m.here
  loc u := (h.listen_on _).mpr (h.bed_ground m.here u)
  needle u := by
    have e := (h.bed_ground m.here u).1
    exact h.same _ ⟨e.1,e.2⟩ e rfl rfl
  ticket := h.loop_ticket (p.bed_patch _ m.here.1) (p.bed_wide c m.z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
