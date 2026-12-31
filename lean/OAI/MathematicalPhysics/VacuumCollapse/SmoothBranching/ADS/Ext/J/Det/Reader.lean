module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.ReadoutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.TestRestTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.FieldKeyCap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimCounter

/-!
# Action and phase readout

At a viewed test we have a response (ray, soloist) good for ordinary
measurements at any seat near that view. At a seat we have a phase
adjustment; it is shared with the dark response in the stationary case.

We do the scalar ordinary decoding up to the phase correction. Then
handle reserve locks including compression through the train and
Latin decoding for even reserve tests (`Reader.reserve`).

References: ADS jfabric, recovery of the test; jbelt, reserve
detection. Then we do fast detection and the Tanner phase correction
for pre-power decoding. Finally provide `Readout`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Reader

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped DPrice

section

/-! ## From a view to the soloists -/

open ZoomCalc Soft

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} {o : View}

lemma ok (h : Eligible s i v) : OkTag s i.1.val :=
  ⟨i.1.int, h.tick.2.fst⟩

lemma dim (h : Eligible s i v) : Eligible s i (dimmer v) :=
  ⟨h.tick, h.pure, (h.pad.sub h.pad.revR).smul _,
    by rw [dimmer, keep_smul, keep_sub, keep_revR, h.free]⟩

lemma beat (h : Eligible s i v) : i.1.val = 0 ↔ i = 0 :=
  ⟨fun e => Prod.ext (Zed.ext e) h.pure, by rintro rfl; rfl⟩

lemma fastEll (hs : s.Valid) {k : K} (hk : k ≠ 0) : (tag s k).ell ≠ 0 := by
  simp [tag, Label.ell, Frame.lab, hk, hs.clk.fast_pos.ne', hs.frame.drift.τ_pos.ne']

lemma dim_test [Test] (hs : s.Valid) (hg : Calm s G) (h : Eligible s 0 v) :
    test s G 0 (dimmer v) = dark (test s G 0 v) := by
  have h' : TestIn s 0 v :=
    ⟨h.pad.mono (by eprice [s.weight_pos]), h.free, h.tick, h.pure⟩
  have b := h'.revR
  rw [neg_zero] at b
  have t := (Test.tools hs).linear hg
  have c := t.rev h'
  rw [neg_zero] at c
  rw [dimmer, t.smul _ (h'.sub b), sub_eq_add_neg, t.add h' b.neg,
    ← neg_one_smul KC (revR v), t.smul _ b, neg_one_smul, ← sub_eq_add_neg, c, dark]

lemma dim_dead [ModeTheory] (hs : s.Valid) (hg : Calm s G)
    {H T : MF} (h : Lawn s 0 (dark H) T) : Dead s G (dark H) := by
  intro r hr
  have e : revF (dark H) = -dark H := by
    rw [dark, revF_smul, revF_sub, revF_revF, ← smul_neg, neg_sub]
  have hf := h.flo
  rw [tag_zero] at hf
  have k := (ModeTheory.ensemble hs).keys hg.timber
  have b := (k.insertions.note h.reg hf.still (k.calibration hr).center).reversal
    (hg.reversible.pen _)
  rw [e, Keyboard.direct, Rest.trio, couple_neg_left] at b
  exact neg_eq_self.mp b

omit [Request] [Design] [Forecast] in
lemma dim_balm {F F' : MF} {p : ℝ} (h : Balm p (F-F')) : Balm p (dark F-dark F') := by
  rw [← dark_sub]
  intro X hx i j
  have ha := h X hx i j
  have hb := h (rev X) hx i j
  have hp : Price 0 (1/2 : KC) := by zprice []
  rw [← zero_add p]
  exact hp.smul (ha.sub ((((price_revWeight i).mul (price_revWeight j)).smul
    hb).mono (by rw [zero_add, zero_add])))

lemma place {d : K} (h : Sits s d) : Place s d :=
  ((sits_iff s).mp h).mono (by eprice [s.weight_pos])

structure Ground (s : Stage) (G : Rest) : Prop where
  hs : s.Valid
  hg : Calm s G

lemma Ground.board [ModeTheory] (h : Ground s G) : Mode.Board s (s.keys G) :=
  (ModeTheory.ensemble h.hs).keys h.hg.timber

section
variable [Stencil] [Chime]

def Pale (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop :=
  i.1.val = 0 → ∀ r, s.TestReed r →
    Price (s.fy 0.1) ((s.keys G).P (test s G i v) r)

/-- Data at a view. -/
structure Screen (s : Stage) (G : Rest) (i : Beat) (v : Ribbon)
    (A : K) (χ : KC) (L : MF) (R : Response) : Prop extends Ground s G where
  eligible : Eligible s i v
  bud : Bud s (tag s i.1.val).ell L
  size : Size s A
  scale : Price 0 χ
  pale : Pale s G i v
  ray : Ray s (tag s i.1.val).ell L R
  singer : Soloist s i.1.val L R

def Flat (s : Stage) (ψ : Reed → KC) : Prop :=
  ∀ r, s.TestReed r → ψ r = 0

/-- Seat data. -/
structure Lit (s : Stage) (G : Rest) (i : Beat) (v : Ribbon)
    (A : K) (χ : KC) (L : MF) (R : Response) (d : K) (ψ : Reed → KC) :
    Prop extends Screen s G i v A χ L R where
  spot : Place s d
  odd (r) : ψ r.opp = -ψ r
  lifts : LiftsOn ψ {r | s.TestReed r}
  phase {r} : s.TestReed r → Price (-s.ny (s.v 230.40)) (ψ r)
  fit :
    ∃ T Z χ' L',
      Lawn s i.1.val (test s G i v) T ∧
      Pose s (tag s i.1.val).ell (s.siteF d T) Z χ' A L' ∧
      Balm (feeInput s) (L' - L) ∧
      Price (tiny s) (χ' - χ) ∧
      ∀ {r}, s.TestReed r → φ s i.1.val d Z r = ψ r

variable [Temper]

/-- At a viewed test, a pair of responses. -/
structure Double (s : Stage) (G : Rest) (i : Beat) (v : Ribbon)
    (o : View) (R S : Response) :
    Prop extends Screen s G i v o.p.A o.p.χ o.p.L R where
  view : Viewed s G i v o
  site {d} : Sits s d → near s o.z d →
    ∃ ψ,
      Lit s G i v o.p.A o.p.χ o.p.L R d ψ ∧
      (i = 0 → Lit s G i (dimmer v) o.p.A 0 (dark o.p.L) S d ψ) ∧
      (i = 0 → revR v = v → Flat s ψ)

variable {R S : Response}

abbrev floorRate (s : Stage) := s.ny (s.v 230.14)

lemma Double.decode [Contact] (p : Double s G i v o R S) (h : QuietPanels s R) :
    Price (floorRate s) o.p.A := by
  obtain ⟨_,_,_,hu,hk,hb⟩ := Contact.rigid p.hs (ok p.eligible) p.bud p.ray h
  exact p.view.seen.guard _ _ _ hu hk hb

lemma Double.fast_faint [Contact] (p : Double s G i v o R S) (hi : i ≠ 0)
    (h : QuietPanels s R) : o.p.Faint s := by
  have k := mt (beat p.eligible).mp hi
  refine ⟨(p.decode h).mono (by eprice [s.weight_pos]), ?_, p.view.seen.blank (.inl k)⟩
  obtain ⟨_, b⟩ := p.view.seen.center
  rw [b.fast (fastEll p.hs k)]
  exact Price.zero

variable [RelayTheory] [SymbolTheory]

omit [Temper] in
lemma Ground.screen {d A : K} {χ : KC} {L T : MF} {Z : Wind}
    (g : Ground s G) (e : Eligible s i v) (p : Pale s G i v) (y : Place s d)
    (t : Lawn s i.1.val (test s G i v) T)
    (b : Pose s (tag s i.1.val).ell (s.siteF d T) Z χ A L) :
    ∃ R, Screen s G i v A χ L R := by
  have k := ((RelayTheory.atSite g.hs g.hg.timber y).posed (ok e) t b).silenced p
  obtain ⟨R,hr,w⟩ := SymbolTheory.response g.hs (ok e) b.bud k
  exact ⟨R,g,e,b.bud,b.size,b.scale,p,hr,w⟩

variable [Test] [ModeTheory] [TemperLaw]

lemma Ground.double (g : Ground s G) (h : Viewed s G i v o) :
    ∃ R S, Double s G i v o R S := by
  have y : Place s (unseat s o.z) := place (by rw [Sits, seat_unseat]; exact h.position)
  obtain ⟨_,b⟩ := h.seen.center
  have hp : Pale s G i v := by
    intro k r hr
    refine ((TemperLaw.size g.hs g.hg h.eligible h.sized).p_price _ ((beat h.eligible).mp k) hr).mono ?_
    simp [inkPrice, Params.pole]
    eprice [s.weight_pos]
  obtain ⟨R,p⟩ := g.screen h.eligible hp y h.lawn b.toPose
  have hd (hi : i = 0) : Lawn s i.1.val (test s G i (dimmer v)) (dark o.T) := by
    subst i
    rw [dim_test g.hs g.hg h.eligible]
    exact h.dark rfl
  obtain ⟨S,q⟩ : ∃ S, i = 0 → Screen s G i (dimmer v) o.p.A 0 (dark o.p.L) S := by
    by_cases hi : i = 0
    · subst i
      have dp : Pale s G 0 (dimmer v) := by
        intro _ r hr
        rw [dim_test g.hs g.hg h.eligible, dim_dead g.hs g.hg (h.dark rfl) r hr]
        exact Price.zero
      obtain ⟨S,q⟩ := g.screen (dim h.eligible) dp y (hd rfl) (b.odd rfl)
      exact ⟨_,fun _ => q⟩
    · exact ⟨R,fun e => (hi e).elim⟩
  refine ⟨R,S,p,h,fun {d} a e => ?_⟩
  obtain ⟨_,_,Z,b',he,hb⟩ := h.seen.close _ e
  have f := (RelayTheory.atSite g.hs g.hg.timber (place a)).posed
    (ok h.eligible) h.lawn b'.toPose
  refine ⟨φ s i.1.val d Z,
    ⟨p,place a,φ_opp _ _ _ _,f.φ_lifts,f.φ_price,_,_,_,_,
      h.lawn,b'.toPose,hb,he,fun _ => rfl⟩, ?_,
    fun hi hv _ hr => f.φ_zero hr (b'.even ⟨hi,hv⟩)⟩
  intro hi
  exact ⟨q hi,place a,φ_opp _ _ _ _,f.φ_lifts,f.φ_price,_,_,_,_,
    hd hi,b'.odd ((beat h.eligible).mpr hi),dim_balm hb,by rw [sub_self]; exact Price.zero,
    f.φ_dark⟩

lemma Ground.seat (g : Ground s G) (e : Eligible s i v) (b : Sized s G i v)
    {d : K} (y : Sits s d) :
    ∃ o R S, Double s G i v o R S ∧ near s o.z d := by
  obtain ⟨o,h,a⟩ := Viewed.seat g.hs g.hg e b y
  obtain ⟨R,S,p⟩ := g.double h
  exact ⟨o,R,S,p,a⟩

end

/-! ## The ordinary quotation -/

section

def cash (s : Stage) (A : K) : KC := A * s.n * KC.I

variable {A : K}

lemma high_money (h : Size s A) : Price (s.ny (-1)) (cash s A) := by
  rw [cash]
  dprice s.weight_pos [h.price,n_price s]

lemma low_money (h : Size s A) : Low (floorRate s) (cash s A) := by
  rw [cash]
  dprice s.weight_pos [h.low,n_price s]

lemma money (h : Size s A) : cash s A ≠ 0 := (low_money h).ne_zero

/-- Scaling part of the adjustment. -/
def wedge (n : ℕ) (χ : KC) := (1 - n/2) * χ

omit [Request] [Design] [Forecast] in
lemma wedge_price (n : ℕ) {χ : KC} (h : Price 0 χ) : Price 0 (wedge n χ) := by
  rw [wedge]
  dprice [h]

/-- Normalized price of an ordinary unmarked coefficient. -/
structure Lead (s : Stage) (i : Beat) (σ : K) (j : KC) : Prop where
  price : Price 0 (j / σ)
  low : i = 0 → Low (s.ny 0.0001) (j / σ)
  fast : i ≠ 0 → j = 0

variable {j t : KC} {σ : K}

lemma Lead.ne (h : Lead s i σ j) (hi : i = 0) :
    j ≠ 0 ∧ (σ : KC) ≠ 0 := div_ne_zero_iff.mp (h.low hi).ne_zero

abbrev halfEcho (s : Stage) := s.ny (-0.0002)
abbrev lump (s : Stage) := -s.ny (s.v 230.40)

structure Quoted (s : Stage) (i : Beat) (σ : K) (j t : KC)
    (A : K) (adj song : KC) : Prop where
  tested : Price (lump s) (t / σ)
  fast : i ≠ 0 → Price (-feeCost s) (t / σ)
  weak : i ≠ 0 → Price (feeCost s) (t / σ) → Price (s.ny 0.02) song
  gross : i = 0 → Price (lump s) (t / j)
  ratio : Price (halfEcho s) song
  unit : i = 0 → Price (halfEcho s) ((t/j-adj)/cash s A)
  close : i = 0 → Price (s.ny 0.06) ((t/j-adj)/cash s A - song)

lemma quote_of_echo (size : Size s A) (lead : Lead s i σ j)
    {adj f p e : KC}
    (lump_adj : Price (lump s) adj)
    (hf : ExactPrice 0 f)
    (hp : Low (s.ny 0.0001) p) (he : Price (s.ny (-0.0001)) e)
    (sig : i = 0 → Price (s.ny 0.1) (j/σ-f*p))
    (echo : Price (s.ny 0.09) (((t/σ)-adj*(j/σ))/cash s A - f*e)) :
    Quoted s i σ j t A adj (e/p) := by
  let y := ((t/σ)-adj*(j/σ))/cash s A
  have yp : Price (s.ny (-0.0001)) y := by
    unfold y; dprice s.weight_pos [hf, he, echo]
  have t_eq : t/σ = y*cash s A + adj*(j/σ) := by
    rw [div_mul_cancel₀ _ (money size), sub_add_cancel]
  have song : Price (halfEcho s) (e/p) := by dprice s.weight_pos [hp, he]
  have cancel : (f*e)/(f*p) = e/p := mul_div_mul_left _ _ hf.ne_zero
  have close (hi : i = 0) :
      Price (s.ny 0.06) ((t/j-adj)/cash s A - e/p) := by
    have form : (t/j-adj)/cash s A = y/(j/σ) := by
      unfold y
      symm
      rw [div_right_comm, sub_div, div_div_div_cancel_right₀ (lead.ne hi).2,
        mul_div_cancel_right₀ _ (lead.low hi).ne_zero]
    rw [form, ← cancel]
    change Price _ (y - _) at echo
    dprice s.weight_pos [echo, sig hi, lead.low hi, he, hp, hf]
  have unit (hi : i = 0) : Price (halfEcho s) ((t/j-adj)/cash s A) := by
    dprice s.weight_pos [song, close hi]
  refine ⟨?_, ?_, ?_, ?_, song, unit, close⟩
  · rw [t_eq]
    dprice s.weight_pos [yp, high_money size, lump_adj, lead.price]
  · intro hi
    -- Rewrite only j, not y.
    rw [t_eq, lead.fast hi, zero_div, mul_zero, add_zero]
    dprice s.weight_pos [yp, high_money size]
  · intro hi ht
    rw [lead.fast hi, zero_div, mul_zero, sub_zero] at echo
    rw [← cancel]
    dprice s.weight_pos [echo, ht, low_money size, hf, hp]
  · intro hi
    rw [← sub_add_cancel (t/j) adj,
      ← div_mul_cancel₀ (t/j-adj) (money size)]
    dprice s.weight_pos [unit hi, high_money size, lump_adj]

lemma recalc (size : Size s A) (lead : Lead s i σ j)
    {adj adj' f e : KC} (err : Price (tiny s) (adj' - adj))
    (echo : Price (s.ny 0.09) ((t-adj'*j) / (σ * A * s.n : K) - f * KC.I * e)) :
    Price (s.ny 0.09) ((t/σ - adj*(j/σ)) / cash s A - f*e) := by
  have r := echo.div ExactPrice.I.low
  rw [sub_zero, KC.ofK_mul, KC.ofK_mul, sub_div, mul_right_comm f,
    mul_div_cancel_right₀ _ ExactPrice.I.ne_zero,
    ← div_mul_eq_div_div, mul_assoc, mul_assoc, ← mul_assoc (A:KC)] at r
  change Price _ ((t-adj'*j) / (σ * cash s A) - _) at r
  rw [div_mul_eq_div_div, sub_div, mul_div_assoc] at r
  apply price_carry r
  rw [sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_left, ← sub_mul]
  dprice s.weight_pos [err, lead.price, low_money size]

variable [Stencil] [Chime] [ChimeLaw] [SymbolTheory]
variable {d c : K} {N : ℕ} {B : Battle (Quire N)} {g : Duel (Quire N)}

lemma chief (h : B.Ordinary s d c) (m : B.Still ↔ i = 0) (w : HardCombat s B g)
    (r : (B.score d).Rings s c) : Lead s i (songScale s N) (B.signal g) := by
  have fast (hi : i ≠ 0) : B.signal g = 0 := ite_eq_right (mt m.mp hi)
  by_cases hi : i = 0
  · obtain ⟨f,hf,p⟩ := SymbolTheory.signal h (m.mpr hi) w
    have q := ((ChimeLaw.kit h.valid).ping_price r.plays).price
    have both : Price 0 (B.signal g / songScale s N) ∧
        Low (s.ny 0.0001) (B.signal g / songScale s N) := by
      dprice s.weight_pos [hf, p, q, r.low]
    exact ⟨both.1, fun _ => both.2, fast⟩
  exact ⟨by rw [fast hi, zero_div]; exact Price.zero, fun e => (hi e).elim, fast⟩

variable [ModeTheory]
variable {χ : KC} {L : MF} {R : Response} {ψ : Reed → KC}

omit [Stencil] [Chime] [ChimeLaw] [SymbolTheory] in
lemma playable (h : B.Ready s) (a) : s.TestReed (B.t.reed (B.n a)) := by
  obtain ⟨_,ht,e⟩ := h.keys
  rw [e]
  exact (((ModeTheory.ensemble h.valid).keys ht).playing (h.tuned a)).reed

lemma Lit.bill (p : Lit s G i v A χ L R d ψ)
    (h : B.Ordinary s d c)
    (hN : Neutral (B.topLabel + tag s i.1.val))
    (m : B.Still ↔ i = 0)
    (w : HardCombat s B g) (r : (B.score d).Rings s c) :
    Quoted s i (songScale s N) (B.signal g) (B.test g (test s G i v)) A
      (B.adjustment χ ψ) (ratio s R (B.score d) c) := by
  obtain ⟨_,Z,χ',_,hu,hz,hb,he,hφ⟩ := p.fit
  obtain ⟨f,hf,sig,echo⟩ := p.singer h ⟨hN,m.trans (beat p.eligible).symm⟩ w hu hz hb
  have lead := chief h m w r
  refine quote_of_echo p.size lead ?_ (by dprice [hf]) r.low
    ((ChimeLaw.kit p.hs).echo_price p.ray.gentle r.plays)
    (fun hi => sig (m.mpr hi)) (recalc p.size lead ?_ echo)
  · refine Price.add ?_ (.sum (fun a _ => p.phase (playable h.toReady a)))
    exact (wedge_price _ p.scale).mono (by eprice [s.weight_pos])
  · unfold Battle.adjustment
    simp only [hφ (playable h.toReady _), add_sub_add_right_eq_sub, ← mul_sub]
    dprice s.weight_pos [he]

end

/-! ## Through the pole train: scalar estimates -/

section
abbrev links (s : Stage) := s.L - 1
abbrev swell (s : Stage) := s.ny (s.v 230.12)

lemma fiveScale (hs : s.Valid) :
    Price (s.ny (-10)) (songScale s 0) ∧ Low (s.ny 10) (songScale s 0) := by
  have nt := n_price s
  have p : 0 < s.τ := hs.frame.drift.τ_pos
  have tp : Price (-s.fy s.geom) s.τ := hs.frame.drift.τ_price
  have ti : Price (-s.fy s.geom) s.τ⁻¹ := hs.frame.drift.τ_inv_price
  have ty : Low (s.fy s.geom) s.τ := by
    dprice s.weight_pos [p.ne', ti]
  have f := (nt.price.mul tp).sqrt
  have g := (nt.low.mul ty).sqrt (mul_pos (n_pos s) p).le
  rw [songScale, add_zero]
  dprice (menu := s.m) s.weight_pos [nt,f,g]

structure Deep (s : Stage) (j : KC) : Prop where
  price : Price (-swell s) (j/rScale s)
  low : Low (swell s) (j/rScale s)

structure Coupled (s : Stage) (j z k : KC) : Prop where
  valid : s.Valid
  error : Price (Train.precision s) (k*j-z)
  ticket : Price (links s * prefixGap s - Train.toll s) k
  ticketLow : Low (links s * prefixGap s + Train.toll s) k
  lead : Lead s 0 (songScale s 0) z

variable {j z k : KC}

lemma Coupled.short (c : Coupled s j z k) :
    Price (s.ny (-11)) z ∧ Low (s.ny 11) z := by
  rw [← div_mul_cancel₀ z (c.lead.ne rfl).2]
  dprice s.weight_pos [c.lead.price,c.lead.low rfl,(fiveScale c.valid).1,(fiveScale c.valid).2]

lemma Coupled.deep (c : Coupled s j z k) : Deep s j := by
  let m : K := mon (-prefixGap s) ^ links s
  have p : ExactPrice (-(links s * prefixGap s)) (m : KC) := by
    rw [← mul_neg]
    exact ((ExactPrice.mon _).pow _).ofK
  have u : Price (-Train.toll s) (k*m) :=
    (c.ticket.mul p.price).mono (by linarith only)
  have l : Low (Train.toll s) (k*m) :=
    (c.ticketLow.mul p.low).mono (by linarith only)
  have e : j / rScale s = (k*j) / ((k*m) * songScale s 0) := by
    rw [mul_right_comm k, mul_assoc, mul_div_mul_left _ _ c.ticketLow.ne_zero]
    exact congrArg (j / ·) (KC.ofK_mul _ _)
  have both : Price (-swell s) (j / rScale s) ∧ Low (swell s) (j / rScale s) := by
    rw [e]
    dprice s.weight_pos [u,l,c.short.1,c.short.2,c.error,(fiveScale c.valid).1,(fiveScale c.valid).2]
  exact ⟨both.1,both.2⟩

/-- Compression error even divided by the signal, when the terminal
readout is ordinary-sized. -/
lemma Coupled.pull (c : Coupled s j z k)
    {t y dr : KC} (h : Price (Train.precision s) (k*(t-j*dr)-y))
    (gross : Price (lump s) (y / z)) :
    Price (feePrecision s) (t/j - dr - y/z) := by
  have l : Low (s.ny 11) (k*j) := by dprice s.weight_pos [c.short.2,c.error]
  have q := ratio_change (m := feePrecision s) gross c.short.2 l
    (h.mono (by eprice [s.weight_pos])) (c.error.mono (by eprice [s.weight_pos]))
  obtain ⟨hk,hj⟩ := mul_ne_zero_iff.mp l.ne_zero
  rwa [mul_div_mul_left _ _ hk, sub_div, mul_div_cancel_left₀ _ hj] at q

lemma Deep.nz (h : Deep s j) : j ≠ 0 ∧ (rScale s : KC) ≠ 0 :=
  div_ne_zero_iff.mp h.low.ne_zero

lemma Deep.down (h : Deep s j) (t : KC) :
    t/rScale s = t/j * (j/rScale s) := by rw [← mul_div_assoc, div_mul_cancel₀ _ h.nz.1]

lemma Deep.up (h : Deep s j) (t : KC) :
    t/j = (t/rScale s) / (j/rScale s) :=
  (div_div_div_cancel_right₀ h.nz.2 _ _).symm

lemma Deep.gross (h : Deep s j)
    {t dr endRatio : KC} (err : Price (feePrecision s) (t/j - dr - endRatio))
    (cost : Price (lump s) dr) (quote : Price (lump s) endRatio) :
    Price (-feeGross s) (t/rScale s) := by
  rw [h.down]
  dprice s.weight_pos [err, cost, quote, h.price]

def factor (s : Stage) : KC := 1 - (5+(links s:KC))/2

lemma factor_price (s : Stage) : ExactPrice 0 (factor s) := by
  have e : Shadows (factor s) ((1 - (5+(links s:ℂ))/2) : ℂ) := by
    rw [factor]
    exact Shadows.one.sub (((Shadows.ofNat 5).add (.natCast _)).div (.ofNat 2) two_ne_zero)
  have p : 1 - (5+(links s:ℝ))/2 ≠ 0 := by linarith only [Nat.cast_nonneg (α := ℝ) (links s)]
  exact e.exactPrice (by simpa using Complex.ofReal_ne_zero.mpr p)

structure Masked (s : Stage) (A : K) (χ j t fee song : KC) :
    Prop extends Deep s j where
  size : Size s A
  scale : Price 0 χ
  cost : Price (-swell s) fee
  ratio : Price (halfEcho s) song
  close : Price (s.ny 0.06) ((t/j - factor s * χ - A * fee)/cash s A - song)

variable {A : K} {χ t bill song : KC}

lemma Deep.masked (h : Deep s j) (size : Size s A) (scale : Price 0 χ)
    {dr endRatio : KC} (err : Price (feePrecision s) (t/j - dr - endRatio))
    (fare : Price (feePrecision s) (dr - ((links s : KC) * (-χ/2) + A * bill)))
    (cost : Price (-swell s) bill) (ratio : Price (halfEcho s) song)
    (close : Price (s.ny 0.06) ((endRatio-wedge 5 χ)/cash s A-song)) :
    Masked s A χ j t bill song := by
  refine ⟨h,size,scale,cost,ratio,price_carry close ?_⟩
  rw [sub_sub_sub_cancel_right, ← sub_div]
  convert ((err.add fare).div (low_money size)).mono
    (show s.ny 0.06 ≤ _ from by eprice [s.weight_pos]) using 3
  unfold factor wedge
  ring

lemma Masked.scale_cost (h : Masked s A χ j t bill song) :
    Price (-swell s) ((t/j - factor s * χ) / A) := by
  have p : Price (halfEcho s) ((t/j-factor s*χ-A*bill)/cash s A) := by
    dprice s.weight_pos [h.ratio, h.close]
  rw [cash, mul_assoc, div_mul_eq_div_div, sub_div _ (A * bill),
    mul_div_cancel_left₀ _ h.size.low.ofK.ne_zero] at p
  rw [← sub_add_cancel (_ / (A : KC)) bill, ← div_mul_cancel₀ (_ - bill)
    (mul_ne_zero (n_price s).ofK.ne_zero ExactPrice.I.ne_zero)]
  dprice s.weight_pos [p, n_price s, h.cost]

lemma Masked.upper (h : Masked s A χ j t bill song) :
    Price (-feeCost s) (t/rScale s) := by
  rw [h.down, ← sub_add_cancel (t/j) (factor s * χ),
    ← div_mul_cancel₀ (t/j - _) h.size.low.ofK.ne_zero]
  dprice s.weight_pos [h.scale_cost, factor_price s, h.scale, h.size.price, h.price]

lemma Masked.faint (h : Masked s A χ j t bill song)
    (ht : Price (feeCost s) (t/rScale s)) (ha : Price (floorRate s) A) :
    Price (s.ny 0.001) χ := by
  have p := h.scale_cost.mul ha.ofK
  rw [div_mul_cancel₀ _ h.size.low.ofK.ne_zero, h.up] at p
  rw [← mul_div_cancel_left₀ χ (factor_price s).ne_zero]
  dprice s.weight_pos [p,ht,h.low,factor_price s]

omit [Request] [Design] [Forecast] in
lemma alternating_div (f : Line → KC) (a : KC) :
    alternating (fun l => f l / a) = alternating f / a := by
  simp only [alternating, ← Finset.sum_div, sub_div]

lemma quiet_reserve {j t fee song : Line → KC} (ha : Size s A)
    (h : ∀ l, Masked s A χ (j l) (t l) (fee l) (song l))
    (ht : ∀ l, Price (feeCost s) (t l / rScale s))
    (hf : Price (feePrecision s) (alternating fee)) :
    Price (s.ny 0.02) (alternating song) := by
  have p : Price (feeCost s - swell s) (alternating fun l => t l / j l) :=
    price_alternating fun l => by rw [(h l).up]; exact (ht l).div (h l).low
  have q := price_alternating fun l => (h l).close
  rw [alternating_sub, alternating_div, alternating_sub, alternating_sub,
    alternating_const, alternating_mul, sub_zero] at q
  dprice s.weight_pos [p,q,ha.price,hf,low_money ha]

end

/-! ## The train for a run -/

lemma links_le (s : Stage) : links s ≤ s.m.v 230.06 := by
  apply (Nat.sub_le _ _).trans
  eprice []

lemma range (s : Stage) : Bond.Range s (prefixGap s) :=
  ⟨le_rfl, by eprice [s.weight_pos]⟩

lemma near_at [PlaneTheory] {N : ℕ} {w : Quire N → Note} {d : K} :
    let B := Battle.full (s.keys G) w
    B.Ready s → (∃ y, B.Near y) → ∀ a,
    Price 0 ((asLeg s (s.frame.reed (w a))).y - d) → B.Near d := by
  intro B h n a p
  obtain ⟨y,ny⟩ := n
  have r : Price 0 ((w a).pitch - d) := by
    rw [← sub_add_sub_cancel _ ((s.frame.reed (w a)).B / (w a).q)]
    exact ((h.tuned a).pitch_reed h.valid |>.mono (by eprice [s.weight_pos])).add p
  have q : Price 0 (y-d) := by
    rw [← sub_add_sub_cancel _ (w a).pitch]
    exact (ny.leaf h.toDuty a).sub_symm.add r
  intro I hi hl
  rw [← sub_add_sub_cancel _ y]
  exact (ny I hi hl).add q

abbrev Sheet (s : Stage) (t : ℝ) := Bond.Tariff s t (prefixGap s)

structure Markup (s : Stage) (A : K) (χ δ fee : KC) (even : Prop) : Prop where
  lumpCost : Price (lump s) δ
  cost : Price (-swell s) fee
  evenError : even → Price (feePrecision s) (δ - (-χ/2 + A * fee))

variable [Stencil] [Chime]
variable {R : Response} {A d : K} {χ : KC} {L : MF} {ψ : Reed → KC}
variable {t : ℝ} {α γ : Bond → KC}

lemma Lit.attachment [ModeTheory] (p : Lit s G 0 v A χ L R d ψ)
    (f : Sheet s t L α γ) {z : Bond} (hz : z.Valid s t (prefixGap s)) (hz' : (z.there d).Here)
    {n m : Note} {h : Hand} (e : ((s.keys G).reed n,(s.keys G).reed m) = z)
    (j : Hand.join n m = h) (b : h.Sound s) :
    Markup s A χ (h.change (s.keys G) (test s G 0 v)) (γ (z.there d)) (Flat s ψ) := by
  obtain ⟨_,Z,χ',_,a,q,l,err,u⟩ := p.fit
  have r := (f.rates p.hg.timber p.spot a q l hz hz').join e
  dsimp only at r
  rw [j] at r
  have t₁ := (p.board.playing b.a).reed
  have t₂ := (p.board.playing b.b).reed
  have t₃ := (p.board.playing b.d).reed
  have k : h.phase (s.keys G) (φ s 0 d Z) = h.phase (s.keys G) ψ := by
    unfold Hand.phase
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (u t₁) (u t₂)) (u t₃)
  rw [k] at r
  have cost := f.join.price (hz.there _) hz'
  refine ⟨?_, cost, fun even => price_carry (r b) ?_⟩
  · have pc : Price (lump s) (h.phase (s.keys G) ψ) :=
      ((p.phase t₁).add (p.phase t₂)).sub (p.phase t₃)
    dprice s.weight_pos [pc, r b, cost, q.scale, p.size.price]
  · rw [sub_sub_sub_cancel_left, add_sub_add_right_eq_sub, Hand.phase,
      even _ t₁, even _ t₂, even _ t₃, add_zero, sub_zero, add_zero, ← sub_div, neg_sub_neg]
    dprice s.weight_pos [err]

lemma Screen.sheet [BondResponseTheory] (p : Screen s G 0 v A χ L R)
    (ht : Bond.TrueScale s t) : ∃ α γ, Sheet s t L α γ :=
  BondResponseTheory.tariff p.hs ht (range _) p.bud

lemma Lit.medic [RelayTheory] (p : Lit s G 0 v A χ L R d ψ) : Medic s (test s G 0 v) := by
  obtain ⟨_,_,_,_,h,_⟩ := p.fit
  exact (RelayTheory.atSite p.hs p.hg.timber p.spot).medic h

omit [Stencil] [Chime] in
lemma adjust_flat [ModeTheory] {B : Battle (Quire 0)}
    (h : B.Ready s) (f : Flat s ψ) : B.adjustment χ ψ = wedge 5 χ := by
  simp [Battle.adjustment, wedge, f _ (playable h _)]

structure Rail (s : Stage) (G : Rest) (t : ℝ)
    (d : K) (j : KC) (T : Ribbon → KC)
    (socket : Fin (links s) → Bond) (a : Score 0) (c : K) :
    Prop extends Deep s j where
  spot : Sits s d
  valid (l) : (socket l).Valid s t (prefixGap s)
  here (l) : (socket l).Here
  measure : ∀ {A χ L R v ψ α γ},
    Lit s G 0 v A χ L R d ψ →
    Sheet s t L α γ →
    Price (-feeGross s) (T v / rScale s) ∧
    (Flat s ψ → Masked s A χ j (T v) (∑ l, γ (socket l)) (ratio s R a c))

section
variable [ChimeLaw] [SymbolTheory] [ModeTheory] [RelayTheory] [MajorityTheory]
variable {c : K} {T : Ribbon → KC}

lemma after_train (seat : Sits s d) (y : Train (links s)) (w : Quire (links s) → Note) :
    let k := s.keys G
    let B := Battle.full k w
    let D := y.last k w
    y.Route s k w d → y.Valid s t (k.reed ∘ w) →
    (D.score d).Rings s c →
    ∀ (g), HardCombat s B g →
    (∀ v, Eligible s 0 v → T v = B.test g (test s G 0 v)) →
    Rail s G t d (B.signal g) T
      (fun l => (y.bond (k.reed ∘ w) l).there d) (D.score d) c := by
  intro k B D r hy ring g hg ht
  have o : D.Ordinary s d c := ⟨r.ready, fun _ => trivial, r.discrepancy, place seat, ring.plays⟩
  have m : D.Still ↔ (0:Beat) = 0 := iff_of_true r.still rfl
  have n : Neutral (D.topLabel + tag s 0) := by rw [tag_zero, add_zero]; exact r.still
  obtain ⟨e,he⟩ := (MajorityTheory.rules r.ready).combat r.near
  have h : Coupled s (B.signal g) (D.signal e) (y.ticket w k) :=
    ⟨o.valid, r.signal hg he, r.price, r.low, chief o m he ring⟩
  have u := r.attachments
  refine ⟨h.deep, seat, fun l => (hy.bond l).there _, u.here, ?_⟩
  intro A χ L R v ψ α γ p f
  rw [ht v p.eligible]
  have cost (l) := p.attachment f (hy.bond l) (u.here l) (u.bond l) (u.join l) (u.sound l)
  have q := p.bill o n m he ring
  have err := h.pull (r.test hg he p.medic (fun l =>
    (p.pale rfl _ (u.test l)).mono (by eprice [s.weight_pos]))) (q.gross rfl)
  refine ⟨h.deep.gross err (.sum fun l _ => (cost l).lumpCost) (q.gross rfl), fun even => ?_⟩
  rw [adjust_flat o.toReady even] at q
  refine h.deep.masked p.size p.scale err ?_ (.sum fun l _ => (cost l).cost)
    q.ratio (q.close rfl)
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using
    Price.sum (fun l (_ : l ∈ Finset.univ) => (cost l).evenError even)

end

structure RailSystem (s : Stage) (G : Rest) (t : ℝ) {b : Book} (u : Input b) :
    Prop extends Ground s G where
  trueScale : Bond.TrueScale s t
  rail : ∀ {x : Run b (links s)} {c},
    x.Valid s t → (x.score s).Rings s c →
    Rail s G t x.d (u.j x.h) (u.t x.h) (x.socket s) (x.score s) c

variable {b : Book} {u : Input b}

lemma system [ChimeLaw] [SymbolTheory] [ModeTheory] [RelayTheory] [MajorityTheory]
    [PlaneTheory] [PoleTheory] (hs : s.Valid) (hg : Calm s G)
    (ht : Bond.TrueScale s t) (hu : u.Renders s G) :
    RailSystem s G t u := by
  refine ⟨⟨hs,hg⟩,ht,?_⟩
  intro x c h ring
  obtain ⟨w,g,f,p,o,n,_,m,e,j,tested⟩ := hu.lock _ x.σ h.cast
  let k := s.keys G
  have w0 : k.reed ∘ w = x.initial s := funext p
  have train := w0.symm ▸ h.train
  have a := near_at o n (.inl 0) (d := x.d) (by rw [p]; exact h.seat _)
  have r := PoleTheory.train (links_le s) o (m.mpr rfl) a f ht train
  have sc : (x.tr.last k w).score x.d = x.score s := by
    change (localReed x.d) ∘ (s.frame.reed ∘ x.tr.terminal w) = _
    rw [Train.reed_terminal, Train.localReed_terminalScore]
    change x.tr.terminalScore (_ ∘ (k.reed ∘ w)) = _
    rw [w0]
    rfl
  have sx : x.socket s = fun l => (x.tr.bond (k.reed ∘ w) l).there x.d := by
    funext l
    rw [w0, Train.there_bond]
    rfl
  rw [← sc] at ring ⊢
  rw [j,sx]
  exact after_train h.sits _ _ r train ring g e tested

/-! ## The reserve campaign -/

omit [Stencil] [Chime] [Request] [Design] [Forecast] in
lemma switch (a : K) (x : KC) : a⁻¹ • x = x/a := by
  rw [KC.smul_def, KC.ofK_inv, div_eq_inv_mul]

omit [Stencil] [Chime] [Request] [Design] [Forecast] in
lemma price_small {x : KC} {p : ℝ} (h : ¬ Low p x) : Price p x :=
  (not_low_iff.mp h).price

omit [Stencil] [Chime] [Request] [Design] [Forecast] in
lemma price_matched {ι : Type} [Fintype ι] {w : Line → ι → KC}
    (e : Equiv.Perm (Fin 5 × ι)) {p : ℝ}
    (h : ∀ x, Price p (w (false,x.1) x.2 - w (true,(e x).1) (e x).2)) :
    Price p (alternating fun l => ∑ j, w l j) := by
  let f (bit : Bool) (x : Fin 5 × ι) := w (bit,x.1) x.2
  have q : Price p (∑ x, (f false x - f true (e x))) :=
    Price.sum (fun x _ => h x)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type] at q
  exact q

variable [Temper]

lemma Rail.mirrored {j T socket a c S} (r : Rail s G t d j T socket a c)
    (p : Double s G 0 v o R S)
    (f : Sheet s t o.p.L α γ) (ev : revR v = v) (nd : near s o.z d) :
    Masked s o.p.A o.p.χ j (T v) (∑ l, γ (socket l)) (ratio s R a c) :=
  let ⟨_,l,_,e⟩ := p.site r.spot nd
  (r.measure l f).2 (e rfl ev)

variable [BondResponseTheory]

lemma RailSystem.campaign [ChimeLaw] [StencilLaw] [Contact]
    (r : RailSystem s G t u)
    {S} (p : Double s G 0 v o R S) (ev : ReserveTest s G v)
    {accept} (h : RProgram b s t accept o.z)
    (small : ∀ l, b.lockTeam l = .reserve → accept l →
      Price (feeCost s) (u.t l v / rScale s)) : o.p.Faint s := by
  obtain ⟨α,γ,f⟩ := p.sheet r.trueScale
  have q : QuietPanels s R := by
    refine Campaign.quiet h r.hs p.ray.gentle ?_
    rintro (_|N) a c hd ring
    swap; · exact (show False from hd).elim
    obtain ⟨x,⟨e,laced⟩,hx⟩ := hd
    have g (l) := r.rail (hx l).1 (c := c l) (by rw [(hx l).2.2.2]; exact ring l)
    have m (l) := (g l).mirrored p f ev.rev (hx l).2.1
    rw [← show (fun l => (x l).score s) = a from funext fun l => (hx l).2.2.2]
    refine quiet_reserve p.size m (fun l => small _ (hx l).1.reserve (hx l).2.2.1)
      (price_matched e fun y => ?_)
    exact f.join.stable ((g _).valid _) ((g _).valid _) ((g _).here _) ((g _).here _)
      ((laced y).mono (by eprice [s.weight_pos]))
  have ha := p.decode q
  refine ⟨ha.mono (by eprice [s.weight_pos]), ?_, p.view.seen.blank (.inr ev.dead)⟩
  obtain ⟨_|N,_,hd,_⟩ := Campaign.exists_pair h r.hs
  swap; · exact (show False from hd).elim
  obtain ⟨x,_,hx⟩ := hd
  obtain ⟨hv,hn,hx,_⟩ := hx (false,0)
  obtain ⟨_,ring⟩ := hv.sounded.rings
  exact ((r.rail hv ring).mirrored p f ev.rev hn).faint (small _ hv.reserve hx) ha

variable [TemperLaw] [Test] [ModeTheory] [RelayTheory] [SymbolTheory]

lemma Rail.lock {j T socket a c} (r : Rail s G t d j T socket a c)
    (g : Ground s G) (ht : Bond.TrueScale s t) :
    LockSize s G (rScale s) j T where
  price := by rw [switch]; exact r.price.mono (by eprice [s.weight_pos])
  low := by rw [switch]; exact r.low.mono (by eprice [s.weight_pos])
  tested v e z := by
    obtain ⟨_,_,_,p,nd⟩ := g.seat e z r.spot
    obtain ⟨_,l,_⟩ := p.site r.spot nd
    obtain ⟨_,_,f⟩ := p.sheet ht
    rw [switch]
    exact (r.measure l f).1
  dim v e z := by
    obtain ⟨_,_,_,p,nd⟩ := g.seat e z r.spot
    obtain ⟨_,_,l,_⟩ := p.site r.spot nd
    obtain ⟨_,_,f⟩ := (l rfl).sheet ht
    rw [switch]
    exact (r.measure (l rfl) f).1

theorem reserve [PoleTheory] [PlaneTheory] [MajorityTheory]
    [ChimeLaw] [StencilLaw] [Contact] {r : Roster b.Lock}
    (hs : s.Valid) (hg : Calm s G) (ht : Bond.TrueScale s t)
    (lay : ReserveLayout b s t r) (hu : u.Renders s G) :
    ReserveRecognition s G b r u := by
  have d := system hs hg ht hu
  constructor
  · intro h hh
    obtain ⟨_,rfl,p⟩ := lay.runs h hh
    obtain ⟨_,ring⟩ := p.sounded.rings
    exact (d.rail p ring).lock d.toGround ht
  · intro h v hh e
    obtain ⟨_,rfl,p⟩ := lay.runs h hh
    obtain ⟨_,ring⟩ := p.sounded.rings
    obtain ⟨_,_,_,a,n⟩ := d.seat e.eligible e.sized p.sits
    obtain ⟨_,_,f⟩ := a.sheet ht
    rw [switch]
    exact ((d.rail p ring).mirrored a f e.rev n).upper
  · intro v e i
    obtain ⟨_,hz,w⟩ := lay.program i
    obtain ⟨j,o,h,n,ne⟩ := Viewed.bold hs hg e.eligible e.sized hz
    obtain ⟨_,_,p⟩ := d.double h
    by_contra bad
    refine ne (d.campaign p e (n.symm ▸ w j) ?_)
    intro l hl hi
    exact price_small fun low => bad ⟨l,hl,hi, by rw [switch]; exact low⟩

end

/-!
## Tanner phase correction and pre-power decoding

After the view preparations we finish the pre-power readout. In
particular we justify the correction made for phase advancement:
we can estimate it individually at any Tanner probe, and it is
negligible on matched alternating sums.

See ADS jfabric, recovery step.
-/

section

open ZoomCalc Soft

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} {o : View}

open Tanner

def unary (s : Stage) {b : Book} (ψ : Reed → KC) (w : Word b.Wave) : KC :=
  w.dot (ψ ∘ b.reed s)

variable {N : ℕ}

lemma adjustment_cast {b : Book} {σ : Cast b N} {w}
    (h : σ.Represents w)
    {B : Battle (Quire N)} (p : ∀ a, B.t.reed (B.n a) = b.sreed s (σ a))
    {ψ} (odd : ∀ r : Reed, ψ r.opp = -ψ r)
    (χ : KC) :
    B.adjustment χ ψ = wedge w.len χ + unary s ψ w := by
  have e : Nat.card (Quire N) = w.len := by rw [h.len]; simp [Quire]
  have l : MI.letters (Quire N) = Finset.univ := by ext; simp
  rw [Battle.adjustment, wedge, e, l, unary, h.dot]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [p]
  rcases Int.units_eq_one_or (σ a).1 with k|k <;> simp [Book.sreed,k,odd]

variable [Stencil] [Chime]

structure Settle (s : Stage) (G : Rest) (i : Beat) {b : Book}
    (w : Word b.Wave) (j : KC) (t : Ribbon → KC) (d : K) (g : Score N) (c : K) :
    Prop extends Lead s i (tScale s w.len) j where
  report : ∀ {v A χ L R ψ}, Lit s G i v A χ L R d ψ →
    Quoted s i (tScale s w.len) j (t v) A
      (wedge w.len χ + unary s ψ w) (ratio s R g c)

lemma settle [ModeTheory] [ChimeLaw] [SymbolTheory]
    {b : Book} {σ : Cast b N} {d c : K} {w j t}
    (pp : Input.Calibrated s G i w j t)
    (h : σ.Represents w) (spot : Sits s d) (ring : (σ.score s d).Rings s c) :
    Settle s G i w j t d (σ.score s d) c := by
  obtain ⟨n,g,f,p,o,_,hN,m,e,rfl,tested⟩ := pp _ h
  let B := Battle.full (s.keys G) n
  have sc : B.score d = σ.score s d := funext fun a => congrArg (localReed d) (p a)
  rw [← sc] at ring ⊢
  have ord : B.Ordinary s d c := ⟨o,fun _ => trivial, fun a =>
    (f a).resonance.mono (by eprice [s.weight_pos]), place spot, ring.plays⟩
  constructor
  · rw [h.len]
    exact chief ord m e ring
  intro v A χ L R ψ l
  rw [tested _ l.eligible, ← adjustment_cast h (B := B) p l.odd, h.len]
  exact l.bill ord hN m e ring

variable [Temper]

structure Catalog (s : Stage) (G : Rest) (a : Album) (k : a.Net)
    (r : Roster a.Probe) (u : Input a.toBook) : Prop extends Ground s G where
  valid : a.Valid s
  layout : TannerLayout a s k r
  input : u.Renders s G
  reed (i : a.Wave) : s.TestReed (a.reed s i)
  listen : ∀ {d h N} {g : Score N} {c},
    Sits s d → Hear a.toBook s d h g → g.Rings s c →
    Settle s G 0 (a.lock h) (u.j h) (u.t h) d g c
  trial : ∀ {N} {b : Booth a.toBook N} {c},
    b.Valid k s → (b.score s).Rings s c →
    Settle s G (ear (a.tone b.p)) (a.probe b.p) (u.jP b.p) (u.tP b.p) b.d (b.score s) c
  see : ∀ {i v o}, Viewed s G i v o → ∃ R S, Double s G i v o R S
  seat : ∀ {i v}, Eligible s i v → Sized s G i v → ∀ {d}, Sits s d →
    ∃ o R S, Double s G i v o R S ∧ near s o.z d

variable {a : Album} {k : a.Net} {r : Roster a.Probe} {u : Input a.toBook}
variable {p : a.Probe} {h : a.Lock}

lemma catalog [ModeTheory] [RelayTheory] [SymbolTheory] [TemperLaw] [ChimeLaw] [Test]
    (hs : s.Valid) (hg : Calm s G) (ha : a.Valid s)
    (l : TannerLayout a s k r) (hu : u.Renders s G) :
    Catalog s G a k r u := by
  have g : Ground s G := ⟨hs,hg⟩
  refine ⟨g,ha,l,hu,?_,?_,?_, g.double,g.seat⟩
  · intro i
    rw [← hu.reed]
    exact (g.board.playing (hu.fresh i).toTuned).reed
  · rintro d h N _ c y ⟨_,_,z,rfl⟩ ring
    exact settle (hu.lock _) z y ring
  · intro N b c z ring
    exact settle (hu.probe _) z.cast z.sits ring

namespace Catalog

variable (C : Catalog s G a k r u)
include C

lemma lock (hh : a.lockTeam h = .tanner) :
    LockSize s G (tScale s (a.lock h).len) (u.j h) (u.t h) := by
  obtain ⟨_,y,_,_,m⟩ := C.layout.locks h hh
  obtain ⟨_,q⟩ := m.1.rings
  have l := C.listen y m q
  constructor
  · rw [switch]; exact l.price.mono (by eprice [s.weight_pos])
  · rw [switch]; exact (l.low rfl).mono (by eprice [s.weight_pos])
  · intro v e z
    obtain ⟨_,_,_,p,n⟩ := C.seat e z y
    obtain ⟨_,f,_⟩ := p.site y n
    rw [switch]; exact (l.report f).tested.mono (by eprice [s.weight_pos])
  · intro v e z
    obtain ⟨_,_,_,p,n⟩ := C.seat e z y
    obtain ⟨_,_,f,_⟩ := p.site y n
    rw [switch]; exact (l.report (f rfl)).tested.mono (by eprice [s.weight_pos])

lemma lead (p : a.Probe) :
    Lead s (ear (a.tone p)) (tScale s (a.probe p).len) (u.jP p) := by
  obtain ⟨_,_,rfl,h⟩ := C.layout.booths p
  obtain ⟨_,q⟩ := h.sounded.rings
  exact (C.trial h q).toLead

lemma tested (e : Eligible s (ear (a.tone p)) v) (z : Sized s G (ear (a.tone p)) v) :
    Price (-feeGross s) ((tScale s (a.probe p).len)⁻¹ • u.tP p v) ∧
    ((a.tone p).1 ≠ 0 →
      Price (-feeCost s) ((tScale s (a.probe p).len)⁻¹ • signal a k s G u p v)) := by
  obtain ⟨_,_,rfl,h⟩ := C.layout.booths p
  obtain ⟨_,q⟩ := h.sounded.rings
  obtain ⟨_,_,_,p,n⟩ := C.seat e z h.sits
  obtain ⟨_,f,_⟩ := p.site h.sits n
  have l := (C.trial h q).report f
  rw [switch]
  refine ⟨l.tested.mono (by eprice [s.weight_pos]), fun hi => ?_⟩
  rw [signal,ite_eq_right hi,switch]
  exact l.fast (mt (ear_zero_iff _).mp hi)

lemma fast [ChimeLaw] [StencilLaw] [TemperLaw] [Contact] {l t}
    (n : s.Need l t) (hi : t.1 ≠ 0) (e : Eligible s (ear t) v) (z : Sized s G (ear t) v)
    (j : r.Bin) :
    ∃ p, accept r l t j p ∧ Low (feeCost s) ((tScale s (a.probe p).len)⁻¹ • signal a k s G u p v) := by
  obtain ⟨_,hz,w⟩ := C.layout.program l t n j
  obtain ⟨k₀,o,h,eq,ne⟩ := Viewed.bold C.hs C.hg e z hz
  obtain ⟨_,_,p⟩ := C.see h
  have campaign := (w k₀).campaign
  rw [← eq] at campaign
  by_contra bad
  have i := mt (ear_zero_iff _).mp hi
  refine ne (p.fast_faint i (campaign.quiet C.hs p.ray.gentle ?_))
  rintro N g c ⟨b,_,m⟩ ring
  refine price_alternating fun x => ?_
  obtain ⟨⟨b₁,b₂,b₃⟩,b₄⟩ := m x
  obtain ⟨_,f,_⟩ := p.site b₁.sits b₂
  have q := C.trial b₁ (c := c x) (by rw [b₄]; exact ring x)
  rw [b₃.2.1,b₄] at q
  refine (q.report f).weak i (price_small fun low => bad ⟨_,b₃,?_⟩)
  rw [signal, ite_eq_right (by rw [b₃.2.1]; exact hi), switch]
  exact low

end Catalog

/-! ## Summing errors

A mixed bound on each term: either a flat (remote) error that we
can afford on every summand, or an error pitched against the weight.
No joint liftability needed for this dichotomy and witnesses; just
liftability of the actual error and weights.
-/

def Mixed (s : Stage) (q : ℝ) (w : K) (x : KC) : Prop :=
  Price (s.fy 0.006) x ∨ ∃ z, x = w • z ∧ Price q z

section
omit [Temper] [Stencil] [Chime]
variable [GenericTheory]

omit [Request] [Design] [Forecast] in
lemma envelope {p q : ℝ} (h : p < q) {x : KC} (t : Price q x) :
    Cart.size x ≤ mon p :=
  (le_abs_self _).trans (price_mon_all_iff.mp (Cart.price_size.mpr t) p h).le

lemma Mixed.envelope' {w : K} {x : KC} {p q : ℝ} (h : Mixed s q w x) (hp : p < q) :
    Cart.size x ≤ mon (s.fy 0.004) + |w| * mon p := by
  rcases h with t | ⟨z,rfl,t⟩
  · exact le_add_of_le_of_nonneg
      (envelope (by eprice [s.weight_pos]) t)
      (mul_nonneg (abs_nonneg _) (mon_pos _).le)
  · rw [Cart.size_smul]
    exact le_add_of_nonneg_of_le (mon_pos _).le
      (mul_le_mul_of_nonneg_left (envelope hp t) (abs_nonneg _))

variable {L : Tablet}

lemma mixed_sum
    {w : L → K} (lw : Lifts w) {f : L → KC} (lf : Lifts f)
    (c : Price (-s.volume) (tabCard L))
    (m : Price 0 (∫ᶻ h, |w h| ∂tabZ L))
    {p q : ℝ} (hp : p < q) (hvol : p ≤ -s.volume + s.fy 0.004)
    (b : ∀ h, Mixed s q (w h) (f h)) :
    Price p (∫ᶻ h, f h ∂tabZ L) := by
  have pm := m.mul (Price.mon p)
  rw [zero_add] at pm
  apply Cart.price_size.mp
  apply (((c.mul (Price.mon _)).mono hvol).add pm).of_le (Cart.size_nonneg _)
  apply (size_integralZ_le_integralZ_size (Lifts.integrableZ lf _)).trans
  rw [← smul_eq_mul, ← tabInt_const, ← integralZ_mul_const, ← integralZ_add]
  exact tabInt_mono (lf.post Cart.lifts_size) (.add (.const _) (lw.abs.mul (.const _)))
    (fun i => (b i).envelope' hp)

/-- Matched errors: sum by row after matching the columns to the
rows. -/
lemma mixed_lines
    {w : Fin 5 → L → K} (lw : ∀ i, Lifts (w i))
    {f : Line → L → KC} (lf : ∀ i, Lifts (f i))
    (c : Price (-s.volume) (tabCard L))
    (m : ∀ i, Price 0 (∫ᶻ h, |w i h| ∂tabZ L))
    {p q : ℝ} (hp : p < q) (hvol : p ≤ -s.volume + s.fy 0.004)
    {e : Equiv.Perm (Fin 5 × L)} (he : Lifts e)
    (b : ∀ x, Mixed s q (w x.1 x.2)
      (f (false, x.1) x.2 - f (true, (e x).1) (e x).2)) :
    Price p (alternating fun i => ∫ᶻ h, f i h ∂tabZ L) := by
  let g (x : Fin 5 × L) := f (true,x.1) x.2
  have lg : Lifts g :=
    LiftsOn.index (p := fun (x : Fin 5 × L) i => f (true,i) x.2)
      (LiftsOn.pi fun i => .post (.snd .id) (lf _)) (.fst .id)
  have re := tabInt_comp he e.bijective lg
  rw [tabInt_prod lg, tabInt_prod (he.post lg), tabInt_fintype, tabInt_fintype] at re
  rw [alternating, ← re, ← Finset.sum_sub_distrib]
  refine Price.sum (fun i _ => ?_)
  rw [← integralZ_sub]
  exact mixed_sum (lw i)
    ((lf _).sub (.post (.pair (.const i) .id) (he.post lg)))
    c (m i) hp hvol (fun h => b (i,h))

end

section
omit [Temper]
variable [GenericTheory]

lemma playlist_sum {d : K} (m : Playlist k s d p) (va : a.Valid s)
    {ψ : Reed → KC} (l : Lifts (ψ ∘ a.reed s)) (hp : ∀ i, Price (lump s) (ψ (a.reed s i))) :
    Price (s.fy 0.006) (unary s ψ (a.probe p) -
      ∫ᶻ h, k.link p h • unary s ψ (a.lock h) ∂tabZ a.Lock) := by
  let f := ψ ∘ a.reed s
  let F i h := k.link p h * (a.lock h).vec i
  have LF : Lifts (Function.uncurry F) :=
    (.mul (.post (.snd .id) m.lifts)
      (.standard (.word_apply (.post (.snd .id) va.lifts_lock) (.fst .id)) _))
  have D (w : Word a.Wave) :
      unary s ψ w = ∫ᶻ i, w.vec i • f i ∂tabZ a.Wave :=
    (tabInt_word w f).symm
  have eq :
      ∫ᶻ h, k.link p h • unary s ψ (a.lock h) ∂tabZ a.Lock =
      ∫ᶻ i, (∫ᶻ h, F i h ∂tabZ a.Lock) • f i ∂tabZ a.Wave := by
    simp_rw [D, ← integralZ_smul, smul_smul, ← integralZ_smul_const]
    exact (tabInt_swap (p := fun i h => F i h • f i) (LF.smul (.post (.fst .id) l))).symm
  rw [eq, D, ← integralZ_sub]
  simp_rw [← sub_smul]
  have x := price_tabInt va.wave_card
    (.smul (.sub (.standard (.word_apply (.const _) .id) _) LF.tabInt) l)
    (fun i => (m.close i).smul (hp i))
  have cut {y : KC} (h : Price (-s.volume + (remote s + lump s)) y) :
      Price (s.fy 0.006) y := by dprice s.weight_pos [h]
  exact cut x

end

/-! ## Phase tokens at a booth -/

structure Kit (C : Catalog s G a k r u)
    (v : Ribbon) (o : View) (R S : Response)
    (b : Booth a.toBook N) (ψ : Reed → KC) : Prop where
  booth : b.Valid k s
  slow : (a.tone b.p).1 = 0
  sized : Sized s G 0 v
  lit : Lit s G 0 v o.p.A o.p.χ o.p.L R b.d ψ
  dim : Lit s G 0 (dimmer v) o.p.A 0 (dark o.p.L) S b.d ψ

variable {R S : Response}
variable {b b' : Booth a.toBook N} {ψ ψ' : Reed → KC}

lemma Catalog.kit (C : Catalog s G a k r u)
    (p : Double s G 0 v o R S) (h : b.Valid k s) (n : near s o.z b.d) (j : (a.tone b.p).1 = 0) :
    ∃ ψ, Kit C v o R S b ψ :=
  let ⟨_,t,d,_⟩ := p.site h.sits n
  ⟨_, h, j, p.view.sized, t, d rfl⟩

namespace Kit

variable {C : Catalog s G a k r u}
variable (B : Kit C v o R S b ψ)
include B

lemma playlist : Playlist k s b.d b.p := B.booth.playlist B.slow

lemma lift : Lifts (ψ ∘ a.reed s) :=
  B.lit.lifts.comp (Prim.lifts_reed C.valid.toValid) (fun _ _ => C.reed _)

lemma charge (i : a.Wave) : Price (lump s) (ψ (a.reed s i)) := B.lit.phase (C.reed _)

def raw (_B : Kit C v o R S b ψ) (h : a.Lock) : KC :=
  (u.t h (dimmer v) / u.j h - unary s ψ (a.lock h)) / cash s o.p.A

def token (B : Kit C v o R S b ψ) (h : a.Lock) : KC :=
  k.link b.p h • B.raw h

def debit (B : Kit C v o R S b ψ) := ∫ᶻ h, B.token h ∂tabZ a.Lock

lemma lifts : Lifts B.token := by
  have unary_l : Lifts (fun h => unary s ψ (a.lock h)) :=
    C.valid.lifts_lock.word_dot (.post (.snd .id) B.lift)
  apply (C.valid.lifts_lockTeam.eq (.const .tanner)).split
  · refine ((B.playlist.lifts.restrict _).smul
      ((((C.input.lifts_t _ B.dim.eligible).restrict _).div (C.input.lifts_j.restrict _) ?_)
      |>.sub (unary_l.restrict _) |>.div (.const _) (fun _ _ => money B.lit.size)))
    intro h hh
    have q := (C.lock hh.2).low.ne_zero
    exact fun z => q (by rw [z, smul_zero])
  · exact (LiftsOn.const 0).congr fun h hh => by rw [token,B.playlist.supported h hh.2,zero_smul]

lemma far (d : Price (remote s) (k.link b.p h)) :
    Price (s.fy 0.006) (B.token h) := by
  by_cases hh : a.lockTeam h = .tanner
  · have lo := (C.lock hh).low
    have pd := (C.lock hh).dim v B.lit.eligible B.sized
    rw [switch] at lo pd
    have ua : Price (lump s) (unary s ψ (a.lock h)) := by
      rw [unary, Word.dot_def]
      refine Price.sum (fun i _ => ?_)
      rw [zsmul_eq_mul, ← zero_add (lump s)]
      exact (Price.intCast _).mul (B.charge i)
    rw [token, raw, ← div_div_div_cancel_right₀ (div_ne_zero_iff.mp lo.ne_zero).2 _ (u.j h)]
    dprice s.weight_pos [d, ua, lo, pd, low_money B.lit.size]
  rw [token,B.playlist.supported h hh,zero_smul]
  exact Price.zero

lemma near_lock {n : ℕ} {g : Score n} {c}
    (l : Hear a.toBook s b.d h g) (r : g.Rings s c) :
    Price (halfEcho s) (B.raw h) ∧ Price (s.ny 0.06) (B.raw h - ratio s S g c) := by
  have t := (C.listen B.booth.sits l r).report B.dim
  rw [wedge, mul_zero, zero_add] at t
  exact ⟨t.unit rfl,t.close rfl⟩

lemma charge_token (h : a.Lock) :
    Mixed s (halfEcho s) (k.link b.p h) (B.token h) := by
  rcases B.playlist.branch h with d|⟨_,_,l⟩
  · exact .inl (B.far d)
  · obtain ⟨_,r⟩ := l.1.rings
    exact .inr ⟨_,rfl,(B.near_lock l r).1⟩

lemma charge_pair [ChimeLaw] [StencilLaw] (B' : Kit C v o R S b' ψ') {h'}
    (t : TunePair k s b h b' h') :
    Mixed s (s.ny 0.06) (k.link b.p h) (B.token h - B'.token h') := by
  rcases t with far | ⟨e,_,_,_,l,l',p⟩
  · exact .inl ((B.far far.1).sub (B'.far far.2))
  rw [token, token, e, ← smul_sub]
  obtain ⟨_,v⟩ := l.1.rings
  obtain ⟨_,r'⟩ := l'.1.rings
  have r := r'.move C.hs v.plays.playable.1 p
  exact .inr ⟨_, rfl,
    ((B.near_lock l r).2.sub_trans
      ((r'.ratio_close r C.hs B.dim.ray.gentle p).mono (by eprice [s.weight_pos]))).sub_trans
    (B'.near_lock l' r').2.sub_symm⟩

lemma debit_eq :
    B.debit =
    (phase a k u b.p v - ∫ᶻ h, k.link b.p h • unary s ψ (a.lock h) ∂tabZ a.Lock) /
      cash s o.p.A := by
  rw [phase, ← integralZ_sub, div_eq_mul_inv, ← integralZ_mul_const_c]
  exact tabInt_congr fun h => by
    rw [token,raw, ← smul_div_assoc, smul_sub, div_eq_mul_inv]

def balance (_B : Kit C v o R S b ψ) :=
  (pre a k u b.p v - wedge (5 + N) o.p.χ) / cash s o.p.A

variable [GenericTheory]

/-- Balance plus debit: ratio with small error. -/
lemma net {c} (ring : (b.score s).Rings s c) :
    Price (halfEcho s) (B.balance + B.debit) ∧
    Price (s.ny 0.06) (B.balance + B.debit - ratio s R (b.score s) c) := by
  let paid := unary s ψ (a.probe b.p)
  let due := ∫ᶻ h, k.link b.p h • unary s ψ (a.lock h) ∂tabZ a.Lock
  have t := C.trial B.booth ring
  rw [(ear_zero_iff _).mpr B.slow] at t
  have q := t.report B.lit
  rw [B.booth.cast.len] at q
  have e : B.balance + B.debit =
      (u.tP b.p v / u.jP b.p - (wedge (5+N) o.p.χ + paid)) / cash s o.p.A +
      (paid - due) / cash s o.p.A := by
    rw [balance,B.debit_eq, ← add_div, ← add_div, pre]
    rw [sub_right_comm _ (phase ..), sub_add_sub_cancel, ← sub_sub, sub_add_sub_cancel]
  have p : Price (s.fy 0.006) (paid - due) := playlist_sum B.playlist C.valid B.lift B.charge
  have err : Price (s.ny 0.06) ((paid - due) / cash s o.p.A) := by
    dprice s.weight_pos [p, low_money B.lit.size]
  rw [e, add_sub_right_comm]
  exact ⟨(q.unit rfl).add (err.mono (by eprice [s.weight_pos])),
    (q.close rfl).add err⟩

lemma paid : Price (s.ny (-0.001)) B.balance := by
  obtain ⟨_,r⟩ := B.booth.sounded.rings
  have d : Price (s.ny (-0.001)) B.debit :=
    mixed_sum B.playlist.lifts B.lifts C.valid.lock_card B.playlist.mass
      (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) B.charge_token
  rw [← add_sub_cancel_right B.balance B.debit]
  exact ((B.net r).1.mono (by eprice [s.weight_pos])).sub d

omit [GenericTheory] in
lemma gap :
    pre a k u b.p v - wedge (a.probe b.p).len o.p.χ = B.balance * cash s o.p.A := by
  rw [balance, div_mul_cancel₀ _ (money B.lit.size), B.booth.cast.len]

lemma scale (h : Price (floorRate s) o.p.A) :
    Price (s.ny (s.v 230.132)) (pre a k u b.p v - wedge (a.probe b.p).len o.p.χ) := by
  rw [B.gap,cash]
  dprice s.weight_pos [B.paid, h, n_price s]

lemma cheap : Price (s.ny (-2)) (pre a k u b.p v) := by
  rw [sub_eq_iff_eq_add.mp B.gap]
  dprice s.weight_pos [B.paid, high_money B.lit.size, wedge_price (a.probe b.p).len B.lit.scale]

end Kit

/-! ## Latin decoding -/

variable [GenericTheory] [ChimeLaw] [StencilLaw] [Contact]

lemma Catalog.decode (C : Catalog s G a k r u)
    (h : Viewed s G 0 v o) (w : Scrambled a k u s v o.z) :
    Price (floorRate s) o.p.A := by
  obtain ⟨R,S,p⟩ := C.see h
  refine p.decode (w.quiet C.hs p.ray.gentle ?_)
  rintro N g c ⟨b,m,f,j⟩ ring
  obtain ⟨e,he,lace⟩ := m.tune
  choose ψ B using fun l => C.kit p (f l).1.1 (f l).1.2.1 (f l).1.2.2
  have cost : Price (s.ny 0.02) (alternating fun l => (B l).debit) :=
    mixed_lines
      (fun i => (B (false,i)).playlist.lifts)
      (fun l => (B l).lifts)
      C.valid.lock_card
      (fun i => (B (false,i)).playlist.mass)
      (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) he
      (fun x => (B _).charge_pair (B _) (lace x))
  have pay : Price (s.ny 0.02) (alternating fun l => (B l).balance) := by
    simp only [Kit.balance]
    rw [alternating_div, alternating_sub, alternating_const, sub_zero]
    dprice s.weight_pos [j, low_money p.size]
  refine price_carry (pay.add cost) ?_
  rw [← alternating_add, ← alternating_sub]
  refine price_alternating fun l => ?_
  rw [← (f l).2]
  exact ((B l).net (by rw [(f l).2]; exact ring l)).2.sub_symm.mono (by eprice [s.weight_pos])

lemma Catalog.finish [TemperLaw] (C : Catalog s G a k r u) :
    EarlyReadout s G a k r u where
  lock _ := C.lock
  probe p := by rw [switch]; exact (C.lead p).price
  tested _ _ e z := (C.tested e z).1
  fast_upper _ _ i e z := (C.tested e z).2 i
  fast_lower _ _ _ := C.fast
  low p j := by
    rw [switch]
    exact ((C.lead p).low ((ear_zero_iff _).mpr j)).mono (by eprice [s.weight_pos])
  cheap p v j e z := by
    obtain ⟨_,_,rfl,w⟩ := C.layout.booths p
    obtain ⟨_,_,_,t,n⟩ := C.seat e z w.sits
    obtain ⟨_,B⟩ := C.kit t w n j
    exact B.cheap
  decode := C.decode
  scale h q w n j := by
    obtain ⟨_,_,t⟩ := C.see h
    obtain ⟨_,B⟩ := C.kit t w n j
    exact B.scale q

end

section

open Soft ZoomCalc

theorem theory [Request] [Design] [Forecast] [Stencil] [Chime] [Temper]
    [GenericTheory] [ModeTheory] [RelayTheory] [SymbolTheory] [PoleTheory]
    [BondResponseTheory] [PlaneTheory] [MajorityTheory]
    [TemperLaw] [Test] [ChimeLaw] [StencilLaw] [Contact] : Readout where
  reserve := reserve
  tanner hs hg ha l hu := (catalog hs hg ha l hu).finish

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Reader.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Reader
