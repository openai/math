module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Gig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Theory

/-!
# Operations on fabric

Essentially a hinge primitive using integrals from far on either side,
with sharp width fee.
Also the rest of the ledger; and turning fabric into stickers.
Finally, finishing the dictionary sale and optical cool-down.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Set Filter ZoomCalc Credit Pass Rotate DSL Ribbon Stave Wing Dict.Mint SlotAperture
open scoped Matrix
set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press]
namespace Session

variable {s : Session} {n : ℕ} {R u : ℝ} {E : Pos → KC} {f g : ViewK}

lemma Fabric.zero : s.Fabric R u 0 :=
  ⟨.const 0, fun _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun h => False.elim (h rfl)⟩

lemma Fabric.add {F} (h : s.Fabric R u E) (k : s.Fabric R u F) :
    s.Fabric R u (fun p => E p + F p) := by
  refine ⟨h.woven.add k.woven, fun e => congrArg₂ _ (h.tile e) (k.tile e),
    fun _ _ _ _ j _ _ l w => congrArg₂ _ (h.latch j l w) (k.latch j l w), ?_⟩
  intro p a
  by_cases b : E p ≠ 0
  · exact h.support b
  exact k.support (fun x => a (by rw [not_ne_iff.mp b, x, add_zero]))

lemma Fabric.scale (h : s.Fabric R u E) (z : KC) :
    s.Fabric R u (fun p => z * E p) :=
  ⟨(Threads.const z).mul h.woven, fun e => congrArg _ (h.tile e),
    fun _ _ _ _ j _ _ l w => congrArg _ (h.latch j l w), fun a => h.support (right_ne_zero_of_mul a)⟩

lemma P.zero : s.P n 0 := ⟨0, Fabric.zero, fun _ _ => rfl⟩

lemma P.add (h : s.P n f) (k : s.P n g) : s.P n (f+g) :=
  let ⟨_, h, x⟩ := h; let ⟨_, k, y⟩ := k
  ⟨_, h.add k, fun _ a => congrArg₂ _ (x _ a) (y _ a)⟩

lemma P.smul (h : s.P n f) (c : KC) : s.P n (c • f) :=
  let ⟨_, h, x⟩ := h
  ⟨_, h.scale c, fun _ a => congrArg _ (x _ a)⟩

lemma P.congr (h : s.P n f) (e : ∀ ⦃r t⦄, s.sleeve.V r t → f r t = g r t) :
    s.P n g :=
  let ⟨_, h, x⟩ := h
  ⟨_, h, fun p a => (x p a).trans (e (r := ray p) (t := p.2.2.2) a)⟩

/-- Multiplier on the fuzzy canvas. -/
structure Trim (s : Session) (R u : ℝ) (F : Pos → K) : Prop where
  lifts : Lifts F
  arc {γ} : Probe s.f R u γ → s.porch (γ 0) → Arc (fun t => F (γ t))
  tile {v z z' : K} {a : Coord K} : s.stage.Tile z z' → F (v, z, a) = F (v, z', a)
  latch : Latched s.e.group s.f F

variable {F : Pos → K}

lemma Trim.cut [ElemTheory] [ArcTheory] (h : s.Trim R u F) (p : ∀ x, F x ∈ Icc 0 1)
    {a b : K} (l : Low 0 (b - a)) : s.Trim R u (fun p => ramp a b (F p)) where
  lifts := h.lifts.post (uniform_ramp l).lifts
  arc g x := (uniform_ramp l).hol _ (h.arc g x)
    (fun _ ht => (h.arc g x).high_sub (fun _ _ => Stage.unit_price (p _)) ht zero_mem_delta)
  tile a := congrArg _ (h.tile a)
  latch := fun _ _ _ _ j _ _ l w => congrArg _ (h.latch j l w)

lemma Trim.comp (h : s.Trim R u F) : s.Trim R u (fun p => 1-F p) where
  lifts := (LiftsOn.const _).sub h.lifts
  arc c p := (Arc.const _).sub (h.arc c p)
  tile a := congrArg _ (h.tile a)
  latch := fun _ _ _ _ j _ _ l w => congrArg _ (h.latch j l w)

lemma Trim.mul [ArcTheory] (k : s.Scope R u) (h : s.Trim R u F)
    (e : s.Fabric R u E) : s.Fabric R u (fun p => F p * E p) where
  woven := ⟨h.lifts.ofK.mul e.woven.lifts, by
    intro γ c
    by_cases p : s.porch (γ 0)
    · exact (h.arc c p).ofK.mul (e.woven.arc c)
    exact (Arc.const 0).congr fun _ t => (not_ne_iff.mp fun z =>
      p (zone_near (e.support (right_ne_zero_of_mul z)) k (c.near t).symm)).symm⟩
  tile a := by rw [h.tile a, e.tile a]
  latch := by intro _ _ _ _ j _ _ l w; dsimp only; rw [h.latch j l w, e.latch j l w]
  support z := e.support (right_ne_zero_of_mul z)

abbrev hinge (s : Session) (p : Pos) := (s.f p.1).hinge p.2.2

private lemma Scope.trim (k : s.Scope R u) (G : K → Coord K → K)
    (h : UniformZ s.gear.b (fun x : (Unit → K) × Coord K => G (x.1 ()) x.2))
    (l : Latched s.e.group s.f (fun p => G p.1 p.2.2)) :
    s.Trim R u (fun p => G p.1 p.2.2) where
  lifts := ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd.snd).post h.lifts
  arc {γ} c _ := h.hol (Stage.spectator (γ 0).1, (γ 0).2.2)
    (@Arc.pair _ _ _ _ _ (fun t => Stage.spectator (γ t).1) _ (fun _ => c.arc.fst) c.arc.snd.snd)
    (fun _ t => (k.rates.va (c.near t)).mono k.rates.bhalf)
  tile _ := rfl
  latch := l

lemma Scope.hinge (k : s.Scope R u) : s.Trim R u s.hinge :=
  k.trim (fun v => (s.f v).hinge) s.stage.quality.hinge (fun _ _ _ _ j _ _ l _ => ((s.latch j).patch l).hinge)

lemma Scope.canvas (k : s.Scope R u) : s.Trim R u s.canvas :=
  k.trim (fun v => (s.f v).canvas) s.stage.quality.canvas (fun _ _ _ _ j _ _ l _ => ((s.latch j).patch l).canvas)

lemma Scope.waste [ArcTheory] (k : s.Scope R u) : s.Trim R u s.waste where
  lifts := k.lifts_waste
  arc := k.waste_arc
  tile := by
    intro v z z' a e
    exact congrArg (fun x => s.r.waste (v, x)) (e.hit v a)
  latch := by
    intro v v' t z j a b l w
    change s.r.waste (v', (s.f v').hit w b) = _
    rw [((s.latch j).patch l).hit, s.ports.turns j]
    rfl

lemma Trim.cuts [ElemTheory] [ArcTheory] (hn : n ≤ c 180)
    (h : s.Trim (s.radius n) (s.slot n) F) (p : ∀ x, F x ∈ Icc 0 1) :
    Cuts (s.P n) (unwrap F) := by
  intro a b _ l _ f hP
  obtain ⟨_, e, x⟩ := hP
  have fee : Low 0 (K.real b - K.real a) :=
    map_sub K.real b a ▸ (ExactPrice.real (sub_pos.mpr l).ne').low
  exact ⟨_, (h.cut p fee).mul (s.lease_scope hn) e, fun _ v => congrArg _ (x _ v)⟩

/-! ## Primitives

The expression with far endpoints works also as an extension
if multiplied by a canvas cutoff. We check widths and deck separately,
then identify with the switch formula on the working area.
-/
abbrev Sharp (s : Session) := Ribbon.Sharp s.f s.y.charge s.y.η

private def edge (s : Session) (p : Pos) :=
  ramp 0.155 0.165 (s.canvas p)

private lemma Scope.edge [ArcTheory] [ElemTheory] (k : s.Scope R u) :
    s.Trim R u s.edge :=
  k.canvas.cut (fun _ => (s.rich _).aperture.canvas _) (by
    rw [show (0.165:K)-0.155=(100:K)⁻¹ by norm_num]
    zprice [])

private lemma prim_tile (e : s.Fabric R u E)
    (M : K) {v z z' a} (t : s.stage.Tile z z') :
    prim M E (v, z, a) = prim M E (v, z', a) :=
  integralZ_congr fun _ _ => e.tile t

variable [ArcTheory]
private lemma prim_latch (e : s.Fabric R u E) (M : K) :
    Latched s.e.group s.f (prim M E) := by
  intro v v' t z j a b l w
  unfold prim
  dsimp only
  rw [((s.latch j).patch l).ruling]
  refine integralZ_congr fun x _ => ?_
  by_cases r : E (v, w, a.1, x) = 0
  · by_cases r' : E (v', w, b.1, x) = 0
    · exact r'.trans r.symm
    exact e.latch j ((s.latch j).along l (.inr (porch_flash (e.support r')))) _
  exact e.latch j ((s.latch j).along l (.inl (porch_flash (e.support r)))) _

variable [ElemTheory]

private lemma frame_prim (e : s.Fabric R u E) {R' u' : ℝ} (k : s.Scope R' u')
    (M : K) (w : BrightWoven s.f R' u' (prim M E)) :
    s.Fabric R' u' (fun p => s.edge p * prim M E p) := by
  have sup {p} (z : s.edge p * prim M E p ≠ 0) : s.porch p := by
    refine ⟨not_not.mp fun a => right_ne_zero_of_mul z ?_,
      .of_le (lt_of_ramp (by exact_mod_cast left_ne_zero_of_mul z) (by norm_num : (0.155:K)<0.165)).le⟩
    unfold prim
    refine (integralZ_congr (g := fun _ => (0:KC)) ?_).trans (integralZ_zero _)
    exact fun _ _ => not_ne_iff.mp fun h => a ((e.support h).1 : _)
  refine ⟨⟨k.edge.lifts.ofK.mul w.lifts, ?_⟩, ?_, ?_, sup⟩
  · intro γ c
    by_cases p : s.porch (γ 0)
    · exact (k.edge.arc c p).ofK.mul (w.arc ⟨c, 0, zero_mem_delta, porch_on p⟩)
    exact (Arc.const 0).congr fun _ t => (not_ne_iff.mp fun z =>
      p (zone_near (sup z) k (c.near t).symm)).symm
  · intro v z z' a t
    rw [k.edge.tile t, prim_tile e M t]
  · intro _ _ _ _ j _ _ l _
    dsimp only
    rw [k.edge.latch j l, prim_latch e M j l]

private lemma fold_prim [CoreTheory] (sht : s.Sharp) (hn : n < c 180)
    (e : s.Cloth n E) :
    s.Cloth (n+1) (fun p => s.edge p * lower s.y.charge E p) ∧
    s.Cloth (n+1) (fun p => s.edge p * upper s.y.charge E p) := by
  obtain ⟨a, b⟩ := CoreTheory.bounds sht
    (le_trans (by yearprice []) s.aim_radius)
    e.woven (fun _ h => porch_on (e.support h))
  have gap : s.radius n + 3*s.y.η ≤ s.radius (n+1) := by
    simp only [radius, Nat.cast_add, Nat.cast_one]
    linarith only [show 3*s.y.η ≤ s.erosion by yearprice []]
  exact ⟨frame_prim e (s.lease_scope hn) _ ⟨a.lifts,
    fun _ h => a.arc ⟨h.1.mono gap (s.slot_mono (Nat.le_succ n)), h.2⟩⟩,
    frame_prim e (s.lease_scope hn) _ ⟨b.lifts,
    fun _ h => b.arc ⟨h.1.mono gap (s.slot_mono (Nat.le_succ n)), h.2⟩⟩⟩

omit [Request] [Design] [Forecast] [Pen.Press] [ElemTheory] [ArcTheory] in
private lemma bend [IntegrationTheory] {r : Ray K} {m a t : K}
    (h : Lifts E) (F : K → KC) (zero : ∀ x ∈ uIcc m a, E (pose r x) = 0)
    (eq : ∀ x ∈ uIcc a t, E (pose r x) = F x) :
    prim m E (pose r t) = integralZ (boxZ a t) F := by
  have e : Lifts (fun x => E (pose r x)) :=
    ((LiftsOn.const _).pair ((LiftsOn.const _).pair ((LiftsOn.const _).pair .id))).post h
  have z : (∫ᶻ x in m..a, E (pose r x)) = 0 := by
    rw [← integralZ_zero (boxZ m a)]
    exact integralZ_congr (by rwa [boxZ_set_k])
  change (∫ᶻ x in m..t, E (pose r x)) = _
  rw [← boxZ_add_k (b := a) (e.mono (subset_univ _)), z, zero_add]
  exact integralZ_congr (by rw [boxZ_set_k]; exact eq)

lemma P.primitive [IntegrationTheory] [CoreTheory] (sht : s.Sharp) (h : s.P n f)
    (hn : n < c 180) : ∃ g, s.P (n+1) g ∧ ∀ ⦃r t⦄, s.sleeve.V r t →
      ∃ a b, s.sleeve.Switch r a b ∧ g r t = s.sleeve.primitive f r a b t := by
  obtain ⟨E, e, eq⟩ := h
  let L := fun p => (s.hinge p : KC) * E p
  let U := fun p => ((1-s.hinge p : K) : KC) * E p
  have k := s.lease_scope hn.le
  have l : s.Cloth n L := k.hinge.mul k e
  have u : s.Cloth n U := k.hinge.comp.mul k e
  let G := fun p => s.edge p * lower s.y.charge L p + s.edge p * upper s.y.charge U p
  refine ⟨unwrap G, ⟨G, (fold_prim sht hn l).1.add (fold_prim sht hn u).2, fun _ _ => rfl⟩, ?_⟩
  intro r t v0
  have v : s.V (pose r t) := v0
  have shine : 0 < (s.f r.i).shine r.l :=
    lt_of_lt_of_le (by norm_num) (s.ports.lights v.1).2
  have a := (s.rich r.i).aperture
  obtain ⟨i, j, p, q, h₀, h₁⟩ := a.switch shine
  refine ⟨i, j, ⟨p, q, h₀, h₁⟩, ?_⟩
  have far' {x} (c : (s.f r.i).canvas (r.l, x) = 1) : |x| < far s.y.charge := by
    have high := (sht.extent (Stage.on (s := s.stage) (p := pose r x) (zero_lt_one.trans_eq c.symm))).high
      (show -2*s.y.charge < _ by yearprice [])
    have hi := high.abs_lt (ExactPrice.mon _).low
    rwa [abs_of_pos (mon_pos _)] at hi
  have along {b x} (c : (s.e.wing s.w r.i).canvas (r.l, b) = 1) (y : x ∈ uIcc b t) :
      E (pose r x) = f r x := by
    have m := (a.canvas (r.l, t)).2
    refine eq _ ⟨v.1, v.2.trans (.of_le ?_)⟩
    rcases mem_uIcc.mp y with ⟨d, k⟩|⟨d, k⟩
    · have f := a.between r.l d k
      rwa [c, min_eq_right m] at f
    · have f := a.between r.l d k
      rwa [c, min_eq_left m] at f
  have g : s.edge (pose r t) = 1 :=
    ramp_eq_one (by norm_num) (v.2.gt (.milli (by norm_num))).le
  dsimp only [unwrap, G]
  rw [g, KC.ofK_one, one_mul, one_mul]
  refine congrArg₂ (·+·) (bend l.woven.lifts _ ?_ ?_) (bend u.woven.lifts _ ?_ ?_)
  · rw [uIcc_of_le (abs_lt.mp (far' p)).1.le]
    intro x y
    have z : s.hinge (pose r x) = 0 :=
      le_antisymm ((a.mono shine y.2).trans_eq h₀) (a.hinge _).1
    dsimp only [L]; rw [z, KC.ofK_zero, zero_mul]
  · exact fun _ y => congrArg _ (along p y)
  · rw [uIcc_of_ge (abs_lt.mp (far' q)).2.le]
    intro x y
    have z : s.hinge (pose r x) = 1 :=
      le_antisymm (a.hinge _).2 (h₁.symm.trans_le (a.mono shine y.1))
    dsimp only [U]; rw [z, sub_self, KC.ofK_zero, zero_mul]
  · intro x y
    dsimp only [U]
    rw [KC.ofK_sub, KC.ofK_one, along q y]
    rfl

end Session

namespace Session
variable {s : Session} {R u : ℝ} {E : Pos → KC} {n : ℕ} {f : ViewK}

/-! ## Remainder of the ledger via Loom -/

lemma Fabric.ribbon (h : s.Fabric R u E) :
    Ribbon.Cloth s.w s.F 0.3 0.155 R u E where
  twin := by
    rintro _ _ (t|⟨j, l⟩)
    · exact h.tile t
    · exact h.latch j l _
  shade _ z := ⟨(h.support z).1, (h.support z).2⟩
  woven := h.woven

lemma Fabric.ofRibbon (h : Ribbon.Cloth s.w s.F 0.3 0.155 R u E) :
    s.Fabric R u E where
  woven := h.woven
  tile t := h.twin (.offset t)
  latch := fun _ _ _ _ j _ _ l _ => h.twin (.latch j l)
  support z := ⟨(h.shade _ z).glow, (h.shade _ z).canvas⟩

lemma lease_range (s : Session) (hn : n ≤ c 180) :
    Range s.e (s.radius n) (s.slot n) :=
  (s.lease_good hn).range

omit [Request] [Design] [Forecast] [Pen.Press] in
lemma mid : Mid 0.3 0.155 := ⟨by norm_num, by norm_num⟩

lemma multiplier (L : Loom s.w s.F) (hn : n ≤ c 180)
    {a} (ha : Stilt s.w s.F a) : Acts (s.P n) (unwrap a) := by
  rintro f ⟨_, h, x⟩
  exact ⟨_, .ofRibbon (h.ribbon.mul L (s.lease_range hn) mid ha),
    fun _ v => congrArg _ (x _ v)⟩

variable [ArcTheory] [ChartTheory] [TransferTheory] [FilterTheory]
lemma P.dot (L : Loom s.w s.F) (h : s.P n f) (hn : n ≤ c 180) :
    s.P n (Dict.Mint.dot f) := by
  obtain ⟨E, h, x⟩ := h
  refine ⟨_, .ofRibbon (h.ribbon.dot L (s.lease_range hn) mid), ?_⟩
  intro p v
  show difZ (unwrap E (ray p)) _ _ = difZ _ _ _
  apply difZ_congr
  have a : HolAt (pose (ray p)) p.2.2.2 :=
    (HolAt.const _).pair ((HolAt.const _).pair ((HolAt.const _).pair .id))
  filter_upwards [a.contAtZ.tendsto.eventually (L.often_lit (s.lease_range hn) 0.3 0.17 p)] with t k
  have l := k.mpr ⟨v.1, v.2⟩
  exact x _ ⟨l.glow, l.canvas⟩

variable [ElemTheory]

lemma terrain (B : Booth s.r s.w s.F) (hn : n ≤ c 180) :
    s.sleeve.Terrain (s.y.pen s.cell 2) (s.P n) where
  wide h := h.wide hn
  congr := P.congr
  zero := P.zero
  add := P.add
  smul _ h := h.smul _
  dot h := h.dot B.toLoom hn
  γ i j := (multiplier B.toLoom hn (B.γ_stilt.entry i j).ofK : _)
  G i j := (multiplier B.toLoom hn (B.inv_stilt.entry i j).ofK : _)
  area := (multiplier B.toLoom hn B.area_stilt.ofK : _)
  area_inv := (multiplier B.toLoom hn B.area_inv_stilt.ofK : _)
  pol i j := (multiplier B.toLoom hn (B.pol_stilt.entry i j).ofK : _)
  w i j := (multiplier B.toLoom hn (B.w_stilt.entry i j).ofK : _)
  quad := (multiplier B.toLoom hn B.quad_zero.ofK : _)
  stretch := (multiplier B.toLoom hn B.stretch_stilt.ofK : _)
  g' := (multiplier B.toLoom hn B.speed_stilt.ofK : _)
  inv_sqrt := (multiplier B.toLoom hn B.inv_sqrt_stilt.ofK : _)
  canvas := ((s.lease_scope hn).canvas.cuts hn (fun _ => (s.rich _).aperture.canvas _) : _)
  gloss := by
    intro lo hi _ _ _ f h
    exact h.smul (ramp (K.real lo) (K.real hi) 1)
  waste := ((s.lease_scope hn).waste.cuts hn s.ports.waste : _)

lemma ledger [IntegrationTheory] [CoreTheory] (B : Booth s.r s.w s.F) :
    s.sleeve.Ledger (s.y.pen s.cell 2) (c 180) s.P where
  one := terrain B
  mono hn _ h := h.mono hn
  primitive hn h := h.primitive (s.ok.sharp s.w) hn

end Session

namespace Session
variable [ArcTheory] [ElemTheory] [ChartTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory] [CoreTheory]

lemma setup {s : Session} (B : Booth s.r s.w s.F) (b : s.Buyer) : (s.shop b).Setup where
  unmuted k _ := s.notMuted b k
  wages := s.wages b
  floor := s.floor_gain
  gain_le := s.gain_le
  shade := s.shadeSound
  decor := s.decor
  ledger := ledger B
  austere h := by cases h
  background := by
    rintro r t ⟨a, x, _⟩
    have v : s.V (pose r t) := ⟨a, .of_le ((by norm_num : (0.17:K)≤0.4).trans x)⟩
    exact (s.ports.bare v).mono (show s.gain + toll s.y ≤ _ by unfold toll; yearprice [])

end Session

namespace Session
open scoped ComplexConjugate

/-! ## Turning fabric into stickers -/

variable (s : Session)
/-- Tape from one component. On lit rays represents the component
through the sleeve, dimmed to zero elsewhere. Also get a mirror tape. -/
def flip : Bool → KC →ₗ[K] KC
  | false => LinearMap.id
  | true => starLinearEquiv K |>.toLinearMap

def silk (f : ViewK) (neg : Bool) : Fiber :=
  fun _ p => flip neg (s.dim f p)

def tape (f : ViewK) (neg : Bool) : Signal :=
  dye s.w (s.silk f neg)

lemma dim_add (f g : ViewK) (p) : s.dim (f+g) p = s.dim f p + s.dim g p := by
  dsimp only [dim, shutter]
  split
  · rfl
  · simp

lemma tape_add (f g : ViewK) (neg) : s.tape (f+g) neg = s.tape f neg + s.tape g neg := by
  funext v X zx
  simp only [tape, dye, Chart.push, silk, dim_add, map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

lemma tape_const (f : ViewK) (neg v X Y) : s.tape f neg v X = s.tape f neg v Y := rfl

lemma tape_mirror (f : ViewK) (neg v X zx) :
    conj (s.tape f neg v X zx) = s.tape f (!neg) v X zx := by
  cases neg
  · exact conj_dye ..
  have h := conj_dye s.w (s.silk f false) v X zx
  change conj (s.tape f false v X zx) = s.tape f true v X zx at h
  rw [← h, RingHomCompTriple.comp_apply]
  rfl

structure Sample (n : ℕ) (w : ℝ) (f : ViewK) : Prop where
  loom : Loom s.w s.F
  budget : n ≤ c 180
  ok : s.P n f
  price : s.sleeve.Paid w f
  guard : s.sleeve.Guarded f

namespace Sample
variable {s} {n : ℕ} {w : ℝ} {f : ViewK}
variable (h : s.Sample n w f)
include h

lemma silk_price (neg) : Price w (s.silk f neg) := by
  intro X p
  have d : Price w (s.dim f p) := by
    by_cases e : s.dim f p = 0
    · rw [e]; exact Price.zero
    rw [dim_eq (dim_front e)]
    exact h.price (dim_front e)
  cases neg
  · exact d
  · exact d.conj

variable [ArcTheory]
lemma weft (neg) : Weft s.w s.F 0.3 0.155 (s.lease n) 0 (s.silk f neg) := by
  have c : Ribbon.Cloth s.w s.F 0.3 0.155 (s.lease n).S (s.lease n).u (s.dim f) :=
    (h.ok.cloth h.budget h.guard).ribbon
  cases neg
  · exact c.weft
  · exact c.conj.weft

variable [ChartTheory]
lemma dressed (neg) : Dressed s.w (s.silk f neg) := (h.weft neg).dressed h.loom mid

lemma sticker (neg) :
    Sticker s.e.desk (s.lease n) s.gear.tiled 0 w (s.tape f neg) :=
  (h.weft neg).sticker h.loom mid (s.lease_range h.budget) (h.silk_price neg)

lemma reflected : Credit.Reflected s.e.group (s.tape f) :=
  ⟨fun neg => (h.weft neg).turns h.loom mid, s.tape_mirror _⟩

lemma porch {v z X neg} {a : Coord K} (d : Bright ((s.f v).chart.light a))
    (nz : s.tape f neg v X (z, (s.f v).chart.pos a) ≠ 0) : s.V (v, z, a) := by
  have m : flip neg (s.dim f (v, z, a)) ≠ 0 :=
    fun g => nz ((h.dressed neg d).trans g)
  exact dim_front (fun z => m (by rw [z, map_zero]))

lemma dark (v neg) : s.e.Dark s.w v {x | (v, x) ∉ s.r.safe} (s.tape f neg) := by
  intro X z a d nz t c hu
  exact hu (s.spool.safe (a:=(a.1, t)) ((h.porch d nz).1.gt (.milli (by norm_num))).le
    ((by norm_num : (0.116:K) ≤ 0.12).trans c)).1

lemma hired (v X) {ink : Bool → K × K4 → KC}
    (i : ink s.side = s.tape f false v X) (other : ∀ e, e ≠ s.side → ink e = 0) :
    s.sleeve.Hired v f ink where
  here {z l t} a := by
    rw [show s.sleeve.e v = s.side from rfl, i]
    have a : s.V (v, z, l, t) := a
    exact (h.dressed false (porch_on (V_porch a))).trans (dim_eq a)
  support {e z x} nz := by
    have ec : e = s.side := not_ne_iff.mp (fun k => nz (by rw [other _ k]; rfl))
    rw [ec, i] at nz
    obtain ⟨a, rfl, d⟩ := h.loom.pose_of_dye nz
    exact ⟨ec, a.1, a.2, h.porch d nz, rfl⟩
  lifts e := by
    by_cases ec : e = s.side
    · rw [ec, i]
      exact ((LiftsOn.const v).pair ((LiftsOn.const (0:Dials)).pair .id)).post (h.sticker false).lifts
    · rw [other e ec]
      exact LiftsOn.const _
  shift e x {z z'} hz := by
    by_cases ec : e = s.side
    · rw [ec, i]
      rcases hz with hz|hz
      · simpa using (h.sticker false).offset v X x z _ (cartInt_k.mpr hz)
      · rw [(h.sticker false).untiled hz v X z', (h.sticker false).untiled hz v X z]
    · rw [other e ec]; rfl

lemma drive (c : s.sleeve.Clean f) (neg) {v x} (low : s.r.waste (v, x) ≤ 0.1) :
    s.e.Drive s.w v x (s.tape f neg) := by
  rintro X z ⟨l, t⟩ _ rfl b
  let r : Ray K := ⟨v, z, l⟩
  have k := s.lease_scope h.budget
  have lit : s.stage.On (pose r t) := Stage.on (lt_of_lt_of_le (by norm_num) b)
  have around : ∀ᶠ x in nhdsZ t, Near s.f (s.radius n) (s.slot n) (pose r t) (pose r x) := by
    filter_upwards [disc_mem_nhdsZ (2*s.radius n)] with x hx
    refine k.rates.near_of_high lit ?_
    simp [pose]
    exact High.zero.pair (High.zero.pair (High.zero.pair hx))
  by_cases a : s.V (pose r t)
  · have j := (h.ok.wide h.budget).lineAt a
    refine (difZ_congr ?_ 1).trans ((j.difZ_linear (flip neg) _).trans ?_)
    · filter_upwards [around] with x hx
      exact (h.dressed neg (k.rates.on lit hx)).trans
        (congrArg _ (dim_eq (zone_near a k hx)))
    · exact (congrArg _ (c a ((by norm_num : (0.4:K)≤0.85).trans b)
        (low.trans (by norm_num)))).trans (map_zero _)
  · refine (difZ_congr ?_ 1).trans (difZ_const 0 _ _)
    filter_upwards [around] with x hx
    exact not_ne_iff.mp (fun nz => a (zone_near (h.porch (k.rates.on lit hx) nz) k hx.symm))

end Sample

abbrev Ink := Dict.Mint.Paint s.y K

abbrev lane (k : Bool) := Pen.Print.lane s.y.menu (s.addr k).batch.2

def sheet (k : Bool) (f : s.Ink) : Item s.y :=
  fun q => s.tape (f (s.lane k q))

lemma sheet_add (k : Bool) (f g : s.Ink) :
    s.sheet k (f+g) = s.sheet k f + s.sheet k g :=
  funext fun _ => funext fun _ => s.tape_add _ _ _

structure Ticket (n : ℕ) (k : Bool) (f : s.Ink) : Prop where
  budget : n < c 180
  loom : Loom s.w s.F
  sample (l) : s.Sample n (s.floors k) (f l)
  clean (l) : k = true → s.sleeve.Clean (f l)

variable {s} {n : ℕ} {k : Bool} {f : s.Ink}
lemma ticket_of_pay {b : s.Buyer} (L : Loom s.w s.F) (hn : n < c 180)
    (h : (s.shop b).CanPay n k f) : s.Ticket n k f :=
  ⟨hn, L, fun l=>⟨L, hn.le, h.entries l, h.price l, h.guard l⟩, h.clean⟩

lemma cold (s : Session) (k) : (s.addr k).task ≠ .heat := by
  cases k <;> intro h <;> cases h

namespace Ticket
variable [ArcTheory] [ChartTheory] (h : s.Ticket n k f)
include h

lemma eligible :
    Item.Eligible s.e.desk (s.lease n) s.gear.tiled s.cell (s.addr k) (s.floors k) (s.sheet k f) := by
  intro q _ neg
  rw [Addr.rate, ite_eq_right (s.cold k)]
  exact (h.sample _).sticker neg

lemma mirror : Item.Mirror s.e.group (s.sheet k f) :=
  fun _ => (h.sample _).reflected

lemma dark (v q neg) : s.e.Dark s.w v {x | (v, x) ∉ s.r.safe} (s.sheet k f q neg) :=
  (h.sample _).dark v neg

lemma drive (hk : k=true) {v x} (low : s.r.waste (v, x) ≤ 0.1) (q neg) :
    s.e.Drive s.w v x (s.sheet k f q neg) :=
  (h.sample _).drive (h.clean _ hk) neg low

lemma housed : Housed s.w s.F 0.3 0.155 (s.sheet k f) :=
  fun _ neg => ((h.sample _).weft neg).occupy h.loom mid

lemma posted (v X) :
    s.sleeve.Posted (s.addr k).batch v f (Item.ink (s.addr k) (s.sheet k f) v X) := by
  intro l hl
  refine (h.sample l).hired v X ?_ ?_
  · rw [Item.ink_lane, ite_eq_left ⟨hl, rfl⟩]
    have lane : s.lane k (Pen.Print.shape s.y.menu l) = l := by
      rw [Session.lane, ← hl]
      exact Pen.Print.lane_shape _ l
    rw [sheet, lane]
  · intro e he
    rw [Item.ink_lane, ite_eq_right (fun h => he h.2)]

end Ticket

end Session

end

section

open Set ZoomCalc Credit Pass DSL Ribbon WZ Dict.Mint Stitch.Stage
open scoped Matrix
set_option genSizeOf false
set_option genInjectivity false

namespace Session
variable [Request] [Design] [Forecast] [Zoom] [Pen.Press]

variable (s : Session)
/-! ## From pre-tile response to dictionary purchase -/

def gig (k : Bool) : Gig s.e := ⟨s.cell, s.addr k⟩

abbrev head [Pen.Chief] (k : Bool) (f : s.Ink) :=
  s.e.item s.cell (s.addr k) (s.sheet k f)

/-- Back to the shop: one pre-tile vacuum response on the positive marker.
Tone shifts don't matter since this is a neutral ticket. -/
def buy [Pen.Chief] : s.Buyer :=
  fun k f y => (s.gig k).Vac (s.sheet k f) false y.1 0 (fun _ => y.2.1) y.2.2

lemma tip : Gig.tip s.y ≤ s.erosion := by yearprice []

lemma capture_fee (n) :
    (s.lease n).S + Gig.tip s.y ≤ s.radius (n+1) ∧
    (s.lease n).u + Gig.tip s.y ≤ s.slot (n+1) := by
  simp only [lease, radius, slot, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [s.tip]

variable {s} {n : ℕ} {k : Bool} {f : s.Ink}
variable [ArcTheory]

lemma capture (hn : n < c 180) {γ}
    (h : Probe s.f (s.radius (n+1)) (s.slot (n+1)) γ) (v : s.V (γ 0)) :
    (s.gig k).Probe (s.lease n) (fun t => (γ t).1) (fun _ => 0)
      (fun t _ => s.stage.clock (γ t)) (fun t => actual s.f (γ t)) := by
  have m := (s.lease_scope hn).rates
  have a := porch_on (V_porch v)
  obtain ⟨r, z⟩ := s.capture_fee n
  have q : (s.lease n).S/2 ≤ s.radius (n+1)/2 :=
    div_le_div_of_nonneg_right (s.radius_mono (Nat.le_succ n)) (by norm_num)
  exact ⟨h.arc.fst, Arc.const _, (m.place_arc h).snd.snd, fun _ t => (h.near t).v.mono r,
    fun _ _ => by simp, fun _ t => (m.actual a (h.near t)).mono r,
    s.side, _, _, h.arc.snd.fst, h.arc.snd.snd, fun _ t => (h.near t).lam.mono z,
    fun _ t => (h.near t).a.mono q, fun _ t => ⟨m.on a (h.near t), rfl, rfl⟩⟩

variable [ChartTheory]
namespace Ticket
variable (h : s.Ticket n k f)
include h

lemma play : (s.gig k).Play (s.lease n) (s.floors k) (s.sheet k f) :=
  ⟨s.ok, s.w.1.property, s.lease_good h.budget.le, h.eligible⟩

variable [Pen.Chief] [GigTheory]

lemma success : (s.gig k).Success (s.lease n) (s.floors k) (s.sheet k f) :=
  h.play.success

lemma receipt (v t) :
    let q := s.shop s.buy
    ∃ ink, q.Posted (q.ticket k) v f ink ∧ q.Receipt k v t ink (q.buy k f v t) := by
  obtain ⟨c, _, hc, _, e, -⟩ := (h.success.single false).coupon v 0 (fun _ => t)
  dsimp only
  rw [s.ticket]
  refine ⟨_, h.posted v 0, ?_⟩
  cases k <;> exact ⟨c, hc, e.symm⟩

lemma buy_add {g} (j : s.Ticket n k g) :
    s.buy k (f+g) = s.buy k f + s.buy k g := by
  unfold buy
  rw [s.sheet_add, h.play.valid.vac_add j.play.valid]
  rfl

lemma front [Stave.Theory] [Pen.SpotTheory] {y} (nz : s.buy k f y ≠ 0) :
    s.stage.Front s.V y := by
  obtain ⟨v, t, x⟩ := y
  obtain ⟨ink, p, c, hc, e⟩ := h.receipt v t
  obtain ⟨z, l, t', a, q, r⟩ := s.sleeveLic.support
    (l := (s.shop s.buy).slip k v t ink) (i := v) rfl rfl p hc
    (x := x) (by rw [e]; exact nz)
  exact ⟨(v, z, l, t'), a, Prod.ext rfl (Prod.ext q r)⟩

lemma marked [Stave.Theory] [Pen.SpotTheory] :
    s.Good (n+1) (s.buy k f) := by
  have w := (h.success.single false).vac
  refine ⟨⟨?_, fun a => h.front a, ?_, ?_⟩, fun _ _ _ _ j _ _ =>
    (h.success.mirror h.mirror false).jump j 0 _ _⟩
  · exact (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair
      ((LiftsOn.pi (fun _ => LiftsOn.id.snd.fst)).pair LiftsOn.id.snd.snd))).post w.uniform.lifts
  · rintro v t t' x (j | j)
    · let d : Stage.TileClock := fun _ => t-t'
      have e := w.tile v 0 (fun _ => t') d (by exact fun _ => j)
      rw [show (fun _ => t') + d = fun _ => t from funext fun _ => add_sub_cancel ..] at e
      exact congrFun e x
    · exact congrFun ((w.untiled j v 0 _).trans (w.untiled j v 0 _).symm) x
  · intro γ p v
    exact (w.arc (capture h.budget p v)).congr fun _ _ => w.mute (notMem_empty _) _ _

/-- Conjugate, and insert tile mean — get the venue head. -/
lemma value (v x) :
    (s.head k f).1 v x = realMean (s.buy k f) v x := by
  refine (h.success.itemE (s.cold k) v x).trans ?_
  rw [(h.success.single false).vac.mean_eq_tile (notMem_empty _),
    (h.success.single true).vac.mean_eq_tile (notMem_empty _)]
  unfold Clock.mean realMean avg
  rw [← integralZ_add]
  apply integralZ_congr
  intro t _
  simp only [Function.uncurry, Pi.add_apply, Function.comp_apply, buy]
  rw [show (fun _ => t 0) = t from funext fun i => congrArg t (Subsingleton.elim _ _)]
  refine congrArg _ ?_
  ext i j : 1
  exact ((h.success.mirror h.mirror false).star v 0 t x i j).symm

end Ticket

variable [Pen.Chief] [GigTheory] [Stave.Theory] [Pen.SpotTheory]
variable [ElemTheory] [Cal.ZoomTheory] [RawTheory] [EE.Theory]

lemma holds (L : Loom s.w s.F) :
    (s.shop s.buy).Holds (s.shop s.buy).Receipt where
  regular hn h := (bond_good hn.le h).nice hn.le (bond_symm hn.le h)
  metric hn h := fun _ _ => bond_metric hn.le h
  record hn h := bond_record hn.le h
  sales hn _ h := (ticket_of_pay L hn h).marked.record hn s.buy
  show_receipt hn _ h := (ticket_of_pay L hn h).receipt
  add hn _ h h' := congrArg castWorld ((ticket_of_pay L hn h).buy_add (ticket_of_pay L hn h'))

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [CoreTheory]
variable [Dict.Theory]

lemma result (L : Loom s.w s.F) {T} (h : s.Order T) :
    ∃ n M f g, Result T s.buy n M f g ∧ s.Ticket n false f ∧ s.Ticket n true g := by
  obtain ⟨_, _, _, _, r⟩ := Dict.Theory.serves (setup ⟨L, s.tr, s.spool⟩ s.buy)
    (s.licensed s.buy) (holds L) _ (h.demand s.buy)
  exact ⟨_, _, _, _, r, ticket_of_pay L r.budget r.tx, ticket_of_pay L r.budget r.iso⟩

end Session

namespace Session
variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
variable {s : Session}

omit [Pen.Chief] in
def wash (s : Session) (M : View K KM) : Dye :=
  fun v t x => twice (s.bond M (v, t, x))

omit [Pen.Chief] in
lemma wash_mean (s : Session) (M) :
    (s.wash M).mean = film (s.bond M) :=
  rfl

variable [ArcTheory] [ElemTheory] [ChartTheory]
variable {T : Dye} {n : ℕ} {M : View K KM} {f g : s.Ink}

lemma Result.clean (r : Result T s.buy n M f g) :
    Visage.Wash s.i s.d s.w s.F (s.wash M) where
  price _ _ _ := twice_price ((r.fee _).mono s.soft)
  periodic v _ _ j := funext fun _ => r.marked.twice.tile (.inl j)
  untiled j _ _ _ := funext fun _ => r.marked.twice.tile (.inr j)
  jumps t := fun _ _ _ _ j x =>
    (congrArg twice (r.marked.spins j t x)).trans (twice_mat _ _)
  lifts := r.marked.twice.lifts
  support v t x nz := by
    obtain ⟨⟨v, z, a⟩, d, h⟩ := r.marked.twice.front nz
    rcases h with ⟨⟩
    exact ⟨z, a, rfl, by change IntK (clk s.w _ - _); rw [sub_self]; exact IntK.zero,
      Lit.mono ⟨d.1, d.2⟩ (by norm_num) (by norm_num)⟩
  woven := by
    have k := (s.lease_scope r.budget.le).atlas.toPort
    have l : ∀ p, s.V p → 1/10 ≤ s.canvas p :=
      fun _ v => (v.2.gt (.milli (by norm_num))).le
    have w := (r.marked.washed k l).woven
    have a := s.lease_warm r.budget.le
    refine ⟨twice ∘ s.stage.wash (s.bond M), Woven.mono ?_ a.S a.u, ?_⟩
    · exact ⟨w.lifts.linear _, fun _ h => (w.arc h).linear _⟩
    · intro p d
      exact congrArg twice (r.marked.wash_eq k l (Stage.on (d.canvas.gt (.milli (by norm_num)))))

end Session

namespace Session
variable [Request] [Design] [Forecast] [Zoom] [Pen.Press]
variable {s : Session} {n : ℕ} {f g : s.Ink}

/-! ## Packing the three items -/

def kit (f g : s.Ink) (c : Item s.y) : WingKit s.y false :=
  fun t =>
  if t.val = .vac then s.sheet false f
  else if t.val = .iso then s.sheet true g
  else c

variable [ArcTheory] [ChartTheory] {k : Bool}

lemma Ticket.opponent (h : s.Ticket n k f) :
    Visage.Opponent s.i s.d s.w s.F (task k) (s.sheet k f) where
  admitted := (h.eligible.widen (s.lease_warm h.budget.le)).budget (by cases k; exact s.hard false; exact s.hard true)
  mirror := h.mirror
  housed := h.housed.mono (by norm_num) (by norm_num)

lemma Ticket.admitted (h : s.Ticket n k f) :
    Visage.Admitted s.i s.w s.issue (task k)
      (wage s.y s.j s.d (task k)) (s.sheet k f) :=
  ((h.eligible.widen (s.lease_warm h.budget.le)).widen s.warm_issue).budget (s.reward _)

variable [Pen.Chief]

omit [ArcTheory] [ChartTheory] in
lemma split (f g : s.Ink) (c : Item s.y) :
    s.e.wingHead s.i false s.w (kit f g c) =
      Visage.payout s.i s.w .cool c + (s.head false f + s.head true g) := by
  rw [Venue.wingHead, TaskOf.sum_paint, add_comm]
  rfl

variable [GigTheory] [Stave.Theory] [Pen.SpotTheory]
variable [ElemTheory] [Cal.ZoomTheory] [RawTheory] [EE.Theory]
variable [IntegrationTheory] [GenericAPI.FubiniTheory]

lemma Result.sold {T M} (r : Result T s.buy n M f g) (h : s.Order T)
    (u : s.Ticket n false f) (v : s.Ticket n true g) {c}
    (w : Visage.Cool s.r s.i s.d s.w (s.sheet false f) (s.sheet true g) (s.wash M) c) :
    Sold s.r s.e s.i s.d s.w T (kit f g c) (film (s.bond M)) where
  issued t := by
    rcases TaskOf.paint t with rfl|rfl|rfl
    · exact ⟨u.admitted, u.mirror⟩
    · exact ⟨v.admitted, v.mirror⟩
    · exact ⟨w.admitted, w.mirror⟩
  screened _ t _ _ := by
    rcases TaskOf.paint t with rfl|rfl|rfl
    · exact u.dark _ _ _
    · exact v.dark _ _ _
    · exact w.dark _ _ _
  idles low t solo _ _ := by
    rcases TaskOf.paint t with rfl|rfl|rfl
    · cases solo
    · exact v.drive rfl low _ _
    · cases solo
  soft := r.soft
  safe := r.safe
  physical low := by
    rw [split, add_assoc, Prod.fst_add, Pi.add_apply, Pi.add_apply, add_sub_assoc]
    apply (w.physical _ _).add
    rw [Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply]
    simp only [Pi.add_apply, u.value, v.value]
    exact r.physical h u.marked v.marked low
  optic h := by
    rw [split, ←add_assoc (Visage.payout ..) (s.head ..), ← wash_mean]
    exact w.optical _ _ _ h

variable [TransferTheory] [FilterTheory] [CoreTheory]
variable [Dict.Theory] [Tuning.Theory] [Pass.Theory] [Visage.Theory]

lemma sale {T} (h : s.Order T) :
    ∃ k m, Sold s.r s.e s.i s.d s.w T k m := by
  obtain ⟨_, _, _, _, r, u, v⟩ := result (make_loom s.ok s.spool) h
  obtain ⟨_, w⟩ := Visage.Theory.cool s.ok s.tr s.spool s.floor u.opponent v.opponent r.clean
  exact ⟨_, _, r.sold h u v w⟩

end Session

theorem theory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericAPI.FubiniTheory] [Cal.ZoomTheory]
    [ChartTheory] [RawTheory] [EE.Theory]
    [Stave.Theory] [Pen.SpotTheory] [Pass.Theory]
    [GigTheory] [CoreTheory] [Tuning.Theory]
    [∀ [Zoom], Dict.Theory] [Visage.Theory] : StitchTheory where
  sell := by
    intro _ _ _ i _ _ _ _ tr ok level works h
    exact Session.sale (s := Session.build i tr ok level works) h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Sync.Stitch.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch
