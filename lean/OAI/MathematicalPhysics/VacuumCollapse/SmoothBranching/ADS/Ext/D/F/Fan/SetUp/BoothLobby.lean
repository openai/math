module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothTrail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Loading and taking home the tape

Part of ADS demit (final splitting). Loading, in particular, the
inserted old packets from Coat; verifying availability in the new
layout. And taking a ledger home (at specialization). Common probe
tests for ledger fields and coats.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open scoped XPay

variable {p : SetUp}

namespace Lobby

variable (h : p.OK) {q : K4} {n : Spot}
include h

theorem depth (s : p.Shelf q) :
    p.scene.depth (p.t.b.pocketChart q) = q 2 :=
  Door.level_chart h.regular (h.shelf_pocket s)

theorem seat (s : p.Shelf q) :
    p.scene.seat (p.t.b.pocketChart q) = 1 := by
  rw [Frame.seat, Function.comp_apply, depth h s]
  apply p.scene.seatX_one
  · have f := (p.scene.floor_bounds h.valid (q 3)).2
    change _ ≤ p.scene.L at f
    have l := ((p.scene.wake_iff h.valid).mp s.1).two_mul (p.scene.base_pos h.valid _).le
    unfold Frame.base at l
    linarith only [l, f, p.scene.L_pos]
  · have u := s.2 (1/500) (by norm_num)
    simp only [map_div₀, map_one, map_ofNat] at u
    exact u.trans (by change _ ≤ 2.004*p.t.L; apply le_of_eq; ring)

theorem set (s : p.Shelf q) (k) :
    p.b.set .fan p.input k (p.t.b.pocketChart q) = p.b.ga (p.t.b.pocketChart q) := by
  rw [House.set, seat h s, one_smul, sub_sub_cancel]

section

theorem mask {u : K → K} (w : UniformZ p.scene.wfee u) (s : p.Shelf n.q) :
    Hol (fun m : Spot => u (m.q 2)) (p.cone n) :=
  (w.hol _).comp (Hol.id.snd.snd.apply 2) (fun _ d => (boxAt_x d).mono (h.bandFee_lo s))

theorem anchor [ArcTheory] (s : p.Shelf n.q) :
    Hol (fun m : Spot => p.b.ga (p.t.b.pocketChart m.q)) (p.cone n) := by
  have c := p.b.seat_carriage .fan (by rw [seat h s]; simp)
  refine (h.lawful.ga_rate.hol _ (p.b.carriage_ground c)).comp (h.cone_chart s) ?_
  intro _ d
  refine (Geo.Spring.chart h.regular).mapsTo_disc (h.shelf_pocket s) (by xpay p.t.y.pos []) ?_
  refine high_pi_iff.mpr fun i => (d.2.2 i).mono ?_
  fin_cases i
  case «2» =>
    exact le_add_of_le_of_nonneg ((h.bandFee_lo s).trans' (by xpay p.t.y.pos []))
      p.width_pos.le
  case «3» => change _ ≤ p.t.db + width p.t.y; xpay p.t.y.pos []
  all_goals change _ ≤ time p.t.y; xpay p.t.y.pos []

variable [ArcTheory] [ElemTheory] [FourierTheory]

theorem hook : Hook p.scene p.reel :=
  trail_flat h (LiftsOn.id.snd.post (p.scene.hook_uniform h.valid).lifts).ofK p.zero_badge
    (g := fun q => p.scene.hookX (q 2))
    (fun s _ => by simp only [Frame.hook, Function.comp_apply, depth h s])
    (fun s _ a b => (mask h p.scene.hookX_uniform s a b).ofK)

theorem set_trail {A} (z : (0 : p.S.Letter) ∈ A) :
    p.Uses A (p.b.set .fan p.input) :=
  fun i j =>
    trail_flat h ((h.lawful.set_bed h.coat.toBed).width.lifts.entry i j) z
      (fun s k => congrArg (fun m : KM => m i j) (set h s k))
      (fun s _ a b => (anchor h s a b).entry i j)

theorem flat [IntegrationTheory] [HullTheory] (w : p.Wireless) :
    Taped p.reel (MI.basis p.flag) (p.b.flat .fan p.input) := by
  intro i j
  have c := h.mint.venue_cue i j
  exact (set_trail h p.flag_badge i j).sub
    (trail_flat h (h.clear.1 _ c ()) p.flag_badge
      (g := fun q => p.house (p.t.b.pocketChart q) i j)
      (fun {q} s _ => (w.flat c (n := (0, 0, q)) s).1 _)
      (fun s => (w.flat c s).2))

end

/-! ## The surviving prior -/

/-- We take trim · incoming; needn't mask for seat since seat is 1 on Shelf.
Rather than try to make this formula in shelf coordinates give a globally
lifting field, we use the actual Cartesian trim. -/
def prior (p : SetUp) : Braid :=
  fun k X => p.scene.trim X • p.input k X

abbrev field (p : SetUp) (i j : Fin 4) : CoatField :=
  fun t a X => (p.w t).metric a X i j

def node (n : Spot) : Node := (n.ξ, (n.τ, n.v), n.q)

def Band (p : SetUp) : Set K4 :=
  {q | Fuzzy (1e-14*p.t.L) (q 2) ∧ Fuzzy (q 2) (2*p.t.L)}

theorem coat (i j) : p.C.Coat p.t.y p.t.b (Band p) (field p i j) := by
  have u := h.coat.coat i j
  rwa [h.lawful.dial] at u

theorem survives (s : p.Shelf q) (m : p.scene.trimX (q 2) ≠ 0) :
    q ∈ Band p := by
  have e := seat h s
  rw [Frame.seat, Function.comp_apply, depth h s] at e
  have t := p.scene.seat_trim_lower (by rw [e];simp) m
  refine ⟨.of_le (le_trans ?_ t.le), (Frame.within_iff (by positivity)).mp s.2⟩
  dsimp [Frame.width, scene, House.frame]
  linarith only [p.scene.L_pos]

variable {c : p.S.Clause}

theorem here_iff (s : p.Shelf n.q) :
    p.here n (.ink c) ↔ p.t.At c n.ξ n.η n.q := by
  rw [here_ink]
  exact ⟨h.ready.separation.shift (h.band (shelf_star.mpr s))
      ⟨by simp, by simp, by simp [Theater.Glimpse]⟩,
    h.ready.separation.shift (h.band s) ⟨by simp, by simp, by simp [Theater.Glimpse]⟩⟩

theorem depth_ok (s : p.Shelf q) (m : p.scene.trimX (q 2) ≠ 0) :
    p.S.depth ≤ q 2 := by
  have e := seat h s
  rw [Frame.seat, Function.comp_apply, depth h s] at e
  exact le_trans (h.ready.ruling.depth_small.le.trans
      (show _ ≤ 0.06*p.scene.width from by
        change _ ≤ 0.06*(1e-10*p.t.L); linarith only [p.t.L_pos]))
    (p.scene.seat_trim_lower (by rw [e];simp) m).le

theorem old (s : p.Shelf n.q) (d : p.S.depth ≤ n.q 2) (g : p.S.atTx c = none) :
    p.here n (.ink c) ↔ p.C.Lives p.t.y (p.S.ray c) n.ξ n.q := by
  rw [here_iff h s]
  constructor
  · intro a
    have l := a.live.old g
    exact ⟨a.window, l.slot, l.cross, l.offset⟩
  · intro l
    refine ⟨l.window, fun _ => ⟨l.slot, l.cross, l.offset, fun _ e => ?_⟩, by simp [g]⟩
    rw [h.right c l.window]
    exact le_trans (mul_le_of_le_one_left h.ready.ruling.depth_pos.le
      (by rw [← map_one K.real]; exact K.real_strictMono.monotone (e.le.trans (by norm_num)))) d

section
variable {band : Set K4} {f : CoatField} {l : K}
local notation "tone" l:max n:max => Fan.color p.t.l p.t.b f l (node n)

theorem stock (t : p.C.Coat p.t.y p.t.b band f) (s : p.Shelf n.q) (b : n.q ∈ band)
    (dep : p.S.depth ≤ n.q 2) (il : IntK l) (nl : l ≠ 0)
    (z : tone l n ≠ 0) :
    ∃ c, p.S.atTx c = none ∧ p.S.len c ≤ 1 ∧ p.S.ax c = l ∧ p.On n (.ink c) := by
  obtain ⟨a, e, d, x, y, ix, ty, v⟩ := t.incident (n := node n) b il nl z
  obtain ⟨c, g, rfl⟩ := h.book.roster.old_cover a (e ▸ nl)
    (d.trans (by exact_mod_cast (show 1 ≤ long p.t.y by eprice [])))
  let k : KV 2 := ![x, 0]
  refine ⟨c, g, d, ((h.book.roster.old g).1.trans e), p.deck n k y,
    .deck (ints.mpr (by intro a; fin_cases a; exact ix; exact .zero)) ty, ?_⟩
  exact (old h (h.shelf_deck s ty) (by simpa using dep) g).mpr v

theorem spectral (t : p.C.Coat p.t.y p.t.b band f) (s : p.Shelf n.q) (b : n.q ∈ band)
    (dep : p.S.depth ≤ n.q 2) {a : p.S.Letter} (l : p.here n a) (z : tone a.ax n ≠ 0) :
    Hol (fun m => KC.wave (-p.sound a m) * tone a.ax m) (p.cone n) := by
  have nodeHol : Hol node (p.cone n) :=
    (Hol.id.fst.apply 0).pair (((Hol.id.snd.fst.apply 0).pair
      (Hol.id.snd.fst.apply 1)).pair Hol.id.snd.snd)
  have map : Set.MapsTo node (p.cone n) ((node n).ball p.t.y) := by
    intro n' d
    have x : time p.t.y ≤ 2*time p.t.y := by xpay p.t.y.pos []
    refine ⟨d.1 0, (High.mono (d.2.1 0) x).pair (d.2.1 1),
      fun k => High.mono (d.2.2 k) ?_⟩
    fin_cases k <;> try exact le_rfl
    exact add_le_add_left (h.bandFee_lo s) _
  cases a with
  | zero => simpa using (t.hol_empty (n := node n) b).comp nodeHol map
  | ink c =>
    obtain ⟨c', g, r, e, w⟩ := stock h t s b dep (h.carrier c).index (h.book.roster.ne c) z
    have eq : c' = c := by cases h.on_unique s w (.here l) e; rfl
    subst c'
    have ⟨ax, phase⟩ := h.book.roster.old g
    simpa only [Cast.strip, sound, Stage.Letter.theme_ink, Stage.Letter.ax_ink, Stage.theme,
      Stage.secondary, g, add_zero, ax, phase] using!
      (t.hol_strip (n := node n) b (ax ▸ h.book.roster.ne c) r ((old h s dep g).mp l)).comp
        nodeHol map
end

variable (i j : Fin 4) {l : K}
local notation "thread" => entry (prior p) i j
local notation "maskVal" q:max => (p.scene.trimX (q 2) : KC)
local notation "oldColor" => Fan.color p.t.l p.t.b (field p i j)

theorem prior_eq (s : p.Shelf q) (r : KV 2) (a) :
    thread (Pict.key r a, p.t.b.pocketChart q) =
      maskVal q • field p i j (r 0) a (p.t.b.pocketChart q) := by
  simp only [entry, prior, Frame.trim, Function.comp_apply, depth h s, Matrix.smul_apply, input,
    incoming, pass_key, sky_key, field]
  exact Algebra.smul_def ..

theorem color (s : p.Shelf n.q) (l) :
    p.color thread l n = maskVal n.q • oldColor l (node n) := by
  simp only [SetUp.color, keyAt, prior_eq h i j s, fourierCoeffZ_smul]
  rfl

theorem color_ne (s : p.Shelf n.q) (z : p.color thread l n ≠ 0) :
    p.scene.trimX (n.q 2) ≠ 0 ∧ oldColor l (node n) ≠ 0 := by
  rw [color h i j s] at z
  exact ⟨fun e => z (by rw [e]; simp), fun e => z (by rw [e, smul_zero])⟩

theorem allowed (s : p.Shelf n.q) (il : IntK l) (nl : l ≠ 0)
    (z : p.color thread l n ≠ 0) :
    ∃ c, p.S.atTx c = none ∧ p.S.len c ≤ 1 ∧ p.S.ax c = l ∧ p.On n (.ink c) := by
  have ⟨m, b⟩ := color_ne h i j s z
  exact stock h (coat h i j) s (survives h s m) (depth_ok h s m) il nl b

section
variable [ArcTheory] [ElemTheory] {a : p.S.Letter}

theorem hold (s : p.Shelf n.q) (l : p.here n a)
    (z : p.color thread a.ax n ≠ 0) :
    Hol (p.strip thread a) (p.cone n) := by
  have ⟨m, u⟩ := color_ne h i j s z
  have old := spectral h (coat h i j) s (survives h s m) (depth_ok h s m) l u
  have maskHol : Hol (fun n' : Spot => maskVal n'.q) (p.cone n) :=
    fun _ a' b' => (mask h p.scene.trimX_uniform s a' b').ofK
  exact (maskHol.mul old).congr fun _ d => by
    rw [strip, color h i j (h.cone_shelf s d), smul_eq_mul]
    exact mul_left_comm ..

theorem hol (s : p.Shelf n.q) (l : p.here n a) :
    Hol (p.strip thread a) (p.cone n) := by
  by_cases z : ∃ n' ∈ p.cone n, p.color thread a.ax n' ≠ 0
  · obtain ⟨_, d, y⟩ := z
    rw [← h.cone_move d]
    exact hold h i j (h.cone_shelf s d) (h.here_move s l d) y
  · push Not at z
    exact (Hol.const 0).congr fun _ d => by rw [strip, z _ d, mul_zero]

local notation "badge" => p.badge (MI.basis p.mailed)

omit [ArcTheory] [ElemTheory] in
theorem zero : (0 : p.S.Letter) ∈ badge := h.mailed_badge (by simp) (by simp)

theorem carries : p.Trail badge thread where
  lifts := (((LiftsOn.id.snd.post (p.scene.trim_uniform h.valid).lifts).smul
    h.coat.width.lifts).entry i j)
  period {q} s _ _ _ u := by
    rw [prior_eq h i j s, prior_eq h i j s, Pi.add_apply]
    by_cases z : p.scene.trimX (q 2) = 0
    · simp [z]
    · rw [(coat h i j).period (survives h s z) _ _ ((ints.mp u) _)]
  beat _ _ b r a := by
    simp only [entry, prior, h.coat.sync.beat b r a]
  outer {q} s n _ _ _ := by
    rw [prior_eq h i j s, prior_eq h i j s]
    by_cases z : p.scene.trimX (q 2) = 0
    · simp [z]
    exact congrArg _ ((coat h i j).outer (survives h s z)
      (fun f => n (Dial.Ap.mono f p.t.Δ_pos.le (by norm_num))) _ _ _)
  allowed {n l} s il z := by
    by_cases e : l = 0
    · rw [e]; exact .zero (zero h)
    obtain ⟨c, g, r, x, w⟩ := allowed h i j s il e z
    exact allowed_iff.mpr ⟨.ink c, h.mailed_badge g r, x, w⟩
  hol := hol h i j

theorem mail [IntegrationTheory] [HullTheory] [FourierTheory] :
    Taped p.reel (MI.basis p.mailed) (p.b.insert .fan p.input) := by
  intro i j
  let f := entry (p.b.insert .fan p.input) i j
  have t := carries h i j
  change p.Trail badge f
  rw [← sub_sub_cancel (entry (prior p) i j) f]
  refine t.sub (trail_flat h (t.lifts.sub ?_) (zero h)
    (g := fun q => maskVal q * p.b.ga (p.t.b.pocketChart q) i j) ?_ ?_)
  · exact (((h.lawful.clean_bed h.coat.toBed).width.lifts.sub
      (h.lawful.set_bed h.coat.toBed).width.lifts).entry i j)
  · intro q s k
    simp only [Pi.sub_apply, f, entry, prior, House.insert_apply, seat h s, one_smul, Frame.trim,
      Function.comp_apply, depth h s, smul_sub, Matrix.sub_apply, Matrix.smul_apply, sub_sub_cancel]
    exact Algebra.smul_def ..
  · intro n s _ a b
    exact (mask h p.scene.trimX_uniform s a b).ofK.mul ((anchor h s a b).entry i j)

end
end Lobby

public theorem OK.booked [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory]
    [FourierTheory] [RawTheory] (h : p.OK) (w : p.Wireless) :
    p.b.Plan .fan p.input p.production :=
  h.plan (h.reel_deck w) (Lobby.hook h) (Lobby.flat h w) (Lobby.mail h)

/-! ## Reading the tape at zero passive shifts -/

@[expose] public section

abbrev Solo := Sky × K4 → KC

variable (p)

/-- Spending a number of length units. -/
def allows (k : ℕ) : p.Badge :=
  p.short (k*toll p.t.chance)

def reserve : Pict.Cloth Unit Feed :=
  p.film (fun d => p.allows d.size)

def stubs : Ledger :=
  p.reserve.pull id (fun _ => Pict.key 0)

/-- Spot testing after specializing the passive shifts. -/
def Bare (n : Spot) : Prop :=
  p.Shelf n.q ∧ CartInt (p.shift n)

def one (f : Solo) (n : Spot) : Card.Ink :=
  fun ζ => f (![n.τ, ζ, n.v], p.t.b.pocketChart n.q)

abbrev hue (f : Solo) (j : K) (n : Spot) := Card.coeff (p.one f n) j

/-- Test also usable for restricted data, e.g., through one disc. -/
structure Screening (A : p.Badge) (D : Set Spot) (f : Solo) : Prop where
  regular {n} : n ∈ D → Card.Regular (p.one f n)
  allowed {n j} : n ∈ D → IntK j → p.hue f j n ≠ 0 → p.Allowed A n j
  clear {n a} : n ∈ D → p.here n a →
    Hol (fun m => KC.wave (-p.sound a m) * p.hue f a.ax m) (p.cone n ∩ D)

/-- Test at specialization including beat periods. -/
structure Shine (A : p.Badge) (f : Solo) : Prop extends p.Screening A {n|p.Bare n} f where
  beat {q} : p.Shelf q → ∀ {b}, p.scene.beat b → ∀ a,
    f (b+a, p.t.b.pocketChart q) = f (a, p.t.b.pocketChart q)

def solo (g : Thread) : Solo := fun y => g (Pict.key 0 y.1, y.2)

variable {p} {A : p.Badge} {n m : Spot}

theorem Screening.mono {D D' : Set Spot} {f} (t : p.Screening A D f) (s : D' ⊆ D) :
    p.Screening A D' f where
  regular b := t.regular (s b)
  allowed b := t.allowed (s b)
  clear b l := (t.clear (s b) l).mono fun _ y => ⟨y.1, s y.2⟩

theorem Trail.shine {g} (t : p.Trail A g) (h : p.OK) : p.Shine A (solo g) := by
  have e {n} (b : p.Bare n) : p.one (solo g) n = p.listen g n := by
    funext ζ
    exact (by simpa using! (t.period b.1 ![n.τ, ζ, n.v] 0 b.2).symm)
  have r {n} (b : p.Bare n) (j) : p.hue (solo g) j n = p.color g j n := by
    rw [hue, e b, color_eq]
  exact ⟨⟨fun b => by rw [e b]; exact t.regular h b.1,
    fun b i nz => t.allowed b.1 i (by rwa [← r b]),
    fun b l => ((t.hol b.1 l).mono Set.inter_subset_left).congr fun _ d =>
      by dsimp [strip]; rw [r d.2]⟩, fun s _ b a => t.beat s b _ a⟩

theorem Bare.also (b : p.Bare n) (h : p.OK) (d : p.Also n m) : p.Bare m := by
  refine ⟨h.shelf_also b.1 d, ?_⟩
  obtain ⟨i, v, s, t, rfl⟩ := d
  simpa using (h.shift_deck n s t).add b.2

theorem one_also (h : p.OK) (s : p.Shelf n.q) (d : p.Also n m) (f) :
    p.one f m = p.one f n := by
  unfold one
  rw [h.chart_also s d]
  obtain ⟨i, v, -, -, rfl⟩ := d
  rfl

theorem stock_pos (p : SetUp) : 0 < stock p.t.chance := by eprice []

end

namespace Housekeeping

abbrev Desk := KV 2 × K4

def seat (p : SetUp) (n : Spot) : Desk := (n.2.1, p.t.b.pocketChart n.q)

def roll (y : Desk) (ζ : K) : Sky × K4 := (![y.1 0, ζ, y.1 1], y.2)

omit [Request] [Design] [Forecast] in
theorem lifts : Lifts (Function.uncurry roll) := by
  refine LiftsOn.pair (LiftsOn.pi fun i => ?_) LiftsOn.id.fst.snd
  fin_cases i
  · exact LiftsOn.id.fst.fst.apply 0
  · exact LiftsOn.id.snd
  · exact LiftsOn.id.fst.fst.apply 1

end Housekeeping

namespace OK
open Housekeeping Hull

variable (h : p.OK)
include h

public theorem stubs_read [ArcTheory] [IntegrationTheory] [HullTheory] {d F}
    (u : p.stubs d F) : p.Shine (p.allows d.size) (F ()) := by
  change Hull (fun f => ∃ g, p.Trail (p.allows d.size) (g ()) ∧
    f = Strip.pull id _ g) F at u
  replace u : Hull (fun f => p.Shine (p.allows d.size) (f ())) F :=
    u.mono (by rintro _ ⟨_, t, rfl⟩;exact t.shine h)
  refine ⟨⟨fun {n} b => ⟨fun ζ _ t => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (u.elim (stable_eqAt () _ () _) fun _ s l => ⟨l, (s.regular b).turn ζ t⟩).2
  · exact ((LiftsOn.const (seat p n)).pair .id).post (lifts.post (u.lifts ()))
  · intro n j b i z
    by_contra e
    exact z (u.mapElim (stable_zeroAt () (seat p n)) (Card.normal_coeff lifts j) fun _ s l =>
      ⟨(Card.normal_coeff lifts j).good l, not_ne_iff.mp (fun z => e (s.allowed b i z))⟩).2
  · intro n a b l γ w m
    exact (u.mapElim (Card.stable_arc_test () (fun t => seat p (γ t))
      (fun t => KC.wave (-p.sound a (γ t)))) (Card.normal_coeff lifts a.ax)
      fun _ s y => ⟨(Card.normal_coeff lifts a.ax).good y, s.clear b l w m⟩).2
  · intro q b _ e a
    exact (u.elim (stable_eqAt () _ () _) fun _ s l => ⟨l, s.beat b e a⟩).2

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
  (w : p.Wireless)
include w

theorem reserve_sound :
    p.s.air.Sound lens {d | d.size ≤ stock p.t.chance} p.reserve := by
  apply h.film_sound w (MI.down_size _) (zero_short ..)
  intro d e l
  rw [MI.size_add]
  unfold allows
  rw [add_mul]
  apply h.rule_short
  change (d+e).size ≤ _ at l
  rw [← add_mul, ← MI.size_add]
  exact (Nat.mul_le_mul_right _ l).trans (by eprice [])

theorem bank : p.s.air.Bank Prod.snd (stock p.t.chance) p.stubs where
  sound := by
    have e : Prod.snd = fun y : Unit × Sky => lens (y.1, Pict.key (τ := Feed) 0 y.2) :=
      funext fun y => (sky_key ..).symm
    rw [e]
    apply (h.reserve_sound w).pull _ (fun _ => lifts_key (.const _) .id)
    erw [← e]
    exact h.mint.clear mild_sky
  mono le _ _ u := u.mono (by
    rintro _ ⟨g, t, rfl⟩
    exact ⟨g, Trail.mono t (p.short_mono (Nat.mul_le_mul_right _ (MI.size_mono le))), rfl⟩)

public theorem owns {f} (b : p.b.Bed .fan f)
    (t : p.Uses (p.short (toll p.t.chance)) f) :
    p.stubs.Owns (Pict.wind p.s f 0 0) id (stock p.t.chance) := by
  have r : (MI.basis ()).size ≤ stock p.t.chance := by simpa using! p.stock_pos
  refine ⟨h.bank w, ?_, fun _ => ((h.bank w).sound.stable r).zero⟩
  intro i j
  simp only [b.metric]
  have g : p.reserve (MI.basis ()) (fun _ => entry f i j) := by
    dsimp only [reserve, film, allows]
    rw [MI.size_basis, one_mul]; exact t i j
  exact (h.reserve_sound w).mem_pull id (fun _ => lifts_key (.const _) .id) r g

end OK

/-! ## Local screening of old coats -/

namespace Lobby

variable (h : p.OK) {band : Set K4} {f : CoatField} (t : p.C.Coat p.t.y p.t.b band f)
  {n : Spot}
include t

local notation "specialized" => fun y : Sky × K4 => f 0 (Prod.fst y) (Prod.snd y)
local notation "tone" l:max n:max => Fan.color p.t.l p.t.b f l (node n)

theorem hue_old (s : p.Bare n) (b : n.q ∈ band) (l) :
    p.hue specialized l n = tone l n := by
  apply congrArg (fun g : K → KC => fourierCoeffZ g l)
  funext w
  exact (by simpa using! (t.period (q := n.q) b ![n.τ, 2*K.pi*w, n.v] 0
    (ints.mp s.2 0)).symm)

include h

/-- Screen an old coat on any domain above the cutoff. -/
public theorem coat_screen [ArcTheory] [ElemTheory] {D : Set Spot}
    (s : ∀ n ∈ D, p.Bare n)
    (b : ∀ n ∈ D, n.q ∈ band)
    (dep : ∀ n ∈ D, p.S.depth ≤ n.q 2)
    (lift : ∀ n ∈ D, Lifts (p.one specialized n)) :
    p.Screening (p.allows 1) D specialized where
  regular {n} d := ⟨fun ζ z v => by
    dsimp only [one]
    have e : ![n.τ, ζ+z, n.v] = ![n.τ, ζ, n.v] + Pi.single 1 z := by
      funext i; fin_cases i <;> simp
    rw [e, t.turn (b n d) _ _ v], lift n d⟩
  allowed {n l} d i z := by
    by_cases e : l=0
    · exact e.symm ▸ Allowed.zero (zero_short ..)
    rw [hue_old t (s n d) (b n d)] at z
    obtain ⟨c, g, r, x, w⟩ := stock h t (s n d).1 (b n d) (dep n d) i e z
    have one : (1 : K) ≤ ↑(1 * toll p.t.chance) :=
      by exact_mod_cast (show 1 ≤ 1*toll p.t.chance by eprice [])
    exact allowed_iff.mpr ⟨.ink c, ⟨r.trans one, by simp [(h.book.roster.bare c).mp g]⟩, x, w⟩
  clear {n a} d l := by
    by_cases z : ∃ m ∈ p.cone n ∩ D, tone a.ax m ≠ 0
    · obtain ⟨m, ⟨y, e⟩, v⟩ := z
      rw [← h.cone_move y]
      exact ((spectral h t (s m e).1 (b m e) (dep m e)
        (h.here_move (s n d).1 l y) v).mono Set.inter_subset_left).congr fun k u =>
        by rw [hue_old t (s k u.2) (b k u.2)]
    · push Not at z
      exact (Hol.const 0).congr fun k u => by rw [hue_old t (s k u.2) (b k u.2), z k u, mul_zero]

end Lobby

/-! ## Visits on a fixed sheet -/

/-- One spot visits another a little way away on the same passive shifts. -/
public structure Visit (p : SetUp) (n m : Spot) : Prop where
  point : High (5*p.t.db) (m.q-n.q)
  weather : High (5*p.t.db) (m.2.1-n.2.1)
  radial : High (p.bandFee n.q + width p.t.y) (m.q 2 - n.q 2)
  shift : p.shift m = p.shift n

public section
namespace Visit

variable {n m : Spot} (d : p.Visit n m) (h : p.OK)
include d

theorem glimpse :
    p.t.Glimpse (p.starPt n) (p.starPt m) (extra p.t.y) := by
  rw [Theater.Glimpse, starPt_x, starPt_x, starPt_y, starPt_y]
  exact ⟨(high_pi_iff.mp d.point 2).mono (by xpay p.t.y.pos []),
    (high_pi_iff.mp d.point 3).mono (by xpay p.t.y.pos [])⟩

variable [ArcTheory]
include h

theorem clocks (s : p.Shelf n.q) : High (2*p.t.db) (m.1-n.1) := by
  have e : High (4.9*p.t.db) (p.starPt m-p.starPt n) :=
    h.star_high (d.point.mono (by xpay p.t.y.pos []))
      ((high_pi_iff.mp d.weather 0).mono (by xpay p.t.y.pos []))
  have a := sub_eq_zero.mpr d.shift
  rw [SetUp.shift, SetUp.shift, sub_sub_sub_comm, sub_eq_zero] at a
  rw [a]
  exact (h.clock_sub (h.clock_shallow (shelf_star.mpr s)) (by xpay p.t.y.pos []) e).mono
    (by xpay p.t.y.pos [])

theorem cone (s : p.Shelf n.q) : m ∈ p.cone n := by
  refine ⟨fun i => (high_pi_iff.mp (d.clocks h s) i).mono ?_,
    fun i => (high_pi_iff.mp d.weather i).mono ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> xpay p.t.y.pos []
  · fin_cases i <;> simp <;> xpay p.t.y.pos []
  · fin_cases i
    case «2» => exact d.radial
    all_goals exact (high_pi_iff.mp d.point _).mono (by simp; xpay p.t.y.pos [])

theorem tail (s : p.Shelf n.q) {c} (l : p.here n (.ink c)) :
    High 0 (p.tail c m-p.tail c n) :=
  h.tail_sub l (here_ink.mp (h.here_move s l (d.cone h s))).window d.glimpse
    ((d.cone h s).1 1)

theorem bare [ElemTheory] (b : p.Bare n) : p.Bare m :=
  ⟨h.cone_shelf b.1 (d.cone h b.1), d.shift.symm ▸ b.2⟩

end Visit

/-- Rule out a hue if no matching letter can be heard nearby. -/
theorem Screening.black [ArcTheory] [ElemTheory] {A D f} {n m : Spot} {j}
    (t : p.Screening A D f) (h : p.OK) (b : p.Shelf n.q) (v : p.View n) (i : IntK j)
    (z : ∀ a ∈ A, a.ax = j → ¬ p.here n a)
    (s : m ∈ D) (d : m ∈ p.cone n) : p.hue f j m = 0 := by
  by_contra nz
  have r : n ∈ p.cone m := (h.cone_move d).symm ▸ boxAt_self
  obtain ⟨a, g, e, l⟩ := v.allowed ((t.allowed s i nz).move h (h.cone_shelf b d) r)
  exact z a g e l

end

/-! ## Ingress for emission

Visitors at zero passive shifts now track individual Fronts. -/

namespace Return

local notation "emitFrm" => p.b.frame Act.emit
local notation "fee" q:max => Chance.floorPrice p.t.chance p.t.boxEnd (q 2) (q 3)

variable (h : p.OK) {x y : Sky × K4} {q : K4}

/-! ### Aperture -/

section
include h

theorem floors (Y) : p.t.emitFloor Y ≤ p.t.fanFloor Y := by
  let f₀ := (emitFrm).lip
  have pos := (emitFrm).lip_pos
  have t : 0 ≤ (p.t.L/f₀).log :=
    (K.log_one).symm.trans_le (K.log_le_log zero_lt_one
      ((le_div_iff₀ pos).mpr ((one_mul _).trans_le p.scene.lip_le_span)))
  have ⟨nn, le⟩ := h.valid.net_bounds Y
  refine mul_le_mul_of_nonneg_left (K.exp_le_exp
    ((ExpOK.log _).of_le (mul_le_of_le_one_right t le)) ?_) pos.le
  exact mul_le_mul_of_nonneg_right (K.log_le_log (div_pos p.t.boxEnd_pos pos)
    (div_le_div_of_nonneg_right (emitFrm).span_le pos.le)) nn

theorem shelf (w : q ∈ p.t.chance.window) : p.Shelf q :=
  ⟨(p.scene.wake_iff h.valid).mpr
    ((Fuzzy.neg w.1).trans (.of_le (by
      rw [neg_mul, neg_neg]; exact mul_le_mul_of_nonneg_left (floors h _) (by norm_num)))),
    (Frame.within_iff (by positivity)).mpr w.2⟩

theorem minFee (u : q ∈ p.t.box) :
    p.t.ω * 0.270 ≤ fee q ∧ p.bandFee q ≤ fee q := by
  have pos : 0 < max (q 2) (p.t.emitFloor (q 3)) :=
    ((emitFrm).floor_pos h.valid (q 3)).trans_le (le_max_right ..)
  have exactFee := p.t.price_floorPrice pos.ne'
  constructor
  · refine Price.le ?_ exactFee.low
    cases max_choice (q 2) (p.t.emitFloor (q 3)) with
    | inl g => exact g.symm ▸ u.2
    | inr g => exact g.symm ▸ (emitFrm).floor_price h.valid _
  · exact ((h.radius_exact q).price.of_le pos.le (max_le_max le_rfl (floors h _))).le exactFee.low

end

/-! ### Pick an observer -/

section
variable (p)

def slab (x : Sky × K4) := (p.t.entryWidth x.2).slab x.1 x.2

def Small (n : Spot) : Prop := Price (p.t.ω*0.270) (n.q 2)

def gap (v : K) : K4 := Pi.single 3 (p.t.b.a*v)

structure Pilot (_p : SetUp) where
  r : KV 2
  v : K
  pay : CartInt r
  turn : Turn v

end

variable (b : Pilot p)

def Pilot.atSky (b : Pilot p) (x : Sky × K4) :=
  p.pose b.r ![x.1 0, x.1 2] (x.2 + gap p b.v)

local notation "b@" => Pilot.atSky b

theorem depth (x) : (b@ x).q 2 = x.2 2 := by
  change (_ + gap p b.v) 2 = _
  simp [gap]

theorem launch (u : x.2 ∈ p.t.box) : Small p (b@ x) := by
  rw [Small, depth]; exact u.2

include h

theorem pick (s : p.Shelf x.2) : ∃ b : Pilot p, p.View (b.atSky x) := by
  let n := p.pose 0 ![x.1 0, x.1 2] x.2
  have z : p.Bare n := ⟨s, by simp [n]⟩
  obtain ⟨m, d, v⟩ := h.view z.1
  have e := (z.also h d).2
  obtain ⟨i, w, -, r, rfl⟩ := d
  refine ⟨⟨_, w, e, r⟩, ?_⟩
  rw [show Pilot.atSky (p := p) ⟨_, w, e, r⟩ x = p.deck n i w from Prod.ext (sub_add_cancel ..) rfl]
  exact v

theorem bare (s : p.Shelf x.2) : p.Bare (b@ x) :=
  ⟨h.shelf_deck (n := (0, 0, x.2)) (i := 0) s b.turn, by simpa [Pilot.atSky] using b.pay⟩

theorem chart (u : p.Bare (b@ x)) :
    p.t.b.pocketChart (b@ x).q = p.t.b.pocketChart x.2 := by
  have e := h.chart_also u.1 (.deck CartInt.zero (turn_neg b.turn))
  have d : (p.deck (b@ x) 0 (-b.v)).q = x.2 := by
    change x.2 + gap p b.v + gap p (-b.v) = x.2
    simp [gap, Pi.single_neg]
  exact (d ▸ e).symm

theorem slab_visit (u : x.2 ∈ p.t.box) (d : y ∈ slab p x) :
    p.Visit (b@ x) (b@ y) ∧ Small p (b@ y) := by
  have ⟨l, g⟩ := minFee h u
  have l' := l.trans (le_add_of_nonneg_right
    (show 0 ≤ p.t.zeta by xpay p.t.y.pos []))
  have ⟨a, x₀, x₁, x₂, x₃⟩ := d
  change High p.t.η _ at a x₃
  change High (2*p.t.η) _ at x₀ x₁
  refine ⟨⟨?_, high_pi_iff.mpr ?_, ?_, by simp [Pilot.atSky]⟩, ?_⟩
  · change High _ ((_ + gap p b.v) - (_ + gap p b.v))
    rw [add_sub_add_right_eq_sub]
    apply high_pi_iff.mpr; intro i; fin_cases i
    · exact x₀.mono (by xpay p.t.y.pos [])
    · exact x₁.mono (by xpay p.t.y.pos [])
    · exact High.mono x₂ (le_trans (by xpay p.t.y.pos []) l')
    · exact x₃.mono (by xpay p.t.y.pos [])
  · intro i; fin_cases i
    · exact (high_pi_iff.mp a 0).mono (by xpay p.t.y.pos [])
    · exact (high_pi_iff.mp a 2).mono (by xpay p.t.y.pos [])
  · rw [depth, depth]
    have e : p.bandFee (b@ x).q = p.bandFee x.2 :=
      h.bandFee_deck (n := (0, 0, x.2)) (i := 0) b.turn
    rw [e]
    exact High.mono x₂ (add_le_add g (show _ ≤ p.t.zeta by xpay p.t.y.pos []))
  · rw [Small, depth, ← sub_add_cancel (y.2 2) (x.2 2)]
    exact (High.mono x₂ l').price.add u.2

theorem sky_hol [ArcTheory] (u : x.2 ∈ p.t.box) :
    Hol (Pilot.atSky b) (slab p x) :=
  have s := (bare h b (shelf h u.1)).1
  h.hol_pose s (Hol.const _) (hol_pi_iff.mpr (by
    intro i; fin_cases i
    · exact Hol.id.fst.apply 0
    · exact Hol.id.fst.apply 2)) (Hol.id.snd.add (.const _))
    (fun _ d => (slab_visit h b u d).1.cone h s)

/-! ### Identify front -/

variable {i : p.choir.Voice} {m : ℤ} {c : p.S.Clause}
local notation "F" => p.choir.front

theorem external : p.choir.External p.t.chance := h.ready.out.external

theorem time_eq (x) :
    p.t.b.pocket (p.starPt (b@ x)) 0 = p.t.b.pocket x.2 0 + x.1 0 := by
  change ((x.2 + gap p b.v) 0 + x.1 0 / _) * _ * _ = x.2 0 * _ * _ + _
  have := h.regular.pocketUnit_pos
  have := h.regular.red_pos
  simp only [gap, Pi.add_apply, Pi.single_eq_of_ne (show (0 : Fin 4) ≠ 3 by decide), add_zero]
  field_simp

omit h in
theorem angle_eq (x) :
    p.starPt (b@ x) 3 = x.2 3 + p.t.b.a*b.v := by
  rw [starPt_y]
  change (x.2 + gap p b.v) 3 = _
  simp [gap]

theorem phase_eq (x) (i) :
    (F i).phase p.t.chance x.1 x.2 =
    (F i).phase p.t.chance 0 (p.starPt (b@ x)) + (F i).freq*x.1 1 := by
  have z : p.t.b.pocket (p.starPt (b@ x)) 1 = p.t.b.pocket x.2 1 := by
    change ((x.2 + gap p b.v) 1 + 0)*_/_ = x.2 1 * _ / _
    simp [gap]
  rw [Front.phase, Front.phase, time_eq h, z, starPt_x, depth, angle_eq]
  rw [show (x.2 2, x.2 3 + p.t.b.a*b.v) = (x.2 2, x.2 3)+(0, p.t.b.a*b.v) from
      Prod.ext (add_zero _).symm rfl,
    ((external h).valid i).space_deck b.turn]
  simp only [Pi.zero_apply, add_zero, mul_add]
  abel

theorem inner
    (u : (F i).Inner p.t.chance (p.t.slot 0 (p.starPt (b@ x)))) :
    (F i).Inner p.t.chance (p.t.slot x.1 x.2) := by
  intro y d
  rw [← ((external h).valid i).gate_deck
    (show Turn (_ * (0 : K)) by rw [mul_zero]; exact turn_zero) b.turn y]
  apply u
  simpa only [Chance.gateBall, Set.mem_ofPred_eq, Chance.slot, time_eq h, angle_eq,
    Prod.fst_add, Prod.snd_add, Pi.zero_apply, add_zero, add_sub_add_right_eq_sub] using d

structure Emits (b : Pilot p) (c : p.S.Clause) (i : p.choir.Voice) (m : ℤ) : Prop where
  ax : p.S.ax c = m * (F i).freq
  shape : ∃ k, Price 0 k ∧ ∀ y, p.Bare (b.atSky y) → Small p (b.atSky y) →
    p.here (b.atSky y) (.ink c) →
    (F i).Inner p.t.chance (p.t.slot y.1 y.2) ∧
      KC.wave (p.sound (.ink c) (b.atSky y)) =
        KC.phase (m * (F i).phase p.t.chance 0 (p.starPt (b.atSky y))) *
        KC.wave (k*(b.atSky y).ξ + p.tail c (b.atSky y))

theorem lights {d} (s : Small p (b@ x)) (l : p.here (b@ x) (.ink c))
    (a : Fan.Small (p.S.key c) d) :
    ∃ i m, m.natAbs ≤ d ∧ Emits b c i m := by
  have depth : p.starPt (b@ x) 2 ≤ 0.1*p.S.depth := by
    rw [starPt_x]
    unfold Small at s
    have l' : 2*p.t.db < p.t.ω*0.270 := by xpay p.t.y.pos []
    have pos : 0 < p.S.depth := h.ready.ruling.depth_pos
    have cost : ExactPrice (2*p.t.db) p.S.depth := h.ready.ruling.depth_exact
    zprice +sign [s, pos, cost, l']
  obtain ⟨_, _, _, j⟩ := h.ready.out.exit (here_ink.mp l) depth
  obtain ⟨i, m, k, n, u, r, v⟩ := h.ready.out.voice j
  refine ⟨i, m, ?_, r, k, u, fun y t sm w => ?_⟩
  · rcases n with rfl|rfl <;> simpa using j.1.bound a
  obtain ⟨f, g⟩ := v (ints.mp t.2 0) (ints.mp t.2 1)
    (by rw [starPt_x]; exact Price.mono sm (by xpay p.t.y.pos []))
    (here_ink.mp w)
  refine ⟨inner h b f, ?_⟩
  rw [sound_eq, KC.wave_add, KC.wave_add, ← mul_assoc]
  exact congrArg (· * _) g

public theorem freq (i m) : IntK ((m : ℤ) * (F i).freq : K) :=
  (IntK.intCast _).mul (by
    have v := ((external h).valid i).freq_int.mul h.valid.mz_int
    rw [div_mul_cancel₀ _ h.valid.mz_pos.ne'] at v
    exact v)

public theorem nz (i) (m0 : m ≠ 0) : (m : K) * (F i).freq ≠ 0 :=
  mul_ne_zero (by exact_mod_cast m0) ((external h).valid i).freq_pos.ne'

public theorem unique {i j} {n m : ℤ} (a : n.natAbs ≤ p.t.m.v 241.5)
    (b : m.natAbs ≤ p.t.m.v 241.5) (u : n ≠ 0) (e : n * (F i).freq = m * (F j).freq) :
    i=j ∧ n=m := by
  obtain rfl := (external h).unique a b u e
  exact ⟨rfl, by exact_mod_cast mul_right_cancel₀ ((external h).valid i).freq_pos.ne' e⟩

variable {A f} (t : p.Shine A f)

omit h [Request] [Design] [Forecast] in
theorem addition (a : Sky) (z : K) :
    a + Pi.single 1 z = ![a 0, z+a 1, a 2] := by
  funext i; fin_cases i <;> simp [add_comm]

variable [FourierTheory]
include t

theorem axial_eq (u : p.Bare (b@ x)) {j} (i : IntK j) :
    axial f j (x.1, p.t.b.pocketChart x.2) =
      KC.phase (j*x.1 1) * p.hue f j (b@ x) := by
  rw [hue, ← coeff_shift (t.regular u) _ i]
  simp only [Card.coeff, axial, addition, one, chart h b u]
  rfl

variable {d : ℕ} (bound : ∀ c, Stage.Letter.ink c ∈ A → Fan.Small (p.S.key c) d)

include bound in
public theorem spectrum {u a k} (s : u ∈ p.t.box) (i : IntK k) (nz : k ≠ 0)
    (z : axial f k (a, p.t.b.pocketChart u) ≠ 0) :
    ∃ j, (F j).Inner p.t.chance (p.t.slot a u) ∧
      ∃ m : ℤ, m.natAbs ≤ d ∧ k = m * (F j).freq := by
  obtain ⟨b, v⟩ := pick h (x := (a, u)) (shelf h s.1)
  have r := bare h b (x := (a, u)) (shelf h s.1)
  rw [axial_eq h b t r i] at z
  obtain ⟨a, g, e, l⟩ := v.allowed (t.allowed r i (right_ne_zero_of_mul z))
  cases a with
  | zero => exact (nz e.symm).elim
  | ink c =>
    obtain ⟨j, m, d, k⟩ := lights h b (launch b s) l (bound c g)
    obtain ⟨_, _, w⟩ := k.shape
    exact ⟨j, (w _ r (launch b s) l).1, m, d, e.symm.trans k.ax⟩

variable [ArcTheory] [ElemTheory]

omit [FourierTheory] in
theorem readings (s : x.2 ∈ p.t.box) {a} (l : p.here (b@ x) a) :
    Hol (fun y => KC.wave (-p.sound a (b@ y)) * p.hue f a.ax (b@ y)) (slab p x) := by
  have z := bare h b (shelf h s.1)
  exact (t.clear z l).comp (sky_hol h b s)
    (fun _ d => let r := (slab_visit h b s d).1; ⟨r.cone h z.1, r.bare h z⟩)

theorem empty (s : x.2 ∈ p.t.box) :
    Hol (fun z => axial f 0 (z.1, p.t.b.pocketChart z.2)) (slab p x) := by
  obtain ⟨b, -⟩ := pick h (shelf h s.1)
  exact (readings h b t s (a := 0) trivial).congr fun _ d => by
    rw [axial_eq h b t ((slab_visit h b s d).1.bare h (bare h b (shelf h s.1))) IntK.zero]
    simp

theorem lit (s : x.2 ∈ p.t.box) (l : p.here (b@ x) (.ink c)) (r : Emits b c i m) :
    Hol (p.t.chance.envelope f (F i) m) (slab p x) := by
  obtain ⟨k, price, v⟩ := r.shape
  have z := bare h b (shelf h s.1)
  have hl : Hol (fun n => KC.wave (k*n.ξ + p.tail c n)) {n | p.Visit (b@ x) n} := by
    refine wave_hol ((((Hol.const _).mul (Hol.id.fst.apply 0)).add
      (h.hol_tail z.1 l)).mono (fun _ (d : p.Visit _ _) => d.cone h z.1))
      (c := k*(b@ x).ξ + p.tail c (b@ x)) ?_
    intro _ (d : p.Visit _ _)
    rw [add_sub_add_comm, ← mul_sub]
    have x := high_pi_iff.mp (d.clocks h z.1) 0
    exact Price.add (by simpa using price.mul (x.price.mono (show 0 ≤ _ by xpay p.t.y.pos [])))
      (d.tail h z.1 l).price
  refine ((hl.comp (sky_hol h b s) (fun _ d => (slab_visit h b s d).1)).mul
    (readings h b t s l)).congr ?_
  intro y d
  have ⟨g, a⟩ := slab_visit h b s d
  have e := (v y (g.bare h z) a (h.here_move z.1 l (g.cone h z.1))).2
  dsimp only
  rw [Chance.envelope, phase_eq h b, axial_eq h b t (g.bare h z) (freq h _ _),
    ← mul_assoc, ← mul_assoc (KC.phase _) _ (p.hue ..), ← KC.phase_add, mul_add (m : K), ← mul_assoc
      (m : K) (F i).freq, neg_add, add_assoc, neg_add_cancel, add_zero,
      Stage.Letter.ax_ink, r.ax]
  congr 1
  rw [KC.wave_neg, e, KC.phase_neg]
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (KC.wave_ne_zero _), one_mul]

include bound in
theorem stripped (cap : d ≤ p.t.m.v 241.5) (v : m.natAbs ≤ p.t.m.v 241.5)
    (s : x.2 ∈ p.t.box) (i) :
    Hol (p.t.chance.envelope f (F i) m) (slab p x) := by
  by_cases w : m=0
  · subst m; exact (empty h t s).congr fun _ _ => by simp [Chance.envelope]
  let j := (m : K) * (F i).freq
  obtain ⟨b, r⟩ := pick h (shelf h s.1)
  have z := bare h b (shelf h s.1)
  by_cases y : ∃ a ∈ A, a.ax = j ∧ p.here (b.atSky x) a
  · obtain ⟨a, g, e, l⟩ := y
    cases a with
    | zero => exact (nz h i w e.symm).elim
    | ink c =>
      obtain ⟨_, _, k, u⟩ := lights h b (launch b s) l (bound c g)
      obtain ⟨rfl, rfl⟩ := unique h v (k.trans cap) w (e.symm.trans u.ax)
      exact lit h b t s l u
  · push Not at y
    refine (Hol.const 0).congr fun n d => ?_
    have k := (slab_visit h b s d).1
    have f := freq h i m
    rw [Chance.envelope, axial_eq h b t (k.bare h z) f,
      t.black h z.1 r f y (k.bare h z) (k.cone h z.1), mul_zero, mul_zero]

theorem back : p.t.Back f := by
  intro u w a
  obtain ⟨b, r⟩ := pick h (x := (a, u)) (shelf h w)
  have z := bare h b (x := (a, u)) (shelf h w)
  let n := b.atSky (a, u)
  let V (v : K) : Spot := (n.1, ![n.τ, n.v + v], n.q)
  let D := disc p.t.η (0 : K)
  have H : Hol V D :=
    (Hol.const _).pair ((hol_pi_iff.mpr (by
      intro i; fin_cases i; exact .const _; exact (.add (.const _) .id))).pair (.const _))
  have mem (v) (k : v ∈ D) : V v ∈ p.cone n := by
    refine ⟨(boxAt_self (r := 0) (n := n)).1, fun i => ?_, (boxAt_self (n := n)).2.2⟩
    fin_cases i
    · exact mem_disc_self
    · change High (time p.t.y) (n.v + v - n.v)
      simpa using High.mono k (show time p.t.y ≤ _ by xpay p.t.y.pos [])
  have bareV (v) : p.Bare (V v) := z
  refine ((Card.hol_iff_coeff (fun v (_ : v ∈ D) => t.regular (bareV v))).mpr ?_ (a 1)).congr ?_
  · intro j i
    change Hol (fun v => p.hue f j (V v)) _
    by_cases y : ∃ a ∈ A, a.ax = j ∧ p.here n a
    · obtain ⟨a, _, rfl, l⟩ := y
      exact ((Hol.const (KC.wave (p.sound a n))).mul ((t.clear z l).comp H
        (fun _ k => ⟨mem _ k, bareV _⟩))).congr fun v _ => by
          dsimp only
          rw [show p.sound a (V v) = p.sound a n from rfl, ← mul_assoc, ← KC.wave_add]
          simp
    · push Not at y
      exact (Hol.const 0).congr (fun _ k => (t.black h z.1 r i y (bareV _) (mem _ k)).symm)
  · intro v _
    change f (![a 0, a 1, a 2 + v], p.t.b.pocketChart n.q) = _
    beta_reduce
    rw [chart h b z, show a + Pi.single 2 v = ![a 0, a 1, a 2+v] by
      funext i; fin_cases i <;> simp]

include bound

public theorem ingress (cap : d ≤ p.t.m.v 241.5) :
    p.choir.Ingress p.t.chance d f where
  back := back h t
  period s _ k r a := by
    rw [add_comm]
    exact t.beat (shelf h s.1) ⟨by rw [mul_div_assoc]; exact h.valid.mz_int.mul k, r⟩ a
  spectrum := spectrum h t bound
  empty s a := empty h t (x := (a, _)) s
  stripped k u s a i := stripped h t bound cap k (x := (a, u)) s i

end Return

public theorem OK.stubs_ingress [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
    [HullTheory] (h : p.OK) {d F} (g : d.size ≤ stock p.t.chance) (u : p.stubs d F) :
    p.choir.Ingress p.t.chance (d.size*toll p.t.chance) (F ()) :=
  Return.ingress h (h.stubs_read u) (fun _ m => m.2)
    ((Nat.mul_le_mul_right _ g).trans (by eprice []))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
