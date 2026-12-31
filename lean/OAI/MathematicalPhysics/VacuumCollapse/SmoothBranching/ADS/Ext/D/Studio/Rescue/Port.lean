module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Extra

/-!
# Port of an era rescue

This is the qualitative argument for what we can preserve using the
physical dictionary at one pen. Cf. ADS breact and its glider/outlet
and disk applications in D. Here with the actual aperture geometry.
In particular:

* From a class of fields (tape `P`) on spacetime, get a ledger class
  `Q` on the posed zone.
* Preserve `Q` by operations of `Dict.Mint.Sleeve.Terrain`;
  in particular a hinge primitive (at pose level) by realizing a
  switched ruling integral (at tape level).
* `Q` (with a support guard) licenses actual issue to the pen,
  with tape guarantee.
* At the end: columns of a rescue (tensor operations).

This is for a non-tiled rescue pen of a studio. The hinge primitive
and other operations won't even use up the ledger budget here.
Importantly we are working jointly over all cases including spectators,
whether needed e.g. to guarantee a width of the tape fields jointly or to
maintain strict compatibilities (such as hard labels).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc DSL Hull Stave SlotAperture Rotate Dict.Mint Filter

variable [Zoom]

/-- A pen of a studio for rescue: geometry in all cases. We're on the
fixed wing `e`. A case is a seat (scenario and spectator). The goal
is to preserve a tape class `P`, and synchronization across certain
pairs of cases. `A` is a coefficient class with which we will have
geometry credentials. The width charges are `width` on spacetime
and `budget` in the ledger. -/
structure Port (s : Pen.Staff) (β ρ : Type) where
  snap : Seat β ρ → Pen.Snap s K
  gear : Gear
  e : Bool
  α : K
  band : ℝ
  probe : ℝ
  P : Strip β ρ → Prop
  A : Strip β ρ → Prop
  width : ℝ
  budget : ℝ
  pair : Seat β ρ → Seat β ρ → Iso → Prop
  pin : K4 → K

variable {s : Pen.Staff} {β ρ : Type}

/-- Spacetime field valued in `R`. -/
abbrev Family (β ρ : Type) (R : Type) := Seat β ρ → K4 → R

/-- View a family on joint variables. -/
abbrev joint {R : Type} (F : Family β ρ R) (n : β) (z : Perch ρ) :=
  F (n,z.1) z.2

namespace Port
variable (p : Port s β ρ)
local notation "ι" => Seat β ρ

def wing (i : ι) : Wing K := (p.snap i).stave.wing p.e

abbrev nom (i) := (p.snap i).nom

def palette : Palette β ρ := Rim.palette (Function.curry p.wing) p.band

def pos (i : ι) (a : Coord K) : K4 := (p.wing i).chart.pos a

def sleeve : Sleeve s ι where
  gear _ := p.gear
  snap := p.snap
  e _ := p.e
  shade r := Glow (p.wing r.i) r.l
  gloss r t := p.pin (p.pos r.i (r.l, t))
  waste _ _ := 0

/-- A world coefficient acts on the tape class. -/
def Buys (m : Strip β ρ) : Prop := ∀ ⦃F⦄, p.P F → p.P (m * F)

/-- Requirements for the port. -/
structure Ready : Prop where
  plain : p.gear.tiled = false
  rich (i) : (p.wing i).Rich p.gear (p.nom i)
  alpha (i) : (p.snap i).mill.α = p.α
  alpha_ne : p.α ≠ 0
  quality : p.palette.Quality p.gear.b p.gear.b p.gear.cost
  stock : Wing.Stocked p.A p.gear (Function.curry p.nom) (Function.curry p.wing)
  volume : p.A (fun n z => ((Stave.volume (p.nom (n, z.1) z.2))⁻¹ : K))
  basis : BasisSet p.A
  probe : p.gear.cost ≤ p.probe
  installed : p.palette.Installed p.probe p.A

  stable : Stable p.P
  dx {F} : p.P F → ∀ i, p.P (Strip.dx i F)
  mul {m} : p.A m → p.Buys m
  act {F} : p.P F → ∀ m : Move, m.Legal p.band → p.P (p.palette.act m F)
  wide (F : Family β ρ KC) : p.P (joint F) → ∀ i, UniformZ p.width (F i)
  width : p.gear.b ≤ p.width
  budget : p.width + p.gear.b ≤ p.budget

  wing {i j φ} : p.pair i j φ →
    WingMatch p.gear.pitch p.gear.ratio Set.univ Set.univ φ false (p.wing i) (p.wing j)
  nom {i j φ} : p.pair i j φ → NomMatch φ Set.univ (p.nom i) (p.nom j)

  pin : UniformZ p.width p.pin
  range (x) : p.pin x ∈ Set.Icc 0 1
  sync {i j φ} : p.pair i j φ → ∀ x, p.pin (φ.pos x) = p.pin x
  shape {χ : K → KC} : UniformZ 0 χ → p.Buys (fun _ z => χ (p.pin z.2))
  trail (i a) : Zone (p.wing i) a →
    0.39 ≤ (p.wing i).canvas a → 0.39 ≤ p.pin (p.pos i a) →
      ∀ t, Trail (p.wing i) a t → p.pin (p.pos i a) ≤ p.pin (p.pos i (a.1,t))

/-! ## The ledger class -/

abbrev V (r : Ray ι) (t : K) := Zone (p.wing r.i) (r.l,t)

/-- Agreement condition on a world field and a pose field. -/
def Fits {R : Type} (F : Family β ρ R) (f : View ι R) : Prop :=
  ∀ ⦃r t⦄, p.V r t → F r.i (p.pos r.i (r.l,t)) = f r t

def Quiet {R : Type} [Zero R] (F : Family β ρ R) : Prop :=
  ∀ ⦃i a⦄, Buffer (p.wing i) a → F i (p.pos i a) = 0

/-- A pose field represented on the tape. No constraint off the zone.
A representative is required silent even at low canvas on buffer launches
(through canvas threshold of the zone), not necessarily anywhere else.
This will permit differentiation (no loss of width), as well as, eventually,
issuing zero-extended programs without destroying the tape property.
-/
def Ad (f : View ι) : Prop :=
  ∃ F, p.P (joint F) ∧ p.Fits F f ∧ p.Quiet F

/-- Pose synchronization. To track it in calculations, match on pairs
given by bridges of the rotation data. We can recover a stronger property
(equal values whenever positions matched) when represented on tape. -/
structure Bridge (φ : Iso) (r r' : Ray ι) (t : K) : Prop where
  pair : p.pair r.i r'.i φ
  left : p.V r t
  offset : r'.z = r.z
  bridge : BridgePair p.gear.pitch p.gear.ratio Set.univ φ false
    (p.wing r.i) (p.wing r'.i) r.z (r.l,t) (r'.l,t)

def Sync {R : Type} (f : View ι R) : Prop :=
  ∀ ⦃φ r r' t⦄, p.Bridge φ r r' t → f r' t = f r t

def Q (f : View ι) : Prop := p.Ad f ∧ p.Sync f

variable {p} {i j : Seat β ρ} {φ : Iso} {r r' : Ray (Seat β ρ)} {t : K} {f g : View (Seat β ρ)}

theorem Bridge.pos (h : p.Bridge φ r r' t) :
    p.pos r'.i (r'.l,t) = φ.pos (p.pos r.i (r.l,t)) := h.bridge.here.patch.pos

theorem Bridge.right (h : p.Bridge φ r r' t) : p.V r' t :=
  (Zone.transfer h.bridge.here.patch).mpr h.left

theorem Ad.congr (hf : p.Ad f) (e : ∀ ⦃r t⦄, p.V r t → f r t = g r t) :
    p.Ad g :=
  let ⟨_,h,k,q⟩ := hf
  ⟨_, h, fun _ _ v => (k v).trans (e v), q⟩

theorem Q.congr (hf : p.Q f) (e : ∀ ⦃r t⦄, p.V r t → f r t = g r t) :
    p.Q g :=
  ⟨hf.1.congr e, fun _ _ _ _ b => by rw [← e b.left, ← e b.right, hf.2 b]⟩

namespace Ready
variable (h : p.Ready)
include h

/-! ### Pairing -/

theorem forward (pair : p.pair r.i j φ) (v : p.V r t) :
    ∃ l, p.Bridge φ r ⟨j,r.z,l⟩ t := by
  obtain ⟨⟨l,s⟩,b⟩ := (h.wing pair).left (Set.mem_univ r.z) v.flash (Set.mem_univ _)
  have e : s = t := b.here.patch.ruling
  subst s
  exact ⟨l, pair, v, rfl, b⟩

theorem sync_world {R : Type} {F : Family β ρ R} {f : View ι R}
    (fit : p.Fits F f) (sync : p.Sync f) (pair : p.pair i j φ)
    {x} (v : Here (p.wing i) x) :
    F j (φ.pos x) = F i x := by
  obtain ⟨⟨l,t⟩,v,rfl⟩ := v
  obtain ⟨m,b⟩ := h.forward (r := ⟨i,0,l⟩) pair v
  have e := sync b
  rw [← fit b.left, ← fit b.right, b.pos] at e
  exact e

theorem here_iff (pair : p.pair i j φ) {x} :
    Here (p.wing j) (φ.pos x) ↔ Here (p.wing i) x := by
  constructor
  · rintro ⟨a,va,e⟩
    obtain ⟨b,k⟩ := (h.wing pair).right (Set.mem_univ 0) va.flash (Set.mem_univ _)
    refine ⟨b, (Zone.transfer k.here.patch).mp va, ?_⟩
    rw [k.here.patch.pos] at e
    simpa only [Iso.pos_symm_pos] using congrArg φ.symm.pos e
  · rintro ⟨⟨l,t⟩,v,rfl⟩
    obtain ⟨m,b⟩ := h.forward (r := ⟨i,0,l⟩) pair v
    exact ⟨_, b.right, b.pos.symm⟩

/-! ### Ledger arithmetic -/

theorem zero : p.Ad 0 :=
  ⟨0, h.stable.zero, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem add (hf : p.Ad f) (hg : p.Ad g) : p.Ad (f + g) := by
  obtain ⟨F,hF,ef,qf⟩ := hf
  obtain ⟨G,hG,eg,qg⟩ := hg
  refine ⟨F+G, h.stable.add hF hG, fun _ _ v => congrArg₂ (· + ·) (ef v) (eg v), ?_⟩
  intro _ _ b; rw [Pi.add_apply, Pi.add_apply, qf b, qg b, add_zero]

theorem sum {α : Type} (S : Finset α) {f : α → View ι}
    (hf : ∀ i ∈ S, p.Ad (f i)) : p.Ad (∑ i ∈ S, f i) :=
  Finset.sum_induction f p.Ad (fun _ _ => h.add) h.zero hf

theorem smul (z : KC) (hf : p.Ad f) : p.Ad (z • f) := by
  obtain ⟨F,hF,ef,qf⟩ := hf
  refine ⟨z • F, h.stable.smul z hF, fun _ _ v => congrArg (z • ·) (ef v), ?_⟩
  intro _ _ b; rw [Pi.smul_apply, Pi.smul_apply, qf b, smul_zero]

/-! ### Multipliers

Often track two criteria on a multiplier: it acts on admitted fields,
and it is synchronous on bridges. (For tensorial factors we want to
track admission individually but synchrony only after contraction.)
-/

theorem acts_const (z : KC) : Acts p.Ad (fun _ _ => z) :=
  fun _ => h.smul z

omit h in
theorem acts_congr (k : Acts p.Ad f)
    (e : ∀ ⦃r t⦄, p.V r t → f r t = g r t) :
    Acts p.Ad g :=
  fun _ hx => (k hx).congr fun _ _ v => congrArg (· * _) (e v)

theorem acts_sum {α : Type} (S : Finset α) {f : α → View ι}
    (hf : ∀ i ∈ S, Acts p.Ad (f i)) : Acts p.Ad (∑ i ∈ S, f i) := by
  intro x hx
  rw [Finset.sum_mul]
  exact h.sum S fun i hi => hf i hi hx

omit h in
private theorem acts_buys {m : Strip β ρ}
    (buys : p.Buys m)
    (e : ∀ ⦃r t⦄, p.V r t → f r t = m r.i.1 (r.i.2, p.pos r.i (r.l,t))) :
    Acts p.Ad f := by
  rintro x ⟨F,hF,ef,qf⟩
  exact ⟨(fun i y => m i.1 (i.2,y) * F i y), buys hF,
    fun _ _ v => congrArg₂ (· * ·) (e v).symm (ef v),
    fun _ _ b => by dsimp only; rw [qf b, mul_zero]⟩

theorem acts_allows [ChartTheory] {m}
    (allow : p.palette.Allows p.A m)
    (e : ∀ ⦃r t⦄, p.V r t → f r t = m r.i.1 (r.i.2,r.l,t)) :
    Acts p.Ad f :=
  let ⟨_,k,eq⟩ := allow 0
  acts_buys (h.mul k) fun _ _ v =>
    (e v).trans (eq _ _ _ (ne_zero_of_eq_one (v.flare (h.rich _))))

omit h in
private theorem acts_Q (k : Acts p.Ad f) (s : p.Sync f) : Acts p.Q f :=
  fun _ hx => ⟨k hx.1, fun _ _ _ _ b => congrArg₂ (· * ·) (s b) (hx.2 b)⟩

/-! ### Geometry multipliers -/

theorem hit (r : Ray ι) (t) : p.sleeve.hit r t = p.pos r.i (r.l,t) :=
  plain_hit ((h.rich _).plain h.plain) ..

theorem posed (v : p.V r t) :
    (p.wing r.i).Posed p.gear (p.nom r.i) r.z (r.l,t) :=
  (h.rich _).posed (by simp [Gear.band, h.plain]) (v.lit (h.rich _))

private theorem portal : (0:K) ∈ p.gear.portal := by simp [Gear.portal, h.plain]

private theorem γ (r : Ray ι) (t) :
    p.sleeve.γ r t = (p.wing r.i).screen (p.nom r.i) 0 0 (r.l,t) :=
  plain_screen ((h.rich _).plain h.plain) ..

theorem sync_γ [ArcTheory] : p.Sync p.sleeve.γ := by
  intro _ _ _ _ b
  rw [h.γ, h.γ]
  exact b.bridge.here.screen (h.rich _).smooth (h.nom b.pair) 0 (Set.mem_univ _)

theorem acts_volume :
    Acts p.Ad (fun r t => ((Stave.volume (p.nom r.i (p.pos r.i (r.l,t))))⁻¹ : K)) :=
  acts_buys (h.mul h.volume) fun _ _ _ => rfl

theorem acts_area [ChartTheory] : Acts p.Ad (fun r t => p.sleeve.area r t) :=
  h.acts_allows (h.stock.pose h.portal).area fun _ _ _ => by
    rw [Sleeve.area, h.γ]; rfl

/-! ### Sleeve widths -/

theorem enough : p.gear.b ≤ p.budget :=
  (le_add_of_nonneg_left (h.quality.nonneg.trans h.width)).trans h.budget

variable [ArcTheory]

theorem shade : p.sleeve.ShadeSound p.budget where
  shine v := le_trans (by norm_num) (Glow.high v)
  band _ := by change _ ∈ p.gear.band _ _; simp [Gear.band, h.plain]
  near v _ high := Glow.near (h.rich _) v (high.mono h.enough)
  deck v mate := Glow.deck v ((h.rich _).twins mate).shine.symm
  shift v _ := v

variable [Finite ρ] [ChartTheory]

private theorem wide_of_fits {R S : Type} [Arcs R] [Reps R S] {f : View ι R} {F}
    (fit : p.Fits F f) (wide : ∀ i, UniformZ p.width (F i)) :
    p.sleeve.Wide p.budget f where
  lifts i := by
    have pos : Lifts (fun z : K × Coord K => p.pos i z.2) :=
      (h.rich i).smooth.chart_pos.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)
    exact (((wide i).lifts.comp pos (Set.mapsTo_univ ..)).mono (Set.subset_univ _)).congr
      fun _ hz => fit hz
  hol {i z} v := by
    change Zone (p.wing i) z.2 at v
    have pos : Hol (fun z' => p.pos i z'.2) (disc p.budget z) :=
      ((h.rich i).smooth.chart_pos.hol z.2).comp Hol.id.snd fun _ h' => h'.snd.mono h.enough
    refine (((wide i).hol (p.pos i z.2)).comp pos ?_).congr
      fun x h' => @fit ⟨i,x.1,x.2.1⟩ x.2.2 (Zone.near (h.rich _) v (h'.snd.mono h.enough))
    intro z' h'
    have t : (i.2,z'.2) ∈ disc (p.width+p.gear.b) (i.2,z.2) := by
      rw [disc_prod]; exact ⟨by simp, h'.snd.mono h.budget⟩
    exact ((h.quality.vision.chart i.1).maps_embark h.width
      ⟨0, ne_zero_of_eq_one (v.flare (h.rich i))⟩ t).snd

theorem decor : p.sleeve.Decor p.budget where
  gloss _ := h.range _
  waste _ := ⟨le_rfl, zero_le_one⟩
  gloss_wide := h.wide_of_fits (F := fun _ => p.pin) (fun _ _ _ => rfl) fun _ => h.pin
  waste_wide := ⟨fun _ => .const _, fun _ => .const _⟩
  trail {c r y _} _ apr tr := by
    obtain ⟨v,s,t⟩ := apr
    have hc : 0.39 ≤ c := le_trans (by norm_num) ‹0.4 ≤ c›
    exact t.trans (h.trail r.i (r.l,y) ⟨v, .of_le (le_trans (by norm_num) (hc.trans s))⟩
      (hc.trans s) (hc.trans t) _ tr)

/-! ### Ruling differentiation -/

omit [Finite ρ] in
private theorem pull_dot {F : Family β ρ KC} (hf : p.P (joint F)) :
    ∃ G, p.P (joint G) ∧
      ∀ i a, Rim.Awake (p.wing i) a →
        G i (p.pos i a) = difZ (fun t => F i (p.pos i (a.1,t))) a.2 1 := by
  choose m hm em using fun k => h.installed.jac (0,1) k 0
  let D := ∑ k, m k * Strip.dx k (joint F)
  have hD : p.P D := h.stable.sum fun k _ => h.mul (hm k) (h.dx hf k)
  refine ⟨(fun i x => D i.1 (i.2,x)), hD, ?_⟩
  intro i a ha
  let v := difZ (p.pos i) a (0,1)
  have x : HasDifZ (fun t => (a.1,t)) a.2 1 (0,1) := (HasDifZ.const _).pair .id
  have y : HasDifZ (fun t => p.pos i (a.1,t)) a.2 1 v :=
    x.comp ⟨_, (h.rich i).smooth.chart_pos.hol a⟩
  have w : HolAt (F i) (p.pos i a) := ⟨_, (h.wide F hf i).hol _⟩
  rw [(y.comp w).difZ]
  change D i.1 _ = w.difZLinear v
  have decomp : ∑ k, v k • Pi.single k (1:K) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp, map_sum]
  simp only [D, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have fl : flare 0 ((p.wing i).chart.light a) = 1 :=
    flare_one (by rw [ha.light (h.rich i).aperture]; norm_num)
  have coeff : (v k : KC) = m k i.1 (i.2,p.pos i a) :=
    em k i.1 i.2 a (ne_zero_of_eq_one fl)
  rw [map_smul, KC.smul_def, coeff]
  rfl

omit [Finite ρ] in
private theorem dot (hf : p.Q f) : p.Q (Dict.Mint.dot f) := by
  obtain ⟨⟨F,hF,fit,q⟩,sync⟩ := hf
  obtain ⟨G,hG,eq⟩ := h.pull_dot hF
  have small (x : K) (w) :
      ∀ᶠ u : K in nhdsZ 0, High w (x + u • 1 - x) :=
    (limZ_line x 1).high w
  have shift (l : Launch K) {x y : K} (high : High p.gear.b (x - y)) :
      High p.gear.b ((l,x) - (l,y)) :=
    high_prod_iff.mpr ⟨by simp, high⟩
  have rep : p.Fits G (Dict.Mint.dot f) := by
    intro r t v
    rw [eq _ _ v.awake]
    exact difZ_congr_line ((small t p.gear.b).mono fun u hu =>
      fit (v.near (h.rich _) (shift _ hu)))
  refine ⟨⟨G,hG,rep,?_⟩,?_⟩
  · intro i a b
    rw [eq _ _ b.awake, ← difZ_const 0 a.2 1]
    exact difZ_congr_line ((small a.2 p.gear.b).mono fun _ high =>
      q (b.near (h.rich _) (shift _ high)))
  · intro φ r r' t b
    rw [← rep b.left, ← rep b.right, eq _ _ b.left.awake, eq _ _ b.right.awake]
    refine difZ_congr_line ((small t (max p.gear.b p.gear.pitch)).mono ?_)
    intro u hu
    have v := b.left.near (h.rich _) (shift _ (hu.mono (le_max_left ..)))
    have high : High p.gear.pitch ((0, t+u • 1-t) : Coord K) :=
      high_prod_iff.mpr ⟨.zero, hu.mono (le_max_right ..)⟩
    have e := (b.bridge.here.halo high).pos
    simp only [Prod.mk_add_mk, add_zero, add_sub_cancel] at e
    simpa only [pos, e] using h.sync_world fit sync b.pair v.here

/-! ### Terrain -/

omit [ArcTheory] in
private theorem access : p.palette.Access p.A :=
  ChartTheory.access h.quality h.basis h.installed

omit [Finite ρ] [ChartTheory] in
private theorem slope (b : p.Bridge φ r r' t) :
    p.sleeve.stretch r' t = p.sleeve.stretch r t ∧ p.sleeve.g' r' t = p.sleeve.g' r t :=
  paired_warp (h.rich _) (h.rich _) (b.left.lit (h.rich _)) (b.right.lit (h.rich _)) b.bridge.here

variable [ElemTheory]

omit h [ArcTheory] [Finite ρ] [ChartTheory] in
theorem even_ramp {x y : K} (gap : Low 0 (y-x)) :
    UniformZ 0 (fun t => (ramp x y t : KC)) :=
  let z := uniform_ramp gap
  ⟨z.lifts.ofK, fun t => (z.hol t).linear (Algebra.linearMap K KC)⟩

omit h [ArcTheory] [Finite ρ] [ChartTheory] in
private theorem ramp_real {x y : ℝ} (gap : x < y) :
    UniformZ 0 (fun t => (ramp (K.real x) (K.real y) t : KC)) :=
  even_ramp (by rw [← map_sub]; exact (ExactPrice.real (sub_pos.mpr gap).ne').low)

theorem terrain [SepTheory] : p.sleeve.Terrain p.budget p.Q where
  wide := fun ⟨⟨F,hF,fit,_⟩,_⟩ => h.wide_of_fits fit (h.wide F hF)
  congr := Q.congr
  zero := ⟨h.zero, fun _ _ _ _ _ => rfl⟩
  add x y := ⟨h.add x.1 y.1, fun _ _ _ _ b => congrArg₂ (· + ·) (x.2 b) (y.2 b)⟩
  smul z x := ⟨h.smul z x.1, fun _ _ _ _ b => congrArg (z • ·) (x.2 b)⟩
  dot := h.dot

  γ i j := by
    refine acts_Q (h.acts_allows ((h.stock.pose h.portal).screen i j) ?_) ?_
    · intro _ _ _; rw [h.γ]; rfl
    · intro _ _ _ _ b; simp only [h.sync_γ b]
  G i j := by
    refine acts_Q (h.acts_allows ((h.stock.pose h.portal).screen_inv i j) ?_) ?_
    · intro _ _ _; rw [Sleeve.G, h.γ]; rfl
    · intro _ _ _ _ b; simp only [Sleeve.G, h.sync_γ b]
  area := by
    refine acts_Q h.acts_area ?_
    intro _ _ _ _ b; simp only [Sleeve.area, h.sync_γ b]
  area_inv := by
    refine acts_Q (h.acts_allows (h.stock.pose h.portal).area_inv ?_) ?_
    · intro _ _ _; rw [Sleeve.area, h.γ]; rfl
    · intro _ _ _ _ b; simp only [Sleeve.area, h.sync_γ b]
  quad := by
    refine acts_Q (h.acts_allows ((h.stock.pose h.portal).quad (Pi.single 0 1)) ?_) ?_
    · intro _ _ _; simp [Sleeve.G, h.γ]
    · intro _ _ _ _ b; simp only [Sleeve.G, h.sync_γ b]
  pol i j := by
    refine acts_Q (h.acts_allows ((h.stock.pose h.portal).pol i j) ?_) ?_
    · intro r t _; exact congrArg (fun z => (z i j : KC))
        (congrFun (((h.rich r.i).plain h.plain).pol r.z) _)
    · intro _ r r' t b
      change ((p.wing r'.i).pol r'.z (r'.l,t) i j : KC) = _
      rw [b.offset, b.bridge.here.patch.pol]; rfl
  w i j := by
    refine acts_Q (h.acts_allows ((h.stock.pose h.portal).w i j) ?_) ?_
    · intro r t _; exact congrArg (fun z => (z i j : KC))
        (congrFun (((h.rich r.i).plain h.plain).w r.z) _)
    · intro _ r r' t b
      change ((p.wing r'.i).w r'.z (r'.l,t) i j : KC) = _
      rw [b.offset, b.bridge.here.patch.w]; rfl

  stretch := acts_Q (h.acts_allows h.installed.stretch fun _ _ _ => rfl)
    (fun _ _ _ _ b => by rw [(h.slope b).1])
  g' := acts_Q (h.acts_allows h.installed.gSlope.val fun _ _ _ => rfl)
    (fun _ _ _ _ b => by rw [(h.slope b).2])
  inv_sqrt := acts_Q
    (h.acts_allows (h.installed.inv_sqrt h.quality h.basis h.probe) fun _ _ _ => rfl)
    (fun _ _ _ _ b => by rw [(h.slope b).2])

  canvas := by
    intro _ _ _ gap _
    refine acts_Q (h.acts_allows
      (h.access.shape le_rfl h.stock.canvas (ramp_real gap)) fun _ _ _ => rfl) ?_
    intro _ _ _ _ b
    exact congrArg (fun x => (ramp _ _ x : KC)) b.bridge.here.patch.canvas
  gloss := by
    intro _ _ _ gap _
    refine acts_Q (acts_buys (h.shape (ramp_real gap)) fun _ _ _ => rfl) ?_
    intro _ _ _ _ b
    simp only [sleeve, b.pos, h.sync b.pair]
  waste := fun x y _ _ _ => acts_Q (h.acts_const (ramp (K.real x) (K.real y) 0)) (fun _ _ _ _ _ => rfl)

end Ready

/-! ### Primitive -/

open ChirpPair

private def leg (p : Port s β ρ) (d : Side) (F : Family β ρ KC) : View (Seat β ρ) :=
  fun r t => Rim.leg d p.gear (p.wing r.i) (F r.i) (r.l,t)

namespace Ready

variable (h : p.Ready) {F : Family β ρ KC}
include h

theorem switch (v : p.sleeve.shade r) :
    ∃ a b, p.sleeve.Switch r a b :=
  let ⟨_,_,l,d,k,u⟩ := (h.rich _).aperture.switch
    (lt_of_lt_of_le (by norm_num) (Glow.high v))
  ⟨_,_,l,d,k,u⟩

theorem between (v : p.V r t) {a} (ca : p.sleeve.canvas r a = 1)
    {u} (hu : u ∈ Set.uIcc a t) : p.V r u := by
  have ap := (h.rich r.i).aperture
  have lt : (p.wing r.i).canvas (r.l,t) ≤ (p.wing r.i).canvas (r.l,a) :=
    (ap.canvas _).2.trans ca.ge
  refine ⟨v.1, v.2.trans_le ?_⟩
  rcases Set.mem_uIcc.mp hu with ⟨l,r⟩ | ⟨l,r⟩
  · exact (le_min lt le_rfl).trans (ap.between _ l r)
  · exact (le_min le_rfl lt).trans (ap.between _ l r)

variable [IntegrationTheory]

private theorem leg_price (d : Side)
    (hf : p.P (joint F)) (fit : p.Fits F f)
    (v : p.V r t) {a} (ca : p.sleeve.canvas r a = 1)
    (off : Rim.weight d (p.wing r.i) (r.l,a) = 0) :
    -p.leg d F r t =
      ∫ᶻ u in a..t, (Rim.weight d (p.wing r.i) (r.l,u) : KC) * f r u := by
  have lf := (h.wide F hf r.i).lifts
  rw [leg, Rim.leg_eq d (h.rich _) lf v.awake off,
    ← boxZ_symm_k ((Rim.payload_lifts d (h.rich _) lf _).mono (Set.subset_univ _))]
  refine integralZ_congr' (fun u hu => ?_)
  rw [boxZ_set_k] at hu
  rw [← fit (h.between v ca hu), Rim.payload, KC.smul_def]
  rfl

variable [ArcTheory] [HullTheory] [SepTheory] [ChartTheory] [Finite ρ]

private theorem leg_Q (d : Side) (hf : p.P (joint F)) (fit : p.Fits F f)
    (quiet : p.Quiet F) (sync : p.Sync f) :
    p.Q (p.leg d F) := by
  obtain ⟨Y,hY,eq⟩ := Rim.leg_field (g := Function.curry p.nom) d (fun _ _ => h.rich _)
    h.quality h.installed h.stock.hinge h.stable (fun k t => h.mul k t) h.act hf
  refine ⟨⟨(fun i x => Y i.1 (i.2,x)), hY,
    fun _ _ v => eq _ _ _ v.awake, ?_⟩, ?_⟩
  · intro i a b
    refine (eq _ _ _ b.awake).trans ?_
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro t ht
    rw [boxZ_set_k] at ht
    change Rim.weight d (p.wing i) (a.1,t) • F i (p.pos i (a.1,t)) = 0
    by_cases z : Rim.weight d (p.wing i) (a.1,t) = 0
    · rw [z, zero_smul]
    have tr := b.awake.trail_far d (h.rich _).aperture ht z
    rw [quiet (b.trail (h.rich _) tr), smul_zero]
  · intro φ r r' t b
    refine Rim.leg_pair d (h.rich _).aperture (h.rich _).aperture b.left.awake b.right.awake
      b.bridge (fun u tr _ pos => ?_)
    rw [pos]
    exact h.sync_world fit sync b.pair (b.left.trail (h.rich _) tr).here

theorem ledger [ElemTheory] (n : ℕ) : p.sleeve.Ledger p.budget n (fun _ => p.Q) where
  one _ := h.terrain
  mono _ _ := id
  primitive _ hf := by
    obtain ⟨⟨F,hF,fit,q⟩,sy⟩ := hf
    have both d := h.terrain.neg (h.leg_Q d hF fit q sy)
    refine ⟨_, h.terrain.add (both .minus) (both .plus), ?_⟩
    intro r t v
    obtain ⟨a,b,s⟩ := h.switch v.1
    refine ⟨a,b,s,?_⟩
    change -p.leg .minus F r t + -p.leg .plus F r t = _
    rw [h.leg_price .minus hF fit v s.left s.zero,
      h.leg_price .plus hF fit v s.right (sub_eq_zero.mpr s.one.symm)]
    simp only [Rim.weight, KC.ofK_sub, KC.ofK_one]
    rfl

end Ready

/-! ### Hard case

If all world amplitudes are supported through positions with binary
hinge, all ledger hinge means vanish. Indeed through a nonzero
amplitude the hinge is constant locally. -/

def Binary (p : Port s β ρ) : Prop :=
  ∀ {F}, p.P (joint F) → ∀ ⦃i a⦄, Zone (p.wing i) a → F i (p.pos i a) ≠ 0 →
    (p.wing i).hinge a = 0 ∨ (p.wing i).hinge a = 1

private theorem binary_eq {x y : K} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : High 0 (x-y)) : x = y := by
  have ne : ¬ High 0 (1 - (0:K)) := by
    rw [sub_zero]
    exact fun g => lt_irrefl _ (g.lt ExactPrice.one.low)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact (ne h.sub_symm).elim
  · exact (ne h).elim
  · rfl

namespace Ready

variable (h : p.Ready) [ArcTheory]
include h

private theorem hinge_zero (bin : p.Binary) {F} (hf : p.P (joint F))
    {a} (v : Zone (p.wing i) a) (nz : F i (p.pos i a) ≠ 0) :
    difZ (p.wing i).hinge a (0,1) = 0 := by
  have hp : HolAt (p.pos i) a := ⟨_, (h.rich i).smooth.chart_pos.hol _⟩
  have ht : HolAt (F i) (p.pos i a) := ⟨_, (h.wide F hf i).hol _⟩
  have hh : HolAt (p.wing i).hinge a := ⟨_, (h.rich i).smooth.hinge.hol _⟩
  have line := limZ_line a (0,1)
  obtain ⟨_,low⟩ := exists_low nz
  refine Eq.trans (difZ_congr_line ?_) (difZ_const ((p.wing i).hinge a) a (0,1))
  filter_upwards [line.high p.gear.b,
    ((line.cont hp.contAtZ).cont ht.contAtZ).eventually_low low,
    (line.cont hh.contAtZ).high 0] with t high lo small
  exact binary_eq (bin hf (v.near (h.rich i) high) lo.ne_zero) (bin hf v nz) small

theorem austere [IntegrationTheory] (bin : p.Binary) (n) :
    p.sleeve.Austere n (fun _ => p.Q) where
  waste _ := rfl
  avg {k f} _ hf := by
    obtain ⟨F,hF,fit,_⟩ := hf.1
    intro r v
    obtain ⟨a,b,s⟩ := h.switch v
    refine ⟨a,b,s,(integralZ_congr' ?_).trans (integralZ_zero _)⟩
    intro u hu
    rw [boxZ_set_k] at hu
    have rgt : p.V r b := ⟨v,.of_le (le_trans (by norm_num) s.right.ge)⟩
    have z := h.between rgt s.left hu
    by_cases nz : F r.i (p.pos r.i (r.l,u)) = 0
    · rw [← fit z, nz, mul_zero]
    have e : p.sleeve.hinge' r u = 0 := h.hinge_zero bin hF z nz
    rw [e, KC.ofK_zero, zero_mul]

end Ready

/-! ## Issuing from the port -/

def Local {R : Type} [Zero R] (p : Port s β ρ) (F : Family β ρ R) : Prop :=
  ∀ ⦃i x⦄, ¬ Here (p.wing i) x → F i x = 0

open scoped Classical in
/-- Zero-extended spacetime realization (for admissible fields the choice
of ray does not matter). -/
def emit (p : Port s β ρ) (f : View ι) : Family β ρ KC :=
  fun i x => if h : Here (p.wing i) x then f ⟨i,0,h.choose.1⟩ h.choose.2 else 0

theorem emit_zero : p.emit 0 = 0 := by funext i x; simp [emit]

theorem emit_add : p.emit (f + g) = p.emit f + p.emit g := by
  funext i x
  rw [Pi.add_apply, Pi.add_apply]
  unfold emit
  split
  · rfl
  · exact (add_zero _).symm

theorem emit_local : p.Local (p.emit f) :=
  fun _ _ hx => dite_eq_right hx

theorem Fits.emit {F} (fit : p.Fits F f) {x} (z : Here (p.wing i) x) :
    p.emit f i x = F i x := by
  obtain ⟨v,e⟩ := z.choose_spec
  rw [Port.emit, dite_eq_left z, ← fit v]
  exact congrArg _ e.symm

theorem Ad.emit (hf : p.Ad f) : p.Fits (p.emit f) f :=
  let ⟨_,_,fit,_⟩ := hf
  fun _ _ v => (fit.emit v.here).trans (fit v)

theorem emit_price {q} (paid : p.sleeve.Paid q f) : Price q (p.emit f) := by
  intro i x
  rw [emit]
  split
  · next z => exact paid z.choose_spec.1
  · exact Price.zero

namespace Ready
variable (h : p.Ready)
include h

theorem emit_sync (hf : p.Q f) (pair : p.pair i j φ) (x) :
    p.emit f j (φ.pos x) = p.emit f i x := by
  by_cases z : Here (p.wing i) x
  · exact h.sync_world hf.1.emit hf.2 pair z
  rw [emit_local z, emit_local ((h.here_iff pair).not.mpr z)]

/-- Cleanliness of a drive on pose space implies the corresponding
differential condition for the actual world signal. -/
theorem emit_clean [ArcTheory] (hf : p.Ad f)
    (clean : ∀ ⦃r t⦄, p.V r t → 0.4 ≤ p.sleeve.canvas r t → dot f r t = 0)
    {a} (ha : 0.4 ≤ (p.wing i).canvas a) :
    difZ (fun a' => p.emit f i (p.pos i a')) a (0,1) = 0 := by
  have line := limZ_line a (0,1)
  by_cases z : Here (p.wing i) (p.pos i a)
  · have light := (h.rich i).aperture.light (lt_of_lt_of_le (by norm_num) ha)
    have v := of_here (h.rich i) (light.symm ▸ one_pos) z
    obtain ⟨l,t⟩ := a
    refine Eq.trans ?_ (@clean ⟨i,0,l⟩ t v ha)
    refine difZ_congr_line ((line.high p.gear.b).mono ?_)
    intro u hi
    have vu := v.near (h.rich i) hi
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at vu ⊢
    exact hf.emit (r := ⟨i,0,l⟩) (t := t + u • 1) vu
  · have hp : HolAt (p.pos i) a := ⟨_, (h.rich i).smooth.chart_pos.hol _⟩
    have miss := (line.cont hp.contAtZ).tendsto.eventually (closed (h.rich i) z)
    exact Eq.trans (difZ_congr_line (miss.mono fun _ nz => emit_local nz)) (difZ_const 0 a (0,1))

/-! Finally, to issue a note while staying on tape we realize the zero
extension: apply actual cutoffs rise through the low-canvas region and the
buffer, using also the pad to get exact support. -/

private def trim (p : Port s β ρ) (i : ι) (a : Coord K) : KC :=
  flare 0 ((p.wing i).chart.light a) *
  (ramp 0.94 0.95 ((p.wing i).shine a.1) : KC) *
  (ramp 0.17 0.22 ((p.wing i).canvas a) : KC)

variable [ChartTheory]

private theorem trim_here (v : p.V r t) (high : 0.22 ≤ (p.wing r.i).canvas (r.l,t)) :
    trim p r.i (r.l,t) = 1 := by
  rw [trim, v.flare (h.rich _),
    ramp_eq_one (by norm_num) v.1.high, ramp_eq_one (by norm_num) high,
    KC.ofK_one, one_mul, one_mul]

omit h [ChartTheory] in
private theorem buffer_trim {a} (outside : ¬ Zone (p.wing i) a) (nz : trim p i a ≠ 0) :
    Buffer (p.wing i) a := by
  have rise {x lo hi : K} (nz : (ramp lo hi x : KC) ≠ 0) (lt : lo < hi) :
      ShadeLE lo x :=
    .of_le (lt_of_ramp (fun z => nz (by rw [z, KC.ofK_zero])) lt).le
  obtain ⟨l,ca⟩ := mul_ne_zero_iff.mp nz
  have zone := rise ca (by norm_num)
  exact ⟨fun g => outside ⟨g,zone⟩, rise (mul_ne_zero_iff.mp l).2 (by norm_num), zone⟩

private theorem realize {F} (fit : p.Fits F f) (q : p.Quiet F)
    (guard : ∀ ⦃r t⦄, p.V r t → p.sleeve.canvas r t < 0.22 → f r t = 0)
    {a} (light : 0 < (p.wing i).chart.light a) :
    trim p i a * F i (p.pos i a) = p.emit f i (p.pos i a) := by
  by_cases v : Zone (p.wing i) a
  · obtain ⟨l,t⟩ := a
    rw [fit.emit (x := p.pos i (l,t)) v.here]
    change p.V ⟨i,0,l⟩ t at v
    rcases lt_or_ge ((p.wing i).canvas (l,t)) 0.22 with low | high
    · have z : F i (p.pos i (l,t)) = 0 := (fit v).trans (guard v low)
      rw [z, mul_zero]
    · exact (congrArg (· * _) (h.trim_here v high)).trans (one_mul _)
  · rw [emit_local (x := p.pos i a) (mt (of_here (h.rich _) light) v)]
    by_cases z : trim p i a = 0
    · rw [z, zero_mul]
    rw [q (buffer_trim v z), mul_zero]

theorem release [Finite ρ] [ElemTheory] (hf : p.Ad f)
    (guard : ∀ ⦃r t⦄, p.V r t → p.sleeve.canvas r t < 0.22 → f r t = 0) :
    p.P (joint (p.emit f)) := by
  obtain ⟨F,hF,fit,q⟩ := hf
  obtain ⟨m,hm,em⟩ := h.access.shape le_rfl h.stock.shine
    (even_ramp (Bright.low (Bright.milli (x:=0.95-0.94) (by norm_num)))) 0
  obtain ⟨n,hn,en⟩ := h.access.shape le_rfl h.stock.canvas
    (even_ramp (Bright.low (Bright.milli (x:=0.22-0.17) (by norm_num)))) 0
  refine (congrArg p.P ?_).mp
    (h.mul (h.installed.pad 0) (h.mul hm (h.mul hn hF)))
  funext b ⟨u,x⟩
  let c := (p.wing (b,u)).chart
  have rich := h.rich (b,u)
  change flare 0 (c.pad x) * (m b (u,x) * (n b (u,x) * F (b,u) x)) =
    p.emit f (b,u) x
  by_cases z : flare 0 (c.pad x) = 0
  · rw [z, zero_mul]
    symm
    refine emit_local ?_
    rintro ⟨a,v,rfl⟩
    have pad : c.pad (p.pos (b,u) a) = (p.wing (b,u)).chart.light a :=
      rich.chart.pad_at (Bright.pos (v.lit rich))
    exact ne_zero_of_eq_one (v.flare rich) (pad ▸ z)
  have pad := (show Visible (c.pad x) from ⟨_, z⟩).pos
  obtain ⟨a,pos,l⟩ : ∃ a, x = p.pos (b,u) a ∧ c.light a = c.pad x :=
    let ⟨j,s⟩ := positive_branch rich.chart pad
    ⟨_, (rich.chart.pos_back pad s).symm, rich.chart.light_back pad s⟩
  subst x
  rw [← l] at z ⊢
  rw [← h.realize fit q guard (l.symm ▸ pad), trim,
    ← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) (congrArg₂ (· * ·)
    (congrArg (_ * ·) (em b u a z).symm) (en b u a z).symm)

end Ready
end Port
end

/-!
## Columns of a rescue

Now we extend the tape/ledger correspondence to tensors, with a frame
change. This is how specifically the Einstein density in spacetime
enters the dictionary problem, and how we can pay with a metric note.
Cf. ADS bchirp/breact.

* `Port.Lien`: constraints for a tensor in Cartesian coordinates.
* `Port.Entries`: constraints for its image on the ledger.
* `Port.bond`: cashing a boosted metric note for a spacetime tensor.
* `Ready.record`: recording a spacetime density on the ledger.

No estimates of width or size of the dials here, just the preservation
argument (tape, synchronization, some boundedness, support).
-/

open ZoomCalc DSL Stave Rotate Dict.Mint
open scoped Matrix

variable [Zoom] {s : Pen.Staff} {β ρ : Type}
local notation "ι" => Seat β ρ

abbrev still (h : Family β ρ KM) : World ι := fun i _ => h i

namespace Port
variable (p : Port s β ρ)

/-- Tape conditions on a tensor. -/
structure Lien (h : Family β ρ KM) : Prop where
  rows (i j) : p.P (joint fun k x => h k x i j)
  pair {i j φ} : p.pair i j φ → ∀ x, h j (φ.pos x) = φ.mat (h i x)
  quiet : p.Local h

/-- Ledger conditions. -/
def Entries (m : View ι KM) : Prop :=
  ∀ i j, p.Q (fun r t => m r t i j)

/-- From a boosted metric to a Cartesian representative. -/
def back (m : View ι KM) : View ι KM :=
  fun r t => (p.sleeve.frame r t).unmetric (m r t)

/-- Bond function: Cartesian metric emitted as a spacetime tensor. -/
def bond (m : View ι KM) : Family β ρ KM :=
  fun k x i j => p.emit (fun r t => p.back m r t i j) k x

variable {p} {m : View (Seat β ρ) KM}

/-! ## Frame admission -/

private def Ads (p : Port s β ρ) (m : View ι KM) : Prop :=
  ∀ i j, p.Ad (fun r t => m r t i j)

private def Factors (p : Port s β ρ) (m : View ι KM) : Prop :=
  ∀ i j, Acts p.Ad (fun r t => m r t i j)

private theorem Factors.transpose (k : p.Factors m) : p.Factors (fun r t => (m r t)ᵀ) :=
  fun i j => k j i

private theorem Ads.transpose (k : p.Ads m) : p.Ads (fun r t => (m r t)ᵀ) :=
  fun i j => k j i

private theorem Ads.smul (k : p.Ads m) {g} (a : Acts p.Ad g) :
    p.Ads (fun r t => g r t • m r t) :=
  fun i j => a (k i j)

private theorem Entries.ads (k : p.Entries m) : p.Ads m := fun i j => (k i j).1

theorem Entries.sync (k : p.Entries m) : p.Sync m :=
  fun _ _ _ _ b => Matrix.ext fun i j => (k i j).2 b

theorem bond_local : p.Local (p.bond m) :=
  fun _ _ z => Matrix.ext fun _ _ => emit_local z

theorem back_guard (g : p.sleeve.Guarded m) : p.sleeve.Guarded (p.back m) := by
  intro r t v lt
  rw [back, g v lt, map_zero]

variable {r r' : Ray (Seat β ρ)} {t : K}

namespace Ready

variable (h : p.Ready)
include h

private theorem left (k : p.Ads m) {n} (a : p.Factors n) :
    p.Ads (fun r t => n r t * m r t) := by
  intro i j
  refine (h.sum Finset.univ fun l _ => a i l (k l j)).congr ?_
  intro r t _
  simp only [Finset.sum_apply, Matrix.mul_apply]
  rfl

private theorem right (k : p.Ads m) {n} (a : p.Factors n) :
    p.Ads (fun r t => m r t * n r t) := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    (h.left k.transpose a.transpose).transpose

private theorem alpha_frame (r : Ray ι) (t) : (p.sleeve.frame r t).α = p.α :=
  h.alpha _

private theorem frame (r : Ray ι) (t) :
    p.sleeve.frame r t = (p.wing r.i).boostFrame p.α r.z (r.l,t) :=
  congrArg (fun α => (p.wing r.i).boostFrame α r.z (r.l,t)) (h.alpha r.i)

private theorem inverse (r : Ray ι) (t) :
    (p.sleeve.frame r t).j⁻¹ =
      ((PoseChart.boost p.α)⁻¹ * ((p.wing r.i).frame 0 0 (r.l,t))⁻¹).map
        (algebraMap K KC) := by
  rw [Boost.Frame.j_inv, h.frame]
  simp only [Wing.boostFrame, Matrix.mul_inv_rev,
    plain_frame ((h.rich _).plain h.plain) r.z]

private theorem valid (v : p.V r t) : (p.sleeve.frame r t).Valid where
  ne := (h.alpha_frame r t).symm ▸ h.alpha_ne
  det := by
    rw [h.frame]
    simp only [Wing.boostFrame, Matrix.det_mul]
    refine mul_ne_zero (h.posed v).frame_low.ne_zero ?_
    simp [PoseChart.boost, PoseChart.weights, Fin.prod_univ_four, h.alpha_ne]

private theorem factors [ChartTheory] : p.Factors (fun r t => (p.sleeve.frame r t).j⁻¹) := by
  intro i j
  have portal : (0:K) ∈ p.gear.portal := by simp [Gear.portal, h.plain]
  let m (k : Fin 4) (r : Ray ι) (t) := ((((p.wing r.i).frame 0 0 (r.l,t))⁻¹ k j : K) : KC)
  have act k : Acts p.Ad (m k) :=
    h.acts_allows ((h.stock.pose portal).frame_inv k j) fun _ _ _ => rfl
  refine acts_congr (h.acts_sum Finset.univ fun k _ =>
    (h.acts_const (((PoseChart.boost p.α)⁻¹ i k : K) : KC)).mul (act k)) ?_
  intro r t _
  dsimp only
  rw [h.inverse, Matrix.map_apply, Matrix.mul_apply, map_sum]
  simp only [Finset.sum_apply, map_mul]
  rfl

private theorem fee [ChartTheory] : Acts p.Ad (fun r t => (p.sleeve.frame r t).fee) := by
  refine acts_congr (((h.acts_const (p.α ^ 4 : K)).mul (h.acts_area.pow 2)).mul h.acts_volume) ?_
  intro r t v
  rw [h.frame, (h.posed v).fee (h.rich _).nominal,
    plain_hit ((h.rich _).plain h.plain), div_eq_mul_inv, KC.ofK_mul, KC.ofK_mul]
  simp only [KC.ofK_pow, pow_two, KC.ofK_mul]
  rfl

private theorem back_ads [ChartTheory] (k : p.Entries m) : p.Ads (p.back m) :=
  (h.right (h.left k.ads h.factors.transpose) h.factors).smul
    (acts_congr (h.acts_const (p.α ^ 2)) fun _ _ _ => by rw [h.alpha_frame])

/-! ## Pairing the frames -/

section

variable [ArcTheory] {φ : Iso}

private theorem jac_pair (b : p.Bridge φ r r' t) :
    (p.sleeve.frame r' t).J = φ.m * (p.sleeve.frame r t).J := by
  simp only [h.frame, Wing.boostFrame, b.offset, b.bridge.here.frame (h.rich _).smooth, mul_assoc]

private theorem fee_pair (b : p.Bridge φ r r' t) :
    (p.sleeve.frame r' t).fee = (p.sleeve.frame r t).fee := by
  have sq : φ.m.det ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two]
      using congrArg Matrix.det φ.orth
  have a : |φ.m.det| = 1 := by
    rcases sq_eq_one_iff.mp sq with j|j <;> simp [j]
  rw [Boost.Frame.fee, Boost.Frame.fee, h.jac_pair b, Matrix.det_mul, abs_mul, a, one_mul]

private theorem inverse_pair (b : p.Bridge φ r r' t) :
    (p.sleeve.frame r' t).j⁻¹ = (p.sleeve.frame r t).j⁻¹ * φ.mcᵀ := by
  have e : (p.sleeve.frame r' t).j = φ.mc * (p.sleeve.frame r t).j := by
    rw [Boost.Frame.j, h.jac_pair b, Matrix.map_mul]
    rfl
  rw [e, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv φ.orth_mc]

private theorem back_pair (k : p.Entries m) (b : p.Bridge φ r r' t) :
    p.back m r' t = φ.mat (p.back m r t) := by
  simp only [back, Boost.Frame.unmetric_apply, k.sync b, φ.mat_smul, h.alpha_frame,
    h.inverse_pair b]
  simp only [Iso.mat, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]

private theorem charge_pair (b : p.Bridge φ r r' t) (x : KM) :
    (p.sleeve.frame r' t).charge (φ.mat x) = (p.sleeve.frame r t).charge x := by
  simp only [Boost.Frame.charge_apply, h.inverse_pair b, h.fee_pair b, Iso.mat,
    Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  rw [← mul_assoc φ.mcᵀ φ.mc, φ.orth_mc, one_mul, ← mul_assoc φ.mcᵀ φ.mc, φ.orth_mc, one_mul]

end

/-! ## Transactions -/

variable [ChartTheory]

theorem record [ArcTheory] {T} (k : p.Lien T) : p.Entries (p.sleeve.charge (still T)) := by
  have ad : p.Ads (p.sleeve.here (still T)) := by
    intro i j
    refine ⟨_, k.rows i j, ?_, fun _ _ b => ?_⟩
    · intro r t _
      simp only [Sleeve.here, still, h.hit]
    · dsimp only
      rw [k.quiet (x := p.pos _ _) (b.outside (h.rich _))]
      rfl
  have gone := (h.right (h.left ad h.factors) h.factors.transpose).smul h.fee
  intro i j
  refine ⟨gone i j, ?_⟩
  intro φ r r' t b
  simp only [Sleeve.charge, Sleeve.here, still, h.hit, b.pos, k.pair b.pair, h.charge_pair b]

theorem fits (k : p.Entries m) : p.Fits (p.bond m) (p.back m) :=
  fun _ _ v => Matrix.ext fun i j => (h.back_ads k i j).emit v

theorem bond_lien [ArcTheory] [Finite ρ] [ElemTheory]
    (k : p.Entries m) (g : p.sleeve.Guarded m) : p.Lien (p.bond m) where
  rows i j := h.release (h.back_ads k i j)
    (fun _ _ v lt => congrArg (fun x => x i j) (back_guard g v lt))
  quiet := bond_local
  pair {i j φ} pair x := by
    by_cases z : Here (p.wing i) x
    · obtain ⟨⟨l,t⟩,v,rfl⟩ := z
      obtain ⟨_,b⟩ := h.forward (r := ⟨i,0,l⟩) pair v
      have e := h.back_pair k b
      rw [← h.fits k b.left, ← h.fits k b.right, b.pos] at e
      exact e
    · rw [bond_local z, bond_local ((h.here_iff pair).not.mpr z), φ.mat_zero]

theorem bond_metric (k : p.Entries m) (v : p.V r t) :
    p.sleeve.metric (still (p.bond m)) r t = m r t := by
  rw [Sleeve.metric, Sleeve.here, still, h.hit, h.fits k v, back,
    (h.valid v).metric_unmetric]

private theorem bond_cases (k : p.Entries m) (i : ι) (x) :
    p.bond m i x = 0 ∨ ∃ r t, p.V r t ∧ p.bond m i x = p.back m r t := by
  by_cases z : Here (p.wing i) x
  · obtain ⟨⟨l,t⟩,v,rfl⟩ := z
    exact .inr ⟨⟨i,0,l⟩,t,v,h.fits k (r := ⟨i,0,l⟩) (t := t) v⟩
  exact .inl (bond_local z)

theorem bond_symm (k : p.Entries m) (s : p.sleeve.Symm m) (i x) :
    (p.bond m i x).IsSymm := by
  rcases h.bond_cases k i x with e | ⟨r,t,v,e⟩
  · rw [e]; exact Matrix.isSymm_zero
  rw [e, back]
  exact Boost.Frame.unmetric_symm _ (s v)

theorem bond_bound (k : p.Entries m) {q} (cost : p.sleeve.Paid q m) :
    ∃ a, Price a (p.bond m) := by
  obtain ⟨u,hu⟩ := exists_price (↑p.α ^ 2 : KC)
  obtain ⟨w,hw⟩ := exists_price (PoseChart.boost p.α)⁻¹
  let l := w + -(5*p.gear.b)
  refine ⟨u+(l+q+l), ?_⟩
  intro i x
  rcases h.bond_cases k i x with e | ⟨r,t,v,e⟩
  · rw [e]; exact Price.zero
  have posed := (h.rich _).posed (z := 0) (by simp [Gear.band, h.plain]) (v.lit (h.rich _))
  have hi : Price l (p.sleeve.frame r t).j⁻¹ := by
    rw [h.inverse]
    exact price_matrix_iff.mpr fun i j => ((hw.matMul posed.frame_inv).entry i j).ofK
  have ht : Price l ((p.sleeve.frame r t).j⁻¹)ᵀ :=
    price_matrix_iff.mpr fun i j => hi.entry j i
  rw [e, back, Boost.Frame.unmetric_apply, h.alpha_frame]
  exact hu.smul ((ht.matMul (cost v)).matMul hi)

omit [ChartTheory] in
theorem nice {T} (k : p.Lien T) (sym : ∀ i x, (T i x).IsSymm) :
    p.sleeve.Nice (still T) := by
  intro r t _
  refine ⟨?_, Filter.Eventually.of_forall (sym _)⟩
  exact fun i j => ⟨_, (h.wide _ (k.rows i j) _).hol _⟩

omit [ChartTheory] in
/-- Going back from coverage. -/
theorem paid {T} (k : p.Local T) {q} (cost : p.sleeve.Paid q (p.sleeve.here (still T))) :
    Price q T := by
  intro i x
  by_cases z : Here (p.wing i) x
  · obtain ⟨⟨l,t⟩,v,rfl⟩ := z
    have e := @cost ⟨i,0,l⟩ t v
    rw [Sleeve.here, h.hit] at e
    exact e
  · rw [k z]; exact Price.zero

end Ready
end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Rescue
