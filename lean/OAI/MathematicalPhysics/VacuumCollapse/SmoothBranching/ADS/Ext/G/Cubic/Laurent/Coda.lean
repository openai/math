module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.MerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.MetreDivLine

/-!
# The Laurent calculation: conclusion

After the gauge fixing, coefficient extraction at order -2 gives
the contribution of an interaction. We assemble the predictions of
the asymptotic calculus into concrete regularity, jet, screen,
support and divergence properties.

`Start` is what we need on the input suites; `fix` obtains the two
aligned suites and the adjustment. `balance` gives the corresponding
splitting: as the gauge is changed, an exact identity transfers
terms between the two leg stresses and the soft variation (`pad`),
before taking the average. The stresses now have the `Screen`
property and the relevant regularity thanks to `Trial`.
Finally `Balance.output` reduces to optical cancellation
and routine background conditions.

Assembly. Given the meromorphic propagation and wall-grade
estimates, the original singles/pairs in each leg form suitable
input suites for the gauge fixing and plane calculation. Applying
`Start.balance` then gives all the conclusions of the Laurent
calculation except the optical one. To supply the latter we
need absence of poles at the optical seats. We have this
because gauge-adjusted singles/pairs are regular on the rays
and the gauge adjustment is zero far from the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
section

open ZoomCalc

variable [Zoom]

open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Set
variable {d : Day} {p : Packet d} {s : Bool}

/-! ## Weighted integration on the dilation table -/

variable {c : ℝ}

namespace Samples

variable (S : Samples)

def weight (j : K) := mon 1 * S.c.weight j

theorem fringe : Fringe (.loose S.set) 0 S.weight := by
  obtain ⟨_,h⟩ := S.sharp
  apply Fringe.loose ((LiftsOn.const _).mul S.good.weight_lifts)
  intro j hj
  exact ((Price.mon 1).mul (h.weight_price j hj)).mono (by norm_num)

theorem mass [IntegrationTheory] : Price 0 S.c.dilations.mass := by
  obtain ⟨_,h⟩ := S.sharp
  rw [Catalyst.dilations, gridBoxZ_mass_k, neg_zero]
  refine h.count_price.of_le (le_max_left ..)
    (max_le (zero_le_one.trans S.good.count_ge) ?_)
  linarith [K.floor_le (S.c.count-1), K.floor_le 0]

end Samples

local instance [IntegrationTheory] (a : Catalyst K) : a.dilations.Finite := by
  unfold Catalyst.dilations
  infer_instance

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {S : Samples}

theorem peek_integral (S : Samples) (v : K → A) :
    peek S (-2) v = ∫ᶻ j, S.weight j • v j ∂S.c.dilations := by
  simp only [peek_neg_two, Samples.weight, mul_smul, integralZ_smul]

theorem peek_zero {v : K → A} (e : ∀ j ∈ S.set, v j = 0) :
    peek S (-2) v = 0 := by
  rw [peek_integral]
  refine Eq.trans (integralZ_congr (fun j hj => ?_)) (integralZ_zero _)
  rw [e j hj, smul_zero]

theorem peek_add (S : Samples) (v w : K → A) :
    peek S (-2) (fun j => v j + w j) = peek S (-2) v + peek S (-2) w := by
  simp only [peek_integral, smul_add, integralZ_add]

variable {X X₀ A₀ : Type} [Reps X X₀] [Reps A A₀]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {P : Pad X} {f : K → X → A}

abbrev Layer (S : Samples) (P : Pad X) (c : ℝ) (f : K → X → A) :=
  Fringe ((Pad.loose S.set).prod P) c (Function.uncurry f)

theorem Layer.weight (a : Layer S P c f) :
    Layer S P (0+c) (fun j x => S.weight j • f j x) :=
  S.fringe.left.smul a

variable [IntegrationTheory]

section
variable [GenericTheory]

theorem Layer.fringe (a : Layer S P c f) : Fringe P c (mix S f) := by
  have h := (a.weight.comp (.pair .right .left)).integral S.mass
  simp only [zero_add] at h
  exact h.congr fun _ _ => (peek_integral ..).symm

theorem peek_price {v : K → A} (l : LiftsOn v S.set)
    (p : ∀ j ∈ S.set, Price c (v j)) :
    Price c (peek S (-2) v) :=
  (Layer.fringe (P := .loose (univ : Set Unit)) (f := fun j _ => v j)
    (Fringe.loose l p).left).price (mem_univ ())

end

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [ArcTheory]

namespace Layer

variable {M : Mesh X} {x : X}

theorem diff (a : Layer S M.pad c f) (k : M.Cozy) (hx : x ∈ M.s) (v : X) :
    difZ (mix S f) x v = peek S (-2) (fun j => difZ (f j) x v) := by
  unfold mix
  simp only [peek_integral]
  refine (a.weight.difZ_integral_left k hx v).trans (integralZ_congr fun j hj => ?_)
  exact ((((a.fixLeft hj).holAt k hx).hasDifZ v).const_smul (S.weight j)).difZ

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀] {v : X}

omit [IntegrationTheory] in
private theorem layerJet (a : Layer S M.pad c f) (k : M.Cozy) (hv : Price 0 v) (n : ℕ) :
    ∃ p, Layer S M.pad p (fun j y => iterZ n (f j) y (fun _ => v)) := by
  induction n with
  | zero => exact ⟨_,a⟩
  | succ n ih =>
    obtain ⟨_,i⟩ := ih
    exact ⟨_,i.diff_right k hv⟩

theorem jet (a : Layer S M.pad c f) (k : M.Cozy) (hx : x ∈ M.s) (hv : Price 0 v) (n : ℕ) :
    iterZ n (mix S f) x (fun _ => v) = peek S (-2) (fun j => iterZ n (f j) x (fun _ => v)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,i⟩ := a.layerJet k hv n
    rw [iterZ_succ]
    refine (difZ_congr ?_ v).trans (i.diff k hx v)
    exact Filter.mem_of_superset (disc_mem_nhdsZ M.cost) fun _ hy =>
      ih (k.sub hx (k.disc hx hy))

end Layer

open Letter

theorem Layer.jet2 {M : Mesh (KV 4)} {x} {g : K → KV 4 → A} (a : Layer S M.pad c g)
    (k : M.Cozy) (hx : x ∈ M.s) :
    bundle x (mix S g) = peek S (-2) (fun j => bundle x (g j)) := by
  unfold mix
  simp only [peek_integral]
  refine (a.weight.bundle_integral k hx).trans (integralZ_congr fun j hj => ?_)
  exact bundle_smul ((a.fixLeft hj).holAt k hx) _

end

/-! ## Wall effect of integration -/

open WAction AxK

/-- Basic conditions for extracting the Laurent coefficient. In
particular, wall grade ≥ 6. -/
structure Cadence (c : ℝ) (u : Part d) : Prop where
  plays : Plays u
  layer (p : Packet d) : Layer p.S p.ice.pad c (u p)
  track : Tracks u
  tile {p : Packet d} {j} : j ∈ p.S.set → TilesOn d.booth.trueSpace (stage d) (u p j)
  grade (p : Packet d) {x} : z x = 0 → Grade p.S x 6 0 (u p)

variable {x : KV 4} {j : K} {u v : Part d}

namespace Cadence

theorem mono {b} (k : Cadence c u) (e : b ≤ c) : Cadence b u :=
  { k with layer := fun p => (k.layer p).mono e }

theorem add [Cal.ZoomTheory] (k : Cadence c u) (l : Cadence c v) :
    Cadence c (u+v) where
  plays := k.plays.add l.plays
  layer p := (k.layer p).add (l.layer p)
  track r := (k.track r).add (l.track r)
  tile hj _ h _ hx := congrArg₂ (·+·) (k.tile hj h hx) (l.tile hj h hx)
  grade p _ hx :=
    ((k.grade p hx).add (l.grade p hx)).congr fun _ _ _ _ => (smul_add ..).symm

variable (k : Cadence c u)
include k

theorem symm (hx : x ∈ stage d) : (mix p.S (u p) x).IsSymm :=
  (map_peek p.S (-2) (fun j => u p j x)
    (Matrix.transposeLinearEquiv _ _ K KC).toLinearMap).trans
    (peek_congr fun j hj =>
      mem_of_mem_nhdsZ (x := x) (S := {y | (u p j y).IsSymm}) (k.plays hj hx).symm)

variable [ArcTheory] [Catalyst.Theory] [IntegrationTheory] [SpoolTheory]

private theorem low (hx : z x = 0) {g}
    (a : Shows p.S lensMesh.pad 6 (rebase p.S x 0 (u p)) g)
    (n : ℕ) (hn : n ≤ 4) :
    iterZ n (mix p.S (u p)) x (fun _ => -dr x) =
      if n = 4 then iterZ 4 g 0 (fun _ => -dr x) else 0 := by
  have hx' := ice_of_wall (d := d) hx
  rw [(k.layer p).jet p.beltIce.cozy hx' (p.beltIce.fringe_dr.price hx').neg]
  have t := a.wall_jet n (fun _ => -dr x)
  simp only [Pi.zero_apply, neg_zero, KC.wave_zero, one_smul] at t
  split
  · subst n
    exact t.peek_eq (mem_univ ())
  · exact (t.order.lower (n := -2) (by omega)).peek_eq (mem_univ ())

theorem twin (hx : z x = 0) (a : Tie 0 6 u) {q} (e : p.Twins q) :
    iterZ 4 (mix p.S (u p)) x (fun _ => -dr x) =
      iterZ 4 (mix q.S (u q)) x (fun _ => -dr x) :=
  let ⟨_,t⟩ := a p x hx
  (k.low hx (t _ (twin_self p)) 4 le_rfl).trans (k.low hx (t _ e) 4 le_rfl).symm

theorem gentle [GenericTheory] (p : Packet d) : Gentle d p.m c (mix p.S (u p)) where
  fringe := (k.layer p).fringe
  tile _ h _ hx := peek_congr fun _ hj => k.tile hj h hx
  symm _ hx := k.symm hx
  jet hx n hn :=
    let ⟨_,a⟩ := k.grade p hx
    (k.low hx a n (by omega)).trans (ite_eq_right (by omega))

end Cadence

theorem Cadence.lift [IntegrationTheory] [GenericTheory] (k : Cadence c u) (a : Ready d)
    (l : Loop d) :
    LiftsOn (fun b => mix (l.pick b.1).S (u (l.pick b.1)) b.2)
      ({i | Eligible d i} ×ˢ stage d) := by
  let P := Pad.loose ({i | Eligible d i} ×ˢ stage d)
  have h : Fringe (P.prod (.loose a.samples.set)) c
      (fun z => u (l.pick z.1.1) z.2 z.1.2) :=
    .of_loose ((k.track l).comp
      (.pair (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) LiftsOn.id.fst.snd)
      fun _ hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩)
      fun z hz => (k.layer (l.pick z.1)).fixRight hz.2
  exact (Layer.fringe (S := a.samples) (P := P)
    (f := fun j z => u (l.pick z.1) j z.2) (h.comp (.pair .right .left))).lift

theorem Rings.cadence {m} (h : Rings 0 m 6 c u) (k : Plays u) : Cadence c u where
  plays := k
  layer p :=
    let ⟨_,a⟩ := (h.plain_order p).fringe_joint
    a.reprice fun _ hx => h.price hx.1 hx.2
  track := h.track
  tile := h.tile
  grade p x hx :=
    let ⟨_,t⟩ := h.tie p x hx
    (t _ (twin_self p)).order

section
variable [Bell.Theory]

theorem Packet.total_wall (p : Packet d) (hx : z x = 0) (s) :
    p.total s x = p.launch s x := by
  have : p.W s x = 0 := by
    rw [W, (Tune.cushion p s).lens_wall hx, Matrix.zero_mulVec, dotProduct_zero]
  rw [total, this, mul_zero, add_zero]

theorem Rings.unshift [Clef] {m q} (h : Rings (φ3 d s) m q c u) : Rings 0 m q c u where
  sings p := (h.sings p).retune
    ((Order.fixed (p.pitch.total s)).congr fun _ _ _ _ =>
      by rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_zero]; rfl)
  tie p x hx := by
    obtain ⟨g,t⟩ := h.tie p x hx
    refine ⟨fun ξ => KC.wave (p.launch s x) • g ξ, fun p' e => ?_⟩
    have n := (Shows.const (KC.wave (p.launch s x))).smul (t p' e)
    rw [zero_add] at n
    exact n.congr_left fun _ _ _ _ => by
      rw [rebase, rebase, φ3, e.launch_eq, p'.total_wall hx,
        smul_smul, ← KC.wave_add, add_neg_cancel,
        Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, neg_zero]
  track := h.track
  tile := h.tile
  price := h.price

end

/-! ## Linear operators -/

section
open Letter

variable {A : Type} [AddCommGroup A] [Module K A]

def Factors (x : KV 4) (D : (KV 4 → Form) → A) :=
  ∃ L : Bundle Form →ₗ[K] A, ∀ h, HolAt h x → D h = L (bundle x h)

variable [ArcTheory]

theorem factors_dB (d : Day) (x) : Factors x (fun u => dB omega (sheet d) u x) := by
  let R := (Raw.weight_linear (algebraMap K KC (omega x)) (dz KC omega x)
    (ddz KC omega x)).mk' _
  let L := (Raw.dT_linear .ein (data omega 0 (sheet d) x)).mk' _
  exact ⟨(L.comp R).restrictScalars K, fun h k => by rw [bundle_eq_jet k]; rfl⟩

variable [Prices A] [Arcs A] [Cart A] [Catalyst.Theory] [SpoolTheory]
variable {D : (KV 4 → Form) → A}

theorem Cadence.comm [IntegrationTheory] [GenericTheory]
    (a : Cadence c u) (p : Packet d) (hx : x ∈ stage d) (h : Factors x D) :
    D (mix p.S (u p)) = peek p.S (-2) (fun j => D (u p j)) := by
  obtain ⟨L,e⟩ := h
  have k := p.beltIce.cozy
  have g := a.layer p
  rw [e _ (g.fringe.holAt k hx), g.jet2 k hx, map_peek]
  exact peek_congr fun _ hj => (e _ (a.plays.hol hj hx)).symm

theorem Cadence.lift_op {A₀ : Type} [Reps A A₀]
    [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    (a : Cadence c u) (p : Packet d) (hx : x ∈ stage d) (h : Factors x D) :
    LiftsOn (fun j => D (u p j)) p.S.set := by
  obtain ⟨L,e⟩ := h
  have b := (((a.layer p).bundle p.beltIce.cozy
    (le_max_left 0 p.ice.cost) (le_max_right ..)).fixRight hx).lift
  exact (b.linear L).congr fun _ hj => (e _ (a.plays.hol hj hx)).symm

theorem Packet.factors_div (p : Packet d) (hx : x ∈ stage d) :
    Factors x (fun u => resDiv omega (sheet d) u x) :=
  ⟨_, fun _ hh => resDiv_eq (p.fringe_sheet.holAt p.beltIce.cozy hx) hh⟩

end

/-! ## Splitting the soft output -/

/-- Price and support needed for a contribution to the soft variation. -/
structure Hush (g : Part d) : Prop where
  cadence : Cadence (fee d 3) g
  kept : Kept (fun _ x => x ∈ Yard) g

def Contained (v : Part d) : Prop :=
  ∀ (p : Packet d) {j x}, j ∈ p.S.set → x ∈ stage d →
    let z := resDiv omega (sheet d) (v p j) x
    Price (0.75 * d.k) z ∧ (x ∈ Yard → z = 0)

/-- Splitting at sample points. -/
structure Split (g : Part d) (τ : Bool → Part d) : Prop where
  hush : Hush g
  div (s : Bool) : Contained (τ s)
  ein : Unison (fun p j => (p.r j).soft.E) (e1 g + ∑ s, τ s)

/-- An aligned splitting. -/
structure Balance (c : ℝ) (g : Part d) (τ : Bool → Part d) : Prop extends Split g τ where
  cadence (s : Bool) : Cadence c (τ s)
  kept (s : Bool) : Kept (lit d s) (τ s)
  tied (s : Bool) : Tie 0 6 (τ s)
  screen {p : Packet d} {s : Bool} {r : Ruling d} :
    Chosen p s r → ∀ Z ∈ Zs d, Screen d r Z p.m (mix p.S (τ s p))

def Silent (d : Day) : Prop :=
  ∀ (p : Packet d), ∀ x ∈ d.booth.Reel d.ret,
    peek p.S (-2) (fun j => (p.r j).soft.O x) = 0

variable {g : Part d} {τ : Bool → Part d}

namespace Balance

variable [Catalyst.Theory] [ArcTheory] [SpoolTheory] [IntegrationTheory] [GenericTheory]
variable [Bell.WindowTheory]

variable (a : Balance c g τ)
include a

theorem echo (p : Packet d) (s) :
    Echo d p.m s c (mix p.S (τ s p)) where
  toGentle := (a.cadence s).gentle p
  zero x hx k :=
    peek_zero fun _ hj => a.kept s hj hx fun l =>
      k ((p.sound.ground.opal_tilt ..).mpr
        ((Tune.windows p).opal_mono (by norm_num) (l s rfl)))
  div_zero x hx :=
    let hy := p.yard_le.1 hx
    ((a.cadence s).comm p hy (p.factors_div hy)).trans
      (peek_zero fun _ hj => (a.div s p hj hy).2 hx)
  div_price x hx :=
    let k := p.factors_div hx
    ((a.cadence s).comm p hx k).symm ▸
      peek_price ((a.cadence s).lift_op p hx k) (fun _ hj => (a.div s p hj hx).1)
  screen o l t c Z z _ := a.screen ⟨⟨o,t,l⟩,c⟩ Z z

theorem receipt (quiet : Silent d) (p : Packet d) :
    Receipt d p.m p.r c (mix p.S (g p)) (fun s => mix p.S (τ s p)) where
  lift_gentle :=
    (a.hush.cadence.mono (by
      unfold fee Day.tickCost
      have : 0 ≤ (d.k : ℝ) := by positivity
      push_cast
      linarith)).gentle p
  lift_zero _ hx n := peek_zero fun _ hj => a.hush.kept hj hx n
  echo := a.echo p
  ein x hx := by
    have e := a.ein
    rw [Fintype.sum_bool] at e ⊢
    refine (peek_neg_two p.S _).symm.trans ((peek_congr (fun j hj => e hj hx)).trans ?_)
    have q := a.hush.cadence.comm p hx (factors_dB d x)
    exact (peek_add p.S (fun j => e1 g p j x)
      (fun j => τ true p j x + τ false p j x)).trans
      (congrArg₂ (·+·) q.symm (peek_add ..))
  optical _ hx := (peek_neg_two p.S _).symm.trans (quiet p _ hx)

end Balance

open Probe in
private theorem lift_replace {f f' : Index × K → Triad}
    (a : Triad.Lift d (roster d) f) (e : EqOn f f' (roster d)) :
    Triad.Lift d (roster d) f' := by
  have h (r : Triad → Reply KC) (b : Reply.Lift d (roster d) (fun i => r (f i))) :
      Reply.Lift d (roster d) (fun i => r (f' i)) := by
    refine ⟨b.wall.congr ?_, b.ice.congr ?_, b.reel.congr ?_⟩
    all_goals exact fun _ hz => by rw [e hz.1]
  exact ⟨fun i s => h (fun t => t.leg i s) (a.leg i s),
    fun i s u => h (fun t => t.pair i s u) (a.pair i s u),
    fun i s => h (fun t => t.mixed i s) (a.mixed i s),
    h Triad.soft a.soft⟩

theorem Source.loop {χ R} (h : Source d χ R) (a : Ready d)
    (e : ∃ i, Eligible d i) :
    ∃ l : Loop d, ∀ i, Eligible d i → (l.pick i).r = R i := by
  classical
  let make i (hi : Eligible d i) : Packet d :=
    ⟨a,_,h.coat,_,_,hi,_,h.book i hi⟩
  obtain ⟨i₀,h₀⟩ := e
  let f i := if t : Eligible d i then make i t else make i₀ h₀
  have q i (hi : Eligible d i) : (f i).r = R i := by dsimp only [f]; rw [dite_eq_left hi]
  exact ⟨⟨f,fun i hi => by dsimp only [f]; rw [dite_eq_left hi]; rfl,
    lift_replace h.lift fun z hz => congrFun (q _ hz.1).symm z.2⟩,q⟩

theorem Balance.output [ArcTheory] [Catalyst.Theory] [SpoolTheory]
    [IntegrationTheory] [GenericTheory] [Bell.WindowTheory]
    (a : Balance c g τ) (quiet : Silent d)
    {χ R} (k : Ready d) (b : Source d χ R) :
    ∃ G T, Output d R c G T := by
  by_cases e : ∃ i, Eligible d i
  · obtain ⟨l,h⟩ := b.loop k e
    refine ⟨fun i => mix (l.pick i).S (g (l.pick i)),
      fun s i => mix (l.pick i).S (τ s (l.pick i)),
      ?_, a.hush.cadence.lift k l, fun s => (a.cadence s).lift k l, ?_⟩
    · intro i hi
      have z := a.receipt quiet (l.pick i)
      rwa [h i hi, show (l.pick i).m = i.1 from congrArg Prod.fst (l.index i hi)] at z
    · intro i j hi hj ij s x hx
      exact (a.cadence s).twin hx (a.tied s) (by
        unfold Packet.Twins
        rwa [l.index i hi, l.index j hj])
  · exact ⟨0,0,fun _ hi => (e ⟨_,hi⟩).elim, LiftsOn.const _, fun _ => .const _,
      fun hi => (e ⟨_,hi⟩).elim⟩

/-! ## The change in splitting under gauge adjustment -/

theorem e1_zero [ArcTheory] : e1 (d := d) 0 = 0 := by
  funext p j x
  obtain ⟨L,h⟩ := factors_dB d x
  exact (h 0 (.const _)).trans (by rw [Letter.bundle_zero, map_zero]; rfl)

theorem Hush.add [Cal.ZoomTheory] (a : Hush u) (b : Hush v) : Hush (u+v) :=
  ⟨a.cadence.add b.cadence,a.kept.add b.kept⟩

theorem Suite.Good.hush [Clef] [Bell.Theory] {A : Suite d} (a : Good s A) :
    Hush A.c :=
  ⟨a.third.rings.unshift.cadence a.third.plays, a.patch.mono (fun _ _ => And.right)⟩

def legStress (A : Bool → Suite d) (t : Bool) := (A t).stress

def pad (A : Bool → Suite d) (g : Part d) : Part d :=
  g + ((A true).c + (A false).c)

/-- Input suite and soft response. -/
structure Start (A : Bool → Suite d) (g : Part d) : Prop extends Split g (legStress A) where
  good (t) : (A t).Good t
  zero (t) : (A t).c = 0
  solves (t) : (A t).Solves
  cued : Cued A

structure Act (A B : Bool → Suite d) : Prop where
  aligned (t) : (B t).Aligned t
  adjusts (t) : Suite.Adjusts t (A t) (B t)

variable {A B : Bool → Suite d}
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]
variable [Cal.ZoomTheory] [WAction.Theory]

theorem Start.fix [IntegrationTheory] [GenericTheory]
    (a : Start A g) (k : ∀ t, Tuning d t) : ∃ B, Act A B := by
  choose B adj f using fun t => (a.good t).fix (k t)
  exact ⟨B,fun t => ⟨f t,(adj t).solves (a.solves t),k t⟩,adj⟩

variable [Clef] [Bell.Theory]

theorem Start.shift (a : Start A g) (b : Act A B) : Split (pad B g) (legStress B) where
  hush := a.hush.add ((b.aligned true).hush.add (b.aligned false).hush)
  div t p _ _ hj hx := by
    unfold legStress
    rw [(b.adjusts t).div (a.good t) (b.aligned t).toGood (b.aligned t).tuning hj hx]
    exact a.div t p hj hx
  ein := by
    refine a.ein.trans ?_
    have h t : Unison (legStress A t) (e1 (B t).c + legStress B t) := by
      have k := (b.adjusts t).e3.symm
      rw [Suite.E3, a.zero, e1_zero, zero_add] at k
      exact k
    rw [Fintype.sum_bool, Fintype.sum_bool]
    refine (Unison.add .self ((h true).add (h false))).trans ?_
    rw [add_add_add_comm (e1 (B true).c), ← add_assoc]
    have t := (b.aligned true).third.plays
    have f := (b.aligned false).third.plays
    exact Unison.add
      (((e1_add a.hush.cadence.plays (t.add f)).trans (.add .self (e1_add t f))).symm)
      .self

variable [PorchTheory] [Bell.WindowTheory] [RulingTheory] [Plane.ZeroTheory]

theorem Start.balance (a : Start A g) (b : Act A B) :
    ∃ c, Balance c (pad B g) (legStress B) := by
  choose m c w using fun t => (b.aligned t).chimes_stress (b.aligned t).tuning
  refine ⟨min (c true) (c false), a.shift b, fun t => ?_, fun t => ?_,
    fun t => (w t).unshift.tie, ?_⟩
  · exact ((w t).unshift.cadence
      ((b.aligned t).plays_stress (b.aligned t).tuning.toBedrock)).mono
      (by cases t; exact min_le_right ..; exact min_le_left ..)
  · exact (b.aligned t).keeps_stress (Tune.quiet_lit t)
  · intro p t r o Z hz
    exact (b.aligned t).screen o.toOrbit hz
      (a.cued.launches a.good b.aligned b.adjusts o)

end

/-! Now the original inputs. -/

open ZoomCalc

variable [Zoom]

open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Set

namespace Coda

open Probe WAction

variable {d : Day} {p : Packet d} {j : K} {x : KV 4} {s : Bool} {w : Word}

/-- Metric and compact Einstein fields as signals (any word). -/
def cloth (d : Day) (w : Word) : Part d :=
  fun p j => (p.reply w j).g
def error (d : Day) (w : Word) : Part d :=
  fun p j => (p.reply w j).E

/-- Input suite; third-order metric term set to zero. -/
def input (d : Day) (s : Bool) : Suite d :=
  ⟨fun i => cloth d (.leg i s), fun i => cloth d (.pair i s s), 0⟩

def soft (d : Day) := cloth d .soft

/-! ## Basic regularity -/

theorem tracks (w) : Tracks (cloth d w) := by
  intro l
  cases w with
  | leg i s => exact (l.lift.leg i s).ice.fst
  | pair i s t => exact (l.lift.pair i s t).ice.fst
  | mixed i s => exact (l.lift.mixed i s).ice.fst
  | soft => exact l.lift.soft.ice.fst

theorem price (hj : j ∈ p.S.set) (hx : x ∈ stage d) (w) :
    Price (fee d w.len) (cloth d w p j x) := by
  have e : fee d w.len = p.price w := by
    cases w <;> simp only [Word.len, fee, Packet.price] <;> push_cast <;> ring
  rw [e]
  exact ((p.decent hj w).raw.ice.fst).price hx

theorem tile (hj : j ∈ p.S.set) (w) :
    TilesOn d.booth.trueSpace (stage d) (cloth d w p j) :=
  fun _ h _ hx => congrArg Prod.fst ((p.decent hj w).ice h hx)

theorem null [MerTheory] (a : w.Pure) : YardNull (error d w) :=
  fun {p} _ _ hj hx => p.mer.E_zero hj w a hx

theorem blind (a : w.Pure) : BlindPart (error d w) :=
  fun {p} _ _ hj hx => Blind.jump ((p.single hj w a).jump _ hx)

variable [SpoolTheory]

theorem plays (w) : Plays (cloth d w) :=
  fun {p} _ _ hj hx =>
    ⟨Cal.niceM_zoom.mpr (p.hol_g hj w hx),
      Filter.mem_of_superset (stage_near p hx) fun _ hy => ((p.decent hj w).symm _ hy).1⟩

variable [Catalyst.Theory]

theorem wall (hj : j ∈ p.S.set) (hx : z x = 0) {y} (hy : y ∈ p.ice.hood x) (w) :
    cloth d w p j y = (p.reply w j).m y :=
  have sat : p.ice.Sat (Foam (1/4)) := sat_foam (Price.one.of_le (by norm_num) (by norm_num))
  have e := ice_of_wall (d := d) hx
  ((p.decent hj w).foam _ (p.beltIce.cozy.sub e hy) ((sat e hy).mpr (foam_wall hx))).1

theorem rebase_cloth (hj : j ∈ p.S.set) (hx : z x = 0) {ξ} (hξ : ξ ∈ lensMesh.s) (w) :
    rebase p.S x (p.phase w) (fun j => (p.reply w j).m) j ξ =
      rebase p.S x (p.phase w) (cloth d w p) j ξ := by
  rw [rebase, rebase, wall hj hx (p.wideIce.zoom_hood (ice_of_wall hx) hj hξ)]

section
variable [GradeTheory] [MerTheory]

theorem hush : Hush (soft d) where
  cadence := {
    plays := plays _
    layer := fun p => by
      obtain ⟨_,a⟩ := (Sings.zero_phase.mp (p.mer.sings_g .soft (.inr rfl))).fringe_joint
      exact a.reprice fun _ hx => price hx.1 hx.2 .soft
    track := tracks _
    tile := fun hj => tile hj _
    grade := fun p _ hx =>
      (GradeTheory.metric p hx .soft).congr (fun _ hj _ hξ => rebase_cloth hj hx hξ _)
  }
  kept := by
    intro p j x hj hx n
    exact ((p.book j hj).calm.stencil x hx).trans (by rw [p.coat.zero _ hx n, zero_smul])

theorem tuned (a : w.Pure) (b : s ∈ w.legs) :
    Tuned s (fun p => p.phase w) w.len (cloth d w) := by
  have c (p : Packet d) j (hj : j ∈ p.S.set) x (hx : x ∈ stage d)
      (n : ¬ lit d s p x) : cloth d w p j x = 0 :=
    congrArg Prod.fst (p.dark_ice hj hx (w := w)
      fun l => n fun _ h => l _ ((singleton_subset_iff.mpr b) h))
  refine ⟨plays _, ?_, fun _ _ _ hj hx => c _ _ hj _ hx, ?_⟩
  · refine ⟨fun p => (p.mer.sings_g _ (.inl a)).mono ?_, ?_,
      tracks _, fun hj hx => price hj hx _, fun hj => tile hj _⟩
    · cases w <;> norm_num [Word.len]
    intro p x hx
    obtain ⟨g,k⟩ := GradeTheory.same p hx w (by rintro rfl; exact a)
    exact ⟨g,fun q t => (k q t).congr_left (fun _ hj _ hξ => rebase_cloth hj hx hξ _)⟩
  · intro p j x hj hx n
    by_cases l : lit d s p x
    · have gauge := (p.single hj w a).gauge _ hx
      rw [p.coat.zero _ hx (fun y => n ⟨l,y⟩), zero_smul, sub_zero] at gauge
      exact gauge
    · rw [tap, c p _ hj _ hx l, Matrix.zero_mulVec]

end

/-! ## The equations -/

section
open Einstein

variable [ArcTheory] [ElemTheory]
variable [Cal.ZoomTheory] [PorchTheory]

section
variable (hj : j ∈ p.S.set) (hx : x ∈ stage d)
include hj hx

theorem first (w) :
    var1 (fun g => B omega g x) d.g (cloth d w p j) = e1 (cloth d w) p j x :=
  var1_eq_dB (p.fringe_g.holAt p.beltIce.cozy hx) (Tune.firm p hx).det.ne_zero
    (p.hol_g hj w hx) (p.beltIce.fringe_omega.holAt p.beltIce.cozy hx)

theorem second (w y) :
    var2 (fun g => B omega g x) d.g (cloth d w p j) (cloth d y p j) =
      e2 (cloth d w) (cloth d y) p j x :=
  var2_eq_d2B (p.fringe_g.holAt p.beltIce.cozy hx) (Tune.firm p hx).det.ne_zero
    (p.hol_g hj w hx) (p.hol_g hj y hx)
    (p.beltIce.fringe_omega.holAt p.beltIce.cozy hx)

theorem third (w y z) :
    var3 (fun g => B omega g x) d.g (cloth d w p j) (cloth d y p j) (cloth d z p j) =
      e3 (cloth d w) (cloth d y) (cloth d z) p j x :=
  var3_eq_d3B (p.fringe_g.holAt p.beltIce.cozy hx) (Tune.firm p hx).det.ne_zero
    (p.hol_g hj w hx) (p.hol_g hj y hx) (p.hol_g hj z hx)
    (p.beltIce.fringe_omega.holAt p.beltIce.cozy hx)

theorem cubic (s) : p.current s j x = legStress (input d) s p j x := by
  simp only [legStress, Suite.stress, Pi.add_apply, Finset.sum_apply]
  exact congrArg₂ (·+·) (third hj hx (.leg 0 s) (.leg 1 s) (.leg 2 s))
    (Finset.sum_congr rfl fun i _ => second hj hx (.leg i s) (.pair i s s))

end

theorem e_leg (i) : Unison ((input d s).E1 i) (error d (.leg i s)) :=
  fun {p} _ _ hj hx => (first hj hx (.leg i s)).symm.trans ((p.rows hj (.leg i s)).ein _ hx)

theorem e_pair (i) : Unison ((input d s).E2 i) (error d (.pair i s s)) :=
  fun {p} _ _ hj hx =>
    (congrArg₂ (·+·) (first hj hx (.pair i s s))
      (second hj hx (.leg (i+1) s) (.leg (i+2) s))).symm.trans
      ((p.rows hj (.pair i s s)).ein _ hx)

theorem e_soft : Unison (error d .soft) (e1 (soft d) + ∑ s, legStress (input d) s) := by
  intro p j x hj hx
  simp only [Pi.add_apply, Finset.sum_apply]
  exact ((p.rows hj .soft).ein _ hx).symm.trans
    (congrArg₂ (·+·) (first hj hx .soft)
      (Finset.sum_congr rfl fun s _ => cubic hj hx s))

theorem solves : (input d s).Solves where
  blind1 i := (blind (w := .leg i s) trivial).unison (e_leg i)
  blind2 i := (blind (w := .pair i s s) rfl).unison (e_pair i)

variable [MerTheory] [GradeTheory]

theorem good : (input d s).Good s where
  first i := tuned (w := .leg i s) trivial rfl
  second i := tuned (w := .pair i s s) rfl (Or.inl rfl)
  third := Tuned.zero
  patch := Kept.zero
  null1 i := (e_leg i).yardNull (null trivial)
  null2 i := (e_pair i).yardNull (null rfl)

variable [WAction.Theory]

theorem split : Split (soft d) (legStress (input d)) where
  hush := hush
  ein := e_soft
  div s p _ _ hj hx := by
    have e : p.current s _ =ᶠ[nhdsZ _] legStress (input d) s p _ :=
      Filter.mem_of_superset (stage_near p hx) fun _ hy => cubic hj hy s
    dsimp only
    have a : Plays (legStress (input d) s) := good.plays_stress Tune.bedrock
    rw [(resDiv_linear ..).congr (a hj hx).nice e.symm]
    exact ⟨(p.mer.div_price hj s hx).mono (by gcongr; norm_num), p.mer.div_zero hj s⟩

end

/-! ## Stress and launch -/

open AxK Filter

theorem stressTrace (hj : j ∈ p.S.set) (hx : z x = 0) (s i) (n) (hn : n ≤ 3) :
    iterZ n (((input d s).u i p + (input d (!s)).u i p) j) x (fun _ => -dr x) =
      if n = 3 then (6 : KC) • p.τ i j x else 0 := by
  have e t : (input d t).u i p j =ᶠ[nhdsZ x] ((p.r j).leg i t).m :=
    mem_of_superset (disc_mem_nhdsZ p.ice.cost) fun _ hy =>
      wall hj hx (p.beltIce.cozy.disc (ice_of_wall hx) hy) (.leg i t)
  have f : (6 : KC) • p.τ i j x = (6 : K) • p.τ i j x := by
    rw [show (6 : KC) = algebraMap K KC 6 by rw [map_ofNat], algebraMap_smul]
  rw [Pi.add_apply, iterZ_congr ((e s).add (e _)), f]
  cases s
  · rw [add_comm]
    exact (p.book j hj).stress i x hx n hn
  · exact (p.book j hj).stress i x hx n hn

variable [Clef] [RulingTheory]

theorem cued [StressTheory] : Cued (input d) := by
  intro p s r o i n hn
  split
  next =>
    subst n
    have c : p.covector s (r.x 0) = r.dq 0 := by
      funext k
      rw [Packet.covector, p.pitch.dU s o.base.ice o.window, dotProduct_single,
        mul_one, o.pen, ← o.leg]
      rfl
    have k := ((Shows.const (6 : KC)).smul (StressTheory.stress p i s)).point
      (yard_wall o.wall)
    rw [wall_fixed o.wall, Packet.hook, c] at k
    exact k.congr_left fun _ hj _ _ => by
      dsimp only
      rw [stressTrace hj o.wall s i 3 hn, ite_eq_left rfl, amp, wall_fixed o.wall, smul_comm]
  next h =>
    exact Shows.zero.congr_left fun _ hj _ _ => by
      dsimp only
      rw [stressTrace hj o.wall s i n hn, ite_eq_right h, smul_zero]

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory]

theorem start [MerTheory] [StressTheory] [GradeTheory] [PorchTheory] :
    Start (input d) (soft d) :=
  ⟨split, fun _ => good, fun _ => rfl, fun _ => solves, cued⟩

/-! ## Optical cancellation -/

variable [Plane.ZeroTheory] [Bell.WindowTheory] [MerTheory]

theorem seats {B} (b : Act (input d) B) (p : Packet d) : p.RegularSeats := by
  intro w hw
  obtain ⟨s,f,F,e,k⟩ :
      ∃ (s : Bool) (f : Mode d), Flight p s f 0 ∧ p.phase w = f.φ p ∧
        Kept (patch d s) (f.u - cloth d w) := by
    cases w with
    | leg i t => exact ⟨_,_,(b.aligned t).fly1 p i,rfl,(b.adjusts t).off1 i⟩
    | pair i t u =>
      obtain rfl : t = u := hw
      exact ⟨_,_,(b.aligned t).fly2 p i,rfl,(b.adjusts t).off2 i⟩
    | _ => exact False.elim hw
  refine ((p.mer.sings_g _ (.inl hw)).comp p.pitch.map_seat).order.of_point ?_
  intro x hx
  have hz := (Tune.plain p).seat_z (abs_le.mpr p.ret_mem) hx
  have n : d.booth.seat x ∉ Yard :=
    fun h => not_lt_of_ge le_rfl (((price_z_yard h).of_le zero_le_one hz.le).high wallFee_pos
      |>.lt ExactPrice.one.low)
  have t := p.pitch.map_seat.maps hx
  exact (F.ordinary.order.point ⟨t,.inl (zero_le_one.trans hz.le)⟩).congr fun j hj => by
    rw [Mode.amplitude, amp, amp, e]
    exact congrArg (_ • ·) (sub_eq_zero.mp (k hj t (fun l => n l.2)))

theorem silent {B} (b : Act (input d) B) : Silent d :=
  fun p _ => p.mer.optical (seats b p)

end Coda

/-! ## Conclusion -/

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory] [Clef]
variable [WAction.Theory] [Cal.ZoomTheory]
variable [Plane.ZeroTheory]
variable [IntegrationTheory] [GenericTheory]
variable [MerTheory] [StressTheory] [GradeTheory]
variable [PorchTheory] [Bell.Theory]

omit [Zoom] in
theorem makeTheory [AxK.Theory] : Theory where
  output {_ d} _ _ h k src := by
    have r : Ready d := ⟨h,k⟩
    have g s : Tuning d s := Tune.tuning s r (fun _ _ _ => h.ground.transverse)
    obtain ⟨B,b⟩ := Coda.start.fix g
    obtain ⟨c,a⟩ := Coda.start.balance b
    exact ⟨c,a.output (Coda.silent b) r src⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Laurent.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
