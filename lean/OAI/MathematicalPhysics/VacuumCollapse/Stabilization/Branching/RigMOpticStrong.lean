module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Rides

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticTimeCosts
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Source
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Strong arrays: estimates into the device

Package the hypotheses and carry several media along: actual and fake,
as well as two stages of homotopy from the station metric to the actual.
`Show`/`Live` describe any of these cases; the environment `Stock` remains
fixed.

We find two possible prices a point can use. The worse is needed only
at points of exceptional times, and at a substantial distance from
the sites or for a fake masked well above its tiny scales.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Optic
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section
variable {cap : Hy ℝ} {x : Hy (V 4)} {g : Hy Fabric}

/-- Convert the through-stop vacuum statement to vanishing Ricci on
a neighborhood. -/
lemma RicFlat.germ (h : Ev (RicFlat cap g)) (hx : Stage cap x) :
    Ev (Coord.ricci (met g) =ᶠ[𝓝 x] 0) := by
  filter_upwards [h,hx.mem,hx.pos] with i h m p
  filter_upwards [isOpen_X.mem_nhds m,
    (contDiffAt_lat (k := 0) m).continuousAt.eventually (gt_mem_nhds p)] with y m p using h y m p

lemma RicFlat.vac (h : Ev (RicFlat cap g)) (hx : Stage cap x) (hl : Lit (met g) x) :
    Ev (∀ᶠ y in 𝓝 x, Source.Vacuum (met g) y) :=
  filter_all _ => ((¡(hl.metric)).and ¡(RicFlat.germ h hx)).mono fun _ m => ⟨m.1,m.2⟩

lemma Solid.germ {E : Type} {f g : Hy (V 4 → E)} (hx : Solid x)
    (h : Ev (EqOn f g X)) : Ev (f =ᶠ[𝓝 x] g) :=
  filter_all _ => (¡h).eventuallyEq_of_mem (isOpen_X.mem_nhds ¡(hx.nz))

lemma Arena.perturb {g G : Hy Met} (h : Arena cap g) (s : Ev (∀ x, (G x).IsSymm))
    (d : ∀ x : Hy (V 4), Stage cap x →
      ‖G x - g x‖ ≺[mac] 1 ∧ (∀ k : ℕ, Ev (ContDiffAt ℝ k (G - g) x))) :
    Arena cap G :=
  arena_of (fun x hx => (h hx).sound.perturb (s.mono (· x)) (d x hx).1)
    (fun x hx k => by
      filter_upwards [(d x hx).2 k,(h hx).cd k] with i m n
      simpa using m.add n)

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {α β : Budget} {A B R : Hy ℝ} {f g' : Hy (E → F)} {z : Hy E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.slack (h : AllJetAt β A f z) (hb : A ≺[β] B) :
    AllJetAt α B f z :=
  fun k => ⟨(h k).cd,by ugrow [(h k).bound,hb]⟩

lemma BJet.change (h : BJet β A R f z) (d : BJet β A R (g'-f) z) : BJet β A R g' z :=
  h.change_by d

lemma met_plus (f g : Fabric) : met (f + g) = met f + met g :=
  funext fun _ => map_add ..

lemma Perturb.solid [Zoom] [Depth] {d : Hy Kit} (h : Perturb d g) (hx : Solid x) :
    AllJetAt mac (r^4) (met g) x :=
  ((h.jet x hx.nz).back le_rfl hx).map mat

end

namespace Strong

/-- Environment data for the strong estimate. -/
structure Stock where
  d : Kit
  τ : ℝ
  mask : V 4 → ℝ
  sharp : Fabric
  shell : Fabric
  w : Fabric
  G : Fabric
  F : Fabric
  k : ℕ → Fabric
  H : Phases
  p : Fabric

namespace Stock

variable (s : Stock)
abbrev model := met s.d.g
abbrev mild := met s.sharp
abbrev actual := met (s.G + s.p)
abbrev fake := met (s.F + s.p)

/-- Increment before any masking or perturbation. -/
def K := met s.G - s.mild
end Stock

variable [Zoom] [Depth]

structure Basis (n : ℕ) (s : Hy Stock) : Prop
    extends StrongSetup s.d n s.τ s.mask s.sharp s.shell s.w s.G s.F s.k s.H where
  perturb : Perturb s.d s.p

structure Show extends Carton where
  floor : ℝ
  χ : V 4 → ℝ
  π : Met

structure Live (n : ℕ) (s : Hy Stock) (P : Hy Show) : Prop extends Basis n s where
  tuneBox : Tuned s.d P.floor P.toCarton
  bgSym : Ev (∀ x, (P.bg x).IsSymm)
  diffSym : Ev (∀ x, (P.g x).IsSymm)
  low {x : Hy (V 4)} : Solid x → AllJetAt poly r (P.bg - s.model) x
  tiny {x : Hy (V 4)} : Solid x → AllJetAt mac (r^4) P.π x
  active : Ev (P.bg = s.mild) ∨ Ev (P.χ = 0)
  split : Ev (EqOn P.diff (P.π + P.χ • s.K) X)
  cut {x : Hy (V 4)} : Solid x → BJet subp 1 (s.d.rel r x) P.χ x
  hole : Ev (∀ x ∈ X, s.d.rel r x < P.floor → P.χ x = 0)

variable {n : ℕ} {s : Hy Stock} {P : Hy Show} {x y : Hy (V 4)}
variable [Early] [Slow] [Deep]

-- Fixed throughout

set_option linter.unusedSectionVars false

namespace Basis

variable (h : Basis n s)
include h

lemma station : Station s.d.cap s.model := h.g.station _

lemma mildLow (hx : Solid x) : AllJetAt poly r (s.mild - s.model) x :=
  (((h.sharp.jet x hx.nz).back (mac_subp.trans subp_poly) hx).map mat).congr
    (.of_forall (.of_forall fun _ => (map_sub ..).symm))

lemma shellJet (hx : Solid x) :
    BJet subp (Real.sqrt b * r / s.d.rel r x) r (met s.shell) x :=
  ((h.shell.size x hx.nz).boost mac_subp hx (by tune [])).map mat

lemma heavy : Heavy s.w := h.remainder

lemma wJet (hx : Solid x) : BJet far r r (met s.w) x :=
  (h.remainder.cost hx (mac_subp.trans (subp_poly.trans poly_far))).map mat

lemma waves (hx : Solid x) : Ev (s.K =ᶠ[𝓝 x] met s.shell + met s.w) := by
  refine hx.germ ?_
  filter_upwards [h.actual] with i m x hx
  simp only [Stock.K,Stock.mild,met,Pi.sub_apply,m hx,Pi.add_apply,map_add]
  abel

lemma Kjet (hx : Solid x) : BJet subp (Real.sqrt b) r s.K x := by
  have a := (h.shellJet hx).mono (B := Real.sqrt b) (by tune [rel_tick s.d x])
  exact (show BJet _ _ _ (met s.shell + met s.w) x from
    a.add ((h.wJet hx).slack (by tune []))).congr_f (h.waves hx)

end Basis

/-! ## Performances

Also two homotopies `leg₁`, `leg₂` along the straight segments
model to sharp to actual. -/

namespace Stock

variable (s : Stock) (R L : ℝ)

def showFake : Show := { carton s.d R s.τ L s.mild s.fake with
  floor := s.τ
  χ := s.mask
  π := met s.p }

-- For the other shows no holes.

def openShow (bg g : Met) (a : ℝ) (π : Met) : Show :=
  { carton s.d R 0 L bg g with floor := 0, χ := fun _ => a, π := π }

def showActual : Show :=
  s.openShow R L s.mild s.actual 1 (met s.p)

def leg₁ (a : ℝ) : Met := s.model + a • (s.mild - s.model)

def leg₂ (a : ℝ) : Met := s.mild + a • (s.actual - s.mild)

def beginShow (a : ℝ) : Show :=
  s.openShow R L (s.leg₁ a) (s.leg₁ a) 0 0

def endShow (a : ℝ) : Show :=
  s.openShow R L s.mild (s.leg₂ a) a (a • met s.p)

lemma end_one : s.endShow R L 1 = s.showActual R L := by
  simp [endShow,showActual,leg₂]

end Stock

private lemma metSym (g : Hy Fabric) : Ev (∀ x, (met g x).IsSymm) :=
  .of_forall (met_symm _)

namespace Basis

variable (h : Basis n s)
include h

lemma doFake : Live n s (s.showFake r dial) := by
  refine ⟨h,tuned _ ?_ _ _,metSym _,metSym _,h.mildLow,h.perturb.solid,.inl (.of_forall rfl),
    ?_,?_,h.carve.inside⟩
  · have p : Ev (b ≤ 1) := by tune []
    filter_upwards [p,h.carve.range] with i p m using ⟨m.1.le,m.2.trans p⟩
  · filter_upwards [h.fake] with i m x hx
    change (s.fake - s.mild) x = _
    simp only [Stock.showFake,Stock.fake,Stock.K,Stock.mild,met,m hx,Pi.sub_apply,Pi.add_apply,
      Pi.smul_apply',map_add,map_smul,map_sub]
    abel
  · intro x hx
    exact (h.carve.jet x hx.nz).boost mac_subp hx (by ugrow [rel_tick s.d x])

variable {a : Hy ℝ}

omit h in
private lemma open_hole :
    Ev (∀ x ∈ X, s.d.rel r x < 0 → a = 0) :=
  filter_all _ => fun x _ m => absurd m (not_lt_of_ge ((¡r_pos).le.trans (s.d.scale_le_rel _ x)))

lemma doBegin (ha : a ≲[mac] 1) : Live n s (s.beginShow r dial a) := by
  have sy : Ev (∀ x, (s.leg₁ a x).IsSymm) :=
    .of_forall fun x => (met_symm _ _).add (((met_symm _ _).sub (met_symm _ _)).smul a)
  refine ⟨h,tuned _ (.of_forall ⟨le_rfl,zero_le_one⟩) _ _,sy,sy,?_,fun _ => .zero,
    .inr (.of_forall rfl),?_,fun _ => .zero,open_hole⟩
  · intro x hx
    change AllJetAt _ _ (s.leg₁ a - s.model) x
    simp only [Stock.leg₁,add_sub_cancel_left]
    exact ((h.mildLow hx).const_smul (ha.mono (mac_subp.trans subp_poly))).mono (by ugrow [])
  · exact .of_forall (by
      intro _ _ _
      change (s.leg₁ a - s.leg₁ a) _ = (0 + (0 : V 4 → ℝ) • s.K) _
      simp)

lemma doEnd (ha : a ≲[mac] 1) : Live n s (s.endShow r dial a) := by
  have sy : Ev (∀ x, (s.leg₂ a x).IsSymm) :=
    .of_forall fun x => (met_symm _ _).add (((met_symm _ _).sub (met_symm _ _)).smul a)
  refine ⟨h,tuned _ (.of_forall ⟨le_rfl,zero_le_one⟩) _ _,metSym _,sy,h.mildLow,
    (fun hx => ((h.perturb.solid hx).const_smul ha).mono (by ugrow [])),
    .inl (.of_forall rfl),?_,fun _ => .const (by tune [ha]),open_hole⟩
  refine .of_forall ?_
  intro _ x _
  change (s.leg₂ a - s.mild) x = a • met s.p x + a • s.K x
  rw [Stock.leg₂,Stock.actual,met_plus,add_sub_cancel_left, ← smul_add]
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Stock.K]
  congr 1
  abel

lemma doActual : Live n s (s.showActual r dial) := by
  simpa only [Stock.end_one] using h.doEnd (a := 1) .rfl

end Basis

namespace Live

variable (h : Live n s P)
include h

lemma cut_r (hx : Solid x) : BJet subp 1 r P.χ x :=
  (h.cut hx).restrict (by tune [rel_tick s.d x]) (by tune [rel_tick s.d x])

lemma tiny_r (hx : Solid x) : BJet mac (r^4) r P.π x :=
  (h.tiny hx).probe_at (by tune [])

lemma diffJet (hx : Solid x) : BJet subp (Real.sqrt b) r P.diff x := by
  have j : BJet subp (Real.sqrt b) r (P.χ • s.K) x :=
    ((h.cut_r hx).smul (h.Kjet hx)).mono (by tune [])
  have k : BJet subp (Real.sqrt b) r (P.π + P.χ • s.K) x :=
    (((h.tiny_r hx).mono_budget mac_subp).mono (by tune [])).add j
  exact k.congr_f (hx.germ h.split)

lemma bg : Station s.d.cap P.bg := by
  refine ⟨h.station.arena.perturb h.bgSym ?_,fun hx =>
    (h.station.jet hx).change_by ((h.low hx.solid).slack (by tune []))⟩
  exact fun _ hx => ⟨by tune [(h.low hx.solid).val], fun k => (h.low hx.solid k).cd⟩

lemma arena : Arena s.d.cap P.g :=
  h.bg.arena.perturb h.diffSym fun x hx =>
    ⟨show ‖P.diff x‖ ≺[mac] 1 by tune [(h.diffJet hx.solid).value],
      (h.diffJet hx.solid).regular (by tune [])⟩

lemma ric (hx : Stage s.d.cap x) :
    BJet mac (r^(0.97:ℝ)) r (Coord.ricci P.bg) x := by
  have j := Source.ricci_diff (h.station.arena hx) (h.bg.arena hx) (h.station.jet hx)
    ((h.low hx.solid).slack (B := r^(0.97:ℝ)) (by tune [])) (by tune [])
  refine AllJetAt.probe_at (j.congr ?_) (by tune [])
  filter_upwards [RicFlat.germ h.vacuum hx] with i m
  exact m.mono fun y hy => (by dsimp only; change Coord.ricci s.model y = 0 at hy; rw [hy,sub_zero])

end Live

lemma Basis.batch (h : Basis n s) : Arena s.d.cap (met s.G) :=
  h.doActual.bg.arena.perturb (metSym _) fun x hx =>
    ⟨show ‖s.K x‖ ≺[mac] 1 by tune [(h.Kjet hx.solid).value],
      (h.Kjet hx.solid).regular (by tune [])⟩

/-! ## Local prices -/

/-- Away from exceptional times, or at sufficiently tiny box width. -/
def Nominal (s : Hy Stock) (P : Hy Show) (x : Hy (V 4)) :=
  Calm s.w x ∨ P.D x ≺[far] 1

/-- Mask potentially active here. -/
def Awake (s : Hy Stock) (P : Hy Show) (x : Hy (V 4)) :=
  Ev (P.bg = s.mild) ∧ P.D x ≲[mac] s.d.rel r x

namespace Live

variable (h : Live n s P)
include h

lemma size (hx : Solid x) : Sizing (P.D x) (P.e x) := h.tuneBox.size hx

omit h in
lemma nominal_shift (hy : ‖y-x‖ ≺[mac] r ^ (0.05:ℝ))
    (hd : P.D y ≲[mac] P.D x) (m : Nominal s P x) :
    Nominal s P y :=
  m.imp (fun c => c.shift hy) (fun c => by tune [hd,c])

lemma awake_shift (hx : Solid x) (hy : ‖y-x‖ ≺[mac] P.D x)
    (aw : Awake s P x) : Awake s P y := by
  have d : ‖y-x‖ ≺[mac] s.d.rel r x := by ugrow [aw.2,hy]
  exact ⟨aw.1,by ugrow [h.tuneBox.near hx hy,rel_near hx d,aw.2]⟩

lemma silent (hx : Solid x) (aw : ¬Awake s P x) : Source.Silent P.toCarton P.π x := by
  have hk : Ev (P.χ =ᶠ[𝓝 x] 0) := by
    rcases h.active with e | e
    · have d : ¬ P.D x ≲[mac] s.d.rel r x := fun p => aw ⟨e,p⟩
      have p : Ev (s.d.rel r x < P.floor) := by
        ugrow [d,h.tuneBox.dist hx,h.tuneBox.floor,rel_tick s.d x]
      filter_upwards [p,hx.nz,h.hole] with i p m hole
      filter_upwards [(rel_cont _ _ m).eventually (gt_mem_nhds p),isOpen_X.mem_nhds m]
        with y p m using hole y m p
    · exact e.mono EventuallyEq.of_eq
  filter_upwards [hk,hx.germ h.split] with i k d
  filter_upwards [k,d] with y k d
  simp [d,k]

lemma common (hx : Stage s.d.cap x) {D ε : Hy ℝ} (sc : Sizing D ε) :
    Source.Common r D P.toCarton P.π x :=
  ⟨r_pos,sc.pos,sc.lo,sc.hi,h.bg.arena hx,(h.bg.jet hx).probe_at (by tune []),
    h.arena hx,h.tiny_r hx.solid⟩

end Live

lemma Live.nominal_w (h : Live n s P) (hx : Solid x) (m : Nominal s P x) (j : ℕ) :
    jnorm j (probe r (met s.w) x) 0 ≺[far] r / P.D x := by
  rcases m with c | c
  · have d : jnorm j (probe r (met s.w) x) 0 ≺[far] r := by
      apply boost_interpolate
      · intro y hy
        exact h.wJet (hx.perturb (by tune [hy]))
      · intro y hy
        change ‖mat (s.w y)‖ ≺[far] r
        vgrow [c y (by tune [hy])]
    tune [d,(h.size hx).tick]
  · tune [(h.wJet hx j).bound,c,(h.size hx).tick]

/-- Mask cost, cheap and expensive pulse costs, corresponding device costs. -/
def veil : Hy ℝ := b^(-0.005:ℝ)
def soft : Hy ℝ := b^(0.46:ℝ)
def hard : Hy ℝ := r^(-0.0001:ℝ)
def lowPrice : Hy ℝ := b^(0.43:ℝ)
def highPrice : Hy ℝ := r^(-0.0003:ℝ)

structure PacketCost (a A D ε : Hy ℝ) : Prop where
  amplitude : Amplitude fine ε A (Real.sqrt ε)
  payment : Source.Payment r D a veil ε A (Real.sqrt ε)
  edge : veil * a ≲[mac] A * Real.sqrt ε ^ 2 / ε

lemma PacketCost.cheap {D ε : Hy ℝ} (sc : Sizing D ε) : PacketCost soft lowPrice D ε := by
  unfold soft lowPrice
  refine ⟨⟨?_,?_,?_,?_,.rfl⟩,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    (try simp only [Source.amp, veil]) <;> tune [sc.tick]

lemma PacketCost.expensive {D ε : Hy ℝ} (sc : Sizing D ε) (d : 1 ≲[far] D) :
    PacketCost hard highPrice D ε := by
  unfold hard highPrice
  refine ⟨⟨?_,?_,?_,?_,.rfl⟩,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    (try simp only [Source.amp, veil]) <;> tune [sc.tick,d]

variable {a A D ε : Hy ℝ}

structure BandCost (s : Hy Stock) (P : Hy Show) (x : Hy (V 4))
    (D ε : Hy ℝ) : Prop where
  stage : Stage s.d.cap x
  sizing : Sizing D ε
  eqD : D ≐[mac] P.D x

inductive Volume (s : Hy Stock) (P : Hy Show) (x : Hy (V 4)) : Hy ℝ → Prop where
  | soft : Nominal s P x → Volume s P x soft
  | hard : Volume s P x hard

/-- Localized at an active point of the band. -/
def PulseCost (s : Hy Stock) (x : Hy (V 4)) (D a : Hy ℝ) :=
  BJet mac (Source.amp r D a) r s.K x

namespace Live

variable (h : Live n s P) (bd : BandCost s P x D ε)
include h bd

lemma pulse (aw : Awake s P x) (ha : Volume s P x @a) :
    PulseCost s x D a := by
  have hw : BJet mac (Source.amp r D a) r (met s.w) x := by
    cases ha
    rename_i m
    · intro j
      refine ⟨(h.wJet bd.stage.solid j).cd,?_⟩
      unfold Source.amp soft
      tune [h.nominal_w bd.stage.solid m j, bd.eqD,bd.sizing.tick]
    · apply (h.wJet bd.stage.solid).slack
      unfold Source.amp hard
      tune [bd.sizing.tick]
  have hs : BJet mac (Source.amp r D a) r (met s.shell) x := by
    apply (h.shellJet bd.stage.solid).slack
    cases ha
    · unfold Source.amp soft
      tune [bd.eqD,bd.sizing.tick,aw.2]
    · unfold Source.amp hard
      tune [bd.eqD,bd.sizing.tick,aw.2]
  exact BJet.congr_f (f := met s.shell + met s.w) (hs.add hw) (h.waves bd.stage.solid)

lemma active_cost (aw : Awake s P x) (ha : Volume s P x @a) :
    Source.Active r D a veil P.toCarton P.π s.K P.χ x := by
  refine ⟨?_,h.pulse bd aw ha,bd.stage.solid.germ h.split,?_,h.ric bd.stage⟩
  · refine ((h.cut bd.stage.solid).restrict (by tune [rel_tick s.d x]) ?_).slack ?_
    · tune [bd.eqD,aw.2]
    · unfold veil; tune []
  · filter_upwards [RicFlat.vac h.placed.vacuum bd.stage (h.batch bd.stage),aw.1] with i v e
    rwa [e,Stock.K,add_sub_cancel]

lemma packet (v : Volume s P x a) (p : PacketCost a A D ε) :
    Packet fine P.toCarton r D ε A (Real.sqrt ε) x := by
  apply (h.common bd.stage bd.sizing).packet (χ := P.χ) (K := s.K)
    mac_fine p.payment (.inl p.edge)
  by_cases aw : Awake s P x
  · exact .inr (h.active_cost bd aw v)
  · exact .inl (h.silent bd.stage.solid aw)

omit bd

lemma center (hx : Stage s.d.cap x) : BandCost s P x (P.D x) (P.e x) :=
  ⟨hx,h.size hx.solid,.rfl,.rfl⟩

include bd

lemma bandNear (d : ‖y-x‖ ≺[mac] P.D x) :
    BandCost s P y D ε :=
  ⟨bd.stage.perturb (by tune [d,(h.size bd.stage.solid).tick]),bd.sizing,
    by tune [bd.eqD,h.tuneBox.near bd.stage.solid d]⟩

omit bd

lemma ready_band (hx : Stage s.d.cap x)
    (v : Volume s P x @a) (p : PacketCost a A (P.D x) (P.e x)) :
    CartonReady fine A (Real.sqrt (P.e x)) P.toCarton x := by
  refine (h.tuneBox.boxed hx).ready p.amplitude h.bg h.arena (fun y dy => ?_)
  obtain ⟨d,i⟩ := (h.size hx.solid).footprint dy
  apply h.packet (h.bandNear (h.center hx) d) _ p
  cases v with
  | hard => exact .hard
  | soft m => exact .soft (nominal_shift (by tune [i]) (h.tuneBox.near hx.solid d).1 m)

lemma ready_normal (hx : Stage s.d.cap x) (m : Nominal s P x) :
    CartonReady fine lowPrice (Real.sqrt (P.e x)) P.toCarton x :=
  h.ready_band hx (.soft m) (.cheap (h.size hx.solid))

omit h in
lemma rare (m : ¬Nominal s P x) :
    (¬Calm s.w x) ∧ 1 ≲[far] P.D x := by
  obtain ⟨c,d⟩ := not_or.mp m
  exact ⟨c,by ugrow [d]⟩

lemma ready_rare (hx : Stage s.d.cap x) (m : ¬Nominal s P x) :
    CartonReady fine highPrice (Real.sqrt (P.e x)) P.toCarton x :=
  h.ready_band hx .hard (.expensive (h.size hx.solid) (rare m).2)

end Live

/-! ## Pointwise prices on stage -/

/-- A useful price working regardless of exceptional points. -/
def fall (r b D : ℝ) : ℝ := b ^ (0.4:ℝ) * (r/D) ^ (0.3:ℝ)

lemma fall_tick (sc : Sizing D ε) :
    Ev (0 < fall r b D) ∧ fall r b D ≲[subp] b^(0.4:ℝ) ∧
      r^(0.35:ℝ) ≲[subp] fall r b D := by
  unfold fall
  tune [sc.tick]

namespace Live

variable (h : Live n s P)
include h

lemma ready (hx : Stage s.d.cap x) :
    ∃ A : Hy ℝ, CartonReady fine A (Real.sqrt (P.e x)) P.toCarton x ∧
      A * Real.sqrt (P.e x) ≲[subp] fall r b (P.D x) := by
  unfold fall
  by_cases m : Nominal s P x
  · refine ⟨_,h.ready_normal hx m,?_⟩
    unfold lowPrice
    tune [(h.size hx.solid).tick]
  · refine ⟨_,h.ready_rare hx m,?_⟩
    unfold highPrice
    tune [(h.size hx.solid).tick,(rare m).2]

variable {t w : Hy ℝ} {z : Hy Phase}

lemma backgroundCost (hz : Mark s.d.cap t z) (proj : Bool) :
    AllJetAt mac (r^(0.97:ℝ)) (Function.uncurry (drift proj P.bg - drift proj s.model)) (t,z) :=
  h.station.drift_diff h.bg hz le_rfl (by tune []) ((h.low hz.stage.solid).slack (by tune [])) proj

lemma raw (hx : Solid x) : BJet subp (fall r b (P.D x)) r P.diff x := by
  have t := h.size hx
  have f := fall_tick t
  have j : BJet subp (fall r b (P.D x)) r P.π x := (h.tiny_r hx).slack (by tune [f])
  by_cases aw : Awake s P x
  swap
  · exact j.congr_f (h.silent hx aw)
  have w : BJet subp (fall r b (P.D x)) r (met s.w) x :=
    (h.wJet hx).slack (by unfold fall; tune [t.tick])
  have k : BJet subp (fall r b (P.D x)) r s.K x :=
    BJet.congr_f (f := met s.shell + met s.w)
      (((h.shellJet hx).mono (by unfold fall; tune [t.tick,aw.2])).add w)
      (h.waves hx)
  exact BJet.congr_f (f := P.π + P.χ • s.K) (j.add (((h.cut_r hx).smul k).mono (by tune [])))
    (hx.germ h.split)

lemma metric (hx : Solid x) :
    ‖P.g x - s.model x‖ ≲[subp] fall r b (P.D x) :=
  .vtrans (h.raw hx).value (by tune [(h.low hx).val, fall_tick (h.size hx)])

variable [Geometry.Kernel.API]

lemma slip (hx : Stage s.d.cap x) : Slip subp (fall r b (P.D x)) P.c x := by
  obtain ⟨_,j,i⟩ := h.ready hx
  exact fun _ hp => ((j.shift hp).mono fine_subp).trans (by tune [i,(h.size hx.solid).tick])

lemma seat (hx : Stage s.d.cap x) : Seat P.c x := by
  obtain ⟨_,j,_⟩ := h.ready hx
  exact ⟨j.regular,fun {_} hp => by tune [h.slip hx hp,fall_tick (h.size hx.solid)]⟩

lemma vertical (hx : Stage s.d.cap x) {p : Hy (V 3)} (hp : Solid p) :
    ‖Geometry.Kernel.vertical P.c (x,p)‖ ≲[subp] fall r b (P.D x) := by
  obtain ⟨_,j,i⟩ := h.ready hx
  exact ((j.vert hp).mono fine_subp).trans i

lemma value (hz : Mark s.d.cap t z) (hw : Ev (0 < w ∧ w ≤ 1)) (proj : Bool) :
    price w (P.drift proj t z - drift proj s.model t z) ≲[subp]
      (1+w/P.D (tx t z.1)) * fall r b (P.D (tx t z.1)) := by
  obtain ⟨_,j,i⟩ := h.ready hz.stage
  refine price_trans hw (((j.value hz.solid proj hw).mono fine_subp).trans (by ugrow [i])) ?_
  refine (price_le hw _).trans (((h.backgroundCost hz proj).val.mono mac_subp).trans ?_)
  have t := h.size hz.stage.solid
  tune [fall_tick t,hw,t.tick]

lemma fee_normal {β : Budget} (hz : Mark s.d.cap t z) (m : Nominal s P (tx t z.1))
    (hb : subp ≤ β) (hw : Ev (0 < w ∧ w ≤ 1)) (d : P.D (tx t z.1) ≲[β] w)
    (proj : Bool) (k : ℕ) :
    let D : Hy ℝ := P.D (tx t z.1)
    Owes β k ((w/D) * (r/D) * b^(0.4:ℝ)) r w (P.drift proj - drift proj s.model) t z := by
  have i := (h.ready_normal hz.stage m).owes hz.solid (fine_subp.trans hb)
    (h.tuneBox.fits hz.stage.solid hb hw d) proj k
  have t := (h.size hz.stage.solid).tick
  exact adjust_fee hw (by tune [t,d,hw,hb])
    ((h.backgroundCost hz proj).mono_budget (mac_subp.trans hb))
    (by tune [t,d,hw,hb]) (i.mono (by unfold lowPrice; tune [t,d,hw,hb]))

lemma fee_rare (hz : Mark s.d.cap t z) (m : ¬Nominal s P (tx t z.1))
    (hw : Ev (0 < w ∧ w ≤ 1)) (d : P.D (tx t z.1) ≲[far] w)
    (proj : Bool) (k : ℕ) :
    Owes far k (r^(0.999:ℝ)) r w (P.drift proj - drift proj s.model) t z := by
  have hb := subp_poly.trans poly_far
  have i := (h.ready_rare hz.stage m).owes hz.solid (fine_subp.trans hb)
    (h.tuneBox.fits hz.stage.solid hb hw d) proj k
  have t := (h.size hz.stage.solid).tick
  have a := (rare m).2
  exact adjust_fee hw (by tune [t,d,hw,a])
    ((h.backgroundCost hz proj).mono_budget (mac_subp.trans hb))
    (by tune [t,d,hw,a]) (i.mono (by unfold highPrice; tune [t,d,hw,a]))

lemma fee_skim (hz : Mark s.d.cap t z) (m : Nominal s P (tx t z.1))
    (hw : Ev (0 < w ∧ w ≤ 1)) (w' : w ≐[poly] 1)
    (d : P.D (tx t z.1) ≐[poly] 1)
    (skim : Skim poly r P.toCarton (tx t z.1) z.2)
    (k : ℕ) :
    ∃ M : Hy ℝ, M ≺[poly] r ∧
      Owes poly k M r w (P.drift true - drift true s.model) t z := by
  have u := h.size hz.stage.solid
  have g := skim.graze u.pos d (by tune [u.tick,d]) u.ep r_pos
  have j := (h.ready_normal hz.stage m).enlarge (fine_subp.trans subp_poly)
    (by unfold lowPrice; tune []) (by tune [u.tick,d])
  obtain ⟨N,n,i⟩ := j.owes_enhanced hz.solid g
    (h.tuneBox.fits hz.stage.solid subp_poly hw (by tune [d,w'])) k
  refine ⟨|N| + r^(1.5:ℝ),by tune [n,u.tick,d],?_⟩
  exact adjust_fee hw (by tune [w'])
    ((h.backgroundCost hz true).mono_budget (mac_subp.trans subp_poly))
    (by tune [w']) (i.mono (by tune [d,w']))

end Live

/-! ## Additional estimates in ordinary boxes -/

structure Plain (s : Hy Stock) (P : Hy Show) (x : Hy (V 4)) : Prop where
  stage : Stage s.d.cap x
  d : P.D x ≐[poly] 1

lemma Plain.rel (hx : Plain s P x) (aw : Awake s P x) : s.d.rel r x ≐[poly] 1 := by
  tune [aw.2,hx.d,rel_tick s.d x]

namespace Live

variable (h : Live n s P)
include h

lemma plain_move (hx : Plain s P x) (hd : ‖y-x‖ ≺[poly] 1) :
    Plain s P y ∧ P.D y ≐[mac] P.D x ∧ (Awake s P x ↔ Awake s P y) := by
  have d : ‖y-x‖ ≺[mac] P.D x := by tune [hd,hx.d]
  have st : Stage s.d.cap y := hx.stage.perturb (by tune [hd])
  have e := h.tuneBox.near hx.stage.solid d
  exact ⟨⟨st,by tune [e,hx.d]⟩,e,h.awake_shift hx.stage.solid d,
    h.awake_shift st.solid (by tune [e,d.vsymm])⟩

lemma nominal_move (hx : Plain s P x) (m : Nominal s P x)
    (hd : ‖y-x‖ ≲[poly] r^(0.07:ℝ)) :
    Nominal s P y :=
  nominal_shift (by tune [hd]) (h.plain_move hx (by tune [hd])).2.1.1 m

variable (hx : Plain s P x)
include hx

lemma day (bd : BandCost s P x D ε) (m : Nominal s P x) :
    BJet poly r r P.diff x ∧ BJet poly 1 r (P.signal D) x := by
  have p := h.packet bd (.soft m) (.cheap bd.sizing)
  have b := fine_subp.trans subp_poly
  exact ⟨(p.incr.mono_budget b).mono (by unfold lowPrice; tune [bd.sizing.tick,bd.eqD,hx.d]),
    (p.signal.mono_budget b).mono (by unfold lowPrice; tune [bd.sizing.tick])⟩

lemma garden (bd : BandCost s P x D ε) (m : Nominal s P x) (aw : Awake s P x) :
    Source.Garden poly r D soft veil P.toCarton P.π s.K P.χ x := by
  refine ⟨mac_subp.trans subp_poly,(PacketCost.cheap bd.sizing).payment.toSizes,?_,?_⟩
  · unfold soft veil; tune [bd.eqD,hx.d]
  · intro y dy
    obtain ⟨hy,_,e⟩ := h.plain_move hx (y := y) (by tune [dy])
    have c := h.bandNear bd (y := y) (by tune [hx.d,dy])
    have k := h.nominal_move hx m (y := y) (by tune [dy])
    exact ⟨h.common hy.stage bd.sizing,h.active_cost c (e.mp aw) (.soft k),
      h.bg.jet hy.stage,(h.day hy c k).2⟩

omit hx in
lemma quiet (bd : BandCost s P x D ε) (aw : ¬Awake s P x) :
    BJet mac (r^4) r P.diff x ∧ BJet mac (r^2) r (P.signal D) x :=
  have he := h.silent bd.stage.solid aw
  ⟨(h.tiny_r bd.stage.solid).congr_f he,(h.common bd.stage bd.sizing).silent_est he⟩

lemma ddiff (m : Nominal s P x) : ‖fderiv ℝ P.diff x‖ ≲[poly] 1 :=
  ((h.day hx (h.center hx.stage) m).1.fder (by tune [])).value.trans (by tune [])

lemma ddiff_rare (m : ¬Nominal s P x) :
    ‖fderiv ℝ P.diff x‖ ≲[far] r^(-0.001:ℝ) := by
  have i := h.center hx.stage
  have p := h.packet i .hard (.expensive i.sizing (rare m).2)
  exact (((p.incr.fder (by tune [])).value).mono
    (fine_subp.trans (subp_poly.trans poly_far))).trans (by
      unfold highPrice
      tune [hx.d,i.sizing.tick])

variable (m : Nominal s P x) (aw : Awake s P x)
include m aw

lemma garden0 : Source.Garden poly r (P.D x) soft veil P.toCarton P.π s.K P.χ x :=
  h.garden hx (h.center hx.stage) m aw

lemma K0 : BJet poly r r s.K x :=
  (h.garden0 hx m aw).wave _ (by simp only [sub_self,norm_zero]; tune [])

lemma dK : ‖fderiv ℝ s.K x‖ ≲[poly] 1 :=
  ((h.K0 hx m aw).fder (by tune [])).value.trans (by tune [])

omit aw in
lemma edge : ‖fderiv ℝ s.K x - fderiv ℝ (met s.shell) x‖ ≺[poly] 1 := by
  have x₀ := hx.stage.solid
  have rn : Ev (r ≠ 0) := by tune []
  have w := h.wJet x₀
  have j : PJet far 1 (jnorm 1 (probe r (met s.w) x) 0) r (met s.w) x :=
    ⟨(w 1).cd,.rfl⟩
  have e : Ev (‖fderiv ℝ s.K x - fderiv ℝ (met s.shell) x‖ = ‖fderiv ℝ (met s.w) x‖) := by
    filter_upwards [h.waves x₀,(h.shellJet x₀).regular rn 1,w.regular rn 1] with i e j k
    rw [e.fderiv_eq, fderiv_add (j.differentiableAt (by simp)) (k.differentiableAt (by simp)),
      add_sub_cancel_left]
  tune [e,(j.fder rn (k := 0)).value,h.nominal_w x₀ m 1,hx.d]

lemma masked {v : Hy (V 4)} (hv : ‖v‖ ≲[poly] 1) :
    ‖fderiv ℝ P.diff x v - P.χ x • fderiv ℝ s.K x v‖ ≺[poly] 1 := by
  have x₀ := hx.stage.solid
  have χ : AllJetAt poly 1 P.χ x := BJet.back ((h.cut x₀).mono_budget subp_poly) (hx.rel aw).2
  have j := h.K0 hx m aw
  have t := h.tiny x₀
  have e : Ev (fderiv ℝ P.diff x v - P.χ x • fderiv ℝ s.K x v =
      fderiv ℝ P.π x v + fderiv ℝ P.χ x v • s.K x) := by
    filter_upwards [x₀.germ h.split,(χ 1).cd,j.regular (by tune []) 1,(t 1).cd]
      with i e c k p
    have u := c.differentiableAt (by simp)
    have w := k.differentiableAt (by simp)
    rw [e.fderiv_eq,fderiv_add (p.differentiableAt (by simp)) (u.smul w),fderiv_smul u w]
    rw [add_apply, add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  vgrow [e,j.value,t.fderiv.val,χ.fderiv.val,hv,mac_subp,subp_poly,poly_far,r_tick,r_small]

end Live

end Strong
end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
