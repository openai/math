module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.RiseFooting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Renewal away from the apertures

* Improvement mechanism using a density splice and short evolution.
* Geometry of shrinking chambers for a run.
* Actual pairs of corridors and proof of the solver contract
  assuming some numerical and base field estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Repeated splicing on shrinking corridors

Abstract solver mechanism (one run, possibly union of corridors).
In each improvement:

* Take current residual, mask to preserve its price on the whole annulus.
* Want to null it on smaller corridors but not spend anything above. So
  splice the masked residual against zero along a level strip, in the
  quiet divergence. Jacobi response pays the cutoff cost, with no
  lateral boundary expense on these corridors since we can go all
  the way to an aperture. (We work throughout with spacetime
  densities and needn't single out the plate data.) Assumption:
  actual metric very close to quiet, relative to desired improvement.
* Ask the radial sweep to add approximately the negative of this splice.
  Collect remaining components on the smaller corridors, using that
  through the strip there is still a **good divergence**. On these
  corridors the equation becomes better!
* Repeat finitely many times for an arbitrarily large gain, gliding
  the apertures and shrinking the level interval.

Finiteness here refers to a construction inside the zoom calculus:
the price gains and geometric shrinkages are standard real numbers.

-/

section

open ZoomCalc Ultra

namespace Nebula.Splice
open Campaign Campaign.Smear Course Set
open EE.Spot

variable [Zoom]
variable {w : Window} {s : K → K → Prop} {U : Set K4} {f g : Bed}

theorem wx_add (h : w.HasWx f) (k : w.HasWx g) : w.HasWx (f+g) :=
  fun _ _ a b _ c => (h _ _ a b _ c).add (k _ _ a b _ c)

theorem reg_add (h : w.Reg f) (k : w.Reg g) : w.Reg (f+g) :=
  ⟨wx_add h.wx k.wx, fun _ _ hx => (h.symm _ _ hx).add (k.symm _ _ hx), h.lifts.add k.lifts⟩

theorem deck_add (h : Deck s U f) (k : Deck s U g) : Deck s U (f+g) where
  period _ _ hx _ _ d := by
    simp only [Pi.add_apply, h.period _ _ hx _ _ d, k.period _ _ hx _ _ d]
  axial _ _ hx _ := by
    simp only [Pi.add_apply, h.axial _ _ hx, k.axial _ _ hx, mul_add, add_mul]

theorem wx_sub (h : w.HasWx f) (k : w.HasWx g) : w.HasWx (f-g) :=
  fun _ _ a b _ c => (h _ _ a b _ c).sub (k _ _ a b _ c)

theorem reg_sub (h : w.Reg f) (k : w.Reg g) : w.Reg (f-g) :=
  ⟨wx_sub h.wx k.wx, fun _ _ hx => (h.symm _ _ hx).sub (k.symm _ _ hx), h.lifts.sub k.lifts⟩

theorem deck_sub (h : Deck s U f) (k : Deck s U g) : Deck s U (f-g) where
  period _ _ hx _ _ d := by
    simp only [Pi.sub_apply, h.period _ _ hx _ _ d, k.period _ _ hx _ _ d]
  axial _ _ hx _ := by
    simp only [Pi.sub_apply, h.axial _ _ hx, k.axial _ _ hx, mul_sub, sub_mul]

theorem fix_add {r : Sweep w} (h : r.Fix f) (k : r.Fix g) : r.Fix (f+g) where
  wx := wx_add h.wx k.wx
  symm _ _ := (h.symm ..).add (k.symm ..)
  deck := deck_add h.deck k.deck
  width := ⟨h.width.lifts.add k.width.lifts, fun _ => (h.width.hol _).add (k.width.hol _)⟩
  price _ _ := (h.price _ _).add (k.price _ _)
  support v x ne := by
    by_cases eq : f v x = 0
    · exact k.support v x (by simpa [eq] using ne)
    · exact h.support _ _ eq

theorem fix_zero (r : Sweep w) : r.Fix 0 where
  wx := fun _ _ _ _ _ _ => Hol.const _
  symm _ _ := Matrix.isSymm_zero
  deck := ⟨by simp, by simp⟩
  width := ⟨.const _, fun _ => .const _⟩
  price _ _ := Price.zero
  support := by simp

structure Mask (w : Window) (m : K4 → K) : Prop where
  wx : Wrapped w (fun z => m z.2)
  lifts : LiftsOn m w.zone
  shift (t) {x} : x ∈ w.zone → m (AxK.shiftT t x) = m x
  rot (t) {x} : x ∈ w.zone → m (AxK.rot t x) = m x
  price {x} : x ∈ w.zone → Price 0 (m x)

def masked (m : K4 → K) (f : Bed) : Bed := fun v x => m x • f v x

variable {m : K4 → K}

theorem Mask.reg (h : Mask w m) (k : w.Reg f) : w.Reg (masked m f) where
  wx := fun _ _ a b _ c => (h.wx _ _ a b _ c).smul (k.wx _ _ a b _ c)
  lifts := (h.lifts.comp LiftsOn.id.snd (fun _ hz => hz.2)).smul k.lifts
  symm _ _ hx := (k.symm _ _ hx).smul _

theorem Mask.deck (h : Mask w m) (k : Deck s w.zone f) :
    Deck s w.zone (masked m f) where
  period _ _ hx _ _ d := by
    rw [masked, h.shift _ hx, k.period _ _ hx _ _ d]; rfl
  axial _ _ hx _ := by
    rw [masked, h.rot _ hx, k.axial _ _ hx, masked, mul_smul_comm, smul_mul_assoc]

def Cost (p : ℝ) (f : Bed) (U : Set K4) : Prop :=
  ∀ v x, x ∈ U → Price p (f v x)

def Close (p : ℝ) (f g : Bed) : Prop :=
  ∀ v x, Price p (f v x - g v x)

theorem Cost.mono {p q} (h : Cost p f U) (l : q ≤ p) : Cost q f U :=
  fun _ _ hx => (h _ _ hx).mono l

theorem Cost.subset {p U'} (h : Cost p f U) (l : U' ⊆ U) : Cost p f U' :=
  fun _ _ hx => h _ _ (l hx)

theorem Close.mono {p q} (h : Close p f g) (l : q ≤ p) : Close q f g :=
  fun _ _ => (h _ _).mono l

theorem Close.trans {p k} (h : Close p f g) (j : Close p g k) : Close p f k :=
  fun v x => sub_add_sub_cancel (f v x) (g v x) _ ▸ (h v x).add (j v x)

theorem Mask.cost {p} (h : Mask w m) (k : Cost p f U)
    (hu : ∀ x ∈ w.zone, m x ≠ 0 → x ∈ U) :
    Cost p (masked m f) w.zone := by
  intro v x hx
  unfold masked
  by_cases eq : m x = 0
  · rw [eq, zero_smul]; exact Price.zero
  · exact ((h.price hx).smul (k _ _ (hu _ hx eq))).mono (zero_add p).ge

theorem Rig.level_peer (h : Rig w s) {x y} (hx : x ∈ w.zone) (hy : y ∈ disc w.width x) :
    Peer (w.b.level x) (w.b.level y) := by
  obtain ⟨a, d⟩ := h.level_cost hx
  have b := Door.high_level h.regular ((mem_disc.mp hy).mono (by
    linarith only [h.chain _ d, h.fee_pos]) (q := cost (w.b.level x)+_))
  exact ⟨(Fuzzy.refl _).perturb_right a.low b, (Fuzzy.refl _).perturb a.low b⟩

/-! ## Model residual -/

structure Book (w : Window) where
  sweep : Sweep w
  Λ : K
  gain : ℝ
  cap : ℝ
  inlet : Bed
  residual : Bed → Bed
  exterior : Set K4

namespace Book
variable (b : Book w)

def base (h : Bed) := b.inlet + h
def extras (h : Bed) := b.residual h - bare b.Λ (b.base h)
abbrev shifts := b.sweep.shifts
abbrev floor := b.sweep.p
abbrev Fix := b.sweep.Fix

structure Valid : Prop extends Loom w b.shifts b.exterior where
  lam : Price (-w.fee) b.Λ
  room : 1e9 * w.width ≤ b.gain
  gain_floor : b.gain ≤ b.floor
  sound {h} : b.Fix h → w.Sound (b.base h)
  deck {h} : b.Fix h → Deck b.shifts w.zone (b.base h)
  small {h} : b.Fix h → Cost (2*b.gain) (b.base h - fun _ => w.b.gCart) w.zone
  reg {h} : b.Fix h → w.Reg (b.residual h)
  symmetry {h} : b.Fix h → Deck b.shifts w.zone (b.residual h)
  lip {h h'} : b.Fix h → b.Fix h' → ∀ {p}, Close p h h' →
    Cost (min b.cap (p+b.gain)) (b.extras h - b.extras h') w.zone

def div (g f : Bed) (v) := divDen (g v) (f v)
def quiet (w : Window) : Bed := fun _ => w.b.gCart

def Paid (h : Bed) (X : Set K4) (p : ℝ) : Prop :=
  b.Fix h ∧ Cost p (b.residual h) X

/-- Recovery is local to a corridor and a cap. -/
structure Reading (C : ℝ) (U : Set K4) : Prop where
  sub : U ⊆ w.zone
  recover {h p} : b.Paid h U p →
    ∀ v x, x ∈ U →
      Price (min C (p+b.gain)) (div (b.base h) (b.residual h) v x)

variable {b} {p q C : ℝ} {h k : Bed}

theorem Paid.mono (a : b.Paid h U p) (l : q ≤ p) : b.Paid h U q :=
  ⟨a.1, a.2.mono l⟩

namespace Valid

variable [SmearTheory] (a : b.Valid)
include a

/-- The extras gain gives an improvement if nothing was done locally.
In general we lose a bit. -/
theorem compare (i : b.Fix h) (j : b.Fix k) (l : Close p h k)
    (v) {x} (hx : x ∈ w.zone) {r}
    (g : ∀ y ∈ disc w.width x, Price r (h v y - k v y))
    (pq : q ≤ min b.cap (p+b.gain)) (rq : q ≤ r-10000*w.width) :
    Price q (b.residual h v x - b.residual k v x) := by
  have e := (SmearTheory.lip_bare a.toGood (a.sound i) (a.sound j)
    a.lam (v := v) (p := r) hx (by simpa [base] using g)).1
  have d := ((a.lip i j l v x hx).mono pq).add (e.mono rq)
  simp only [extras, Pi.sub_apply] at d
  rwa [sub_sub_sub_comm, sub_add_cancel] at d

theorem noisy (i : b.Fix h) (j : b.Fix k) (l : Close p h k)
    (pq : q ≤ b.cap) (rq : q ≤ p-10000*w.width) :
    Cost q (b.residual h - b.residual k) w.zone :=
  fun _ _ hx => a.compare i j l _ hx (fun _ _ => l _ _)
    (le_min pq (by linarith only [a.width, a.fee_pos, a.room, rq])) rq

/-- Recovery also works in the quiet connection. -/
theorem recover (r : b.Reading C U) (i : b.Paid h U p)
    (v) {x} (hx : x ∈ U) (l : q ≤ C) (pq : q ≤ p+b.gain) :
    Price q (div (quiet w) (b.residual h) v x) := by
  have z := r.sub hx
  have d := (SmearTheory.lip_bare a.toGood (a.sound i.1)
    (SmearTheory.sound_cart a.toGood) a.lam (v := v) z
    (fun _ hy => a.small i.1 _ _ (SmearTheory.wide a.toGood z hy))).2
  rw [← sub_sub_self (div (b.base h) (b.residual h) v x)
    (div (quiet w) (b.residual h) v x)]
  apply ((r.recover i v x hx).mono (le_min l pq)).sub
  intro j
  simp only [Pi.sub_apply, div, divDen, EE.divDen, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← sub_mul]
  exact Price.sum fun _ _ => .sum fun _ _ =>
    (((d.apply j).apply _ |>.apply _).mul ((i.2 _ _ hx).entry _ _)).mono
      (by linarith only [a.width, a.fee_pos, a.room, pq])

end Valid

/-! ## Geometry for a step -/

/-- Lower sweep bound, sweep top taper, angular/radial mask, final level cut.
The mask preserves current prices; the cut is used for the splice. -/
structure Drill where
  l : K
  t : K
  t' : K
  mask : K4 → K
  cut : K → K

variable (b)

structure Arm (C : ℝ) (X : Set K4) (d : Drill) (lo up : K) (U : Set K4) : Prop where
  sector : w.Sector lo up U
  sub : U ⊆ X
  exterior : U ⊆ b.exterior
  low : ∀ x ∈ U, Fuzzy d.l (w.b.level x)
  high : Fuzzy d.t' up
  one : ∀ x ∈ U, ∀ᶠ y in nhdsZ x, d.mask y = 1
  reading : b.Reading C U

structure Gap (C : ℝ) (X X' : Set K4) (d : Drill) : Prop where
  levels : ¬Fuzzy d.l w.l ∧ ¬Fuzzy d.t d.l ∧ ¬Fuzzy d.t' d.t ∧ ¬Fuzzy w.u d.t'
  top : Fuzzy d.t' b.sweep.t'
  mask : Mask w d.mask
  support : ∀ x ∈ w.zone, d.mask x ≠ 0 → x ∈ X
  cut : (drum w b.shifts).Air 0 (probe w d.cut)
  free : ∀ t, Fuzzy d.t t → d.cut t = 0
  one : ∀ x ∈ X', ∀ t, Peer (w.b.level x) t → d.cut t = 1
  arms : ∀ x ∈ X', ∃ lo up U, x ∈ U ∧ b.Arm C X d lo up U

/-! ## Sweep step -/

def step (d : Drill) (p : ℝ) : Sweep w where
  shifts := b.shifts
  l' := d.l
  t := d.t
  t' := d.t'
  p := p - b.gain / 100
  q := p + b.gain / 2

def aim (h Q k : Bed) : Bed := b.residual (h+k) - b.residual h + Q

set_option genSizeOf false
set_option genInjectivity false

structure Run (C : ℝ) (X X' : Set K4) (d : Drill) (h : Bed) (p : ℝ) (Q : Bed) : Prop
    extends b.Valid, b.Gap C X X' d where
  paid : b.Paid h X p
  lower : b.floor + b.gain ≤ p
  upper : p + b.gain ≤ C
  highest : C ≤ b.cap
  crate : Crate w b.shifts (p - 4*w.width) Q
  match_cut : ∀ v x, x ∈ w.zone → FlatCut d.cut (w.b.level x) →
    Q v x = d.cut (w.b.level x) • masked d.mask (b.residual h) v x
  div_cut : ∀ v x, x ∈ w.zone → x ∈ b.exterior →
    div (quiet w) Q v x =
    d.cut (w.b.level x) • div (quiet w) (masked d.mask (b.residual h)) v x

variable {b} {X X' : Set K4} {d : Drill} {Q : Bed}

section
variable [SmearTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory] [SolveTheory] [ElemTheory]
variable [AxK.Theory] [Geo.Locate] [EE.Theory]

theorem Valid.run (a : b.Valid) (g : b.Gap C X X' d) (i : b.Paid h X p)
    (l : b.floor + b.gain ≤ p) (r : p + b.gain ≤ C) (u : C ≤ b.cap) :
    ∃ Q, b.Run C X X' d h p Q := by
  have k : Crate w b.shifts p (masked d.mask (b.residual h)) :=
    ⟨g.mask.reg (a.reg i.1), g.mask.deck (a.symmetry i.1), g.mask.cost i.2 g.support⟩
  obtain ⟨_, e, j, o⟩ := a.toLoom.cut k g.cut
  exact ⟨_, a, g, i, l, r, u, e, j, o⟩
end

namespace Run
variable (r : b.Run C X X' d h p Q)
include r
local notation "t" => b.step d p

local macro "scale " r:ident : tactic =>
  `(tactic| (try dsimp only [step]) <;> linarith only [($r).width, ($r).fee_pos,
      ($r).room, ($r).gain_floor, ($r).lower, ($r).upper, ($r).highest])

theorem cumul (i : (t).Fix k) : b.Fix (h+k) := by
  apply fix_add r.paid.1
  have l : b.floor ≤ (t).p := by scale r
  exact { i with
    price := fun _ _ => (i.price _ _).mono l
    support := fun _ _ e => ⟨(i.support _ _ e).1, fun a => (i.support _ _ e).2 (r.top.trans a)⟩ }

omit r in
theorem close (i : (t).Fix k) : Close (t).p (h+k) h :=
  fun _ _ => by simpa using i.price _ _

variable [SmearTheory]

omit r [SmearTheory] in
private theorem flip {a b : K} (h : ¬Fuzzy b a) : Fuzzy a b :=
  Fuzzy.of_le (le_of_not_ge (fun k => h (Fuzzy.of_le k)))

theorem untouched (i : (t).Fix k) {a}
    (l : Fuzzy d.t a)
    (dead : ∀ v x, Fuzzy a (w.b.level x) → k v x = 0)
    (v) {x} (hx : x ∈ w.zone) (u : Fuzzy a (w.b.level x)) :
    Price (t).q (b.aim h Q k v x) := by
  have e := r.free _ (l.trans u)
  have z := r.match_cut v x hx (fun _ peer => (r.free _ ((l.trans u).trans peer.1)).trans e.symm)
  rw [e, zero_smul] at z
  simp only [aim, Pi.add_apply, Pi.sub_apply, z, add_zero]
  refine r.compare (r.cumul i) r.paid.1 (close i) v hx (r := p+b.gain) ?_ (le_min ?_ ?_) ?_
  · intro y hy
    rw [Pi.add_apply, Pi.add_apply, dead _ _ (u.trans (r.level_peer hx hy).1), add_zero, sub_self]
    exact Price.zero
  all_goals scale r

theorem spec : (t).Spec b.Λ (b.base h) (b.aim h Q) where
  lam := r.lam
  order := r.levels
  room := by scale r
  sound := r.sound r.paid.1
  deck := r.deck r.paid.1
  regular _ i := reg_add (reg_sub (r.reg (r.cumul i)) (r.reg r.paid.1)) r.crate.reg
  deck_out _ i :=
    deck_add (deck_sub (r.symmetry (r.cumul i)) (r.symmetry r.paid.1)) r.crate.deck
  start _ _ hx := by
    rw [aim, add_zero, sub_self, zero_add]
    exact (r.crate.price _ _ hx).mono (by scale r)
  lip k k' i j q _ f v x hx := by
    have l : Close q (h+k) (h+k') := by intro _ _; simpa using f _ _
    have e := r.lip (r.cumul i) (r.cumul j) l v x hx
    have eq k : b.aim h Q k v x - bare b.Λ (b.base h+k) v x =
        b.extras (h+k) v x - (b.residual h v x - Q v x) := by
      simp only [extras, aim, base, add_assoc, Pi.add_apply, Pi.sub_apply]; abel
    rw [eq, eq, sub_sub_sub_cancel_right]
    exact e.mono (min_le_min (by scale r) (by scale r))
  untouched _ i _ a _ dead _ _ hx u := r.untouched i (flip a) dead _ hx (flip u)

theorem pay_step (i : (t).Fix k) :
    Cost (p-b.gain/20) (b.residual (h+k) - b.residual h) w.zone :=
  r.noisy (r.cumul i) r.paid.1 (close i) (by scale r) (by scale r)

variable [Cal.ZoomTheory] {lo up : K}

/-- Arm includes the region where we collect, **also** through and
above the transition strip. Thanks to the splice we can use divergence
there. -/
theorem arm_div (i : (t).Fix k) (a : b.Arm C X d lo up U) (v) {x} (hx : x ∈ U) :
    Price (t).q (div (quiet w) (b.aim h Q k) v x) := by
  have j : b.Paid h U p := ⟨r.paid.1, r.paid.2.subset a.sub⟩
  have j' : b.Paid (h+k) U (p-b.gain/20) := by
    refine ⟨r.cumul i, fun s y hy => ?_⟩
    rw [← sub_add_cancel (b.residual (h+k) s y) (b.residual h s y)]
    exact (r.pay_step i _ _ (a.sector.subset hy)).add ((j.2 s y hy).mono (by scale r))
  have l : (t).q ≤ C := by scale r
  have o := r.recover a.reading j v hx l (by scale r)
  have o' := r.recover a.reading j' v hx l (by scale r)

  have z := a.sector.subset hx
  have nice {f} (hf : w.Reg f) := Cal.niceM_zoom.mpr (reg_hol r.toGood hf v z)
  have n := nice (r.reg j.1)
  have n' := nice (r.reg j'.1)

  change Price _ (divDen _ (fun y => b.residual (h+k) v y - b.residual h v y + Q v y) _)
  rw [(divDen_linear _).add (n'.sub n) (nice r.crate.reg),
    (divDen_linear _).sub n' n]
  apply (o'.sub o).add
  change Price _ (div _ Q v x)
  have eq : div (quiet w) (b.residual h) v x =
      div (quiet w) (masked d.mask (b.residual h)) v x :=
    (divDen_linear _).congr n ((a.one x hx).mono fun _ e => by simp [masked, e])
  rw [r.div_cut _ _ z (a.exterior hx), ← eq]
  have val : Price 0 (d.cut (w.b.level x)) := by
    obtain ⟨q, hq, rfl⟩ := r.onto z
    rw [r.cartesian (r.band hq)]
    exact r.toGap.cut.price (0, q) ⟨trivial, hq⟩
  exact (val.smul o).mono (zero_add _).ge

theorem advance :
    ∃ g, b.Paid g X' (p + b.gain/4) ∧ Close (t).p g h := by
  obtain ⟨k, i, proj⟩ := SmearTheory.smear r.toGood r.spec
  refine ⟨_, ⟨r.cumul i, ?_⟩, close i⟩
  intro v x hx
  obtain ⟨lo, up, U, z, a⟩ := r.arms _ hx
  have m := r.one _ hx
  have e := m _ (.refl _)
  have s := r.match_cut v x (a.sector.subset z) (fun _ l => (m _ l).trans e.symm)
  have kx : d.mask x = 1 := NearZ.mem (S := {y | d.mask y = 1}) (a.one x z)
  rw [e, masked, kx, one_smul, one_smul] at s
  rw [show b.residual (h+k) v x = b.aim h Q k v x by simp [aim, s]]

  have l := SmearTheory.collect (p := p-b.gain/20) (q := (t).q-w.fee) r.toGood
    (SmearTheory.sound_cart r.toGood) (r.spec.regular _ i) a.sector
  refine (l ?_ ?_ ?_ ?_ v x z).mono (by scale r)
  · intro _ _ hy
    exact (r.pay_step i _ _ (a.sector.subset hy)).add
      ((r.crate.price _ _ (a.sector.subset hy)).mono (by scale r))
  · exact fun _ _ hy => proj _ _ (a.sector.subset hy) (a.low _ hy)
  · intro _ _ hy eq
    refine (r.untouched i (flip r.levels.2.2.1) ?_ _ (a.sector.subset hy)
      (eq.symm ▸ a.high)).mono (by scale r)
    exact fun _ _ g => by_contra fun ne => (i.support _ _ ne).2 g
  · exact fun _ hq _ _ _ hy => (r.arm_div i a _ hy).mono (by linarith only [hq.2, r.fee_pos])

end Run

variable [SmearTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory] [SolveTheory] [ElemTheory]
variable [AxK.Theory] [Geo.Locate] [EE.Theory]

/-- Iteration with arbitrarily fine standard shrinkage. -/
theorem Valid.train (a : b.Valid) {X : ℝ → Set K4} {u v : ℝ}
    (gaps : ∀ t, 0 ≤ t → ∀ s, t < s → s ≤ 1 → ∃ d, b.Gap C (X t) (X s) d)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (i : b.Paid h (X u) p) (l : b.floor + b.gain ≤ p) (pq : p ≤ q)
    (qC : q + b.gain ≤ C) (cap : C ≤ b.cap) :
    ∃ g, b.Paid g (X v) q ∧ Close (p-b.gain/100) g h := by
  let δ := b.gain / 4
  have d : 0 < δ := by dsimp [δ]; linarith only [a.width, a.fee_pos, a.room]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q < p + n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/δ)
    exact ⟨n, by linarith only [(div_lt_iff₀ d).mp hn]⟩
  induction n generalizing u h p with
  | zero => simp at hn; exact (not_lt.mpr pq hn).elim
  | succ n ih =>
    have step s (us : u < s) (hs : s ≤ 1) :
        ∃ g, b.Paid g (X s) (p+δ) ∧ Close (p-b.gain/100) g h := by
      obtain ⟨_, g⟩ := gaps u hu _ us hs
      obtain ⟨_, r⟩ := a.run g i l ((add_le_add_left pq _).trans qC) cap
      exact r.advance
    rcases le_total q (p+δ) with t|t
    · obtain ⟨_, j, c⟩ := step _ huv hv
      exact ⟨_, j.mono t, c⟩
    · obtain ⟨_, s, r⟩ := exists_between huv
      obtain ⟨_, j, c⟩ := step _ s (r.le.trans hv)
      obtain ⟨_, k, e⟩ := ih (hu.trans s.le) r j (by linarith only [l, d]) t
        (by push_cast at hn; linarith only [hn])
      exact ⟨_, k, (e.mono (by linarith only [d])).trans c⟩

end Book
end Nebula.Splice
end

/-!
# Chamber geometry for gliding apertures

Regions stable on windows, and shrinking with controlled cutoffs.
Build the geometry of an iteration by choosing a shrinking
family covered by some of the basic sectors.

-/

section

open ZoomCalc Ultra

namespace Nebula.Splice
open Campaign Campaign.Smear T.Glide Course Set

variable [Zoom] {w : Window} {s : K → K → Prop} {A B A' B' : Set K4}

theorem Mask.mul {m n} (h : Mask w m) (g : Mask w n) : Mask w (fun x => m x * n x) where
  wx := fun _ _ p q _ d => (h.wx _ _ p q _ d).mul (g.wx _ _ p q _ d)
  lifts := h.lifts.mul g.lifts
  shift _ _ hx := by rw [h.shift _ hx, g.shift _ hx]
  rot _ _ hx := by rw [h.rot _ hx, g.rot _ hx]
  price hx := by simpa using (h.price hx).mul (g.price hx)

theorem Mask.compl {m} (h : Mask w m) : Mask w (fun x => 1 - m x) where
  wx := fun _ _ p q _ d => (Hol.const _).sub (h.wx _ _ p q _ d)
  lifts := (LiftsOn.const _).sub h.lifts
  shift _ _ hx := by rw [h.shift _ hx]
  rot _ _ hx := by rw [h.rot _ hx]
  price hx := Price.one.sub (h.price hx)

/-- A useful unweighted rate for testing an infinitesimal neighborhood. -/
def pad (w : Window) := w.dl + w.fee

structure Firm (w : Window) (A : Set K4) : Prop where
  sub : A ⊆ w.zone
  wide : ∀ x ∈ A, disc (pad w) x ⊆ A

theorem Firm.near (h : Firm w A) {x} (hx : x ∈ A) : NearZ x A :=
  ((WideZ.disc ..).near mem_disc_self).mono (h.wide _ hx)

theorem Firm.inter (h : Firm w A) (g : Firm w B) : Firm w (A ∩ B) :=
  ⟨inter_subset_left.trans h.sub,
    fun _ hx _ hy => ⟨h.wide _ hx.1 hy, g.wide _ hx.2 hy⟩⟩

theorem Firm.union (h : Firm w A) (g : Firm w B) : Firm w (A ∪ B) :=
  ⟨union_subset h.sub g.sub,
    fun _ hx _ hy => Or.imp (fun a => h.wide _ a hy) (fun b => g.wide _ b hy) hx⟩

structure Shrink (w : Window) (A B : Set K4) : Prop where
  firm : Firm w B
  exists_mask : ∃ m, Mask w m ∧ (∀ x ∈ w.zone, m x ≠ 0 → x ∈ A) ∧ (∀ x ∈ B, m x = 1)

theorem Shrink.sub (h : Shrink w A B) : B ⊆ A := by
  obtain ⟨_, _, a, b⟩ := h.exists_mask
  exact fun _ hx => a _ (h.firm.sub hx) (by rw [b _ hx]; exact one_ne_zero)

theorem Shrink.inter (h : Shrink w A B) (g : Shrink w A' B') :
    Shrink w (A ∩ A') (B ∩ B') := by
  obtain ⟨_, m, a, b⟩ := h.exists_mask
  obtain ⟨_, n, c, d⟩ := g.exists_mask
  refine ⟨h.firm.inter g.firm, _, m.mul n, fun _ hx e => ?_, fun _ hx => ?_⟩
  · exact ⟨a _ hx (left_ne_zero_of_mul e), c _ hx (right_ne_zero_of_mul e)⟩
  · rw [b _ hx.1, d _ hx.2, one_mul]

theorem Shrink.union (h : Shrink w A B) (g : Shrink w A' B') :
    Shrink w (A ∪ A') (B ∪ B') := by
  obtain ⟨_, m, a, b⟩ := h.exists_mask
  obtain ⟨_, n, c, d⟩ := g.exists_mask
  refine ⟨h.firm.union g.firm, _, (m.compl.mul n.compl).compl, fun x hx => ?_, ?_⟩
  · contrapose!
    intro hx'
    have ha := not_or.mp hx'
    rw [not_imp_comm.mp (a _ hx) ha.1, not_imp_comm.mp (c _ hx) ha.2]
    simp
  · rintro _ (hx|hx)
    · simp [b _ hx]
    · simp [d _ hx]

theorem Rig.level_pad (h : Rig w s) {x y} (hx : x ∈ w.zone) (hy : y ∈ disc (pad w) x) :
    Peer (w.b.level x) (w.b.level y) := by
  obtain ⟨a, d⟩ := h.level_cost hx
  have b := Door.high_level h.regular ((mem_disc.mp hy).mono (by
    unfold pad; linarith only [d.2, h.fee_pos])
    (q := cost (w.b.level x)+_))
  exact ⟨(Fuzzy.refl _).perturb_right a.low b, (Fuzzy.refl _).perturb a.low b⟩

theorem Rig.firm (h : Rig w s) : Firm w w.zone :=
  ⟨le_rfl, fun _ hx _ hy =>
    ⟨hx.1.trans (h.level_pad hx hy).1, (h.level_pad hx hy).2.trans hx.2⟩⟩

/-! ## Level cutoffs for strict bounds -/

def Less (a b : K) := ¬ Fuzzy b a

variable {a b : K}

theorem Less.lt (e : Less a b) : a < b :=
  lt_of_not_ge fun g => e (.of_le g)

theorem Less.le (e : Less a b) : a ≤ b := e.lt.le

theorem Less.fuzzy (e : Less a b) : Fuzzy a b := .of_le e.le

theorem Less.before {c} (e : Less a b) (g : Fuzzy c a) : Less c b :=
  fun k => e (k.trans g)

theorem Less.after {c} (e : Less a b) (g : Fuzzy b c) : Less a c :=
  fun k => e (g.trans k)

theorem less_coeff {v : K} (hv : 0 < v) {a b : ℝ} (e : a < b) :
    Less (K.real a * v) (K.real b * v) :=
  fun h => (h.lt_coeff hv e).false

structure Descent (a b : K) (f : K → K) : Prop where
  lifts : Lifts f
  price (x) : Price 0 (f x)
  one {x} : Fuzzy x a → f x = 1
  zero {x} : Fuzzy b x → f x = 0
  hol {x d} : 0 < x → Low d x → Hol f (disc d x)

theorem Less.descent [ElemTheory] (e : Less a b) (hb : 0 < b) :
    ∃ f, Descent a b f := by
  have h : ¬ Fuzzy (-a) (-b) := fun k => e (Fuzzy.neg_iff.mp k)
  unfold Fuzzy at h
  push Not at h
  obtain ⟨ε, p, r⟩ := h
  rw [abs_neg, abs_of_pos hb] at r
  let q := K.real (ε/3) * b
  have qp : 0 < q := mul_pos
    (by simpa only [map_zero] using K.real_strictMono (show 0 < ε/3 by positivity)) hb
  let g := fun x => (b - x) * q⁻¹ - 1
  let f := fun x => K.smoothTransition (g x)
  have z {x} (e : Fuzzy b x) : f x = 0 := by
    refine K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ?_)
    rw [← div_eq_mul_inv, div_le_one qp]
    have l := e.neg (ε/3) (by positivity)
    rw [abs_neg, abs_of_pos hb] at l
    dsimp [q]; linarith only [l]
  refine ⟨f, ?_, fun x => Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _),
    ?_, z, ?_⟩
  · exact LiftsOn.smoothTransition ((((LiftsOn.const _).sub .id).mul (.const _)).sub (.const _))
  · intro x e
    apply K.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ qp]
    have g : Fuzzy x (K.real (1-ε) * b) :=
      e.trans_right (by rw [map_sub, map_one]; linarith only [r])
    have t := g.lt_coeff hb (b := 1-2*(ε/3)) (by linarith only [p])
    rw [map_sub, map_one, map_mul, map_ofNat] at t
    dsimp [q]; linarith only [t]
  · intro x d hx k
    rcases le_total b x with l|l
    · exact (Hol.const 0).congr fun _ hy =>
        (z ((Fuzzy.of_le l).trans ((Fuzzy.refl _).perturb_right k (mem_disc.mp hy)))).symm
    · have low : Low d q := by
        simpa only [zero_add] using (ExactPrice.real (show ε/3 ≠ 0 by positivity)).low.mul
          ((Fuzzy.of_le l).low hx.le k)
      refine (hol_smoothTransition (g x)).comp
        ((((Hol.const _).sub .id).mul (.const _)).sub (.const _)) ?_
      intro y hy
      rw [mem_disc, sub_sub_sub_cancel_right, ← sub_mul, show b-y-(b-x) = -(y-x) by abel]
      simpa only [add_neg_cancel] using (mem_disc.mp hy).neg.mul_price low.inv

theorem Descent.mask [SmearTheory] (h : Rig w s) {f} (e : Descent a b f) :
    Mask w (f ∘ w.b.level) where
  wx := by
    intro v p hp z d k
    have r : p 2 ∈ levels w := Door.level_chart h.regular hp ▸ z
    obtain ⟨l, u⟩ := h.level_cost r
    obtain rfl := k.uniq l
    refine ((e.hol (r.1.pos h.pos) k.low).comp (Hol.id.snd.apply 2) ?_).congr ?_
    · exact fun _ hz => mem_disc.mpr ((mem_box.mp hz.2 2).mono (h.chain _ u).2.2.2.1)
    · intro _ hz
      simp only [Function.comp_apply, Door.level_chart h.regular
        (SmearTheory.box_inside h.toGood hp z k _ hz.2).1]
  lifts := e.lifts.comp ((LiftsOn.const _).mul
    ((h.regular.pitch_lifts.mono (subset_univ _)).sub (.const _))) (fun _ _ => trivial)
  shift _ _ _ := by simp only [Function.comp_apply, Ann.level, h.regular.pitch_time]
  rot _ _ _ := by simp only [Function.comp_apply, Ann.level, h.regular.pitch_rot]
  price _ := e.price _

theorem Descent.air [SmearTheory] (h : Rig w s) {f} (e : Descent a b f) :
    (drum w s).Air 0 (probe w f) where
  lifts := e.lifts.comp ((LiftsOn.const _).mul ((LiftsOn.id.snd.apply 2).sub (.const _)))
    (fun _ _ => trivial)
  hol _ hz := (h.wrapped.mp (e.mask h).wx _ hz).congr fun _ hu =>
    congrArg f (h.cartesian (h.band (h.drum_good.stay hz hu).2))
  price _ _ := e.price _
  sym _ hd _ _ := by rw [probe, Prod.snd_add, Pi.add_apply, hd.1.1, add_zero]; rfl

def below (w : Window) (a : K) : Set K4 :=
  {x | x ∈ w.zone ∧ Fuzzy (w.b.level x) a}

def above (w : Window) (a : K) : Set K4 :=
  {x | x ∈ w.zone ∧ Fuzzy a (w.b.level x)}

namespace Rig
variable (h : Rig w s)
include h

theorem firm_below (a) : Firm w (below w a) :=
  ⟨fun _ hx => hx.1, fun _ hx _ hy =>
    ⟨h.firm.wide _ hx.1 hy, (h.level_pad hx.1 hy).2.trans hx.2⟩⟩

theorem firm_above (a) : Firm w (above w a) :=
  ⟨fun _ hx => hx.1, fun _ hx _ hy =>
    ⟨h.firm.wide _ hx.1 hy, hx.2.trans (h.level_pad hx.1 hy).1⟩⟩

variable [ElemTheory] [SmearTheory]

theorem lower (e : Less a b) (hb : 0 < b) : Shrink w (below w b) (below w a) := by
  obtain ⟨_, d⟩ := e.descent hb
  refine ⟨h.firm_below _, _, d.mask h, ?_, fun _ hx => d.one hx.2⟩
  exact fun _ hx n => ⟨hx, Less.fuzzy (mt d.zero n)⟩

theorem higher (e : Less a b) (hb : 0 < b) : Shrink w (above w a) (above w b) := by
  obtain ⟨_, d⟩ := e.descent hb
  refine ⟨h.firm_above _, _, (d.mask h).compl, ?_, fun _ hx => by simp [d.zero hx.2]⟩
  exact fun _ hx n => ⟨hx, Less.fuzzy (fun k => n (sub_eq_zero.mpr (d.one k).symm))⟩

end Rig

/-! ## Chamber paths -/

namespace Book

/-- A region that is a union of sectors with common upper level. -/
structure Arch (w : Window) (l u : K) (A : Set K4) : Prop extends Firm w A where
  lower : ∀ x ∈ A, Fuzzy l (w.b.level x)
  upper : ∀ x ∈ A, Fuzzy (w.b.level x) u
  cover : ∀ x ∈ A, ∃ lo U, x ∈ U ∧ U ⊆ A ∧ Firm w U ∧ w.Sector lo u U

theorem Arch.union {l u} (h : Arch w l u A) (g : Arch w l u B) : Arch w l u (A ∪ B) where
  toFirm := h.toFirm.union g.toFirm
  lower _ hx := Or.elim hx (h.lower _) (g.lower _)
  upper _ hx := Or.elim hx (h.upper _) (g.upper _)
  cover := by
    rintro _ (hx|hx)
    · obtain ⟨_, _, z, r, j⟩ := h.cover _ hx
      exact ⟨_, _, z, r.trans subset_union_left, j⟩
    · obtain ⟨_, _, z, r, j⟩ := g.cover _ hx
      exact ⟨_, _, z, r.trans subset_union_right, j⟩

abbrev span := Icc (0:ℝ) 1

structure Path (w : Window) (l : K) (u : ℝ → K) (X : ℝ → Set K4) : Prop where
  low : Less w.l l
  high : Less (u 0) w.u
  step : ∀ i ∈ span, Less l (u i)
  arch : ∀ i ∈ span, Arch w l (u i) (X i)
  shrink : ∀ i ∈ span, ∀ j ∈ span, i < j →
    Less (u j) (u i) ∧ Shrink w (X i) (X j)

variable {p : Book w} {C : ℝ} {l : K} {u : ℝ → K} {X : ℝ → Set K4}

theorem Path.gaps [SmearTheory] [ElemTheory]
    (h : Path w l u X) (r : Rig w p.shifts) (top : Fuzzy (u 0) p.sweep.t')
    (ext : X 0 ⊆ p.exterior)
    (read : ∀ U ⊆ X 0, Firm w U → p.Reading C U)
    (i : ℝ) (hi : 0 ≤ i) (j : ℝ) (ij : i < j) (hj : j ≤ 1) :
    ∃ d, p.Gap C (X i) (X j) d := by
  obtain ⟨k, ik, kj⟩ := exists_between ij
  obtain ⟨n, kn, nj⟩ := exists_between kj
  have i0 : i ∈ span := ⟨hi, ij.le.trans hj⟩
  have j0 : j ∈ span := ⟨hi.trans ij.le, hj⟩
  have k0 : k ∈ span := ⟨hi.trans ik.le, kj.le.trans hj⟩
  have n0 : n ∈ span := ⟨k0.1.trans kn.le, nj.le.trans hj⟩
  have e := h.step n n0
  obtain ⟨f, cut⟩ := (h.shrink n n0 j j0 nj).1.descent
    (r.pos.trans (h.low.lt.trans e.lt))
  have shr := (h.shrink i i0 k k0 ik).2
  obtain ⟨m, mask, sup, one⟩ := shr.exists_mask
  obtain ⟨a, b⟩ := h.shrink 0 ⟨le_rfl, zero_le_one⟩ k k0 (hi.trans_lt ik)

  refine ⟨⟨l, u n, u k, m, f⟩, ⟨h.low, e, (h.shrink k k0 n n0 kn).1, h.high.before a.fuzzy⟩,
    a.fuzzy.trans top, mask, sup, cut.air r, fun _ => cut.zero, ?_, ?_⟩
  · exact fun _ hx _ g => cut.one (g.2.trans ((h.arch j j0).upper _ hx))
  intro x hx
  have z := h.arch k k0
  obtain ⟨lo, U, xU, Ux, firm, sec⟩ := z.cover _ ((h.shrink k k0 j j0 kj).2.sub hx)
  have sub := Ux.trans b.sub
  exact ⟨lo, u k, U, xU, sec, Ux.trans shr.sub, sub.trans ext, fun _ hy => z.lower _ (Ux hy), .refl _,
    fun _ hy => (z.near (Ux hy)).mono fun _ hx => one _ hx,
    read U sub firm⟩

end Book
end Nebula.Splice
end

/-!
# Angular geometry in the window
-/

section

open ZoomCalc Ultra

namespace Nebula.Splice
open Campaign Campaign.Smear T.Glide Course Set

variable [Zoom] {w : Window} {s : K → K → Prop} {A B A' B' : Set K4}

def hood (w : Window) (d : Dial K) (j : K) : Set K4 :=
  {x | x ∈ w.zone ∧ ¬ d.Admit w.b j x}

structure Mesh (w : Window) (d : Dial K) : Prop where
  pos : 0 < d.Δ
  low : Low w.fee d.Δ

variable {d : Dial K} {j k : K}

theorem Mesh.incl (m : Mesh w d) (h : j ≤ k) : hood w d j ⊆ hood w d k :=
  fun _ hx => ⟨hx.1, fun g => hx.2 (g.mono m.pos.le h)⟩

theorem Rig.firm_hood (h : Rig w s) (m : Mesh w d) (j) :
    Firm w (hood w d j) where
  sub _ hx := hx.1
  wide _ hx _ hy :=
    ⟨h.firm.wide _ hx.1 hy, fun g => hx.2 (g.perturb h.regular h.fee_pos.le
      m.pos.le m.low (by
        rw [← neg_sub]; exact ((mem_disc.mp hy).mono (by
          unfold pad; linarith only [h.lo_du, h.span, h.fee_pos])).neg) (h.tube hx.1))⟩

/-- Regions that are angular tests on the zone. -/
structure ArcTest (w : Window) (A : Set K4) : Prop extends Firm w A where
  shape : ∃ I : Set K,
    (∀ p ∈ w.range, ∀ y ∈ I, disc (w.my p) y ⊆ I) ∧
    ∀ q ∈ w.b.pocketBand, w.b.pocketChart q ∈ w.zone →
      (w.b.pocketChart q ∈ A ↔ q 3 ∈ I)

theorem ArcTest.inter (a : ArcTest w A) (b : ArcTest w B) : ArcTest w (A ∩ B) := by
  obtain ⟨I, i, h⟩ := a.shape
  obtain ⟨J, j, k⟩ := b.shape
  exact ⟨a.toFirm.inter b.toFirm, I ∩ J,
    fun _ hp _ hx _ hy => ⟨i _ hp _ hx.1 hy, j _ hp _ hx.2 hy⟩,
    fun _ hq z => and_congr (h _ hq z) (k _ hq z)⟩

theorem Rig.y_rate (h : Rig w s) {p} (hp : p ∈ w.range) : w.fee ≤ w.my p := by
  linarith only [h.chain p hp, h.fee_pos]

theorem Rig.arcTest (h : Rig w s) (m : Mesh w d) (j) : ArcTest w (hood w d j) := by
  refine ⟨h.firm_hood m j, {y | ¬ d.Ap w.b j y}, fun _ hp _ hx _ hy g => ?_, ?_⟩
  · apply hx
    apply g.perturb m.pos.le m.low
    rw [← neg_sub]; exact ((mem_disc.mp hy).mono (h.y_rate hp)).neg
  · intro _ hq z
    simp only [hood, mem_ofPred_eq, z, true_and, Dial.admit_pocket h.regular hq]

theorem ArcTest.box [SmearTheory] (a : ArcTest w A) (h : Rig w s)
    {q p r} (hq : q ∈ w.b.pocketBand) (z : w.b.pocketChart q ∈ w.zone)
    (e : ExactPrice r (q 2)) (hp : p ∈ box (w.widths r) q) :
    w.b.pocketChart p ∈ A ↔ w.b.pocketChart q ∈ A := by
  obtain ⟨I, i, k⟩ := a.shape
  obtain ⟨m, n⟩ := SmearTheory.box_inside h.toGood hq z e _ hp
  have y : High (w.my r) (p 3 - q 3) := mem_box.mp hp 3
  obtain ⟨d, t, l⟩ := SmearTheory.prices h.toGood z
  rw [Door.level_chart h.regular hq] at l
  obtain rfl := e.uniq l
  rw [k _ hq z, k _ m n]
  refine ⟨fun g => i _ t _ g ?_, fun g => i _ t _ g (mem_disc.mpr y)⟩
  rw [mem_disc, ← neg_sub]; exact y.neg

def room (w : Window) (l u : K) (A : Set K4) : Set K4 :=
  above w l ∩ below w u ∩ A

theorem ArcTest.arch (a : ArcTest w A) (h : Rig w s) {l t u}
    (lo : w.l ≤ t) (lt : l ≤ t) (ord : t ≤ u) (up : u ≤ w.u) :
    Book.Arch w l u (room w t u A) := by
  have f := ((h.firm_above t).inter (h.firm_below u)).inter a.toFirm
  obtain ⟨I, i, k⟩ := a.shape
  refine ⟨f, fun _ hx => (Fuzzy.of_le lt).trans hx.1.1.2, fun _ hx => hx.1.2.2,
    fun _ hx => ⟨t, _, hx, subset_rfl, f, ⟨lo, ord, up⟩, f.sub, I, i, ?_⟩⟩
  intro q hq
  rw [← Door.level_chart h.regular hq]
  refine ⟨fun z => ⟨z.1.1.2, z.1.2.2, (k _ hq (f.sub z)).mp z.2⟩, ?_⟩
  rintro ⟨b, c, r⟩
  have z : w.b.pocketChart q ∈ w.zone :=
    ⟨b.trans_left lo, c.trans_right up⟩
  exact ⟨⟨⟨z, b⟩, z, c⟩, (k _ hq z).mpr r⟩

/-! ## Masks for the apertures -/

structure Light (w : Window) (d : Dial K) (j k : K) (φ : K → K) : Prop where
  uniform : UniformZ w.fee φ
  price (y) : Price 0 (φ y)
  turn (y) {v} : Turn v → φ (y+w.b.a*v) = φ y
  on {y} : d.Ap w.b k y → φ y = 1
  support {y} : φ y ≠ 0 → d.Ap w.b j y

def Lights (w : Window) : Prop :=
  ∀ d, Mesh w d → ∀ j : K, 0 ≤ j → ∃ φ, Light w d j (j+1) φ

/-- Rescale the aperture unit to use arbitrarily fine standard gaps. -/
theorem Lights.pair (a : Lights w) (m : Mesh w d)
    {i r : ℝ} (hi : 0 ≤ i) (e : i < r) :
    ∃ φ, Light w d (K.real i) (K.real r) φ := by
  let v := r-i
  have vp : 0 < v := sub_pos.mpr e
  have up : 0 < K.real v := by simpa using K.real_strictMono vp
  let d' := { d with Δ := K.real v * d.Δ }
  have m' : Mesh w d' := ⟨mul_pos up m.pos, (zero_add w.fee) ▸
    (ExactPrice.real vp.ne').low.mul m.low⟩
  let j := K.real i / K.real v
  have hj : 0 ≤ j := div_nonneg
    (by simpa using K.real_strictMono.monotone hi) up.le
  obtain ⟨φ, h⟩ := a _ m' j hj
  have edge : d'.edge w.b j = d.edge w.b (K.real i) := by
    unfold Dial.edge j d'; dsimp only
    rw [← mul_assoc, div_mul_cancel₀ _ up.ne']
  have edge' : d'.edge w.b (j+1) = d.edge w.b (K.real r) := by
    unfold Dial.edge
    rw [add_mul, one_mul, ← sub_sub, ← Dial.edge, edge]
    simp only [Dial.edge, d', v, map_sub]
    ring
  refine ⟨φ, h.uniform, h.price, h.turn, ?_, ?_⟩
  · intro y g
    apply h.on
    rcases g with l|⟨i, _, k, l⟩
    · exact .inl l
    refine .inr ⟨i, _, k, fun p hp => ?_⟩
    rw [edge']
    simpa only [map_mul, mul_assoc] using l _ (mul_pos hp vp)
  · intro y g
    rcases h.support g with l|⟨i, _, k, l⟩
    · exact .inl l
    refine .inr ⟨i, _, k, fun p hp => ?_⟩
    have z := l _ (div_pos hp vp)
    rw [edge, map_div₀, show d'.Δ = K.real v*d.Δ from rfl, ← mul_assoc, div_mul_cancel₀ _ up.ne'] at z
    exact z

theorem Rig.shrink_hood [Geo.Locate] [AxK.Theory] [SmearTheory] (h : Rig w s)
    (m : Mesh w d) (a : Lights w) {i r : ℝ} (hi : 0 ≤ i) (e : i < r) :
    Shrink w (hood w d (K.real r)) (hood w d (K.real i)) := by
  obtain ⟨φ, g⟩ := a.pair m hi e
  let rep := fun x => Classical.epsilon fun q => q ∈ w.b.band ∧ w.b.chart q = x
  let f := fun x => φ (w.b.a * rep x 3)
  have formula {q} (hq : q ∈ w.b.band) :
      f (w.b.chart q) = φ (w.b.a * q 3) := by
    let p := rep (w.b.chart q)
    have k : p ∈ w.b.band ∧ w.b.chart p = w.b.chart q :=
      Classical.epsilon_spec (p := fun r => _ ∧ w.b.chart r = w.b.chart q)
        ⟨q, hq, rfl⟩
    have deck := (h.regular.chart_eq k.1 hq).mp k.2
    change φ (w.b.a*p 3) = _
    rw [show w.b.a*p 3 = w.b.a*q 3 + w.b.a*(p-q) 3 by simp only [Pi.sub_apply]; ring]
    exact g.turn _ deck.2.2.2
  have pocket {q} (hq : q ∈ w.b.pocketBand) :
      f (w.b.pocketChart q) = φ (q 3) := by
    rw [Ann.pocketChart, Function.comp_apply, formula hq]
    change φ (w.b.a * (q 3 / w.b.a)) = _
    rw [mul_div_cancel₀ _ h.regular.a.pos.ne']
  have shift {x} (hx : x ∈ w.zone) t z :
      f (AxK.shiftT t (AxK.rot z x)) = f x := by
    obtain ⟨q, hq, rfl⟩ := h.onto hx
    have b := h.band hq
    rw [← h.regular.chart_slide b, formula, formula b]
    · change φ (_ * (q 3 + 0)) = _
      rw [add_zero]
    · change w.b.Wide (q 2 + 0)
      rwa [add_zero]
  have mask : Mask w f := by
    refine ⟨?_, ?_, fun t _ hx => by simpa [AxK.rot_zero] using shift hx t 0,
      fun z _ hx => by simpa [AxK.shiftT_zero] using shift hx 0 z,
      fun _ => g.price _⟩
    · intro _ p hp z v k
      obtain ⟨_, u, l⟩ := SmearTheory.prices h.toGood z
      rw [Door.level_chart h.regular hp] at l
      obtain rfl := k.uniq l
      exact ((g.uniform.hol (p 3)).comp (Hol.id.snd.apply 3)
        (fun _ hz => mem_disc.mpr ((mem_box.mp hz.2 3).mono (show _ ≤ w.widths v 3 from h.y_rate u)))).congr
        (fun _ hz => (pocket (SmearTheory.box_inside h.toGood hp z k _ hz.2).1).symm)
    · have l : LiftsOn (fun z : Dom => f z.2) (shop w) :=
        h.via_lifts ((g.uniform.lifts.comp ((LiftsOn.const w.b.a).mul (LiftsOn.id.snd.apply 3))
          (fun _ _ => trivial)).congr (fun _ hz => (formula (h.band hz.2)).symm))
      exact l.comp ((LiftsOn.const 0).pair .id) (fun _ hx => ⟨trivial, hx⟩)

  refine ⟨h.firm_hood m _, _, mask.compl, ?_, ?_⟩
  · intro x hx ne
    obtain ⟨q, hq, rfl⟩ := h.onto hx
    exact ⟨hx, fun ap => ne (by rw [formula (h.band hq),
      g.on ((Dial.admit_chart h.regular (h.band hq)).mp ap), sub_self])⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := h.onto hx.1
    rw [formula (h.band hq)]
    have z : φ (w.b.a * q 3) = 0 := by_contra fun n =>
      hx.2 ((Dial.admit_chart h.regular (h.band hq)).mpr (g.support n))
    rw [z, sub_zero]

end Nebula.Splice
end

/-!
# Two-tier renewal on a depth window

There are two wakes, bronze and gold, for the two targets. Each
run uses shrinking chambers. Gold improves the result of bronze,
on a smaller region (two arms).

Here we state just what is needed from the geometry and prices of
the year. Correction arguments don't depend on previous history.

-/

section

open ZoomCalc Ultra

set_option genSizeOf false
set_option genInjectivity false

namespace Nebula.Splice
open Stage Silo Stage.Scenario
open Campaign Campaign.Smear

private theorem scale_lt [Zoom] {c d : ℝ} {u v : K}
    (hu : 0 < u) (e : u ≤ v) (hd : 0 ≤ d) (k : c < d) :
    Less (K.real c * u) (K.real d * v) :=
  (less_coeff hu k).after (.of_le (mul_le_mul_of_nonneg_left e
    (by simpa using K.real_strictMono.monotone hd)))

private theorem sci [Zoom] (n : ℕ) (b : Bool) (d : ℕ) :
    K.real (OfScientific.ofScientific n b d) = OfScientific.ofScientific n b d := by
  erw [NNRatCast.toOfScientific_def, map_nnratCast]
  rfl

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

local notation "W" => Dial.W (Slip.dial z)
local notation "H" => Dial.Hdiam (Slip.dial z)
local notation "a" => Dial.a (Slip.dial y)
local notation "T" => Year.P (Slip.year y) 31
local notation "T₁" => Year.P (Slip.year z) 2
local notation "T₂" => Year.P (Slip.year z) 31
local notation "ℓ" => window.b.level
local notation "Y" => hood window (Slip.dial y)
local notation "Z" => hood window (Slip.dial z)

/-- Sufficient numerical and geometric conditions. -/
structure Setup : Prop extends Rig window sweep.shifts where
  lights : Lights window
  boost : window.b.Boosted (window.fee/10000)
  mesh : Mesh window (y).dial
  mesh' : Mesh window (z).dial
  door : 181 * (y).dial.Δ ≤ window.b.a * window.b.door / 4
  h₁ : W ≤ H
  h₂ : H ≤ a
  pad : pad window ≤ (y).x * c 70
  prices : 1e9 * window.width ≤ margin ∧ 10*margin ≤ T ∧ T ≤ T₁ ∧ T₁ ≤ T₂

theorem Setup.on (h : Setup) : Y 181 ⊆ bronze :=
  h.mesh.incl (by norm_num)

/-- Assumptions on the base fields. -/
structure Ready [Cast] [TrayBed] [Hand] : Prop extends Setup where
  lam : Price (-window.fee) hall.lam
  sound {h} : Fix h → window.Sound (base h)
  deck {h} : Fix h → Smear.Deck sweep.shifts window.zone (base h)
  small {h} : Fix h → Cost (2*margin) (base h - fun _ => window.b.gCart) window.zone

section
variable [Cast] [TrayBed] [Hand]

def solver (F : Bed → Bed) (m : K4 → K) : Book window where
  sweep := sweep
  Λ := hall.lam
  gain := margin
  cap := 20*T₂
  inlet := TrayBed.g
  exterior := Y 181
  residual h := masked m (F h) + masked (fun x => 1-m x) (bare hall.lam (base h))

structure Patch (F : Bed → Bed) (m : K4 → K) : Prop extends Ready where
  oracle : Oracle F
  mask : Mask window m
  fringe : Shrink window bronze (Y 183)
  support : ∀ x ∈ window.zone, m x ≠ 0 → x ∈ Y 183
  one_mask : ∀ x ∈ Y 181, m x = 1

namespace Patch
variable {F : Bed → Bed} {m : K4 → K} (s : Patch F m) {h : Bed}
include s

theorem use_m {x} (hx : x ∈ window.zone) (n : m x ≠ 0) : x ∈ bronze :=
  s.fringe.sub (s.support _ hx n)

theorem actual {x} (hx : x ∈ Y 181) (v) :
    (solver F m).residual h v x = F h v x := by
  simp [solver, masked, s.one_mask _ hx]

theorem masked_reg [SmearTheory] (i : Fix h) : window.Reg (masked m (F h)) where
  symm v x hx := by
    by_cases n : m x = 0
    · rw [masked, n, zero_smul]; exact Matrix.isSymm_zero
    exact (s.oracle.symm i v x (s.use_m hx n)).smul _
  wx := by
    intro v q hq zq p d
    by_cases k : window.b.pocketChart q ∈ bronze
    · exact (s.mask.wx _ _ hq zq _ d).smul (s.oracle.wx i _ _ _ hq k d)
    refine (Hol.const 0).congr fun u hu => ?_
    have zp := (SmearTheory.box_inside s.toGood hq zq d _ hu.2).2
    have b := (s.arcTest s.mesh 185).box s.toRig hq zq d hu.2
    have e : m (window.b.pocketChart u.2) = 0 := by_contra fun n => k (b.mp (s.use_m zp n))
    rw [masked, e, zero_smul]
  lifts := by
    obtain ⟨_, k, g, o⟩ := s.fringe.exists_mask
    have l := k.lifts.comp LiftsOn.id.snd (U := shop window) (fun _ hx => hx.2)
    apply LiftsOn.glue₂ (.ne l (.const 0)) (.ne l (.const 1))
    · intro _ _; exact or_iff_not_imp_left.mpr fun n => (not_not.mp n).symm ▸ zero_ne_one
    · exact (s.mask.lifts.comp LiftsOn.id.snd (fun _ hx => hx.1.2)).smul
        ((s.oracle.lifts i).mono (fun _ hx => ⟨trivial, g _ hx.1.2 hx.2⟩))
    · refine (LiftsOn.const 0).congr fun x hx => ?_
      have e : m x.2 = 0 := by_contra fun n => hx.2 (o _ (s.support _ hx.1.2 n))
      simp [Function.uncurry, masked, e]

theorem masked_deck (i : Fix h) : Smear.Deck sweep.shifts window.zone (masked m (F h)) where
  period _ x hx _ _ k := by
    rw [masked, s.mask.shift _ hx, masked]
    by_cases e : m x = 0
    · simp [e]
    rw [(s.oracle.deck i).period _ _ (s.use_m hx e) _ _ k]
  axial _ x hx _ := by
    rw [masked, s.mask.rot _ hx, masked, mul_smul_comm, smul_mul_assoc]
    by_cases e : m x = 0
    · simp [e]
    rw [(s.oracle.deck i).axial _ _ (s.use_m hx e)]

variable [SmearTheory] [ElemTheory]

theorem valid : (solver F m).Valid where
  toLoom := s.loom s.boost (window.b.center 0) (by
    intro q hq hx v k
    by_contra! n
    apply hx.2
    apply (Dial.admit_chart s.regular (s.band hq)).mpr
    refine .inr ⟨0, v, k, fun r p => ?_⟩
    rw [← mul_sub, ← sub_sub, abs_mul, abs_of_pos s.regular.a.pos]
    refine (mul_le_mul_of_nonneg_left n s.regular.a.pos.le).trans ?_
    have rp : 0 < K.real r := by simpa using K.real_strictMono p
    rw [Dial.edge]
    exact le_add_of_le_of_nonneg (by linarith only [s.door]) (mul_pos rp s.mesh.pos).le)
  lam := s.lam
  room := s.prices.1
  gain_floor := show margin ≤ 4*T from by linarith only [s.prices, s.width, s.fee_pos]
  sound i := s.sound i
  deck i := s.deck i
  small i := s.small i
  reg i := reg_add (s.masked_reg i)
    (s.mask.compl.reg (SmearTheory.reg_bare s.toGood (s.sound i) _))
  symmetry i := deck_add (s.masked_deck i)
    (s.mask.compl.deck (SmearTheory.deck_bare s.toGood (s.sound i) (s.deck i) _))
  lip := by
    intro h k i j p g v x hx
    have eq h : (solver F m).extras h v x = m x • extras F h v x := by
      simp only [Book.extras, Book.base, solver, masked, extras, base, Pi.sub_apply, Pi.add_apply,
        sub_smul, one_smul, smul_sub]
      abel
    rw [Pi.sub_apply, Pi.sub_apply, eq, eq, ← smul_sub]
    by_cases n : m x = 0
    · rw [n, zero_smul]; exact Price.zero
    exact ((s.mask.price hx).smul (s.oracle.lip i j _ g _ _ (s.use_m hx n))).mono (zero_add _).ge

theorem read [Cal.ZoomTheory] {C} {U}
    (sub : U ⊆ Y 181) (tier : C = 20*T₁ ∨ (U ⊆ gold ∧ C = 20*T₂)) (firm : Firm window U) :
    (solver F m).Reading C U where
  sub := firm.sub
  recover := by
    intro h p paid v x hx
    have cost (r) (hr : r ∈ U) : Price p (F h v r) :=
      s.actual (sub hr) v ▸ paid.2 v r hr
    rw [Book.div, (EE.Spot.divDen_linear _).congr
      (Cal.niceM_zoom.mpr (reg_hol s.toGood (s.valid.reg paid.1) v (firm.sub hx)))
      ((firm.near hx).mono fun _ hr => s.actual (sub hr) v)]
    exact s.oracle.recovery paid.1 v U p C (sub.trans s.on)
      (fun _ hx => (disc_anti s.pad).trans (firm.wide _ hx)) tier cost x hx

end Patch

theorem Ready.patch [SmearTheory] [Geo.Locate] [AxK.Theory]
    {F} (s : Ready) (g : Oracle F) : ∃ m, Patch F m := by
  have k := s.shrink_hood s.mesh s.lights (by norm_num) (show 181 < 183 by norm_num)
  have l := s.shrink_hood s.mesh s.lights (by norm_num) (show 183 < 185 by norm_num)
  simp only [map_ofNat] at k l
  obtain ⟨_, m, n, o⟩ := k.exists_mask
  exact ⟨_, s, g, m, l, n, o⟩

end

/-! ## Paths -/

def low (t : ℝ) : K := K.real (0.17e-6 + 0.06e-6*t) * W
def far (t : ℝ) : K := K.real (0.36 + 0.02*t) * H
def top (t : ℝ) : K := K.real (8 - 4*t) * a

def west (t : ℝ) := Y (K.real (180 - 35*t))
def east (t : ℝ) := Z (K.real (398 - 6*t))

def one (t : ℝ) := room window (low t) (top t) (west t)
def two (t : ℝ) :=
  room window (far t) (top t) (west t) ∪ room window (low t) (top t) (west t ∩ east t)

namespace Setup

open Book (span)

omit [Aperture] [Vista] in
theorem posW : 0 < W := mon_pos _
omit [Aperture] [Vista] in
theorem posa : 0 < a := mon_pos _

theorem cut_low : Less window.l (low 0) := by
  change Less (0.16e-6*W) _
  rw [← sci]
  exact less_coeff posW (by norm_num)

theorem cut_high : Less (top 0) window.u := by
  change Less _ (9*a)
  rw [← map_ofNat K.real]
  exact less_coeff posa (by norm_num)

theorem fits : Fuzzy (top 0) sweep.t' := by
  change Fuzzy _ (8.5*a)
  rw [← sci]
  exact (less_coeff posa (by norm_num)).fuzzy

variable (s : Setup)
include s

theorem levels {i} (hi : i ∈ span) :
    low 0 ≤ low i ∧ Less (low i) (far i) ∧ Less (far i) (top i) ∧ top i ≤ window.u := by
  obtain ⟨p, q⟩ := hi
  refine ⟨mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (by linarith)) posW.le,
    scale_lt posW s.h₁ (by linarith) (by linarith),
    scale_lt (posW.trans_le s.h₁) s.h₂ (by linarith) (by linarith), ?_⟩
  exact le_trans
    (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (by linarith)) posa.le)
    cut_high.le

theorem paths_at {i} (hi : i ∈ span) :
    Less (low 0) (top i) ∧ Book.Arch window (low 0) (top i) (one i) ∧
      Book.Arch window (low 0) (top i) (two i) := by
  obtain ⟨l, p, q, u⟩ := s.levels hi
  have g : ArcTest window (west i) := s.arcTest s.mesh _
  have e : ArcTest window (east i) := s.arcTest s.mesh' _
  have lo := cut_low.le.trans l
  have o := p.le.trans q.le
  exact ⟨(p.after q.fuzzy).before (.of_le l), g.arch s.toRig lo l o u,
    (g.arch s.toRig (lo.trans p.le) (l.trans p.le) q.le u).union
      ((g.inter e).arch s.toRig lo l o u)⟩

theorem paths [Geo.Locate] [SmearTheory] [AxK.Theory] [ElemTheory] :
    Book.Path window (low 0) top one ∧ Book.Path window (low 0) top two := by
  have step {i j : ℝ} (hi : i ∈ span) (hj : j ∈ span) (e : i < j) :
      Less (top j) (top i) ∧ Shrink window (one i) (one j) ∧ Shrink window (two i) (two j) := by
    have w : Shrink window (west i) (west j) :=
      s.shrink_hood s.mesh s.lights (by linarith only [hj.2]) (by linarith)
    have g : Shrink window (east i) (east j) :=
      s.shrink_hood s.mesh' s.lights (by linarith only [hj.2]) (by linarith)
    have p := s.pos.trans cut_low.lt
    have c := s.levels hj
    have l := s.higher («a» := low i) (less_coeff posW (by linarith)) (p.trans_le c.1)
    have r := s.higher («a» := far i) (less_coeff (posW.trans_le s.h₁) (by linarith))
      (p.trans_le (c.1.trans c.2.1.le))
    have t : Less (top j) (top i) := less_coeff posa (by linarith)
    have b := s.lower t (p.trans (s.paths_at hi).1.lt)
    exact ⟨t, (l.inter b).inter w,
      ((r.inter b).inter w).union ((l.inter b).inter (w.inter g))⟩
  exact ⟨⟨cut_low, cut_high, fun _ h => (s.paths_at h).1, fun _ h => (s.paths_at h).2.1,
      fun _ hi _ hj e => ⟨(step hi hj e).1, (step hi hj e).2.1⟩⟩,
    ⟨cut_low, cut_high, fun _ h => (s.paths_at h).1, fun _ h => (s.paths_at h).2.2,
      fun _ hi _ hj e => ⟨(step hi hj e).1, (step hi hj e).2.2⟩⟩⟩

theorem route {i} (hi : i ∈ span) : two i ⊆ one i := by
  rintro x (⟨⟨⟨u, l⟩, t⟩, r⟩ | ⟨p, r, _⟩)
  · exact ⟨⟨⟨u, (s.levels hi).2.1.fuzzy.trans l⟩, t⟩, r⟩
  · exact ⟨p, r⟩

theorem in_one : one 0 ⊆ Y 181 := by
  intro _ hx
  exact s.mesh.incl (by simp only [mul_zero, sub_zero, map_ofNat]; norm_num) hx.2

theorem in_two : two 0 ⊆ gold := by
  intro x hx
  refine ⟨s.on (s.in_one (s.route ⟨le_rfl, zero_le_one⟩ hx)), ?_⟩
  rcases hx with g|g
  · left
    rw [← sci]
    exact g.1.1.2.trans_left
      (less_coeff (posW.trans_le s.h₁) (by norm_num)).le
  · right
    exact (s.mesh'.incl (by simp only [mul_zero, sub_zero, map_ofNat]; norm_num) g.2.2).2

theorem exit {x}
    (l : 0.25e-6 * W ≤ ℓ x)
    (u : ℓ x ≤ 3*a)
    (b : ¬ (y).dial.Admit window.b 145 x) :
    x ∈ one 1 ∧ ((0.39 * H ≤ ℓ x ∨ ¬ (z).dial.Admit window.b 392 x) → x ∈ two 1) := by
  rw [← sci] at l
  rw [← map_ofNat K.real] at u
  have p : low 1 ≤ ℓ x := LE.le.trans (less_coeff posW (by norm_num)).le l
  have q : ℓ x ≤ top 1 := u.trans (less_coeff posa (by norm_num)).le
  have c := s.levels (i := 1) ⟨zero_le_one, le_rfl⟩
  have w : x ∈ window.zone :=
    ⟨.of_le (cut_low.le.trans (c.1.trans p)), .of_le (q.trans c.2.2.2)⟩
  have west' : x ∈ west 1 :=
    ⟨w, by norm_num; rwa [map_ofNat]⟩
  have i : x ∈ one 1 := ⟨⟨⟨w, .of_le p⟩, w, .of_le q⟩, west'⟩
  refine ⟨i, ?_⟩
  rintro (g|g)
  · left
    rw [← sci] at g
    exact ⟨⟨⟨w, (less_coeff (posW.trans_le s.h₁) (by norm_num)).fuzzy.trans_right g⟩, i.1.2⟩, west'⟩
  · right
    exact ⟨i.1, west', w, by norm_num; rwa [map_ofNat]⟩

end Setup

/-! ## Applying the improvement mechanism -/

variable [Cast] [TrayBed] [Hand]
variable [SmearTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory] [SolveTheory] [ElemTheory]
variable [AxK.Theory] [Geo.Locate] [EE.Theory]

namespace Patch
variable {F : Bed → Bed} {m : K4 → K} (s : Patch F m)
include s
local notation "book" => solver F m
open Book (span)

local macro "allow " s:ident : tactic =>
  `(tactic| (try dsimp only [solver, Book.floor, sweep]) <;>
    linarith only [($s).prices, ($s).width, ($s).fee_pos])

theorem runs :
    ∃ h, (book).Paid h (one 1) (14*T₁) ∧ (book).Paid h (two 1) (14*T₂) := by
  have v := s.valid
  obtain ⟨p, q⟩ := s.paths
  have start : (book).Paid 0 (one 0) (4.8*T) :=
    ⟨fix_zero _, fun _ _ hx => s.actual (s.in_one hx) _ ▸ s.oracle.start _ _ (s.on (s.in_one hx))⟩
  have half : 0.5 ∈ span := ⟨by norm_num, by norm_num⟩
  have e0 : (0:ℝ) < 0.5 := by norm_num
  have e1 : (0.5:ℝ) < 1 := by norm_num
  obtain ⟨h, j, _⟩ := v.train
    (p.gaps v.toRig Setup.fits s.in_one
      (fun _ u => s.read (u.trans s.in_one) (.inl rfl))) le_rfl e0 half.2
    start (q := 17*T₁) (by allow s) (by allow s) (by allow s) (by allow s)
  have second : (book).Paid h (two 0.5) (17*T₁) := ⟨j.1, j.2.subset (s.route half)⟩
  have top0 := (s.route (i := 0) ⟨le_rfl, zero_le_one⟩).trans s.in_one
  obtain ⟨g, k, l⟩ := v.train
    (q.gaps v.toRig Setup.fits top0
      (fun _ u => s.read (u.trans top0) (.inr ⟨u.trans s.in_two, rfl⟩))) half.1 e1 le_rfl
    second (q := 17*T₂) (by allow s) (by allow s) (by allow s) le_rfl

  have f := v.noisy k.1 j.1 l (q := 14*T₁) (by allow s) (by allow s)
  have shr := (p.shrink _ half _ ⟨zero_le_one, le_rfl⟩ e1).2
  refine ⟨g, ⟨k.1, fun t x hx => ?_⟩, k.mono (by allow s)⟩
  rw [← sub_add_cancel ((book).residual g t x) ((book).residual h t x)]
  exact (f _ _ (shr.firm.sub hx)).add ((j.2 _ _ (shr.sub hx)).mono (by allow s))

end Patch

theorem solve (r : Ready) {F} (input : Oracle F) :
    ∃ h, Fix h ∧
      ∀ v x, 0.25e-6*W ≤ ℓ x → ℓ x ≤ 3*a → ¬ (y).dial.Admit window.b 145 x →
        Price (14*T₁) (F h v x) ∧
          ((0.39 * H ≤ ℓ x ∨ ¬ (z).dial.Admit window.b 392 x) →
            Price (14*T₂) (F h v x)) := by
  obtain ⟨_, s⟩ := r.patch input
  obtain ⟨h, i, j⟩ := s.runs
  have shr := (s.paths.1.shrink _ ⟨le_rfl, zero_le_one⟩ _ ⟨zero_le_one, le_rfl⟩ zero_lt_one).2
  refine ⟨h, i.1, ?_⟩
  intro v x l u b
  obtain ⟨e, k⟩ := s.exit l u b
  rw [← s.actual (s.in_one (shr.sub e))]
  exact ⟨i.2 _ _ e, fun g => j.2 _ _ (k g)⟩

end Nebula.Splice
end

section
open ZoomCalc Ultra Stage Stage.Scenario Silo Campaign Nebula Nebula.Splice

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [VisorTheory] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Glide.Echo] [Forecast.Ready]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section
open scoped Doors
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

private theorem renewal_setup (r : Nebula.Ready) (hm : Scenario.lane = .main) :
    Setup where
  toGood := r.good
  gap d h := by
    refine le_trans ?_ (my_fee h)
    rw [show (1e-3:ℝ) = 1/1000 by norm_num, add_le_add_iff_left]
    price_tail [rates h]
  zero := Round.zero
  lights d m j hj := by
    obtain ⟨φ, h⟩ := VisorTheory.visor r.ann r.good.fee_pos m.pos m.low hj
    exact ⟨φ, h.uniform, fun x => .of_le .one (h.range x).1 (h.range x).2,
      h.turn, h.on, h.support⟩
  boost := by
    have g : spineWidth ≤ window.fee/10000 := by
      unfold spineWidth
      rw [hm]
      split
      · price_tail []
      next hl =>
        have h := Calendar.xw_all hm (i := 0) (Calendar.run (by decide))
        rw [Calendar.dw_early hl, one_mul] at h
        calc
          1e50 * (s 581 : ℝ) ≤ s 790 := by
            rw [show (1e50:ℝ) = 10^50 by norm_num]
            eprice []
          _ ≤ (y).x / (y).page.v 245 := h.le
          _ ≤ _ := by price_tail []
    have b := T.Glide.Echo.holds.boosted
    exact ⟨b.jac, b.conn, b.frame.mono (neg_le_neg g),
      b.frame_det, b.frame_inv.mono (neg_le_neg g)⟩
  mesh := ⟨(y).scale.Δ_pos, (y).scale.Δ.low.mono (by price_tail [])⟩
  mesh' := ⟨(z).scale.Δ_pos, (z).scale.Δ.low.mono (by price_tail [])⟩
  door := by
    have h : 2 * footing < (y).dialPrices.Δ := by price_tail []
    change _ ≤ hall.ann.a * hall.ann.door / 4
    ezprice +sign [(y).scale.Δ, r.ann.a.inv, r.ann.door.inv, r.ann.a.pos, r.ann.door.pos, h]
  h₁ := by doors [lengths]
  h₂ := by doors [lengths]
  pad := by unfold pad; price_tail []
  prices := by
    rw [show (1e9:ℝ) = 10^9 by norm_num]
    price_tail []

private theorem renewal_ready [ArcTheory] [Cast] [TrayBed] [Hand]
    (hm : Scenario.lane = .main) (b : Buffer) : Splice.Ready where
  toSetup := renewal_setup b.ready hm
  lam := by
    have h : Price 0 hall.m :=
      (Calendar.read_power (s 800)).2.exactPrice.price.mono
        (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _))
    exact (show Price 0 hall.lam by unfold Hall.lam; ezprice [h]).mono (by price_tail [])
  sound := b.sound
  deck := b.deck
  small k v _ hx := (b.close k v (bigger hx)).mono (by price_tail [])

end

theorem makeDynasty [Cast] [TrayBed] [Nebula.Ingress]
    [SmearTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] [SolveTheory] [ElemTheory]
    [AxK.Theory] [Geo.Locate] [EE.Theory] : Dynasty where
  solve hm _ := Splice.solve (renewal_ready hm (Ingress.buffer hm))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.makeDynasty

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
