module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mac

/-!
# Single-tone packets and slack

F.D5b (axial projection; prescribing clock mean) and D8; ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place Engine Engine.Kiln Engine.Aurora
open scoped Matrix Engine.ArrayFast Classical

-- Favor the same additive dictionary path as in Engine.Array.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-!
## The thin packet space

These packets depend on the clocks only through χ and live in the
lit region. At a late show, the holds criterion simplifies: the only
weather tests needed are on day poses. We prove stability of this
space under the differential operations of the Killing projection.
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

def tones (b : Book) : Set K :=
  {η | ∃ ζ, IntK ζ ∧ ζ ≠ 0 ∧ η = ζ*b.mz}

abbrev bench (o : Office b) : Bench :=
  ⟨b.ann, {x | b.Lit x}, b.w, o.wide, tones b⟩

abbrev play (o : Office b) (e : Age) := e.showing o.toJar
abbrev Pose (o : Office b) (e : Age) := (play o e).ZoomPose (play o e).day

/-- Equipment for a late show and its single-tone packet calculus. -/
structure Day (o : Office b) (e : Age) : Prop where
  good : (bench o).Good
  spin : (bench o).Spins
  admission : (play o e).Admission
  late : (play o e).program.stage = .late
  dx {f} : (o.hearth e).space f → ∀ i, (o.hearth e).space (Site.dx i f)
  pose {d} : Pose o e d → b.Lit (d 0).2.2 →
    Arc (fun t => (d t).2.2) ∧ Set.MapsTo (fun t => (d t).2.2) delta (disc (500*b.w) (d 0).2.2)

/-- The scalar conditions needed at a late show on one clock. -/
structure Thin (o : Office b) (e : Age) (f : PixelSite → KC) : Prop where
  light {d} : f d ≠ 0 → b.Lit d.2.2
  lift : Lifts f
  loop (a θ x z) : IntK z → f (a, θ+z, x) = f (a, θ, x)
  arc {d} : Pose o e d → Arc (fun t => f (d t))

section
variable {m : Menu}

abbrev AllSite (m : Menu) := Site (Fin (G.dim m))

def pin (z : AllSite m) : PixelSite := (z.1, chi z.2.1, z.2.2)

omit [Place.Socket] in
theorem lift_pin : Lifts (pin (m := m)) :=
  .pair LiftsOn.id.fst (.pair (LiftsOn.id.snd.fst.apply _) LiftsOn.id.snd.snd)

private def stub (m : Menu) (d : PixelSite) : AllSite m :=
  (d.1, enc 0 0 d.2.1, d.2.2)

private theorem lift_stub : Lifts (stub m) :=
  .pair LiftsOn.id.fst (.pair (liftsOn_enc (.const _) (.const _) LiftsOn.id.snd.fst)
    LiftsOn.id.snd.snd)

private theorem pin_stub (d) : pin (stub m d) = d := by simp [stub, pin]

theorem pin_seat [FourierTheory] {B : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] [Module KC B] [IsScalarTower K KC B]
    (f : PixelSite → B) (d) {l : Label m} (hl : CartInt l) :
    seat (f ∘ pin) d l = if l = 0 then f d else 0 := by
  simp only [seat, Function.comp_apply, pin, chi_enc]
  change fourierCoeffZ (fun _ => f d) _ = _
  rw [fourierCoeffZ_const _ hl]
  split <;> simp [*]

end

namespace Day

variable {o : Office b} {e : Age} (h : Day o e) {f : PixelSite → KC}
include h

private theorem cv : (play o e).canvas.Valid := h.admission.payable.canvas

omit h [Place.Socket] in
private theorem motion {d} (hd : Pose o e d) :
    (play o e).motion d ∈ (play o e).canvas.scans :=
  Or.inl ⟨d, ⟨_, rfl, hd⟩, rfl⟩

theorem width (hf : Thin o e f) : UniformZ o.wide f := by
  refine h.admission.payable.wide 0 hf.lift (fun d hd => ⟨hf.light hd, h.cv.zero d⟩) ?_
  intro d hd
  exact (hf.arc hd).congr fun t ht => by
    rw [show (play o e).dye (d t) 0 = 1 from h.cv.dye_zero (motion hd) t ht, one_mul]

private theorem regular (hf : Thin o e f) :
    Film.Regular o.wide (f ∘ pin (m := b.page)) where
  width := ⟨lift_pin.post hf.lift, fun x c hc hm =>
    (h.width hf).hol (pin x) (.pair hc.fst (.pair (hc.snd.fst.apply _) hc.snd.snd))
      (fun _ ht => by
        have p := high_prod_iff.mp (mem_disc.mp (hm ht))
        have q := high_prod_iff.mp p.2
        exact mem_disc.mpr (high_prod_iff.mpr ⟨p.1, high_prod_iff.mpr ⟨q.1.apply _, q.2⟩⟩))⟩
  loop a x θ z hz := hf.loop _ _ _ _ ((cartInt_decode.mp hz).2.2)

omit [Socket] h in
private theorem scan (hf : Thin o e f) {s} (hs : s ∈ (play o e).canvas.scans) :
    s.wash.ok (fun t => f (s.path t)) := by
  rcases hs with ⟨d, ⟨_, rfl, hd⟩, rfl⟩|⟨_, q, d, _, rfl⟩
  · exact hf.arc hd
  · exact .const (f d)

variable [FourierTheory]

theorem space (hf : Thin o e f) : (o.hearth e).space (f ∘ pin) := by
  refine ⟨⟨h.regular hf, ?_, ?_, ?_⟩, fun hi => nomatch (h.late.symm.trans hi)⟩
  · intro d l hl
    rw [pin_seat _ _ hl]
    by_cases hz : l = 0
    · subst l; exact fun _ => h.cv.zero d
    · simp only [hz, ite_false, ne_eq, not_true_eq_false, false_implies]
  · intro s hs l hl
    have v := h.cv.scans hs
    by_cases hz : l = 0
    · subst l
      refine (scan hf hs).congr fun t ht => ?_
      obtain ⟨L, w⟩ := v.rev ht
      dsimp only
      rw [h.cv.dye_zero hs t ht, w, map_zero, one_mul, pin_seat _ _ hl, ite_eq_left rfl]
    · refine (Wash.ok.const 0).congr fun t ht => ?_
      obtain ⟨L, w⟩ := v.rev ht
      dsimp only
      rw [pin_seat _ _ ((v.lat ht l).mpr hl), w, ite_eq_right ((map_ne_zero_iff _ L.injective).mpr hz), mul_zero]
  · intro x hx a θ θ' l hl
    have z (r) : f (a, r, x) = 0 := by_contradiction fun hn => hx (hf.light hn)
    rw [pin_seat _ _ hl, pin_seat _ _ hl, z, z]

theorem thin (hf : (o.hearth e).space (f ∘ pin))
    (light : ∀ d, f d ≠ 0 → b.Lit d.2.2) :
    Thin o e f where
  light := light _
  lift := (lift_stub.post hf.1.regular.width.lifts).congr fun _ _ => congrArg f (pin_stub _)
  loop a θ x z hz := by
    have p := hf.1.regular.loop a x (enc 0 0 θ) (enc 0 0 z)
      (cartInt_enc.mpr ⟨.zero, .zero, hz⟩)
    simpa [pin, chi_add] using p
  arc {d} hd := by
    have hm := motion hd
    have p : Arc (fun t =>
        ((play o e).motion d).dye t 0 * seat (f ∘ pin (m := b.page)) (d t) 0) :=
      hf.1.tunes hm _ .zero
    exact p.congr fun t ht => by
      dsimp only
      rw [h.cv.dye_zero hm t ht, one_mul, pin_seat _ _ .zero, ite_eq_left rfl]

end Day

namespace Thin

variable {o : Office b} {e : Age} {f g : PixelSite → KC}

omit [Place.Socket]

theorem van (hf : Thin o e f) {d} (hn : ¬ b.Lit d.2.2) : f d = 0 :=
  by_contradiction fun h => hn (hf.light h)

theorem zero : Thin o e 0 :=
  ⟨fun h => (h rfl).elim, .const _, fun _ _ _ _ _ => rfl, fun _ => .const _⟩

theorem add (hf : Thin o e f) (hg : Thin o e g) : Thin o e (f+g) where
  light {d} hn := by
    by_contra h
    exact hn (by rw [Pi.add_apply, hf.van h, hg.van h, add_zero])
  lift := hf.lift.add hg.lift
  loop _ _ _ _ hz := congrArg₂ (·+·) (hf.loop _ _ _ _ hz) (hg.loop _ _ _ _ hz)
  arc hd := (hf.arc hd).add (hg.arc hd)

theorem neg (hf : Thin o e f) : Thin o e (-f) where
  light hn := hf.light (neg_ne_zero.mp hn)
  lift := hf.lift.neg
  loop _ _ _ _ hz := congrArg Neg.neg (hf.loop _ _ _ _ hz)
  arc hd := (hf.arc hd).neg

theorem sub (hf : Thin o e f) (hg : Thin o e g) : Thin o e (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end Thin

abbrev AirPair := Air × K

def stick {T : Type} (f : AirPair → X → T) : PixelSite → T :=
  fun d => f (d.1, d.2.1) d.2.2

def slice {T : Type} (f : PixelSite → T) (u : AirPair) (x : X) :=
  f (u.1, u.2, x)

namespace Day

variable {o : Office b} {e : Age} (h : Day o e)
include h

theorem lit {d} (hd : Pose o e d) {t r} (ht : t ∈ delta) (hr : r ∈ delta)
    (hs : b.Lit (d t).2.2) : b.Lit (d r).2.2 :=
  (h.admission.sturdy.pose hd ht hr hs).lit.mp hs

theorem soft {f} (hf : Thin o e f) (u) : (bench o).Soft (slice f u) where
  van hx := hf.van hx
  hol x _ hc hm := (h.width hf).hol (u.1, u.2, x) (.pair (.const _) (.pair (.const _) hc))
    (fun t ht => by
      simp only [mem_disc, high_prod_iff, Prod.fst_sub, Prod.snd_sub, sub_self]
      exact ⟨.zero, .zero, hm ht⟩)

variable [ArcTheory] [TransferTheory] [FilterTheory] [FourierTheory]

theorem law {η} (ht : η ∈ tones b) :
    ModuleLaw b.ann (fun _ : AirPair => η) (fun _ f => Thin o e (stick f)) where
  weaken hf _ := hf
  zero := Thin.zero
  plus := Thin.add
  minus := Thin.sub
  dx {m f} i hf :=
    h.thin (h.dx (h.space hf) i) (fun d hn => by_contradiction fun hx =>
      hn (((h.soft hf (d.1, d.2.1)).dx h.good i).van hx))
  act {m f} k hf := {
    light := fun hn => hf.light (right_ne_zero_of_mul hn)
    lift := local_scale hf.lift
      ((h.good.lift k).comp ((LiftsOn.const η).pair LiftsOn.id.snd.snd)
        (fun _ hn => ⟨ht, hf.light hn⟩))
      (fun _ hn => (h.good.coeff ht (hf.light hn) k).price)
    loop := fun _ _ _ _ hz => congrArg (_ * ·) (hf.loop _ _ _ _ hz)
    arc := fun {d} hd => by
      change Arc (fun t => coef _ _ _ _ * stick f (d t))
      by_cases h0 : b.Lit (d 0).2.2
      · exact ((h.good.micro ht h0 k).hol (h.pose hd h0).1 (h.pose hd h0).2).mul (hf.arc hd)
      · exact (Arc.const 0).congr fun t hr => by
          have hx := mt (h.lit hd hr zero_mem_delta) h0
          rw [hf.van hx, mul_zero]
  }

end Day

end

/-!
## Thin packets on a single axial tone
-/

section

open Filter

section Local

variable [Zoom] {b : T.Glide.Ann K}

private theorem local_law [ArcTheory] (η x) :
    ModuleLaw b (fun _ : Unit => η) (fun _ f => ∀ᶠ y in nhdsZ x, f () y = 0) where
  weaken h _ := h
  zero := .of_forall fun _ => rfl
  plus f g := (f.and g).mono fun _ e => by rw [Pi.add_apply, Pi.add_apply, e.1, e.2, add_zero]
  minus f g := (f.and g).mono fun _ e => by rw [Pi.sub_apply, Pi.sub_apply, e.1, e.2, sub_zero]
  act _ f := f.mono fun _ e => by dsimp only; rw [e, mul_zero]
  dx {m f} i hf := by
    have e : f () =ᶠ[nhdsZ x] fun _ => 0 := hf
    exact (eventually_eventually_nhdsZ e).mono fun _ hy =>
      (difZ_congr hy _).trans (HasDifZ.const 0).difZ

theorem local_project [ArcTheory] {f x} (e : ∀ᶠ y in nhdsZ x, f y = 0) (η) :
    project b η f x = 0 := by
  ext i j : 1
  have h := (local_law (b := b) η x).remove (m := 0) (f := fun _ => f)
    (fun _ _ => e.mono fun _ h => by dsimp only; rw [h]; rfl) i j
  exact mem_of_mem_nhdsZ (S := {y | project b η f y i j = 0}) h

end Local

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

open Rotate Cal

abbrev Strip := PixelSite → KM

def send (m : Menu) (f : Strip) : Packet m := fun a z => f (pin (a, z))

/-- A symmetric matrix packet on one clock and one tone. -/
structure Single (o : Office b) (e : Age) (η : K) (f : Strip) : Prop where
  thin (i j) : Thin o e (fun d => f d i j)
  sym (d) : (f d).IsSymm
  move {a a' φ} : Dance b a a' φ → ∀ θ x, f (a', θ, φ.pos x) = φ.mat (f (a, θ, x))
  shift (d t) : f (north d t) = KC.phase (η*t) • f d

/-- Project on each (sky, one-clock) slice. -/
def turn (b : Book) (η : K) (f : Strip) : Strip :=
  stick fun u => project b.ann η (slice f u)

namespace Single

omit [Place.Socket]
variable {o : Office b} {e : Age} {η : K} {f : Strip} (hf : Single o e η f)
include hf

theorem lift : Lifts f := .matrix fun i j => (hf.thin i j).lift

theorem wave (u t) :
    Match (Iso.az 0 t) (KC.phase (η*t)) (slice f u) (slice f u) := by
  have h : Dance b (u.1 + Pi.single 1 t) u.1 (Iso.az 0 t) :=
    .rest (by simp) (by simp [Sky.turn])
  intro x
  rw [slice, hf.move h, show f (u.1 + Pi.single 1 t, u.2, x) = _ from hf.shift (u.1, u.2, x) t,
      Iso.mat_smul]
  rfl

end Single

namespace Day

variable {o : Office b} {e : Age} {η : K} {f : Strip} (h : Day o e)
include h

theorem calm (hf : Single o e η f) (u) : (bench o).Calm (slice f u) :=
  fun i j => h.soft (hf.thin i j) _

variable [ArcTheory] [ZoomTheory] [TransferTheory] [FilterTheory] [EE.Theory]
variable (ht : η ∈ tones b) (hf : Single o e η f)
include ht hf

private theorem preserved {φ q u v} (hr : Turned φ)
    (hh : Match φ q (slice f u) (slice f v)) :
    Match φ q (slice (turn b η f) u) (slice (turn b η f) v) := by
  have g := h.good.match_div h.spin ht hr (h.calm hf u) (h.calm hf v) hh
  have quiet (s) := h.good.diverge ht (h.calm hf s)
  have k := h.good.match_Q h.spin ht hr (quiet _) (quiet _) g
  intro x
  change slice f v (φ.pos x) - Q (bench o).b η (δ (bench o).b (slice f v)) (φ.pos x) =
    q • φ.mat (slice f u x - Q (bench o).b η (δ (bench o).b (slice f u)) x)
  rw [hh, k, ← smul_sub]
  simp [Iso.mat, mul_sub, sub_mul]

variable [ElemTheory]

private theorem done (u x) :
    (slice (turn b η f) u x).IsSymm ∧ δ b.ann (slice (turn b η f) u) x = 0 := by
  have hc := h.calm hf u
  have v := h.good.diverge ht hc
  obtain ⟨s, d⟩ := h.good.right h.spin ht v
    (fun t => h.good.match_div h.spin ht ⟨0, t, rfl⟩ hc hc (hf.wave u t)) x
  refine ⟨(hf.sym _).sub s, ?_⟩
  exact (congrFun (h.good.div_sub ht hc (h.good.solve ht v)) x).trans
    (sub_eq_zero.mpr d.symm)

theorem div_turn (u) : δ b.ann (slice (turn b η f) u) = 0 :=
  funext fun x => (h.done ht hf u x).2

theorem single_turn [FourierTheory] : Single o e η (turn b η f) where
  thin := (h.law ht).remove (m := 0) (f := slice f) hf.thin
  sym d := (h.done ht hf (d.1, d.2.1) d.2.2).1
  move {a a' φ} hd θ x := by
    have hr : Turned φ := by
      rcases hd with ⟨_, rfl⟩|⟨_, rfl⟩
      · exact .ident
      · exact ⟨_, _, rfl⟩
    have hx : Match φ 1 (slice f (a, θ)) (slice f (a', θ)) :=
      fun y => by rw [one_smul]; exact hf.move hd θ y
    simpa using! h.preserved ht hf hr hx x
  shift d t := by
    have hx : Match .ident (KC.phase (η*t))
        (slice f (d.1, d.2.1)) (slice f ((north d t).1, d.2.1)) :=
      fun y => by simpa using! hf.shift (d.1, d.2.1, y) t
    simpa using! h.preserved ht hf .ident hx d.2.2

end Day

section

variable [FourierTheory] {o : Office b} {e : Age} {ζ : K} {f : Strip}

private theorem seats (d) {l} (hl : CartInt l) :
    (send b.page f).seats d l = if l = 0 then f d else 0 :=
  pin_seat f d hl

private theorem pure_iff :
    PureTone o (send b.page f) ζ ↔ ∀ d t, f (north d t) = KC.phase (ζ*b.mz*t) • f d := by
  constructor
  · intro h d t
    have hr : channel (0 : Label b.page).1 ∈ Kin.ret :=
      Or.inl (by simp [Kin.core, channel])
    simpa [seats _ .zero, coin, channel] using h .zero hr d t
  · intro h l hl _ d t
    rw [seats _ hl, seats _ hl]
    by_cases hz : l = 0
    · subst l; simpa [coin, channel] using h d t
    · simp only [hz, ite_false, smul_zero]

omit [FourierTheory] [Request] [Design] [Forecast] [Size] [Socket] in
private theorem plain (φ : Iso) (v : KM) : (Rotate.Map.mk φ false).mat v = φ.mat v := by
  have e : v.map (Rotate.Map.mk φ false).scalar = v :=
    Matrix.ext fun i j => Rotate.Map.scalar_apply _ _
  rw [Rotate.Map.mat_apply, e]

theorem Day.packs {p : Pod o.toJar} (h : Day o p.age) (w : Latch o p.age)
    (hf : Single o p.age (p.ζ*b.mz) f)
    (vault : ∀ d, f d ≠ 0 → Vault o d.2.2)
    (reach : ∀ d, f d ≠ 0 → p.Reaches d) :
    Packs o p 0 (send b.page f) := by
  have c : Cabin o p.age (send b.page f) := {
    has := fun i j => h.space (hf.thin i j)
    symm := fun _ _ => hf.sym _
    move := by
      rintro a a' φ hd θ θ' rfl x _
      rw [plain]
      exact hf.move hd (chi θ) x
    vault := fun hn => vault _ hn }
  refine ⟨c, w.ext (w.tt_law.closed c) c ?_, pure_iff.mpr hf.shift, ?_⟩
  · intro d l hl
    rw [w.out_tt c d hl, seats _ hl]
    split
    · subst l; simp [fig, channel]
    · exact fig_zero ..
  · intro d l hl
    rw [seats _ hl]
    split
    · exact fun hn => ⟨‹_›, reach d hn⟩
    · exact fun hn => (hn rfl).elim

end

def base {m : Menu} (g : Packet m) : Strip := fun d => g d.1 (0, d.2.2)

omit [Socket] in
theorem base_send {m : Menu} {g : Packet m} (hg : center g = g) :
    send m (base g) = g := by rw [← hg]; rfl

theorem Day.single_base [FourierTheory] {o : Office b} {e : Age} {ζ : K}
    (h : Day o e) {g} (c : Cabin o e g) (hg : center g = g) (pure : PureTone o g ζ) :
    Single o e (ζ*b.mz) (base g) where
  thin i j := by
    have has : (o.hearth e).Has (send b.page (base g)) := by rw [base_send hg]; exact c.has
    exact h.thin (f := fun d => base g d i j) (has i j) fun d hn =>
      (c.vault (a := d.1) (z := (0, d.2.2)) fun hz =>
        hn (congrArg (fun v => v i j) hz)).1
  sym _ := c.symm _ _
  shift := pure_iff.mp (by rw [base_send hg]; exact pure)
  move hd _ x := by
    have hx := c.move hd (show 0 = _ from rfl) (Set.mem_univ x)
    rw [plain] at hx
    exact hx

end

/-!
## Operations on whole packets
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Zoom] {b : Book}

open Filter Cal EE.Spot

abbrev spool (b : Book) := Air × Spool b.page

def rollSlice {m : Menu} (f : Packet m) (d : Air × Spool m) : S :=
  fun x => f d.1 (d.2, x)

def pressure (b : Book) (f : Packet b.page) :=
  fun a (y : Spool b.page × X) => δ b.ann (rollSlice f (a, y.1)) y.2

/-- Project on each (sky, clocks) slice. -/
def cut (b : Book) (η : K) (f : Packet b.page) : Packet b.page :=
  fun a y => project b.ann η (rollSlice f (a, y.1)) y.2

theorem cut_send (η : K) (f : Strip) :
    cut b η (send b.page f) = send b.page (turn b η f) := rfl

variable {o : Office b} {f : Packet b.page}

def Flat (o : Office b) (f : Packet b.page) : Prop :=
  ∀ d, (bench o).Calm (rollSlice f d)

theorem Day.flat [Socket] {e : Age} (h : Day o e) {η g} (hg : Single o e η g) :
    Flat o (send b.page g) :=
  fun d => h.calm hg (d.1, chi d.2)

/-- Equipment for the posterior estimate on slack; no dependence on age. -/
structure Active (o : Office b) : Prop where
  good : (bench o).Good
  venue {x} : b.Lit x → ∀ a, o.oracle.venue a x = cart b.ann x

theorem Flat.van (hf : Flat o f) (a y) (hx : ¬ b.Lit y.2) : f a y = 0 :=
  (hf (a, y.1)).van hx

theorem Active.div [ArcTheory] [Cal.ZoomTheory] (h : Active o)
    (hf : ∀ a y, ¬ b.Lit y.2 → f a y = 0) :
    divNom o.rig f = pressure b f := by
  funext a y j
  change divDen (o.oracle.venue a) (rollSlice f (a, y.1)) y.2 j = δ b.ann _ _ _
  rw [divDen, δ]
  by_cases hx : b.Lit y.2
  · have e : cart b.ann =ᶠ[hood y.2] o.oracle.venue a :=
      mem_nhdsZ.mpr ⟨_, fun _ hz => (h.venue (h.good.wide hx hz) a).symm⟩
    rw [← chart_Γ h.good.reg (h.good.sub hx)]
    have eq : christ (o.oracle.venue a) y.2 = christ (cart b.ann) y.2 := by
      rw [christ, christ, hood_self e,
        dm_congr (cart_metric h.good.reg (h.good.sub hx)).nice e]
    rw [eq]; rfl
  · have z : rollSlice f (a, y.1) y.2 = 0 := hf a y hx
    simp [EE.divDen, z]

omit [Size] in
theorem tones_mz (b : Book) : b.mz ∈ tones b :=
  ⟨1, .one, one_ne_zero, (one_mul _).symm⟩

theorem Flat.zero : Flat o 0 := fun _ _ _ => Bench.Soft.zero

theorem Flat.sub {g} (hf : Flat o f) (hg : Flat o g) : Flat o (f-g) :=
  fun _ _ _ => (hf ..).sub (hg ..)

namespace Active

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable (h : Active o) {η : K}
include h

theorem cost_cut (ht : η ∈ tones b) (hf : Flat o f) {p} (hp : Price p f) :
    Price (p-5*o.wide) (cut b η f) :=
  fun _ _ => h.good.cost_project ht (hf _) (fun _ => hp _ _) _

section
variable [Cal.ZoomTheory]

theorem cut_sub (ht : η ∈ tones b) {g} (hf : Flat o f) (hg : Flat o g) :
    cut b η (f-g) = cut b η f - cut b η g := by
  have e (d) : project b.ann η (rollSlice f d - rollSlice g d) =
      project b.ann η (rollSlice f d) - project b.ann η (rollSlice g d) := by
    simp only [project]
    rw [h.good.div_sub ht (hf _) (hg _),
      h.good.Q_sub ht (h.good.diverge ht (hf _)) (h.good.diverge ht (hg _))]
    abel
  exact funext fun _ => funext fun _ => congrFun (e _) _

end

omit [TransferTheory] [FilterTheory] h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.cut_zero : cut b η 0 = 0 :=
  funext fun _ => funext fun _ => local_project (.of_forall fun _ => rfl) _

theorem cut_fixed (ht : η ∈ tones b) (hz : pressure b f = 0) : cut b η f = f := by
  have e (d) : δ b.ann (rollSlice f d) = 0 :=
    funext fun x => congrFun (congrFun hz d.1) (d.2, x)
  have z : Q b.ann η 0 = 0 := zero_of_price fun r =>
    (h.good.cost_Q ht (fun _ => .zero) (p := r+4*o.wide) Price.zero).mono (by dsimp [bench]; linarith)
  funext a y
  rw [cut, project, e, z, sub_zero]
  rfl

omit [ArcTheory] [TransferTheory] [FilterTheory] h in
private theorem cut_eq (a y) :
    cut b η f a y = f a y - Q b.ann η (δ b.ann (rollSlice f (a, y.1))) y.2 := rfl

theorem by_pressure (ht : η ∈ tones b) (hf : Flat o f) (hz : cut b η f = 0)
    {p} (hp : Price p (pressure b f)) :
    Price (p-4*o.wide) f := by
  intro a y
  have e : f a y = Q b.ann η (δ b.ann (rollSlice f (a, y.1))) y.2 :=
    sub_eq_zero.mp (by
      rw [← cut_eq, hz]
      rfl)
  rw [e]
  have v : Price p (δ b.ann (rollSlice f (a, y.1))) := fun x => hp a (y.1, x)
  exact h.good.cost_Q ht (h.good.diverge ht (hf _)) v _

variable {A R : Type} [Reps A R]

theorem lift_cut {η : A → K} (ht : ∀ i, η i ∈ tones b) (l : Lifts η)
    {g : A → Packet b.page} (lg : LiftsPacket g) (fg : ∀ i, Flat o (g i)) :
    LiftsPacket (fun i => cut b (η i) (g i)) := by
  let s := fun d : A × spool b => rollSlice (g d.1) d.2
  have ls : Lifts (Function.uncurry s) :=
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.fst.snd.snd.pair LiftsOn.id.snd))).post lg
  have law := h.good.jointly (η := fun d : A × spool b => η d.1)
    (LiftsOn.id.fst.post l) (fun _ => ht _)
  refine .matrix fun i j => ?_
  have r := (law.remove (f := s) (m := 0)
    (fun i j => ⟨fun _ => fg _ _ i j, ls.entry i j⟩) i j).2
  exact ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst)).pair
    LiftsOn.id.snd.snd.snd).post r

theorem lift_press {g : A → Packet b.page} (lg : LiftsPacket g) (fg : ∀ i, Flat o (g i))
    (a y) : Lifts (fun i => pressure b (g i) a y) := by
  let s := fun i => rollSlice (g i) (a, y.1)
  have ls : Lifts (Function.uncurry s) :=
    (LiftsOn.id.fst.pair ((LiftsOn.const a).pair
      ((LiftsOn.const y.1).pair LiftsOn.id.snd))).post lg
  refine .pi fun j => (LiftsOn.id.pair (.const y.2)).post
    ((h.good.jointly (.const _) (fun _ => tones_mz b)).diverge (f := s) (m := 0)
      (fun i j => ⟨fun _ => fg _ _ i j, ls.entry i j⟩) j).2

variable [IntegrationTheory]

theorem cut_center (ht : η ∈ tones b) (lf : Lifts (Function.uncurry f)) (hf : Flat o f) :
    cut b η (center f) = center (cut b η f) := by
  funext a y
  exact h.good.avg_project unitZ ht (f := fun w => rollSlice f (a, w))
    (((LiftsOn.const a).pair LiftsOn.id).post lf) (fun _ => hf _) y.2

variable [GenericTheory]

theorem cut_sum [Tabular A] (ht : η ∈ tones b) {g : A → Packet b.page}
    (lg : LiftsPacket g) (fg : ∀ i, Flat o (g i)) :
    cut b η (packetSum g) = packetSum (fun i => cut b η (g i)) := by
  funext a y
  exact h.good.avg_project (tabZ A) ht (f := fun i => rollSlice (g i) (a, y.1))
    ((LiftsOn.id.fst.pair ((LiftsOn.const a).pair
      ((LiftsOn.const y.1).pair LiftsOn.id.snd))).post lg)
    (fun _ => fg _ _) y.2

theorem press_sum [Tabular A] {g : A → Packet b.page}
    (lg : LiftsPacket g) (fg : ∀ i, Flat o (g i)) (a y) :
    pressure b (packetSum g) a y = ∫ᶻ i, pressure b (g i) a y ∂tabZ A :=
  h.good.avg_div (tabZ A) (tones_mz b) (f := fun i => rollSlice (g i) (a, y.1))
    ((LiftsOn.id.fst.pair ((LiftsOn.const a).pair
      ((LiftsOn.const y.1).pair LiftsOn.id.snd))).post lg)
    (fun _ => fg _ _) y.2

end Active

variable [IntegrationTheory]

theorem Flat.centered (hf : Flat o f) (l : Lifts (Function.uncurry f)) :
    Flat o (center f) := by
  intro d i j
  have e : (fun x => rollSlice (center f) d x i j) =
      fun x => ∫ᶻ w, rollSlice f (d.1, w) x i j ∂unitZ :=
    funext fun _ => Bench.Good.entry_int _ _ _ _
  rw [e]
  refine ⟨?_, ?_⟩
  · intro x hx
    have z (w) := (hf (d.1, w) i j).van hx
    simp only [z, integralZ_zero]
  · intro x
    exact hol_integralZ (fun _ _ => (hf _ i j).hol x)
      (fun y _ => ((((LiftsOn.const d.1).pair
        (LiftsOn.id.pair (.const y))).post (l.entry i j))).integrableZ)

section
variable {A R : Type} [Reps A R] {m : Menu} {g : A → Packet m}

omit [IntegrationTheory] in
theorem take_lift (lg : LiftsPacket g) (i) : Lifts (Function.uncurry (g i)) :=
  ((LiftsOn.const i).pair LiftsOn.id).post lg

omit [IntegrationTheory] in
theorem re_lift (lg : LiftsPacket g) {B R : Type} [Reps B R] {k : B → A} (lk : Lifts k) :
    LiftsPacket (g ∘ k) :=
  ((LiftsOn.id.fst.post lk).pair LiftsOn.id.snd).post lg

theorem center_lift [GenericTheory] (lg : LiftsPacket g) :
    LiftsPacket (center ∘ g) :=
  LiftsOn.integralZ_finite
    ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd.snd))).post lg)

theorem center_sum [GenericTheory] [Tabular A] (lg : LiftsPacket g) :
    center (packetSum g) = packetSum (center ∘ g) := by
  funext a y
  exact integralZ_swap_finite (f := fun w i => g i a (w, y.2))
    ((LiftsOn.id.snd.pair ((LiftsOn.const a).pair
      (LiftsOn.id.fst.pair (.const y.2)))).post lg)

end

end

/-!
## Slack: orthogonality and the posterior estimate
-/

section

open scoped ZoomCalc.Tablet

section Orthogonality
variable [Zoom] [GenericTheory] [FourierTheory] [IntegrationTheory]
variable {A R : Type} [Reps A R] [Tabular A]

omit [FourierTheory] in
private theorem comm {g : K → A → KC} (l : Lifts (Function.uncurry g)) (k : K) :
    fourierCoeffZ (fun t => ∫ᶻ a, g t a ∂tabZ A) k =
      ∫ᶻ a, fourierCoeffZ (fun t => g t a) k ∂tabZ A := by
  simp only [fourierCoeffZ_apply, waveZ, pairZ_k]
  refine (integralZ_congr (g := fun t => ∫ᶻ a, KC.wave (-k*t) • g t a ∂tabZ A) ?_).trans
    (integralZ_swap_finite (((LiftsOn.const _).mul LiftsOn.id.fst).wave.mul (l.restrict _)))
  exact fun t _ => map_integralZ _ (g t) (LinearMap.mulLeft K _)

private theorem orthogonal {r : A → K} (lr : Lifts r) (ir : ∀ a, CartInt (r a))
    (inj : Function.Injective r) {v : A → KC} (lv : Lifts v)
    (nil : ∀ a, r a ≤ 0 → v a = 0) {p}
    (hp : ∀ t, Price p (∫ᶻ a, waveZ (r a) t • v a + waveZ (-(r a)) t • star (v a) ∂tabZ A))
    (b) : Price p (v b) := by
  by_cases hs : r b ≤ 0
  · rw [nil b hs]; exact .zero
  let g := fun t a => waveZ (r a) t • v a + waveZ (-(r a)) t • star (v a)

  have l : Lifts (Function.uncurry g) := by
    change Lifts (fun z : K × A => g z.1 z.2)
    simp only [g, waveZ, pairZ_k]
    exact .add (((LiftsOn.id.snd.post lr).mul LiftsOn.id.fst).wave.mul (LiftsOn.id.snd.post lv))
      (((LiftsOn.id.snd.post lr).neg.mul LiftsOn.id.fst).wave.mul (LiftsOn.id.snd.post lv).conj)
  have c (a) : fourierCoeffZ (fun t => g t a) (r b) = if a = b then v a else 0 := by
    unfold g
    rw [fourierCoeffZ_add, fourierCoeffZ_waveZ_smul _ (ir a) (ir b),
        fourierCoeffZ_waveZ_smul _ (ir a).neg (ir b)]
    split
    · rename_i he
      obtain rfl := inj he
      rw [ite_eq_left rfl, ite_eq_right (by intro h; exact hs (by linarith)), add_zero]
    · rename_i he
      rw [ite_eq_right (show a ≠ b by rintro rfl; exact he rfl), zero_add]
      split
      · rw [nil _ (by linarith), star_zero]
      · rfl
  rw [← tabInt_ite_eq' b v]
  simp only [← c, ← comm l]
  exact price_fourierCoeffZ (l.restrict _ |>.integralZ_finite) (fun t _ => hp t) _

end Orthogonality
variable [Request] [Design] [Forecast] [E.Size] [Zoom] {b : Book}

open Filter Cal

abbrev Coin (b : Book) := ↥b.vault.set

abbrev cash (i : Coin b) : K := i.val.val

def note (i : Coin b) : K := if 0 < cash i then cash i * b.mz else b.mz

omit [E.Size] in section

theorem cash_lift : Lifts (cash (b := b)) :=
  J.Zed.lifts_val_iff.mpr LiftsOn.id.val

theorem pos_lift : Lifts (fun i : Coin b => 0 < cash i) :=
  J.Zed.lifts_lt (.const 0) LiftsOn.id.val

theorem note_lift : Lifts (note (b := b)) :=
  pos_lift.if_then_else (cash_lift.mul (.const _)) (.const _)

theorem note_tone (i : Coin b) : note i ∈ tones b := by
  unfold note
  split
  · rename_i hp; exact ⟨_, i.val.int, hp.ne', rfl⟩
  · exact tones_mz b

end

variable {o : Office b} {m : Menu}

def twin (f : Packet m) : Packet m := f + companion f

def full {A R : Type} [Reps A R] [Tabular A] (g : A → Packet m) :=
  twin (packetSum g)

theorem full_pair {A R : Type} [Reps A R] [Tabular A] (g : A → Packet m) :
    full g = packetSum (twin ∘ g) := by
  rw [full, twin, companion_packetSum, ← linear_packetSum.map_add]
  rfl

theorem full_sub {A R : Type} [Reps A R] [Tabular A] (f g : A → Packet m) :
    full (f-g) = full f - full g := by
  simp only [full, twin, linear_packetSum.map_sub f g, linear_companion.map_sub (packetSum f) (packetSum g)]
  abel

def Gyrates (η : K) (f : Packet m) : Prop :=
  ∀ a y z, f (a + Pi.single 1 z) y = KC.phase (η*z) • f a y

theorem Single.gyrates [Socket] {e η f} (hf : Single o e η f) :
    Gyrates η (send b.page f) :=
  fun a y z => hf.shift (pin (a, y)) z

theorem Gyrates.sub {η} {f g : Packet m} (hf : Gyrates η f) (hg : Gyrates η g) :
    Gyrates η (f-g) := by
  intro a y z; simp only [Pi.sub_apply, hf _ _ _, hg _ _ _, smul_sub]

open EE.Spot

private def double : KC →ₗ[K] KC :=
  LinearMap.id + (starLinearEquiv K (A := KC)).toLinearMap

variable {f : Packet b.page}

private theorem Flat.both (hf : Flat o f) : Flat o (twin f) := by
  intro d i j
  let s := fun x => rollSlice f d x i j
  change (bench o).Soft (double ∘ s)
  have c : (bench o).Soft s := hf d i j
  exact ⟨fun hx => by rw [Function.comp_apply, c.van hx, map_zero],
    fun x _ ha hm => (c.hol x ha hm).linear _⟩

variable [ArcTheory]

private theorem press_map (hf : Flat o f) (L : KC →ₗ[K] KC) {a a'} {g : Packet b.page}
    (e : ∀ y i j, g a' y i j = L (f a y i j)) (y j) :
    pressure b g a' y j = L (pressure b f a y j) := by
  simp only [pressure, δ, dm, Matrix.of_apply, rollSlice, e, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have c := nice_zoom.mp ((hf (a, y.1) i j).nice' y.2)
    exact ((c.hasDifZ _).linear L).difZ
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Γ, KC.ofK, ← Algebra.smul_def, map_smul]

private theorem press_wave (hf : Flat o f) {η} (hf' : Gyrates η f) (a y z j) :
    pressure b (twin f) (a + Pi.single 1 z) y j =
      KC.phase (η*z) • pressure b f a y j + star (KC.phase (η*z) • pressure b f a y j) := by
  let L := double.comp (LinearMap.mulLeft K (KC.phase (η*z)))
  have d (v) : L v = KC.phase (η*z) • v + star (KC.phase (η*z) • v) := rfl
  rw [← d]
  exact press_map hf L (a := a) (fun y i j => by
    rw [d, twin, Pi.add_apply, Pi.add_apply, companion, hf' a y z]; rfl) y j

private theorem pressure_zero (o : Office b) : pressure b 0 = 0 :=
  funext fun a => funext fun y => funext fun j =>
    press_map (o := o) Flat.zero 0 (a := a) (a' := a) (g := 0) (fun _ _ _ => rfl) y j

/-- Positive tones with zero projected part. -/
structure Tail (o : Office b) (g : Coin b → Packet b.page) : Prop where
  lift : LiftsPacket g
  nil (i) : cash i ≤ 0 → g i = 0
  flat (i) : Flat o (g i)
  gyr (i) : Gyrates (cash i * b.mz) (g i)
  zero (i) : cut b (note i) (g i) = 0

def Slack (o : Office b) : Set (Packet b.page) := {f | ∃ g, Tail o g ∧ full g = f}

theorem slack_zero : 0 ∈ Slack o := by
  refine ⟨0, ⟨.const _, fun _ _ => rfl, fun _ => .zero, ?_, fun _ => cut_zero⟩, ?_⟩
  · intro _ a y z; simp only [Pi.zero_apply, smul_zero]
  · rw [full, linear_packetSum.map_zero, twin, companion_zero, add_zero]

variable [TransferTheory] [FilterTheory]

theorem Active.slack_sub [ZoomTheory] (h : Active o) {f f'} (hf : f ∈ Slack o)
    (hf' : f' ∈ Slack o) : f - f' ∈ Slack o := by
  obtain ⟨g, x, rfl⟩ := hf
  obtain ⟨g', y, rfl⟩ := hf'
  exact ⟨g-g', {
    lift := x.lift.sub y.lift
    nil := fun i e => by rw [Pi.sub_apply, x.nil i e, y.nil i e, sub_zero]
    flat := fun i => (x.flat i).sub (y.flat i)
    gyr := fun i => (x.gyr i).sub (y.gyr i)
    zero := fun i => by
      rw [Pi.sub_apply, h.cut_sub (note_tone i) (x.flat _) (y.flat _), x.zero, y.zero, sub_zero]
  }, full_sub ..⟩

def Active.slack [ZoomTheory] (h : Active o) : AddSubgroup (Packet b.page) where
  carrier := Slack o
  zero_mem' := slack_zero
  add_mem' hf hg := by simpa using h.slack_sub hf (h.slack_sub slack_zero hg)
  neg_mem' hf := by simpa using h.slack_sub slack_zero hf

namespace Tail
variable (h : Active o) {g : Coin b → Packet b.page} (t : Tail o g)
include t

omit [ArcTheory] [TransferTheory] [FilterTheory] in
private theorem twin_lift : LiftsPacket (twin ∘ g) :=
  .matrix fun i j => (t.lift.entry i j).add (t.lift.entry i j).conj

include h
variable [ZoomTheory] [GenericTheory] [IntegrationTheory]

private theorem press (a y) :
    divNom o.rig (full g) a y = ∫ᶻ i, pressure b (twin (g i)) a y ∂tabZ (Coin b) := by
  rw [full_pair, h.div _, h.press_sum t.twin_lift (fun _ => (t.flat _).both)]
  · rfl
  · intro a y hn
    rw [packetSum, integralZ_congr (g := fun _ => 0) _, integralZ_zero]
    exact fun i _ => (t.flat i).both.van a y hn

private theorem see (mz : b.mz ≠ 0) (a y j) (r : K) :
    divNom o.rig (full g) (a + Pi.single 1 (2*K.pi*r/b.mz)) y j =
      ∫ᶻ i, waveZ (cash i) r • pressure b (g i) a y j +
        waveZ (-cash i) r • star (pressure b (g i) a y j) ∂tabZ (Coin b) := by
  rw [t.press h, integralZ_apply]
  refine integralZ_congr fun i _ => ?_
  rw [press_wave (t.flat i) (t.gyr i)]
  have eq : KC.phase (cash i * b.mz * (2*K.pi*r/b.mz)) = waveZ (cash i) r := by
    simp only [waveZ, pairZ_k, KC.wave]; congr 1; field_simp
  rw [eq, star_smul]
  have c : star (waveZ (cash i) r) = waveZ (-cash i) r := by
    simp only [waveZ, pairZ_k, neg_mul]; exact KC.conj_wave _
  rw [c]

variable [FourierTheory]

private theorem estimate (mz : b.mz ≠ 0) {p} (hp : Price p (divNom o.rig (full g))) (i) :
    Price (p-4*o.wide) (g i) := by
  apply h.by_pressure (note_tone _) (t.flat i) (t.zero i)
  intro a y j
  exact orthogonal cash_lift (fun i => cartInt_k.mpr i.val.int)
    (fun _ _ e => Subtype.ext (J.Zed.ext e))
    ((h.lift_press t.lift t.flat a y).apply j)
    (fun i hi => by rw [t.nil i hi, pressure_zero o]; rfl)
    (fun r => by rw [← t.see h mz]; exact hp _ _ _) i

end Tail

theorem Active.posterior [ZoomTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
    (h : Active o) (mz : b.mz ≠ 0) {u} (hc : Price u (tabCard (Coin b)))
    (hf : f ∈ Slack o) (p) (hp : Price p (divNom o.rig f)) :
    Price (u + (p-4*o.wide)) f := by
  obtain ⟨g, t, rfl⟩ := hf
  have s : Price (u + (p-4*o.wide)) (packetSum g) :=
    fun a y => price_tabInt hc ((LiftsOn.id.pair (.const (a, y))).post t.lift)
      (fun i => t.estimate h mz hp i a y)
  exact s.add (fun _ _ _ _ => (s _ _ _ _).conj)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
